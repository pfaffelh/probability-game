#!/usr/bin/env bash
# On the server (without root): fetch, build and restart the game. Everything lives in ~/lean:
#   journal/            the journal (Journal.Notes.RandDoUnbundled), at the commit of server/journal.rev
#                       (the one the solutions were checked with), with Mathlib from the cache
#   repl/               leanprover-community/repl, built with the journal's toolchain
#   probability-game/   this repository, branch main (the bridge runs from here)
#   sites/main          the built site, served at /pg/ (sites/pg links it; server/build-sites.sh)
#   sites/home          the start page at / (server/home), with the sitemap (server/sitemap.py)
#   nginx/              nginx's prefix: `sites` links ~/lean/sites
#   allowed.txt         the contexts the bridge accepts (Lean/Rules.lean, Lean/World*.lean)
#   contexts/           these contexts, which the bridge elaborates ahead (WARM)
# The first time: clone the three repositories into ~/lean (see server/README.md).
set -euo pipefail
L=$HOME/lean
export PATH=$HOME/bin:$HOME/.elan/bin:$PATH

# bash reads a script while it runs it: after the pull, the rest is done by the new version
if [ -z "${DEPLOY_PULLED:-}" ]; then
  git -C $L/probability-game pull -q --ff-only
  DEPLOY_PULLED=1 exec $L/probability-game/server/deploy.sh "$@"
fi

# The C files of Verso's Markdown package (MD4Lean) are compiled with `cc` (only compiled: Lean links
# with its own toolchain); they need the C headers of the system (libc6-dev). Without a C compiler on
# the system, `cc` is the clang of the Lean toolchain, with clang's own headers from the toolchain.
if [ -x /usr/bin/cc ]; then
  rm -f ~/bin/cc
else
  T=$(cd $L/probability-game && lean --print-prefix)
  mkdir -p ~/bin && rm -f ~/bin/cc
  cat > ~/bin/cc <<EOF
#!/bin/sh
# made by server/deploy.sh: the clang of the Lean toolchain, with its headers and those of the system
exec $T/bin/clang -isystem $T/include/clang "\$@"
EOF
  chmod +x ~/bin/cc
fi

# (the journal at the commit the game was checked with, not at what its master is today: a change
# there, or a newer Mathlib, reaches the game when server/journal.rev names it)
git -C $L/journal fetch -q origin
git -C $L/journal checkout -q --detach "$(cat $L/probability-game/server/journal.rev)"
(cd $L/journal && lake exe cache get >/dev/null && lake build Journal.Notes.RandDoUnbundled)
# the REPL at the tag of the journal's Lean version (when the REPL has one), built with that toolchain
v=$(sed 's/.*://' $L/journal/lean-toolchain)
git -C $L/repl fetch -q --tags origin || true
if git -C $L/repl rev-parse -q --verify "refs/tags/$v" >/dev/null; then git -C $L/repl checkout -q -f "$v"; fi
cp $L/journal/lean-toolchain $L/repl/lean-toolchain && (cd $L/repl && lake build)
# The site is built beside the one that is served (sites/main.new), and put in place only when the
# bridge has the new contexts: a new page would send a context the old bridge refuses.
NOSWAP=1 $L/probability-game/server/build-sites.sh $L/sites
# (the start page at /, with the cover of nng4 for its tile)
rm -rf $L/sites/home.new && cp -r $L/probability-game/server/home $L/sites/home.new
cp $L/nng-repl/nng4/images/cover.png $L/sites/home.new/nng-cover.png 2>/dev/null || true
cp $L/sites/allowed.txt $L/allowed.txt
rm -rf $L/contexts && mv $L/sites/contexts $L/contexts
mkdir -p $L/nginx/tmp && ln -sfn $L/sites $L/nginx/sites
# (a configuration nginx cannot read stops the deploy here, before anything is switched)
/usr/sbin/nginx -t -q -p $L/nginx -c $L/probability-game/server/nginx.conf -e stderr

# the new site in place of the old one (the game is served at /pg/: sites/pg links sites/main)
switch() {
  rm -rf $L/sites/main.old
  if [ -d $L/sites/main ]; then mv $L/sites/main $L/sites/main.old; fi
  mv $L/sites/main.new $L/sites/main && rm -rf $L/sites/main.old
  ln -sfn main $L/sites/pg
  rm -rf $L/sites/home && mv $L/sites/home.new $L/sites/home
  python3 $L/probability-game/server/sitemap.py $L/sites
}

mkdir -p ~/.config/systemd/user && cp $L/probability-game/server/systemd/*.service ~/.config/systemd/user/
systemctl --user daemon-reload
# (the bridge only when what it runs has changed: the contexts, itself, the journal, the REPL; a
# restart ends the sessions of all players, and the contexts have to be elaborated again)
stamp=$(cat $L/allowed.txt $L/probability-game/server/bridge.py $L/probability-game/server/systemd/probgame-bridge.service $L/repl/.lake/build/bin/repl | sha256sum)-$(git -C $L/journal rev-parse HEAD)
if [ "${1:-}" = --start ]; then
  systemctl --user enable probgame-bridge probgame-web
  switch
  systemctl --user restart probgame-bridge probgame-web
elif systemctl --user -q is-active probgame-bridge; then
  if [ "$stamp" != "$(cat $L/bridge.stamp 2>/dev/null)" ]; then
    systemctl --user restart probgame-bridge
  else
    echo "bridge unchanged: not restarted"
  fi
  switch
  systemctl --user reload probgame-web
else
  switch
fi
# Do they answer? The bridge needs a while until its REPLs have loaded the journal.
if systemctl --user -q is-active probgame-bridge; then
  for _ in $(seq 1 150); do curl -fsS -m 3 -o /dev/null http://127.0.0.1:8091/health 2>/dev/null && break; sleep 2; done
  if curl -fsS -m 5 http://127.0.0.1:8091/health; then
    echo; echo "$stamp" > $L/bridge.stamp
  else
    echo "the bridge does not answer:"; journalctl --user -u probgame-bridge -n 30 --no-pager; exit 1
  fi
  curl -fsS -m 10 -o /dev/null http://127.0.0.1:8080/pg/ || { echo "the site does not answer at http://127.0.0.1:8080/pg/"; exit 1; }
fi
systemctl --user --no-pager status probgame-bridge probgame-web | grep -E '●|Active' || true
