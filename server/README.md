# The public server

The game runs on a Linux machine without root, behind a reverse proxy that does HTTPS and forwards
to port 8080. One nginx serves the site and passes `/lean/` to the bridge; the bridge keeps a pool
of Lean REPLs, each in bubblewrap.

| File | What |
|---|---|
| `bridge.py` | Lean for the game: `/start`, `/check`, `/event`, `GET /health` (see its docstring); each proof is one command of the REPL, with the goals of each line from the info tree |
| `nginx.conf` | the sites and the bridges on 8080 (gzip, a limit on requests per visitor, the redirects of old addresses) |
| `systemd/` | the two user services, `probgame-bridge` and `probgame-web` |
| `deploy.sh` | fetch, build, restart (see below) |
| `build-sites.sh` | builds the site into `<sites>/main.new`, with the contexts the bridge accepts (`allowed.txt`) |
| `journal.rev` | the commit of the journal the game is built on |
| `stats.py`, `serverstats.py`, `sitemap.py` | what players do, the load of the server, the sitemap |
| `home/` | the start page `/` with the tiles of the games |

## What the machine needs (once, by its administrators)

* packages `bubblewrap`, `nginx`, `git`, `curl`, `python3`, `libc6-dev` (the C headers; a C
  compiler is not needed: without one, `deploy.sh` compiles the little C there is with the clang of
  the Lean toolchain);
* `loginctl enable-linger <user>`, so that the user services run without a login;
* user namespaces for `bwrap` (on Ubuntu 26.04 the `apparmor` package allows them with its
  profile `bwrap-userns-restrict`);
* no connections from the machine into the internal network.

## The first time

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
mkdir -p ~/lean && cd ~/lean
git clone -b master https://github.com/pfaffelh/journal.git
git clone https://github.com/pfaffelh/probability-game.git
git clone https://github.com/leanprover-community/repl.git
~/lean/probability-game/server/deploy.sh --start
```

After that, `~/lean/probability-game/server/deploy.sh` brings the server to the newest commit of
`main`, served at `/pg/`; the bridge at `/pg/lean/`. Old addresses lead there (`/main/`, until
2026-12-14; `/probability-game/`; `/show/` and `/monad/`, editions until 2026-12-02; the worlds that
were merged; `/pg/Circuits/`, now `/pg/Bool/`). In this order: pull; the journal at the commit of
`journal.rev` (a newer journal reaches the game only when `journal.rev` names it); the REPL; the site
into `sites/main.new`; `nginx -t`; the bridge restarted if its code, its contexts or the journal
changed; then the new site switched in, nginx reloaded, and `/pg/lean/health` awaited.
`journalctl --user -u probgame-bridge -f` shows what Lean is asked (a line per request).

## What players do

The game sends events (a level opened, solved, the time played at it, lines Lean does not take, taps
on Tips) with a random id made anew with each page (a world) and stored nowhere, no address; the bridge appends them to `~/lean/events.jsonl`
(`EVENTS` in the service). Not from browsers driven by a program (the tests). Per level:

    python3 ~/lean/probability-game/server/stats.py ~/lean/events.jsonl [--since 2026-12-06] [--world Bernoulli] [--errors 3]

## The sandbox

Each REPL runs in `bwrap --unshare-all`: no network, its own processes, and a file system that is
read-only and shows only `/usr`, the Lean toolchain, the journal and the REPL, with a `/tmp` of
64 MB. Lean code from visitors (`#eval` with IO, `run_tac`) can neither reach out nor read the
home directory. A request may take `TIMEOUT` seconds (then the REPL is restarted), a REPL
`MEMORY_GB` (then it is killed), and the bridge accepts only the game's own contexts (`ALLOWED`).

## The other games: /nng-repl/ and /fg/

[nng-verso](https://github.com/pfaffelh/nng-verso): nng4 with the stage of this game, at `/nng-repl/`
against the Lean REPL (its own bridge, `repl/bridge.py` there, a copy of this `bridge.py`; the user
service `nng-repl-bridge`, port 8092, which nginx serves at `/nng-repl/lean/`). The Filter Game
([filter-game](https://github.com/pfaffelh/filter-game)) is at `/fg/`, with its own bridge and its
deploy `deploy/fg.sh` there. The Natural Number Game's deploy is in nng-verso (`deploy/nng-repl.sh`, see `repl/README.md` there); it needs this
game's REPL (`~/lean/repl`) and nginx. After `deploy.sh`:

```bash
~/lean/nng-repl/deploy/nng-repl.sh --start   # the first time; later without --start
```

`journalctl --user -u nng-repl-bridge -f` shows the requests.
