# The public server

The game runs on a Linux machine without root, behind a reverse proxy that does HTTPS and forwards
to port 8080. One nginx serves the site and passes `/lean/` to the bridge; the bridge keeps a pool
of Lean REPLs, each in bubblewrap.

| File | What |
|---|---|
| `bridge.py` | Lean for the game: `/start`, `/check`, `/step`, `/simp` (see its docstring) |
| `nginx.conf` | the site and `/lean/` on 8080, a limit on requests per visitor |
| `systemd/` | the two user services, `probgame-bridge` and `probgame-web` |
| `deploy.sh` | fetch, build, restart |
| `nng-repl.sh` | the Natural Number Game in the style of the game, at `/nng-repl/` and `/nng-hhu/` (below) |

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
`main`, served at `/main/` (`/show/` and `/monad/`, editions until 2026-12-02, lead there).
`journalctl --user -u probgame-bridge -f` shows what Lean is asked (a line per request).

## The sandbox

Each REPL runs in `bwrap --unshare-all`: no network, its own processes, and a file system that is
read-only and shows only `/usr`, the Lean toolchain, the journal and the REPL, with a `/tmp` of
64 MB. Lean code from visitors (`#eval` with IO, `run_tac`) can neither reach out nor read the
home directory. A request may take `TIMEOUT` seconds (then the REPL is restarted), a REPL
`MEMORY_GB` (then it is killed), and the bridge accepts only the game's own contexts (`ALLOWED`).

## The Natural Number Game at /nng-repl/

[nng-verso](https://github.com/pfaffelh/nng-verso), branch `main`: nng4 with the stage of this game,
played against the Lean REPL. It has a bridge of its own, the user service `nng-repl-bridge` (this
`bridge.py`, `import Game` in nng4, one REPL, at most 4 GB; port 8092), which nginx serves at
`/nng-repl/lean/`; the site is `~/lean/sites/nng-repl`. The same site, built with `NNG_SERVER=/hhu`,
is at `/nng-hhu/` (`~/lean/sites/nng-hhu`): it plays against the Lean Game Server of the HHU
Düsseldorf through the proxy `/hhu/` (in `nginx.conf`, only nng4's routes), so that the REPL and the
HHU's server can be compared side by side. nng4 needs the Lean version of the REPL (that of the
journal). After `deploy.sh`:

```bash
~/lean/probability-game/server/nng-repl.sh --start   # the first time; later without --start
```

It clones or updates `~/lean/nng-repl` (with the submodule nng4, Mathlib from the cache), builds
nng4 and the site, and restarts the bridge when what it runs has changed.
`journalctl --user -u nng-repl-bridge -f` shows the requests.
