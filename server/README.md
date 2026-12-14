# The public server

The game runs on a Linux machine without root, behind a reverse proxy that does HTTPS and forwards
to port 8080. One nginx serves the site and passes `/lean/` to the bridge; the bridge keeps a pool
of Lean REPLs, each in bubblewrap.

| File | What |
|---|---|
| `bridge.py` | Lean for the game: `/start`, `/check`, `/simp` (see its docstring); each proof is one command of the REPL, with the goals of each line from the info tree |
| `nginx.conf` | the site and `/lean/` on 8080, a limit on requests per visitor |
| `systemd/` | the two user services, `probgame-bridge` and `probgame-web` |
| `deploy.sh` | fetch, build, restart |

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
`main`, served at `/pg/` (`/main/`, its address until 2026-12-14, `/probability-game/`, and `/show/` and `/monad/`, editions until 2026-12-02, lead there); the bridge at `/pg/lean/` (and `/lean/`).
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

## The Natural Number Game at /nng-repl/ and /nng-hhu/

[nng-verso](https://github.com/pfaffelh/nng-verso): nng4 with the stage of this game, at `/nng-repl/`
against the Lean REPL (its own bridge, `repl/bridge.py` there, the same as this `bridge.py`; the user
service `nng-repl-bridge`, port 8092, which nginx serves at `/nng-repl/lean/`), and at `/nng-hhu/`
against the Lean Game Server of the HHU through the proxy `/hhu/` (in `nginx.conf`, only nng4's
routes). Its deploy is in nng-verso (`deploy/nng-repl.sh`, see `repl/README.md` there); it needs this
game's REPL (`~/lean/repl`) and nginx. After `deploy.sh`:

```bash
~/lean/nng-repl/deploy/nng-repl.sh --start   # the first time; later without --start
```

`journalctl --user -u nng-repl-bridge -f` shows the requests.
