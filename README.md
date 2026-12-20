# The Probability Game

Online at https://lean.mathematik.uni-freiburg.de/pg/. A game in the style of the Natural Number
Game: probability theory in Lean, from `Bool` to the hypergeometric distribution, on plain Mathlib
measures (`Measure` with `IsProbabilityMeasure`, as Mathlib's PR #34138 has them unbundled).

**The worlds** (121 levels): Bool, ℝ≥0∞, Discrete, [0, 1], Bernoulli, Binomial, Uniform,
Hypergeometric, and the Lexicon of every move, tactic and rule. Each world ends in a boss.

## How it is played

A level is either a *board* followed by its proof, or a proof alone:

* A board finds the statement: a circuit of gates (`not`, `and`, `or`) and Bernoulli trials, or
  distributions as bar charts that moves (maps) push forward; checked exactly, for every `p`.
* The proof is in Lean, one tactic per line, with an inventory of tactics and theorems that grows
  from level to level. A few rules are given (as Peano's axioms in the NNG); a lemma the player
  proves is unlocked after its level. `simp` is the game's: `simp only` with the simp rules of the
  inventory. Everything can be played by taps: a tap on a theorem offers the tactics it fits.

A world's page is a *stage* as high as the screen: one level at a time, a dot per level, the board
or the proof in the middle, the inventory beside it, the tool bar below (one row of symbols on
phones). A level's text is a tip that appears once (under *Tips* again); a tip at a word of the goal
appears where that word is. The front page leads to *Start* or *Continue*; a map of the worlds shows
what is done. English and German (the switch EN | DE in the header).

Progress is kept in the browser, per level under the name of the lemma the level proves (else a
hash of its statement), so that levels can be moved without losing it.

## How it works

* The site is a static [Verso](https://github.com/leanprover/verso) document (Lean v4.36.0). A world
  is `ProbGame/Worlds/NN-World.lean`; a level is a directive of `ProbGame/Level.lean`
  (`::::circuit`, `::::leanonly`, `::::quiz`) with `:::en` / `:::de` texts, `:::hint` tips and
  `:::solution` blocks (2–4 per level; not in the page, read by the tests). `ProbGame/Lexicon.lean`
  is written by `tests/uses.py`.
* `ProbGame/game.js` plays it in the browser (inlined into every page, with `game.css`): the boards
  with exact fractions, the stage, the inventory (`INVENTORY`, with the statements in `LEAN_SIGS`),
  the proof line by line against Lean, progress, the two languages.
* `Lean/Rules.lean` (and `Lean/WorldBool.lean` for the Bool boards) is the Lean context of the
  levels: the game's definitions and notation, the given rules and the player's lemmas, all proved.
  It has no `import`: the bridge puts `import Journal.Notes.RandDoUnbundled` in front (the
  [journal](https://github.com/pfaffelh/journal), which has Mathlib), so the editor shows it with
  errors and `./check-proofs.sh` checks it.
* `server/bridge.py` runs a pool of Lean REPLs (in bubblewrap on the server) and checks a proof
  line by line: `/start` loads the statement in the context of its level, `/check` returns the goals
  after each line. See [server/README.md](server/README.md) for the public server.

A level:

```
::::leanonly (proof := "(p : I) : IsProbabilityMeasure (Ber p)") (lemma := "Ber_total, prob_Ber")
    (new := "…") (uses := "…")
:::en
*Title.* What the level is about.
:::
:::de
*Titel.* Worum es geht.
:::
:::solution
```
…
```
:::
::::
```

`new` is what the level brings into the inventory, `lemma` the lemma it becomes for the levels after
it, `uses` what the level shows (written by `tests/uses.py` from the solutions; `-x` takes `x`
away). The inventory of a level is what the levels before it brought (Verso's traverse pass,
`ProbGame/Level.lean`). A line with a tactic or theorem that is not in the inventory is refused
before Lean sees it. Why a level shows what it shows: [INVENTORY.md](INVENTORY.md).

## Working on it

```bash
lake build && lake exe probgame          # the site in _out/html-multi
python3 tests/uses.py                    # the uses of every level, and the Lexicon
python3 tests/sigs.py                    # the statements of the inventory (after changing Lean/Rules.lean)
KEEPGOING=1 ./check-proofs.sh            # the contexts and every solution, in the journal
```

A bridge on your machine (it answers only pages of this machine):

```bash
cd ~/Code/lean/journal && BASE="import Journal.Notes.RandDoUnbundled" \
  REPL=~/Code/lean/repl-v4.36/.lake/build/bin/repl python3 -I ~/Code/lean/probability-game/server/bridge.py 8091
```

and the site served with `python3 -m http.server 8004 --directory <sites>` (`tests/dev.sh <sites>`
builds into `<sites>/main`), opened with `?backend=http://127.0.0.1:8091`. The browser tests use
the installed Chrome (`cd tests && npm install` once):

```bash
cd tests
node playthrough.mjs [World …]           # plays the worlds as a player does: boards, then proofs
node stage.mjs                           # the stage in five screen sizes
node language.mjs                        # EN and DE on every page
```

with `BASE=…/pg/` and `BACKEND=…/pg/lean` for the public server. `tests/alt.py` checks other
solutions as the game would, `tests/tactics.py` counts where each tactic is used.

Deploy: commit, push, then `ssh polya '~/lean/probability-game/server/deploy.sh'`.

## License

Apache 2.0, see `LICENSE`.
