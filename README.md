# The Probability Game

Online at https://lean.mathematik.uni-freiburg.de/main/ (the branch `main`). The editions `show`
(the boards alone) and `monad` (with the grid) ended on 2026-12-02; their branches are kept.

Distributions as bar charts. A distribution (a probability measure, in Lean a `Measure` with `IsProbabilityMeasure`) is
drawn as a bar over each point of its space, as high as the point's mass; a *move* applies a map to
it, the mass of each point goes to its image (animated), and where several points have the same image
the masses add up. The new distribution is the *image measure* (pushforward)
$P \circ f^{-1}$. Tapping a bar shows its preimage.

Every level has two parts, as in the Natural Number Game: first the **statement**, found on a board
(a circuit of gates and Bernoulli trials, a distribution, a map; checked exactly for every $p$), then the
**proof** in Lean, one tactic after another, with an inventory of tactics and theorems that grows
from level to level. Many levels are in Lean only. A few rules are given (as Peano's axioms in the
NNG); the lemmas the player proves are unlocked after their levels. `simp` is the game's: `simp only`
with the simp-marked rules of the inventory. A level's dot is half green after the board, green after
the proof.

**The worlds** (main, the first version): Bool, ℝ≥0∞, DiscreteMeasure, [0, 1], Bernoulli, Multi-Stage
Experiments, Counting, Sequences, Binomial, and the Lexicon. Conditioning and the worlds after
Binomial (Geometric, Thinning, ℝ, Hypergeometric, Uniform) are in the branch `later-worlds`.
What each is for, its tactics and the path of its levels: [WORLDS.md](WORLDS.md); what is open:
[PLAN.md](PLAN.md).

## How it is played

A world's page is a *stage* as high as the screen, as in the
[Incredible Proof Machine](https://github.com/pfaffelh/ipm): one level at a time, nothing to scroll.
On top the world, the name of the level and a dot per level (← → go to the previous and next
level); in the middle the board, with the moves (or building blocks) in a column beside it (below
it on phones), or the proof once the board is solved; below, a line that says what to do next, and
the tool bar: Undo, Start over, Lean (what Lean makes of the board), Tips, Proof/Board, Next (at the
last level: the next world). On phones the tool bar is one row of symbols at the bottom. There is
no text above the board: a level's text is under *Tips* and appears once, when the level is first
played (with the text of the world at the first level), together with the moves new in the level,
drawn as maps; the text of a proof appears when the proof is first opened, with the tactics and
rules new in it. The proof has the inventory in a column beside it (below on phones).
`tests/stage.mjs` checks the stage on every world in five screen sizes.

In place of the table of contents, a *map of the worlds*: a circle per world with the share of its
levels done (☰ on phones). The front page has one big button, *Start* or *Continue* (where one left
off). The *lexicon* (`ProbGame/Lexicon.lean`, filled by `game.js`) shows every move and building
block with its picture, and every tactic and rule, of the game.

## How it works

* The site is a static [Verso](https://github.com/leanprover/verso) document (Lean v4.36.0, as the
  journal); a level is a directive of `ProbGame/Level.lean` (`::::circuit`, `::::leanonly`,
  `::::quiz`), with `:::en` and `:::de` texts.
* `ProbGame/game.js` plays it in the browser: exact fractions, the moves as maps, the pushforward,
  the animation, the preimage of a tapped bar, the Lean expression of the moves played, one
  level at a time with a dot per level, progress in the browser, English or German (the switch EN | DE in the header, as in the IPM; texts in `:::en` and `:::de`, headings translated by `game.js`).
* `Lean/*.lean` are the Lean contexts of the levels (`Lean/WorldBool.lean` for the Bool boards,
  `Lean/Rules.lean` for everything else). They are not modules: they have no `import`, the bridge
  puts `import Journal.Notes.RandDoUnbundled` in front, and this project (Verso) does not
  have the journal and Mathlib. So the editor shows them with errors;
  `./check-proofs.sh` checks them, and every solution of the levels, in the journal.

## The proofs

* `Lean/Rules.lean` is the context of the proofs: the rules, stated with `Ber p`, `binom p n`,
  `dirac`, `do_rand` and `P.map f` (masses as `P {b}`, Mathlib's names for the laws: `dirac_bind`,
  `bind_bind`, …), proved from the journal, and the lemmas of the player. The bridge loads it
  once (`/start` with the context and `example <statement>`) and checks a proof line by line
  (`/check`).
* A level is one block, with all that belongs to it, and no number:

  ```
  ::::leanonly (proof := "(p : I) (b : Bool) : (Ber p).map (fun _ => b) = dirac b")
      (lemma := "Ber_const") (new := "bool_ext") (uses := "bool_ext, map_true, apply, rw")
  :::proofen … ::: :::proofde … :::  the texts of the proof (`:::hint` for a tip at a word)
  :::solution
  ```
  apply bool_ext
  …
  ```
  :::
  :::solution                        (several: 2–4 natural solutions)
  …
  :::
  ::::
  ```

  `new` is what the level brings into the inventory; `lemma` the lemma it becomes (for the levels
  after it); `uses` the theorems and tactics shown in the level (written by `tests/uses.py` from the
  solutions); `play` the moves that solve its board; `:::solution` its proof as a player types it. The solution is not in the
  page; the tests read it from the source (`tests/levels.py`).
* The inventory of a level is what the levels before it in its group brought (`chance`; `bool` for
  *True and False*, `walk` for *Walking on the Grid*): Verso's traverse pass collects it
  (`ProbGame/Level.lean`), so that a level can be moved or removed alone. `INVENTORY` in `game.js`
  only says what each tactic, rule and lemma is; a line is refused before Lean sees it when it uses
  a tactic or theorem that is not in the inventory (or anything from Mathlib or the journal by its
  full name). Texts refer to levels by their names, not by numbers.
* A world `W` is `ProbGame/Worlds/NN-W.lean` (numbered in the order of the game, module `ProbGame.Worlds.«NN-W»`); its rules are in `Lean/Rules.lean` (with the proved
  lemmas). After a change there: `python3 tests/sigs.py` (the statements in the inventory's popup),
  and the bridge must accept the new context (`ALLOWED`, see below). `./check-proofs.sh` checks every solution with Lean, `python3 -I tests/proofs.py` plays them
  through the bridge, `node tests/play.mjs` plays the site (`ONLY=<page>` for one world).

## Lean as the referee

The game is built on plain `Measure`, as Mathlib's PR #34138 has it (unbundled): the journal's
`Journal.Notes.RandDoUnbundled` with `do_rand`, `binom` and `iidSequence`; `Ber p` is Mathlib's
`bernoulliMeasure true false p` with `p : unitInterval`, its complement `σ p`. (Until 2026-12-04 the
game was built on a type `DiscreteMeasure`; that version is the branch `type_discrete_measure`.) After each move the game asks Lean for the normal form of
the state: the moves played as a `Measure`, e.g. `((Ber p).map not).map Bool.toNat`,
simplified with `#simp only [rules]`; the rules are those of the level's context and lemmas of
the journal (`Ber_not`, `map_dirac`). The normal form is shown below the board
(`map Bool.toNat (Ber (σ p))`), and a level is solved when the distribution is the target and Lean gives
the state and the target the same normal form, so that it holds for every `p`. Different correct
ways to the target lead to the same normal form; a wrong one does not.

Lean runs in the bridge `server/bridge.py` (copied from nng-verso's `repl/bridge.py`), on the Lean REPL, with
`Journal.Notes.RandDoUnbundled` as its base:

```bash
cd ~/Code/lean/journal && BASE="import Journal.Notes.RandDoUnbundled" \
  REPL=~/Code/lean/repl-v4.36/.lake/build/bin/repl python3 -I ~/Code/lean/probability-game/server/bridge.py 8091
# then the site with ?backend=http://127.0.0.1:8091
# ALLOWED=<file>: only the contexts whose SHA-256 is in the file (sha256sum Lean/*.lean), as on the server
```

Without the bridge the boards still play (exactly, for every `p`), with a note that Lean is not
connected; the proofs need it. (The REPL with all of Mathlib loaded needs about 7 GB; `DiscreteMeasure` imports all of
Mathlib, and importing only what it needs would make that much smaller.)

## Building

```bash
lake build && lake exe probgame          # writes the site to _out/html-multi
cd _out/html-multi && python3 -m http.server 8004
./check-proofs.sh                        # the contexts and all solutions, in the journal
python3 -I tests/proofs.py               # the solutions through the bridge, line by line
node tests/language.mjs                  # EN and DE on every page
BASE=http://127.0.0.1:8004/ node tests/playthrough.mjs <World>   # a world as a player plays it (mouse, stage)
node tests/play.mjs [desktop|phone]      # every level in Chrome: board, then proof (playwright-core)
node tests/stage.mjs                     # the stage: tips, tool bar, nothing to scroll, five screen sizes
```

## License

Apache 2.0, see `LICENSE`.
