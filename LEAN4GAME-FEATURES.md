# What the Probability Game has that lean4game does not

[The Probability Game](https://lean.mathematik.uni-freiburg.de/pg/) is a static Verso site with a small Lean bridge. This list shows what it does beyond lean4game, each with a level where you can see it. The links open the level directly.

Compared with the current state of lean4game (main). Things lean4game has by now are left out, such as hovering over the parts of the goal.

## Playing without a keyboard

### Tapping a rule asks for the tactic

Tap a rule in the inventory, then choose the tactic: `rw`, `rw at h`, `rw ←`, `simp_rw`, `apply`, `exact`. Choosing the tactic is what players should learn. This way the whole game can be played on a phone.

Example: [Discrete 5](https://lean.mathematik.uni-freiburg.de/pg/Discrete/#level-5)

### Arguments suggested from the goal

When a rule fits at several places of the goal, the game offers it with the matching arguments. In the induction step these are `binomial_succ`, `binomial_succ p n` and `binomial_succ p (n + m)`. So players say without a keyboard which place to rewrite. The same works for `add_comm a` and `mass_not P b`.

Example: [Binomial 5 (mid-boss)](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-5)

### A row of keys from the context

Above the inventory are the names from the goal (variables, hypotheses such as `ih`), plus `←`, a space for arguments, delete and clear.

Example: [Binomial 13](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-13)

## New kinds of levels

### A board before the proof

Players build a circuit of Bernoulli trials and gates until its distribution is the target distribution. The game checks this exactly, for every `p`. Lean confirms the result: board and target must have the same normal form. Then players prove in Lean what the board shows. The level's dot turns half green, then green.

Example: [Binomial 5](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-5), [Bool 1](https://lean.mathematik.uni-freiburg.de/pg/Circuits/#level-1)

### Quiz: which statements does this tactic prove?

Given a tactic, such as `rw [add_comm]`, players pick the statements it proves from several. Lean checks every statement.

Example: [ℝ≥0∞ 4](https://lean.mathematik.uni-freiburg.de/pg/ENNReal/#level-4), [Bool 14](https://lean.mathematik.uni-freiburg.de/pg/Circuits/#level-14)

### Gaps in the statement

The statement has a gap with choices, such as `a + 0 = ⟦a ‖ a, 0⟧`. Players fill it in correctly first, then prove the statement.

Example: [ℝ≥0∞ 2](https://lean.mathematik.uni-freiburg.de/pg/ENNReal/#level-2), [Binomial 12](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-12)

## Display

### Hovering over the statement too, and types at the arrows

Hovering over a part of the statement shows its type, its form with the implicit arguments, and the docstring. This works before the first line is written. The switch `↑:` writes the types right at every cast, such as `(↑p : ℝ≥0∞)`. Both appear only in the worlds where types change; before that they would only distract.

Example: [[0, 1] 1](https://lean.mathematik.uni-freiburg.de/pg/Unit-Interval/#level-1), [Bernoulli 10 (boss)](https://lean.mathematik.uni-freiburg.de/pg/Bernoulli/#level-10)

### No `inst✝`

Every type class assumption has a name (`hP : IsProbabilityMeasure P`). The game hides pure plumbing such as `DecidableEq` or `MeasurableSpace` in the statement and the goal.

Example: [Discrete 1](https://lean.mathematik.uni-freiburg.de/pg/Discrete/#level-1)

### Lean errors in plain words

The game translates common messages, in English and German. For example, *Function expected* becomes: “The rule takes fewer arguments here: only those written in front of the colon in its statement.”

Example: [ℝ≥0∞ 10](https://lean.mathematik.uni-freiburg.de/pg/ENNReal/#level-10) (try `exact ne_top_of_le_one` without an argument)

## Inventory and tips

### The inventory makes players choose

Next to the rules a level needs, it shows a few plausible others: partners like `Ber_false` next to `Ber_true`, and rules of the same family. Working through the inventory one by one does not reach the goal.

Example: [Bernoulli 2](https://lean.mathematik.uni-freiburg.de/pg/Bernoulli/#level-2)

### A `simp` of its own

In the game, `simp` is exactly `simp only` with the inventory rules marked as simp. So players see what `simp` may use, and it never solves a goal with rules they do not have yet.

Example: [Discrete 12](https://lean.mathematik.uni-freiburg.de/pg/Discrete/#level-12)

### Tips at the place they are about

A tip appears at the statement box, the word in the statement, the rule in the inventory, or the gap it explains, once, when it is needed. A tip at the statement box keeps the statement in view while it is read. Afterwards the Tips button shows only the tips that have already come.

Example: [Discrete 1](https://lean.mathematik.uni-freiburg.de/pg/Discrete/#level-1) (tip at `hP : IsProbabilityMeasure P`), [Binomial 5](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-5) (tip at `binomial_succ`), [Uniform 2](https://lean.mathematik.uni-freiburg.de/pg/Uniform/#level-2) (tip at the statement box)

### A lexicon of all rules and all texts

One page with every tactic and rule and its statement, followed by all texts of the game: world intros, level texts and tips, in English and German. It can be searched with Ctrl+F. A script builds the page from the world files.

Example: [Lexicon](https://lean.mathematik.uni-freiburg.de/pg/Lexicon/)

## Technology and authoring

### Static site, small bridge

The game is a static Verso site. Lean runs behind a small bridge on the Lean REPL. It loads a level's context once and then checks the proof line by line. It accepts only contexts whose SHA-256 is on its list. Without Lean, the boards still play.

Example: every page

### Levels without numbers

A level is one block, without a number. What it adds to the inventory follows from the order, which Verso collects at build time. So a level can be moved or removed without renumbering anything. When a level moves, the players' progress moves with it.

Example: [Binomial 11](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-11) (moved here from place 9 today)

### Several solutions per level, all checked

Every level has two to four sample solutions. Lean checks all of them (`check-proofs.sh`). A browser plays every world through as a player would, also by taps only, and checks the stage at five screen sizes. A script derives from the solutions which rules a level shows.

Example: [Binomial 15](https://lean.mathematik.uni-freiburg.de/pg/Binomial/#level-15)

### Statistics per level

Without names or IP addresses, the game reports what happens in a level: opening, solving, time played, lines Lean rejects, and tips opened. This shows where players get stuck.

Example: [front page](https://lean.mathematik.uni-freiburg.de/pg/) (section “Statistics”)
