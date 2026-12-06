# The levels: content and dependencies (state of 2026-12-06)

Every level of the game, world by world in game order: 139 levels in 11 worlds. For each level: what it asks and brings, which earlier levels its solutions build on, which later levels build on it, and whether it serves the goal of its world. See WORLDS.md for the worlds themselves.

## How the dependencies were computed

- **Levels.** A level is a directive block `::::circuit`, `::::leanonly` or `::::quiz` (any number of colons ≥ 3) in `ProbGame/Worlds/*.lean`. They are numbered 1, 2, … in file order, as in the game; quizzes count.
- **Kinds.** *board + Lean*: a circuit board, then the proof (`::::circuit`). *fill board + Lean*: a `::::leanonly` level with a board to fill in (`board := "maps"` or `"bind"`). *Lean only*: `::::leanonly`. *quiz*: `::::quiz`, which statements a tactic proves.
- **Statements.** `⟦a⟧` marks a gap; `a` is its correct answer (the choices are left out).
- **Items a level uses.** The entries of its `uses` attribute (written by `tests/uses.py` from *all* its `:::solution` blocks, not only the first) that actually occur in one of its solutions. `uses.py` also adds the *partners* of a theorem (for example `Ber_total` beside `mass_total`) so that the inventory offers a choice; a partner is shown, not used, and is left out here. (Without this filter, Discrete 4 would depend on Bernoulli 3.) For a quiz, the items are the theorems and tactics in its `tactic` attribute. `-x` in `uses` (the level takes `x` away) is noted, not counted.
- **Where an item comes from.** The first level in game order that has the item in `lemma` (proved there) or `new` (a tactic or a given rule shown there for the first time). Every used item has such a level: rules from Mathlib or `Lean/Rules.lean` enter the inventory through the `new` of a level (for example ℝ≥0∞ 1 brings `zero_add`, `add_comm`, …). So no item is "given" without a level, and no level uses an item before the level that brings it.
- **Depends on** lists, for each earlier level, the items of it that the solutions use. **Needed by** lists, for each item a level brings, the later levels (any world) that use it; long lists are counted per world.
- **Not counted.** Uses that no solution names: `simp` uses the simp-marked rules of the inventory (`SIMP_ITEMS` in game.js) without naming them, `push_cast` the rules tagged `push_cast` (`mass_mul`, `mass_zero`, `mass_one`, `symm_twice`, `mass_pow`), and `IsProbabilityMeasure` instances come from Mathlib, not from the lemmas `prob_dirac`, `prob_map`, `prob_Ber`. Such items are marked where they occur. Syntax such as `←` is no inventory item. Hint texts are not read.
- **Map** (`PREDS` in game.js): Bool → Discrete ← ℝ≥0∞; Discrete → Bernoulli ← [0, 1]; Bernoulli → Several Trials; Several Trials → Counting → Binomial → Multi-Stage Experiments → Hypergeometric; Binomial → Sequences. ℝ≥0∞ and [0, 1] are side worlds with no way in; Multi-Stage Experiments and Hypergeometric are a side way after Binomial, Sequences another. The sections below are in file order (Multi-Stage Experiments before Counting). Dependencies follow the file order, not the map: ℝ≥0∞ uses `rw` from Bool 3, and [0, 1] uses `exact` and `apply` from ℝ≥0∞, although the map has no way from Bool into ℝ≥0∞ or from ℝ≥0∞ into [0, 1].

## Levels that nothing later depends on

**A. Levels that bring a lemma or a new item, none of which any later level uses (15).** The first candidates for cutting (bosses among them are the end of their world, not candidates).

- Bool 4, *Always true, without always true*: `Bool.or_not_self` (in the game's simp set)
- Bool 7, *Never both*: `Bool.and_not_self` (in the game's simp set)
- Bool 10, *bif with !c*: `Bool.cond_not`
- Discrete 10, *Surely a distribution*: `prob_dirac` (Lean takes the instance from Mathlib)
- Discrete 16, *A move keeps the whole mass*: `prob_map` (Lean takes the instance from Mathlib)
- [0, 1] 4, *What is left to one*: `eq_symm_of_add`
- [0, 1] 5, *Taken and divided away*: `mass_mul_div`, `mass_ne_zero`, `ENNReal.mul_div_cancel_right`
- [0, 1] 7, *Boss, part 2: the rest of the rest*: `one_sub_symm`
- Bernoulli 6, *Flip `Ber p`*: `Ber_not`
- Several Trials 7, *Both `true`*: `Ber_and`
- Binomial 9, *B(2, p) * B(2, p) = B(4, p)*: `binom_add`
- Binomial 19, *The end, for now*: `binom_formula`
- Hypergeometric 8, *Drawing all the balls*: `hyper_all`
- Sequences 6, *The mass of a list*: `seq_mass`, `List.length_cons`
- Sequences 7, *Boss: binom counts*: `binom_eq_count`

**B. Levels that bring nothing (no lemma, no new item), so nothing can depend on them (40).** Quizzes, practice levels and bosses. Whether they are worth their place is a question of the world's goal, not of dependencies.

- Bool: 14 (*Quiz: what `revert f b; decide` proves*), 15 (*Quiz: what `cases x <;> rfl` proves*), 17 (*The boss: exactly one*)
- ℝ≥0∞: 3 (*Brackets, and `←`*), 4 (*Quiz: where `rw [add_comm]` rewrites*), 6 (*Multiplying out*), 11 (*Boss*)
- Discrete: 3 (*Quiz: what `exact mass_total _` proves*), 4 (*Nothing at true*)
- Bernoulli: 7 (*Surely `false`, but there is no “always `false`”*), 8 (*Flipped twice*)
- Several Trials: 1 (*Two trials*), 5 (*At least one true*), 6 (*Quiz: what the game's `simp` proves*), 14 (*One `Ber p` too many*), 16 (*Boss: exactly one `true`*)
- Multi-Stage: 1 (*A gate of your own*), 2 (*Two steps: `bind`*), 3 (*Only after true*), 4 (*One more try*), 5 (*A `Ber` that remembers*), 6 (*A chain: flip, and flip back*), 7 (*One step forward*), 8 (*A distribution that stays*), 10 (*A chain that forgets*), 11 (*Boss: three tries*)
- Counting: 2 (*Surely zero*), 4 (*Two coins, counted*), 5 (*Three coins*), 7 (*The majority of three*), 8 (*Boss: the majority, weighed*)
- Binomial: 3 (*The number of `true`*), 4 (*Quiz: which blocks are `binom`*), 5 (*Three times `Ber p`*), 6 (*The majority of three*)
- Hypergeometric: 4 (*One of each*), 10 (*Put back*), 11 (*Put back: two colours*), 13 (*The second ball*), 15 (*Boss: when the white ball comes*)

**C. Levels where part of what they bring is never used later (16).** The level is needed, the listed items are not.

- Bool 6: `Bool.and_self` (in the game's simp set)
- Bool 13: `Bool.apply_apply_apply`
- ℝ≥0∞ 7: `tsub_zero` (in the game's simp set)
- ℝ≥0∞ 9: `top_add`, `add_top`
- Discrete 1: `prob_iff`
- [0, 1] 1: `mass_zero` (in the game's simp set; a `push_cast` rule), `mass_pow` (a `push_cast` rule)
- [0, 1] 2: `mass_le_mass`, `le_one_I`
- [0, 1] 3: `symm_twice` (a `push_cast` rule)
- Bernoulli 1: `Ber_apply_true`
- Bernoulli 2: `Ber_apply_false`
- Bernoulli 3: `prob_Ber` (Lean takes the instance from Mathlib)
- Binomial 7: `binom_never`
- Binomial 15: `mul_assoc`
- Hypergeometric 3: `dirac_one_zero`
- Hypergeometric 12: `mass_mul_real`
- Hypergeometric 14: `mass_add_mul_real`

## 1. Bool (17 levels)

*File `ProbGame/Worlds/01-Bool.lean`, page "Circuits". Start of the game. Leads to Discrete.*

**Goal.** A circuit is a function, and a function on `Bool` is its truth table: two circuits are equal when all rows agree. Tactics: `rfl`, `rw`, `cases`, `<;>`, `revert`, `decide`.

### Bool 1. A wire

- **Content.** Board + Lean. Statement: `(x : Bool) : x = x`. New tactic: `rfl`.
- **Depends on.** Nothing.
- **Needed by.** `rfl`: 33 levels: 12 in Bool, 2 in Discrete, 2 in Several Trials, 2 in Multi-Stage, 3 in Counting, 6 in Binomial, 5 in Hypergeometric, 1 in Sequences.
- **Why.** The entry point: the board and Lean on the trivial circuit. It brings `rfl`, which 32 later levels use.

### Bool 2. Not

- **Content.** Board + Lean. Statement: `(!true) = false ∧ (!false) = true`. Proves `Bool.not_true`, `Bool.not_false`. New tactic: `constructor`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `Bool.not_true`: 15 levels: 6 in Bool, 4 in Discrete, 2 in Bernoulli, 1 in Several Trials, 2 in Sequences; `Bool.not_false`: 14 levels: 6 in Bool, 5 in Discrete, 1 in Bernoulli, 1 in Several Trials, 1 in Sequences; `constructor`: 11 levels: 3 in Bool, 1 in ℝ≥0∞, 1 in Discrete, 1 in Multi-Stage, 2 in Binomial, 2 in Hypergeometric, 1 in Sequences.
- **Why.** The truth table of `not` as two rules, proved by computing. They are used in 15 later levels, so this level carries weight.

### Bool 3. Flipped twice

- **Content.** Board + Lean. Statement: `(x : Bool) : (!(!x)) = x`. Proves `Bool.not_not`. New tactics: `cases`, `rw`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`).
- **Needed by.** `Bool.not_not`: Discrete 14, Discrete 15, Bernoulli 8; `cases`: 33 levels: 12 in Bool, 11 in Discrete, 5 in Several Trials, 1 in Multi-Stage, 2 in Counting, 2 in Sequences; `rw`: 108 levels: 7 in Bool, 10 in ℝ≥0∞, 18 in Discrete, 6 in [0, 1], 6 in Bernoulli, 12 in Several Trials, 9 in Multi-Stage, 4 in Counting, 16 in Binomial, 13 in Hypergeometric, 7 in Sequences.
- **Why.** The first equality of circuits proved row by row (`cases`): exactly the goal of the world. It brings `cases` and `rw`, used all through the game.

### Bool 4. Always true, without always true

- **Content.** Board + Lean. Statement: `(x : Bool) : (x || !x) = true`. Proves `Bool.or_not_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`).
- **Needed by.** Nothing: `Bool.or_not_self` (in the game's simp set) is never used later.
- **Why.** Practice of `cases` on one input, on the board too. The lemma is never named later; it is in the game's simp set, so a later `simp` may use it silently. Close to Bool 7.

### Bool 5. bif with true and with false

- **Content.** Lean only. Statement: `(a b : Bool) : (bif true then a else b) = ⟦a⟧ ∧ (bif false then a else b) = ⟦b⟧`. 2 gaps. Proves `Bool.cond_true`, `Bool.cond_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`).
- **Needed by.** `Bool.cond_true`: 27 levels: 3 in Bool, 7 in Discrete, 2 in Bernoulli, 6 in Several Trials, 5 in Multi-Stage, 1 in Binomial, 3 in Hypergeometric; `Bool.cond_false`: 26 levels: 3 in Bool, 7 in Discrete, 2 in Bernoulli, 6 in Several Trials, 5 in Multi-Stage, 3 in Hypergeometric.
- **Why.** Not about circuits, but the `bif` rules are used in 26 later levels (maps, `bind` with `bif`). It serves the game more than this world.

### Bool 6. Twice the same

- **Content.** Board + Lean. Statement: `(x : Bool) : (x && x) = x`. Proves `Bool.and_self`. New tactic: `<;>`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`).
- **Needed by.** `Bool.and_self`: nothing (in the game's simp set); `<;>`: 26 levels: 8 in Bool, 6 in Discrete, 5 in Several Trials, 2 in Multi-Stage, 2 in Counting, 1 in Hypergeometric, 2 in Sequences.
- **Why.** Brings `<;>`, used in 26 later levels. The lemma `Bool.and_self` is never named later (only in the simp set).

### Bool 7. Never both

- **Content.** Board + Lean. Statement: `(x : Bool) : (x && !x) = false`. Proves `Bool.and_not_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`).
- **Needed by.** Nothing: `Bool.and_not_self` (in the game's simp set) is never used later.
- **Why.** Practice of `cases` with `<;>`. The lemma is never named later (only in the simp set). Close to Bool 4: one of the two could go.

### Bool 8. The tables of `&&` and `||`, as rules

- **Content.** Lean only. Statement: `(x : Bool) : (true && x) = ⟦x⟧ ∧ (false && x) = ⟦false⟧ ∧ (true || x) = ⟦true⟧ ∧ (false || x) = ⟦x⟧`. 4 gaps. Proves `Bool.true_and`, `Bool.false_and`, `Bool.true_or`, `Bool.false_or`. New tactic: `decide`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`); Bool 6 (`<;>`).
- **Needed by.** `Bool.true_and`: Bool 16, Bool 17, Several Trials 7, Several Trials 15, Several Trials 16; `Bool.false_and`: Bool 16, Bool 17, Several Trials 7, Several Trials 15, Several Trials 16; `Bool.true_or`: Bool 16, Bool 17, Several Trials 5, Several Trials 15, Several Trials 16; `Bool.false_or`: Bool 16, Bool 17, Several Trials 5, Several Trials 15, Several Trials 16; `decide`: Bool 11, Bool 13, Bool 14, Multi-Stage 1, Counting 1.
- **Why.** The truth tables of `&&` and `||` as rules, proved before they are used (De Morgan, the boss, Several Trials 5, 7, 15, 16). Brings `decide`.

### Bool 9. bif with the same twice (no title in the source)

- **Content.** Lean only. Statement: `(c a : Bool) : (bif c then a else a) = ⟦a⟧`. 1 gap. Proves `Bool.cond_self`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`).
- **Needed by.** `Bool.cond_self`: Discrete 18, Multi-Stage 10, Hypergeometric 8, Hypergeometric 10.
- **Why.** A `bif` rule used later in Discrete 18, Multi-Stage 10 and Hypergeometric 8, 10 (chains that forget). It serves later worlds more than this one.

### Bool 10. bif with !c

- **Content.** Lean only. Statement: `(c a b : Bool) : (bif !c then a else b) = ⟦bif c then b else a⟧`. 1 gap. Proves `Bool.cond_not`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`).
- **Needed by.** Nothing: `Bool.cond_not` is never used later.
- **Why.** Practice of `cases` with the `bif` rules. Nothing later uses `Bool.cond_not`: a candidate for cutting.

### Bool 11. Tests

- **Content.** Lean only. Statement: `(b : Bool) : (b == b) = ⟦true⟧ ∧ (b == true) = ⟦b⟧ ∧ (true == b) = ⟦b⟧ ∧ (false == b) = ⟦!b⟧ ∧ (b == false) = ⟦!b⟧`. 5 gaps. Proves `beq_self_eq_true`, `beq_true`, `Bool.true_beq`, `Bool.false_beq`, `beq_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`).
- **Needed by.** `beq_self_eq_true`: Discrete 15, Binomial 10; `beq_true`: Discrete 9, Discrete 12, Discrete 17; `Bool.true_beq`: Discrete 13, Discrete 16, Bernoulli 7; `Bool.false_beq`: Discrete 13, Discrete 16; `beq_false`: Discrete 9.
- **Why.** The point tests `==`, which later appear in `map_apply` and `dirac_apply` (Discrete 9, 12, 13, 15, 16, 17, Bernoulli 7, Binomial 10). It serves Discrete more than Bool.

### Bool 12. A sum over Bool

- **Content.** Lean only. Statement: `(x y : ℕ) : ∑ a, (bif a then x else y) = x + y`. New rule (given): `Fintype.sum_bool`. Takes away `rfl`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`).
- **Needed by.** `Fintype.sum_bool`: 16 levels: 3 in Discrete, 8 in Several Trials, 4 in Multi-Stage, 1 in Counting.
- **Why.** Prepares the sums behind masses (`prob_iff`, `bind_apply`); `Fintype.sum_bool` is used in 15 later levels. Not about circuits. `rfl` is taken away so that the rules are used.

### Bool 13. Three times

- **Content.** Lean only. Statement: `(f : Bool → Bool) (b : Bool) : f (f (f b)) = ⟦f b⟧`. 1 gap. Proves `Bool.apply_apply_apply`. New tactic: `revert`.
- **Depends on.** Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`).
- **Needed by.** `Bool.apply_apply_apply`: nothing; `revert`: Bool 14, Multi-Stage 1, Counting 1.
- **Why.** Shows that there are only four maps `Bool → Bool`, so `revert` + `decide` can check all of them. The lemma is never used later; `revert` is used in Bool 14, Multi-Stage 1, Counting 1.

### Bool 14. Quiz: what `revert f b; decide` proves (no title in the source)

- **Content.** Quiz. Which of 5 statements does `revert f b; decide` prove? Right: 2, 4 (`f (f (f (f b))) = f (f b)`; `(f b && !f b) = false`).
- **Depends on.** Bool 8 (`decide`); Bool 13 (`revert`).
- **Needed by.** Nothing (a quiz).
- **Why.** Checks that `decide` decides a statement for every `f`, and fails on a false one. Nothing builds on it.

### Bool 15. Quiz: what `cases x <;> rfl` proves (no title in the source)

- **Content.** Quiz. Which of 6 statements does `cases x <;> rfl` prove? Right: 1, 3, 6 (`(x && x) = x`; `(x || !x) = true`; `(true && x) = x`).
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`); Bool 6 (`<;>`).
- **Needed by.** Nothing (a quiz).
- **Why.** The goal of the world as a question: all rows agree, or not. Nothing builds on it.

### Bool 16. De Morgan (no title in the source)

- **Content.** Board + Lean. Statement: `(x y : Bool) : (!(x && y)) = (!x || !y)`. Proves `Bool.not_and`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_and`, `Bool.true_or`, `Bool.true_and`, `Bool.false_or`).
- **Needed by.** `Bool.not_and`: Bool 17.
- **Why.** Two inputs, four rows. The lemma `Bool.not_and` is used only in one of the boss's solutions (the 4th).

### Bool 17. The boss: exactly one (no title in the source)

- **Content.** Board + Lean. Statement: `(x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y)`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_or`, `Bool.false_and`, `Bool.true_or`, `Bool.true_and`); Bool 16 (`Bool.not_and`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The goal in full: two circuits with two inputs are equal by their table. WORLDS.md notes that its proof line is the same as for De Morgan.

## 2. ℝ≥0∞ (11 levels)

*File `ProbGame/Worlds/02-ENNReal.lean`. Side world (training world): no way leads in, one way out, to Discrete.*

**Goal.** Computing with masses, numbers in `[0, ∞]`, where taking away stops at 0 and `∞` swallows. Tactics: `rw` (with `←`), `exact`, `apply`.

### ℝ≥0∞ 1. Adding

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : 0 + (a + b) = b + a`. New rules (given): `zero_add`, `add_comm`, `add_assoc`, `mul_one`, `mul_zero`, `mul_comm`, `add_mul`, `mul_add`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `zero_add`: 22 levels: 2 in ℝ≥0∞, 7 in Discrete, 2 in Bernoulli, 3 in Several Trials, 5 in Binomial, 2 in Hypergeometric, 1 in Sequences; `add_comm`: 14 levels: 5 in ℝ≥0∞, 6 in Discrete, 1 in Binomial, 2 in Hypergeometric; `add_assoc`: ℝ≥0∞ 3, ℝ≥0∞ 11, Binomial 5, Binomial 8, Binomial 9, Binomial 16, Binomial 19, Hypergeometric 8, Hypergeometric 15; `mul_one`: 18 levels: 2 in ℝ≥0∞, 1 in Discrete, 1 in [0, 1], 7 in Several Trials, 2 in Multi-Stage, 1 in Binomial, 1 in Hypergeometric, 3 in Sequences; `mul_zero`: 11 levels: 1 in ℝ≥0∞, 1 in Discrete, 5 in Several Trials, 1 in Multi-Stage, 3 in Binomial; `mul_comm`: ℝ≥0∞ 5, [0, 1] 1, [0, 1] 5, Several Trials 13, Several Trials 14, Binomial 15, Binomial 17, Hypergeometric 10; `add_mul`: ℝ≥0∞ 6, Several Trials 13, Several Trials 14, Multi-Stage 10; `mul_add`: ℝ≥0∞ 6, Several Trials 13, Several Trials 14, Multi-Stage 9.
- **Why.** Brings the basic rules of computing (`zero_add` alone is used in 21 later levels). First `rw` with given rules.

### ℝ≥0∞ 2. Zero on the right

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) : a + 0 = ⟦a⟧`. 1 gap. Proves `add_zero`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`, `zero_add`).
- **Needed by.** `add_zero`: 25 levels: 1 in ℝ≥0∞, 5 in Discrete, 1 in [0, 1], 6 in Several Trials, 1 in Multi-Stage, 9 in Binomial, 2 in Hypergeometric.
- **Why.** Proved before used: `add_zero` from `add_comm` and `zero_add`. Used in 24 later levels.

### ℝ≥0∞ 3. Brackets, and `←` (no title in the source)

- **Content.** Lean only. Statement: `(a b c : ℝ≥0∞) : a + (b + c) = c + (a + b)`. Also new (in a hint, not an inventory item, so not counted): `rw [← h]`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`, `add_comm`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Brings `rw [← …]`, used in many later chains (Discrete 4, 5, 7, Binomial 9, Hypergeometric 8, …). It proves no lemma.

### ℝ≥0∞ 4. Quiz: where `rw [add_comm]` rewrites (no title in the source)

- **Content.** Quiz. Which of 5 statements does `rw [add_comm]` prove? Right: 1, 2, 4 (`a + b = b + a`; `a + b + c = c + (a + b)`; `0 + a = a + 0`).
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`).
- **Needed by.** Nothing (a quiz).
- **Why.** Teaches which sum `rw` turns round; this matters for every later `rw` chain. Nothing builds on it by name.

### ℝ≥0∞ 5. One and zero on the left (no title in the source)

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) : 1 * a = ⟦a⟧ ∧ 0 * a = ⟦0⟧`. 2 gaps. Proves `one_mul`, `zero_mul`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`, `mul_one`, `mul_zero`).
- **Needed by.** `one_mul`: Several Trials 9, Several Trials 13, Several Trials 14, Multi-Stage 10, Binomial 19; `zero_mul`: ℝ≥0∞ 11, Several Trials 9.
- **Why.** Proved before used: `one_mul` and `zero_mul` from `mul_comm`. Used in 4 and 2 later levels.

### ℝ≥0∞ 6. Multiplying out

- **Content.** Lean only. Statement: `(a b c d : ℝ≥0∞) : (a + b) * (c + d) = a * c + a * d + (b * c + b * d)`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_mul`, `mul_add`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Practice of `add_mul` and `mul_add`. No lemma; nothing builds on the level itself.

### ℝ≥0∞ 7. Subtracting masses

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : ⟦a - a + b⟧ = b`. 1 gap. New rules (given): `tsub_self`, `tsub_zero`, `ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`, `add_tsub_cancel_of_le`, `ENNReal.sub_sub_cancel`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`).
- **Needed by.** `tsub_self`: Hypergeometric 15; `tsub_zero`: nothing (in the game's simp set); `ENNReal.add_sub_cancel_left`: ℝ≥0∞ 8, Discrete 7; `ENNReal.add_sub_cancel_right`: ℝ≥0∞ 11, [0, 1] 4; `add_tsub_cancel_of_le`: [0, 1] 6; `ENNReal.sub_sub_cancel`: [0, 1] 7.
- **Why.** The heart of the world: taking away stops at 0. Its rules are used in ℝ≥0∞ 8, 11, Discrete 7 and [0, 1] 4, 6, 7. `tsub_self` and `tsub_zero` are never named later (both in the simp set).

### ℝ≥0∞ 8. Taking back

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) (h : a ≠ ∞) : a + b - a = b`. New tactic: `exact`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`).
- **Needed by.** `exact`: 20 levels: 3 in ℝ≥0∞, 7 in Discrete, 2 in [0, 1], 4 in Bernoulli, 2 in Several Trials, 1 in Multi-Stage, 1 in Hypergeometric.
- **Why.** The condition `a ≠ ∞` is the point of the world. Brings `exact`, used in 20 later levels.

### ℝ≥0∞ 9. At most

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : a ≤ b + a`. New rules (given): `le_self_add`, `top_add`, `add_top`, `ne_top_of_le_ne_top`, `ENNReal.one_ne_top`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 8 (`exact`).
- **Needed by.** `le_self_add`: ℝ≥0∞ 11, Discrete 5; `top_add`: nothing; `add_top`: nothing; `ne_top_of_le_ne_top`: ℝ≥0∞ 10, Discrete 6; `ENNReal.one_ne_top`: ℝ≥0∞ 10, Discrete 6, [0, 1] 7.
- **Why.** `≤` for masses, needed for Discrete 5 and the boss. Of its new rules, `top_add` and `add_top` are never used.

### ℝ≥0∞ 10. Finite

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ⟦∞⟧`. 1 gap. Proves `ne_top_of_le_one`. New tactic: `apply`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`ne_top_of_le_ne_top`, `ENNReal.one_ne_top`).
- **Needed by.** `ne_top_of_le_one`: ℝ≥0∞ 11, [0, 1] 3; `apply`: 22 levels: 1 in ℝ≥0∞, 5 in Discrete, 1 in [0, 1], 4 in Bernoulli, 6 in Several Trials, 2 in Multi-Stage, 3 in Hypergeometric.
- **Why.** Brings `apply` (20 later levels); its lemma is used in the boss and in [0, 1] 3.

### ℝ≥0∞ 11. Boss

- **Content.** Lean only. Statement: `(a b c : ℝ≥0∞) (h : a ≤ 1) : b ≤ (c + (b + a)) * 1 - a + 0 * c`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`, `add_assoc`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`zero_mul`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_right`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`le_self_add`); ℝ≥0∞ 10 (`ne_top_of_le_one`, `apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss: the rules of the world together. It is the goal; nothing builds on it.

## 3. Discrete (20 levels)

*File `ProbGame/Worlds/03-Discrete.lean`. After Bool and ℝ≥0∞. Leads to Bernoulli.*

**Goal.** A distribution on `Bool` is two masses that add up to one; one of them fixes it (`bool_ext`); a move carries each mass to its image (`map_true`). Tactics: `ext`, `simp_rw`, `simp`.

### Discrete 1. What a distribution is

- **Content.** Lean only. Statement: `(P : Measure Bool) : IsProbabilityMeasure P ↔ P {true} + P {false} = 1`. Proves `prob_bool`. New rule (given): `prob_iff`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`).
- **Needed by.** `prob_bool`: Discrete 2, Discrete 10, Discrete 16, Bernoulli 3; `prob_iff`: nothing.
- **Why.** The definition of the world. `prob_bool` is used in Discrete 2, 10, 16 and Bernoulli 3. `prob_iff` is used only here.

### Discrete 2. The whole mass

- **Content.** Lean only. Statement: `(P : Measure Bool) [h : IsProbabilityMeasure P] : P {true} + P {false} = 1`. Proves `mass_total`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); Discrete 1 (`prob_bool`).
- **Needed by.** `mass_total`: Discrete 3, Discrete 4, Discrete 5, Discrete 7, Discrete 16, Discrete 19, Several Trials 13, Several Trials 14.
- **Why.** "Two masses that add up to 1", the first half of the goal. Used in 7 later levels.

### Discrete 3. Quiz: what `exact mass_total _` proves (no title in the source)

- **Content.** Quiz. Which of 5 statements does `exact mass_total _` prove? Right: 1, 4 (`P {true} + P {false} = 1`; `Q {true} + Q {false} = 1`).
- **Depends on.** ℝ≥0∞ 8 (`exact`); Discrete 2 (`mass_total`).
- **Needed by.** Nothing (a quiz).
- **Why.** Checks that `exact` needs the exact form. Nothing builds on it.

### Discrete 4. Nothing at true

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (h : P {true} = 0) : P {false} = ⟦1⟧`. 1 gap.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`); Discrete 2 (`mass_total`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The total mass at work, with `rw [← …]`. No lemma; nothing builds on it.

### Discrete 5. At most one

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1`. Proves `mass_le_one`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`le_self_add`); Discrete 2 (`mass_total`).
- **Needed by.** `mass_le_one`: Discrete 6.
- **Why.** A step on the way to `bool_ext`: needed only by Discrete 6.

### Discrete 6. Finite

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≠ ⟦∞⟧`. 1 gap. Proves `mass_ne_top`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`ne_top_of_le_ne_top`, `ENNReal.one_ne_top`); ℝ≥0∞ 10 (`apply`); Discrete 5 (`mass_le_one`).
- **Needed by.** `mass_ne_top`: Discrete 7.
- **Why.** A step on the way to `bool_ext`: needed only by Discrete 7.

### Discrete 7. The rest of the mass

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = ⟦1 - P {!b}⟧`. 1 gap. Proves `mass_not`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`); ℝ≥0∞ 8 (`exact`); Discrete 2 (`mass_total`); Discrete 6 (`mass_ne_top`).
- **Needed by.** `mass_not`: Discrete 8.
- **Why.** A step on the way to `bool_ext`: needed only by Discrete 8.

### Discrete 8. One bar is enough

- **Content.** Lean only. Statement: `(P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {⟦true⟧}) : P = Q`. 1 gap. Proves `bool_ext`. New tactic: `ext`.
- **Depends on.** Bool 2 (`Bool.not_false`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 8 (`exact`); Discrete 7 (`mass_not`).
- **Needed by.** `bool_ext`: 16 levels: 4 in Discrete, 4 in Bernoulli, 6 in Several Trials, 2 in Multi-Stage; `ext`: Discrete 13, Discrete 20, Several Trials 4, Several Trials 9, Several Trials 10, Several Trials 11, Several Trials 12, Several Trials 13, Several Trials 15, Counting 1.
- **Why.** "One mass fixes the distribution", central to the goal. `bool_ext` is used in 15 later levels; `ext` in 10.

### Discrete 9. Surely `b`

- **Content.** Lean only. Statement: `(b : Bool) : dirac b {true} = (bif b then ⟦1⟧ else ⟦0⟧) ∧ dirac b {false} = (bif b then ⟦0⟧ else ⟦1⟧)`. 4 gaps. Proves `dirac_true`, `dirac_false`. New rule (given): `dirac_apply`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 11 (`beq_true`, `beq_false`).
- **Needed by.** `dirac_true`: 14 levels: 3 in Discrete, 2 in Bernoulli, 6 in Several Trials, 2 in Multi-Stage, 1 in Counting; `dirac_false`: Discrete 10, Discrete 15, Discrete 18, Several Trials 9; `dirac_apply`: Several Trials 4, Counting 4, Counting 5, Binomial 10.
- **Why.** The sure distribution `dirac b`. `dirac_true` is used in 13 later levels.

### Discrete 10. Surely a distribution

- **Content.** Lean only. Statement: `(b : Bool) : IsProbabilityMeasure (dirac b)`. Proves `prob_dirac`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 2 (`add_zero`); Discrete 1 (`prob_bool`); Discrete 9 (`dirac_true`, `dirac_false`).
- **Needed by.** Nothing: `prob_dirac` (Lean takes the instance from Mathlib) is never used later.
- **Why.** Practises `prob_bool`. The lemma `prob_dirac` is never used: Lean takes the instance for `dirac` from Mathlib. A candidate for cutting.

### Discrete 11. Where the mass goes

- **Content.** Fill board (maps) + Lean. Statement: `(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then ⟦P {true}⟧ else 0) + (bif f false == b then ⟦P {false}⟧ else 0)`. 2 gaps. Proves `map_bool`. New rules (given): `map_apply`, `sum_with`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`).
- **Needed by.** `map_bool`: Discrete 12, Discrete 13, Discrete 16, Discrete 17, Discrete 20, Bernoulli 7, Several Trials 4, Several Trials 11, Several Trials 12; `map_apply`: Discrete 12; `sum_with`: Discrete 12.
- **Why.** The image measure on `Bool`, the "move" half of the goal. `map_bool` is used in 9 later levels.

### Discrete 12. The mass at true after a move

- **Content.** Lean only. Statement: `(f : Bool → Bool) (P : Measure Bool) : (P.map f) {true} = (bif f true then P {true} else 0) + (bif f false then P {false} else 0)`. Proves `map_true`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 11 (`beq_true`); Bool 12 (`Fintype.sum_bool`); Discrete 11 (`map_bool`, `map_apply`, `sum_with`).
- **Needed by.** `map_true`: Discrete 13, Discrete 16, Discrete 17, Discrete 18, Discrete 19, Discrete 20, Bernoulli 6, Bernoulli 7, Several Trials 4.
- **Why.** The goal's `map_true`. Used in 9 later levels.

### Discrete 13. Doing nothing

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] : P.map (fun x => x) = ⟦P⟧`. 1 gap. Proves `map_id`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 11 (`Bool.true_beq`, `Bool.false_beq`); ℝ≥0∞ 1 (`zero_add`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`, `ext`); Discrete 11 (`map_bool`); Discrete 12 (`map_true`).
- **Needed by.** `map_id`: Discrete 14, Bernoulli 8.
- **Why.** Used in Discrete 14 and Bernoulli 8 only.

### Discrete 14. Turned over twice, in one move

- **Content.** Lean only. Statement: `(P : Measure Bool) : P.map (fun x => !(!x)) = ⟦P⟧`. 1 gap. New tactic: `simp_rw`.
- **Depends on.** Bool 3 (`Bool.not_not`, `rw`); Discrete 13 (`map_id`).
- **Needed by.** `simp_rw`: 26 levels: 1 in Discrete, 1 in Bernoulli, 9 in Several Trials, 1 in Multi-Stage, 2 in Counting, 7 in Binomial, 3 in Hypergeometric, 2 in Sequences.
- **Why.** Shows that `rw` does not reach under `fun`, and brings `simp_rw` (24 later levels). The level itself proves no lemma.

### Discrete 15. The simplifier

- **Content.** Lean only. A long expression with `bif`, `==`, `!(!true)`, `* 0`, `* 1` and `dirac true {false}` equals `P {true} + P {false}`. New tactic: `simp`.
- **Depends on.** Bool 2 (`Bool.not_true`); Bool 3 (`Bool.not_not`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 11 (`beq_self_eq_true`); ℝ≥0∞ 1 (`mul_zero`, `mul_one`); ℝ≥0∞ 2 (`add_zero`); Discrete 9 (`dirac_false`).
- **Needed by.** `simp`: 62 levels: 3 in Discrete, 1 in Bernoulli, 13 in Several Trials, 9 in Multi-Stage, 5 in Counting, 15 in Binomial, 9 in Hypergeometric, 7 in Sequences.
- **Why.** Brings `simp` (57 later levels). It is a tactic level, not about distributions.

### Discrete 16. A move keeps the whole mass

- **Content.** Lean only. Statement: `(f : Bool → Bool) (P : Measure Bool) [h : IsProbabilityMeasure P] : IsProbabilityMeasure (P.map f)`. Proves `prob_map`.
- **Depends on.** Bool 2 (`Bool.not_false`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 11 (`Bool.false_beq`, `Bool.true_beq`); ℝ≥0∞ 1 (`zero_add`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 8 (`exact`); Discrete 1 (`prob_bool`); Discrete 2 (`mass_total`); Discrete 11 (`map_bool`); Discrete 12 (`map_true`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`).
- **Needed by.** Nothing: `prob_map` (Lean takes the instance from Mathlib) is never used later.
- **Why.** States part of the goal (a move gives a distribution), with a long four-case proof. The lemma `prob_map` is never used: Lean takes the instance from Mathlib. A candidate for cutting or shortening.

### Discrete 17. Where does the mass go?

- **Content.** Lean only. Statement: `(P : Measure Bool) : (P.map not) {true} = ⟦P {false}⟧`. 1 gap. Proves `map_not_true`.
- **Depends on.** Bool 2 (`Bool.not_true`, `Bool.not_false`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`zero_add`); Discrete 11 (`map_bool`); Discrete 12 (`map_true`).
- **Needed by.** `map_not_true`: Bernoulli 6, Bernoulli 7.
- **Why.** Used in Bernoulli 6 and 7.

### Discrete 18. A sure thing, moved

- **Content.** Lean only. Statement: `(f : Bool → Bool) (b : Bool) : (dirac b).map f = ⟦dirac (f b)⟧`. 1 gap. Proves `map_dirac`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`zero_add`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 9 (`dirac_true`, `dirac_false`); Discrete 12 (`map_true`).
- **Needed by.** `map_dirac`: Bernoulli 7, Counting 2, Binomial 6, Sequences 7.
- **Why.** Used in Bernoulli 7, Binomial 6 and Sequences 7.

### Discrete 19. Always the same

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = ⟦dirac b⟧`. 1 gap. Proves `map_const`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 10 (`apply`); Discrete 2 (`mass_total`); Discrete 8 (`bool_ext`); Discrete 9 (`dirac_true`); Discrete 12 (`map_true`); Discrete 15 (`simp`).
- **Needed by.** `map_const`: Bernoulli 7, Counting 2.
- **Why.** Used only in Bernoulli 7 (its first solution).

### Discrete 20. Boss: two moves are one

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map ⟦fun x => g (f x)⟧`. 1 gap. Proves `map_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`, `ext`); Discrete 11 (`map_bool`); Discrete 12 (`map_true`); Discrete 15 (`simp`).
- **Needed by.** `map_map`: Bernoulli 7, Bernoulli 8, Counting 2.
- **Why.** The boss: two moves are one. Used in Bernoulli 7, 8 and Counting 2.

## 4. [0, 1] (7 levels)

*File `ProbGame/Worlds/04-UnitInterval.lean`. Side world (training world): no way leads in, one way out, to Bernoulli.*

**Goal.** The rules of ℝ≥0∞, now for the masses `↑p` of probabilities `p : I`. Boss: `↑p + ↑(σ p) = 1` and `1 - ↑(σ p) = ↑p`. Tactic: `push_cast`.

### [0, 1] 1. Probabilities as masses

- **Content.** Lean only. Statement: `(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)`. New tactic: `push_cast`. New rules (given): `mass_mul`, `mass_zero`, `mass_one`, `mass_pow`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`, `mul_comm`); ℝ≥0∞ 2 (`add_zero`).
- **Needed by.** `push_cast`: Bernoulli 5, Several Trials 7, Binomial 18, Binomial 19, Hypergeometric 9, Hypergeometric 13, Hypergeometric 15; `mass_mul`: Several Trials 7; `mass_zero`: nothing (in the game's simp set; a `push_cast` rule); `mass_one`: [0, 1] 2; `mass_pow`: nothing (a `push_cast` rule).
- **Why.** Brings the casts and `push_cast` (6 later levels). `mass_zero` and `mass_pow` are never named later, but they carry the `push_cast` attribute, so `push_cast` may use them.

### [0, 1] 2. At most one

- **Content.** Lean only. Statement: `(p : I) : (↑p : ℝ≥0∞) ≤ 1`. Proves `mass_I_le_one`. New rules (given): `mass_le_mass`, `le_one_I`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); [0, 1] 1 (`mass_one`).
- **Needed by.** `mass_I_le_one`: [0, 1] 3, [0, 1] 6, [0, 1] 7; `mass_le_mass`: nothing; `le_one_I`: nothing.
- **Why.** Needed by [0, 1] 3, 6 and 7. Its two new rules are used only here.

### [0, 1] 3. A probability is finite

- **Content.** Lean only. Statement: `(p : I) : (↑p : ℝ≥0∞) ≠ ∞`. Proves `mass_finite`. New rules (given): `mass_symm`, `symm_twice`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`ne_top_of_le_one`); [0, 1] 2 (`mass_I_le_one`).
- **Needed by.** `mass_finite`: [0, 1] 4, [0, 1] 5; `mass_symm`: [0, 1] 4, [0, 1] 6, [0, 1] 7; `symm_twice`: nothing (a `push_cast` rule).
- **Why.** `mass_finite` is needed by [0, 1] 4 and 5; `mass_symm` by 4, 6, 7. `symm_twice` is never named (it is a `push_cast` rule).

### [0, 1] 4. What is left to one

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) (p : I) (h : a + ↑p = 1) : a = ↑(σ p)`. Proves `eq_symm_of_add`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_right`); [0, 1] 3 (`mass_symm`, `mass_finite`).
- **Needed by.** Nothing: `eq_symm_of_add` is never used later.
- **Why.** Practice of `ENNReal.add_sub_cancel_right` on masses. `eq_symm_of_add` is never used: a candidate for cutting.

### [0, 1] 5. Taken and divided away

- **Content.** Lean only. Statement: `(p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a`. Proves `mass_mul_div`. New rules (given): `mass_ne_zero`, `ENNReal.mul_div_cancel_right`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`); [0, 1] 3 (`mass_finite`).
- **Needed by.** Nothing: `mass_mul_div`, `mass_ne_zero`, `ENNReal.mul_div_cancel_right` are never used later.
- **Why.** Division plays no role later: neither the lemma nor its two new rules are used again. A candidate for cutting.

### [0, 1] 6. Boss, part 1: p and its rest

- **Content.** Lean only. Statement: `(p : I) : (↑p + ↑(σ p) : ℝ≥0∞) = 1`. Proves `add_symm_eq_one`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`add_tsub_cancel_of_le`); [0, 1] 2 (`mass_I_le_one`); [0, 1] 3 (`mass_symm`).
- **Needed by.** `add_symm_eq_one`: Bernoulli 3, Several Trials 5, Several Trials 13, Several Trials 14, Multi-Stage 9, Multi-Stage 10.
- **Why.** The key fact of the world, used in Bernoulli 3, Several Trials 5, Multi-Stage 9, 10 (and in the simp set).

### [0, 1] 7. Boss, part 2: the rest of the rest

- **Content.** Lean only. Statement: `(p : I) : 1 - (↑(σ p) : ℝ≥0∞) = ↑p`. Proves `one_sub_symm`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`ENNReal.sub_sub_cancel`); ℝ≥0∞ 9 (`ENNReal.one_ne_top`); [0, 1] 2 (`mass_I_le_one`); [0, 1] 3 (`mass_symm`).
- **Needed by.** Nothing: `one_sub_symm` is never used later.
- **Why.** The second half of the boss. `one_sub_symm` is never used later: the boss states the goal, but nothing builds on it.

## 5. Bernoulli (8 levels)

*File `ProbGame/Worlds/05-Bernoulli.lean`. After Discrete and [0, 1]. Leads to Several Trials.*

**Goal.** The Bernoulli trial `Ber p`: its two masses, every distribution on `Bool` is one (`eq_Ber`), and what moves do with it (a flipped one is `Ber (σ p)`).

### Bernoulli 1. The mass at true

- **Content.** Board + Lean. Statement: `(p : I) : Ber p {true} = p`. Proves `Ber_true`. New rule (given): `Ber_apply_true`.
- **Depends on.** ℝ≥0∞ 8 (`exact`).
- **Needed by.** `Ber_true`: 17 levels: 4 in Bernoulli, 5 in Several Trials, 5 in Multi-Stage, 1 in Counting, 2 in Sequences; `Ber_apply_true`: nothing.
- **Why.** The first mass of a trial, on the first board with a trial. `Ber_true` is used in 15 later levels.

### Bernoulli 2. The mass at false

- **Content.** Lean only. Statement: `(p : I) : Ber p {false} = ⟦σ p⟧`. 1 gap. Proves `Ber_false`. New rule (given): `Ber_apply_false`.
- **Depends on.** ℝ≥0∞ 8 (`exact`).
- **Needed by.** `Ber_false`: 13 levels: 2 in Bernoulli, 4 in Several Trials, 4 in Multi-Stage, 1 in Counting, 2 in Sequences; `Ber_apply_false`: nothing.
- **Why.** The other mass. `Ber_false` is used in 11 later levels.

### Bernoulli 3. `Ber p` is a distribution

- **Content.** Lean only. Statement: `(p : I) : IsProbabilityMeasure (Ber p)`. Proves `Ber_total`, `prob_Ber`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); Discrete 1 (`prob_bool`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`).
- **Needed by.** `Ber_total`: Several Trials 13, Several Trials 14, Multi-Stage 10; `prob_Ber`: nothing (Lean takes the instance from Mathlib).
- **Why.** `Ber_total` is used in Several Trials 13 and Multi-Stage 10. `prob_Ber` is never used (Mathlib's instance).

### Bernoulli 4. Every distribution is a `Ber`

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = p) : P = Ber ⟦p⟧`. 1 gap. Proves `eq_Ber`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Bernoulli 1 (`Ber_true`).
- **Needed by.** `eq_Ber`: Bernoulli 6, Several Trials 7, Multi-Stage 8, Multi-Stage 9.
- **Why.** The goal of the world: every distribution on `Bool` is a `Ber`. Used in Bernoulli 6, Several Trials 7, Multi-Stage 8, 9.

### Bernoulli 5. A sure `Ber`

- **Content.** Lean only. Statement: `Ber 1 = ⟦dirac true⟧`. 1 gap. Proves `Ber_one`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 9 (`dirac_true`); [0, 1] 1 (`push_cast`); Bernoulli 1 (`Ber_true`).
- **Needed by.** `Ber_one`: Hypergeometric 5, Hypergeometric 7.
- **Why.** Practises `push_cast`. `Ber_one` is used only in the side world (Hypergeometric 5, 7).

### Bernoulli 6. Flip `Ber p`

- **Content.** Board + Lean. Statement: `(p : I) : (Ber p).map not = Ber ⟦σ p⟧`. 1 gap. Proves `Ber_not`.
- **Depends on.** Bool 2 (`Bool.not_true`, `Bool.not_false`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 12 (`map_true`); Discrete 17 (`map_not_true`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Bernoulli 4 (`eq_Ber`).
- **Needed by.** Nothing: `Ber_not` is never used later.
- **Why.** Part of the goal (a flipped trial is `Ber (σ p)`), on the board. The lemma `Ber_not` is never used later.

### Bernoulli 7. Surely `false`, but there is no “always `false`”

- **Content.** Board + Lean. Statement: `(p : I) : ((Ber p).map (fun _ => true)).map not = dirac false`.
- **Depends on.** Bool 2 (`Bool.not_true`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`); Bool 11 (`Bool.true_beq`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 9 (`dirac_true`); Discrete 11 (`map_bool`); Discrete 12 (`map_true`); Discrete 17 (`map_not_true`); Discrete 18 (`map_dirac`); Discrete 19 (`map_const`); Discrete 20 (`map_map`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The move rules of Discrete applied to a trial. Practice; nothing builds on it.

### Bernoulli 8. Flipped twice

- **Content.** Board + Lean. Statement: `(p : I) : ((Ber p).map not).map not = Ber p`.
- **Depends on.** Bool 3 (`Bool.not_not`, `rw`); Discrete 13 (`map_id`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Discrete 20 (`map_map`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Practice of `map_map` and `map_id`; close to Discrete 14. Nothing builds on it.

## 6. Several Trials (16 levels)

*File `ProbGame/Worlds/05b-SeveralTrials.lean`. After Bernoulli. Leads to Counting (main way) and to Multi-Stage Experiments (side way).*

**Goal.** Independent trials one after the other: a `do_rand` block, its masses, and the laws of `do_rand` that Counting and Binomial need. Tactics: `ring`, `congr`.

### Several Trials 1. Two trials

- **Content.** Board + Lean. Statement: `(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Introduces `do_rand` on the board. In Lean it only says that `do_rand` is `bind` (`rfl`); nothing builds on it. Multi-Stage 2 has the same statement.

### Several Trials 2. Two ways to true

- **Content.** Fill board (bind) + Lean. Statement: `(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true}`. Proves `bind_true`. New rule (given): `bind_apply`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`); Discrete 14 (`simp_rw`).
- **Needed by.** `bind_true`: 17 levels: 8 in Several Trials, 9 in Multi-Stage; `bind_apply`: 12 levels: 7 in Several Trials, 4 in Multi-Stage, 1 in Counting.
- **Why.** The core of the world: the mass at `true` comes two ways. `bind_true` is used in 16 later levels, `bind_apply` in 11.

### Several Trials 3. Draw and give back

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; dirac x) = ⟦P⟧`. 1 gap. Proves `bind_dirac`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 9 (`dirac_true`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`).
- **Needed by.** `bind_dirac`: Binomial 9, Binomial 13, Binomial 14.
- **Why.** A law of `do_rand`, used in Binomial 9 and Binomial 13, 14.

### Several Trials 4. A move is a `do_rand` block

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) : (do_rand let x ← P; ⟦dirac (f x)⟧) = P.map f`. 1 gap. Proves `bind_dirac_eq_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_zero`, `mul_one`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`, `ext`); Discrete 9 (`dirac_true`, `dirac_apply`); Discrete 11 (`map_bool`); Discrete 12 (`map_true`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** `bind_dirac_eq_map`: Several Trials 11, Several Trials 12, Counting 2, Sequences 7.
- **Why.** A move is a `do_rand` block. Used in Several Trials 11, 12, Counting 2, Sequences 7.

### Several Trials 5. At least one true

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x || y)) {true} = (⟦↑p + ↑(σ p) * ↑p⟧ : ℝ≥0∞)`. 1 gap.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 8 (`Bool.true_or`, `Bool.false_or`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); Discrete 9 (`dirac_true`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 2 (`bind_true`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The first mass of two trials, on the board. Practice for the boss; nothing builds on it.

### Several Trials 6. Quiz: what the game's `simp` proves (no title in the source)

- **Content.** Quiz. Which of 6 statements does `simp` prove? Right: 1, 4, 5 (`Ber p {true} = ↑p`; `Ber p {true} + Ber p {false} = 1`; `(x && !x) = false`).
- **Depends on.** Discrete 15 (`simp`).
- **Needed by.** Nothing (a quiz).
- **Why.** Shows which rules the game's `simp` has. Nothing builds on it.

### Several Trials 7. Both `true`

- **Content.** Board + Lean. Statement: `(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber ⟦p * q⟧`. 1 gap. Proves `Ber_and`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 8 (`Bool.true_and`, `Bool.false_and`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 9 (`dirac_true`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); [0, 1] 1 (`mass_mul`, `push_cast`); Bernoulli 1 (`Ber_true`); Bernoulli 4 (`eq_Ber`); Several Trials 2 (`bind_true`).
- **Needed by.** Nothing: `Ber_and` is never used later.
- **Why.** Independence as a product, on the board. The lemma `Ber_and` is never used later.

### Several Trials 8. The same product twice

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : a * b + b * a = 2 * a * b`. New tactic: `ring`.
- **Depends on.** Nothing.
- **Needed by.** `ring`: 17 levels: 4 in Several Trials, 2 in Counting, 3 in Binomial, 5 in Hypergeometric, 3 in Sequences.
- **Why.** Brings `ring` (14 later levels). A tactic level, not about trials.

### Several Trials 9. A sure draw

- **Content.** Lean only. Statement: `(b : Bool) (f : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (f x)] : (do_rand let x ← dirac b; f x) = ⟦f b⟧`. 1 gap. Proves `dirac_bind`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`zero_mul`, `one_mul`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`, `ext`); Discrete 9 (`dirac_true`, `dirac_false`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** `dirac_bind`: 12 levels: 1 in Several Trials, 6 in Binomial, 3 in Hypergeometric, 2 in Sequences.
- **Why.** A law of `do_rand`, used in 12 later levels.

### Several Trials 10. A `do_rand` block in a `do_rand` block

- **Content.** Lean only. Statement: `(P : Measure Bool) (f g : Bool → Measure Bool) : (do_rand let y ← (do_rand let x ← P; f x); g y) = (do_rand let x ← P; let y ← f x; ⟦g y⟧)`. 1 gap. Proves `bind_bind`.
- **Depends on.** Bool 12 (`Fintype.sum_bool`); Discrete 8 (`ext`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 2 (`bind_apply`); Several Trials 8 (`ring`).
- **Needed by.** `bind_bind`: Several Trials 11, Several Trials 12, Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 8, Binomial 9, Sequences 7.
- **Why.** A law of `do_rand`, used in 9 later levels.

### Several Trials 11. A move before a draw

- **Content.** Lean only. Statement: `(P : Measure Bool) (f : Bool → Bool) (g : Bool → Measure Bool) : (do_rand let x ← P.map f; g x) = (do_rand let x ← P; ⟦g (f x)⟧)`. 1 gap. Proves `bind_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); Discrete 8 (`ext`); Discrete 11 (`map_bool`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 2 (`bind_apply`); Several Trials 4 (`bind_dirac_eq_map`); Several Trials 8 (`ring`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`).
- **Needed by.** `bind_map`: Sequences 7.
- **Why.** A law of `do_rand`, used only in Sequences 7.

### Several Trials 12. A move after a draw

- **Content.** Lean only. Statement: `(P : Measure Bool) (g : Bool → Measure Bool) (f : Bool → Bool) : (do_rand let x ← P; g x).map f = (do_rand let x ← P; ⟦(g x).map f⟧)`. 1 gap. Proves `map_bind`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); Discrete 8 (`ext`); Discrete 11 (`map_bool`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 2 (`bind_apply`); Several Trials 4 (`bind_dirac_eq_map`); Several Trials 8 (`ring`); Several Trials 10 (`bind_bind`).
- **Needed by.** `map_bind`: Binomial 6, Sequences 7.
- **Why.** A law of `do_rand`, used in Binomial 6 and Sequences 7.

### Several Trials 13. An unused `Ber p`

- **Content.** Lean only. Statement: `(p : I) (Q : Measure Bool) : (do_rand let _ ← Ber p; Q) = ⟦Q⟧`. 1 gap. Proves `Ber_unused`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`add_mul`, `mul_one`, `mul_comm`, `mul_add`); ℝ≥0∞ 5 (`one_mul`); Discrete 2 (`mass_total`); Discrete 8 (`ext`); Discrete 15 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Bernoulli 3 (`Ber_total`); Several Trials 2 (`bind_apply`).
- **Needed by.** `Ber_unused`: Several Trials 14, Multi-Stage 10, Counting 2, Hypergeometric 8, Hypergeometric 10.
- **Why.** Used in Several Trials 14, Multi-Stage 10, Counting 2, Hypergeometric 8, 10.

### Several Trials 14. One `Ber p` too many

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let _ ← Ber p; Ber p) = Ber p`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_mul`, `mul_comm`, `mul_add`, `mul_one`); ℝ≥0∞ 5 (`one_mul`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 2 (`mass_total`); Discrete 8 (`bool_ext`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Bernoulli 3 (`Ber_total`); Several Trials 2 (`bind_true`); Several Trials 13 (`Ber_unused`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** `Ber_unused` on the board. Practice; nothing builds on it.

### Several Trials 15. The same `Ber p`, two results

- **Content.** Lean only. Statement: `(p : I) : (do_rand let x ← Ber p; dirac (x && x)) = (do_rand let x ← Ber p; dirac ⟦x || x⟧)`. 1 gap. New tactic: `congr`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_and`, `Bool.false_or`, `Bool.true_and`, `Bool.true_or`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`, `ext`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** `congr`: Counting 1.
- **Why.** Brings `congr`, used again only in Counting 1. No lemma.

### Several Trials 16. Boss: exactly one `true`

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac ((x || y) && !(x && y))) {true} = (2 * ↑p * ↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Bool 2 (`Bool.not_true`, `Bool.not_false`); Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 8 (`Bool.true_or`, `Bool.false_or`, `Bool.true_and`, `Bool.false_and`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); Discrete 9 (`dirac_true`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 2 (`bind_true`); Several Trials 8 (`ring`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss: the mass of two independent trials, computed. Nothing builds on it.

## 7. Multi-Stage Experiments (11 levels)

*File `ProbGame/Worlds/06-MultiStage.lean`. After Binomial. Leads to Hypergeometric.*

**Goal.** A second stage that depends on the first (total probability); chains that keep a distribution or forget their start. Counting does not need it.

### Multi-Stage 1. A gate of your own

- **Content.** Board + Lean. Statement: `(x y : Bool) : (bif x then !y else y) = (x ^^ y)`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`); Bool 13 (`revert`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The `bind` gate on `Bool`: a statement about `Bool`, not about measures. It prepares the board, nothing builds on it.

### Multi-Stage 2. Two steps: `bind`

- **Content.** Board + Lean. Statement: `(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Explains `bind` with a waiting trial. In Lean it is the same statement as Several Trials 1 (`rfl`).

### Multi-Stage 3. Only after true

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else dirac false)) {true} = (↑p * ↑p : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_zero`); ℝ≥0∞ 2 (`add_zero`); Discrete 9 (`dirac_true`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A first dependent second stage. Serves the goal; nothing builds on it.

### Multi-Stage 4. One more try

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then dirac true else Ber p)) {true} = (↑p + ↑(σ p) * ↑p : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_one`); Discrete 9 (`dirac_true`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Total probability with a sure branch. Serves the goal; nothing builds on it.

### Multi-Stage 5. A `Ber` that remembers

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else Ber (σ p))) {true} = (↑p * ↑p + ↑(σ p) * ↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 12 (`Fintype.sum_bool`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Two different trials in the two branches. Serves the goal; nothing builds on it.

### Multi-Stage 6. A chain: flip, and flip back

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac false else dirac true); (bif y then dirac false else dirac true)) {true} = (↑p : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A first chain of three stages; brings `simp [h]`. Nothing builds on it.

### Multi-Stage 7. One step forward

- **Content.** Lean only. One step of a chain from `Ber p`, with `Ber q` after `true` and `Ber r` after `false`: mass `p q + (1 - p) r` at `true` and `p (1 - q) + (1 - p)(1 - r)` at `false`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`, `bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Total probability, stated in general. Nothing builds on it.

### Multi-Stage 8. A distribution that stays

- **Content.** Lean only. Statement: `(p q r : I) (h : ↑p * ↑q + ↑(σ p) * ↑r = (↑p : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Bernoulli 4 (`eq_Ber`); Several Trials 2 (`bind_true`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A stationary distribution. Nothing builds on it; Multi-Stage 9 is the form that is used.

### Multi-Stage 9. A balance that stays

- **Content.** Lean only. Statement: `(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p`. Proves `Ber_stays`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_add`, `mul_one`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`bool_ext`); Discrete 15 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 4 (`eq_Ber`); Several Trials 2 (`bind_true`).
- **Needed by.** `Ber_stays`: Hypergeometric 10, Hypergeometric 13.
- **Why.** The balance form of Multi-Stage 8. `Ber_stays` is used in Hypergeometric 10 and 13.

### Multi-Stage 10. A chain that forgets

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then Ber (σ p) else Ber (σ p))) {true} = (↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`add_mul`); ℝ≥0∞ 5 (`one_mul`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 1 (`Ber_true`); Bernoulli 3 (`Ber_total`); Several Trials 2 (`bind_true`); Several Trials 13 (`Ber_unused`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A chain that forgets its start. Nothing builds on it.

### Multi-Stage 11. Boss: three tries

- **Content.** Board + Lean. Try `Ber p` up to three times until `true` comes: mass `p + (1 - p)(p + (1 - p) p)` at `true`.
- **Depends on.** Bool 3 (`rw`); Discrete 15 (`simp`); Several Trials 2 (`bind_true`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss of the world. Nothing builds on it.

## 8. Counting (8 levels)

*File `ProbGame/Worlds/07-Counting.lean`. After Several Trials. Leads to Binomial.*

**Goal.** Counting the `true` with `Bool.toNat`, with coins of their own (`Ber p`, `Ber q`, `Ber r`): the masses of the count, and the majority of three. Only `Ber`, no `binom` yet.

### Counting 1. From sides to numbers

- **Content.** Board + Lean. Statement: `(p : I) : (Ber p).map Bool.toNat = (Ber p).map (fun b => if b then 1 else 0)`. New rules (given): `Bool.toNat_true`, `Bool.toNat_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`); Bool 13 (`revert`); Discrete 8 (`ext`); Several Trials 15 (`congr`).
- **Needed by.** `Bool.toNat_true`: Counting 4, Binomial 13, Binomial 14, Sequences 3, Sequences 5; `Bool.toNat_false`: Counting 2, Counting 4, Binomial 13, Binomial 14, Sequences 3, Sequences 5.
- **Why.** From `Bool` to numbers. `Bool.toNat_true` and `Bool.toNat_false` are used throughout Counting, and in Binomial and Sequences.

### Counting 2. Surely zero

- **Content.** Board + Lean. Statement: `(p : I) : ((Ber p).map (fun _ => false)).map Bool.toNat = dirac 0`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Discrete 18 (`map_dirac`); Discrete 19 (`map_const`); Discrete 20 (`map_map`); Several Trials 4 (`bind_dirac_eq_map`); Several Trials 13 (`Ber_unused`); Counting 1 (`Bool.toNat_false`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A number that is surely 0, on the board. Practice; nothing builds on it.

### Counting 3. `Ber p` first

- **Content.** Lean only. Statement: `{β : Type} (p : I) (f : Bool → Measure β) (x : β) : (do_rand let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x}`. Proves `Ber_bind_apply`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 2 (`bind_apply`).
- **Needed by.** `Ber_bind_apply`: Counting 4, Counting 5, Binomial 13, Binomial 14, Hypergeometric 4, Hypergeometric 15.
- **Why.** `bind_true` at any point. Used in Counting 4, 5, 8, Binomial 13, 14 and Hypergeometric 4.

### Counting 4. Two coins, counted

- **Content.** Board + Lean. Statement: `(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x.toNat + y.toNat)) {1} = ↑p * ↑(σ q) + ↑(σ p) * ↑q`.
- **Depends on.** Bool 3 (`rw`); Discrete 9 (`dirac_apply`); Discrete 15 (`simp`); Counting 1 (`Bool.toNat_true`, `Bool.toNat_false`); Counting 3 (`Ber_bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Two coins of their own, counted: the mass of exactly one `true`. `simp` computes with numbers here. Nothing builds on it.

### Counting 5. Three coins

- **Content.** Board + Lean. Statement: `(do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (x.toNat + y.toNat + z.toNat)) {2} = ↑p * ↑q * ↑(σ r) + ↑p * ↑(σ q) * ↑r + ↑(σ p) * ↑q * ↑r`.
- **Depends on.** Bool 3 (`rw`); Discrete 9 (`dirac_apply`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Counting 3 (`Ber_bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Three coins of their own: the mass of two `true`, in three ways. Practice; nothing builds on it.

### Counting 6. The majority, counted

- **Content.** Lean only. Statement: `(x y z : Bool) : decide (2 ≤ x.toNat + (y.toNat + z.toNat)) = (x && y || x && z || y && z)`. Proves `majority_count`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`); Bool 6 (`<;>`).
- **Needed by.** `majority_count`: Counting 7, Counting 8, Binomial 6.
- **Why.** A `Bool` fact, needed by Counting 7, 8 and Binomial 6.

### Counting 7. The majority of three

- **Content.** Board + Lean. Statement: `(do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac ((x && y) || (x && z) || (y && z))) = (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (decide (2 ≤ x.toNat + (y.toNat + z.toNat))))`.
- **Depends on.** Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Counting 6 (`majority_count`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The majority of three, with `&&`/`||` and counted: `majority_count` under the draws. Nothing builds on it.

### Counting 8. Boss: the majority, weighed

- **Content.** Lean only. Statement: `(do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (decide (2 ≤ x.toNat + (y.toNat + z.toNat)))) {true} = ↑p * ↑q + ↑p * ↑(σ q) * ↑r + ↑(σ p) * ↑q * ↑r`.
- **Depends on.** Discrete 9 (`dirac_true`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Counting 6 (`majority_count`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss: the mass of the majority of three coins of their own, through `majority_count`.

## 9. Binomial (19 levels)

*File `ProbGame/Worlds/08-Binomial.lean`. After Counting. Leads to Multi-Stage Experiments and to Sequences.*

**Goal.** `binom p n`, the number of `true` among `n` trials, defined at the start of the world; counts add (`binom_add`); its masses, up to the binomial formula (`binom_formula`). Tactic: `induction'`.

### Binomial 1. No trial

- **Content.** Lean only. Statement: `(p : I) : binom p 0 = dirac 0`. Proves `binom_zero`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `binom_zero`: 12 levels: 11 in Binomial, 1 in Sequences.
- **Why.** The definition of `binom`, first case. Used in 12 later levels.

### Binomial 2. One trial more

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binom p (n + 1) = (do_rand let X ← Ber p; let Y ← binom p n; dirac ⟦X.toNat + Y⟧)`. 1 gap. Proves `binom_succ`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `binom_succ`: Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 7, Binomial 8, Binomial 13, Binomial 14, Sequences 7.
- **Why.** The definition of `binom`, second case. Used in 9 later levels.

### Binomial 3. The number of `true`

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binom p 2`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** `binom p 2` is two counted trials, on the board. Serves the goal; nothing builds on it.

### Binomial 4. Quiz: which blocks are `binom` (no title in the source)

- **Content.** Quiz. Which of 6 statements does `simp [binom_succ, binom_zero, bind_bind]` prove? Right: 1, 3, 6 (`binom p 2 = (do_rand let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat))`; `binom p 1 = (do_rand let x ← Ber p; dirac x.toNat)`; `binom p 3 = (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac (x.toNat + (y.toNat + z.toNat)))`).
- **Depends on.** Discrete 15 (`simp`); Several Trials 10 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** Nothing (a quiz).
- **Why.** Checks what `binom p n` is. Nothing builds on it.

### Binomial 5. Three times `Ber p`

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac (x.toNat + y.toNat + z.toNat)) = binom p 3`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`); ℝ≥0∞ 2 (`add_zero`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** `binom p 3`, on the board. Practice; nothing builds on it.

### Binomial 6. The majority of three

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac ((x && y) || (x && z) || (y && z))) = (binom p 3).map (fun n => decide (2 ≤ n))`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 14 (`simp_rw`); Discrete 18 (`map_dirac`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`); Several Trials 12 (`map_bind`); Counting 6 (`majority_count`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The majority as a move of the count, with `binom p 3`. A side topic; nothing builds on it.

### Binomial 7. `Ber 0` never shows `true`

- **Content.** Lean only. Statement: `(n : ℕ) : binom 0 n = dirac 0`. Proves `binom_never`. New tactic: `induction'`. New rule (given): `Ber_zero`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Discrete 15 (`simp`); Several Trials 9 (`dirac_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** `binom_never`: nothing; `induction'`: 12 levels: 6 in Binomial, 4 in Hypergeometric, 2 in Sequences; `Ber_zero`: Hypergeometric 5, Hypergeometric 6.
- **Why.** Brings `induction'` (11 later levels) and `Ber_zero` (Hypergeometric 5, 6). The lemma `binom_never` is never used.

### Binomial 8. A new building block

- **Content.** Board + Lean. Statement: `(p : I) (n : ℕ) : (do_rand let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1)`. Proves `binom_succ'`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`); ℝ≥0∞ 2 (`add_zero`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`); Binomial 7 (`induction'`).
- **Needed by.** `binom_succ'`: Binomial 9.
- **Why.** The trial at the other end. Needed by Binomial 9 only.

### Binomial 9. B(2, p) * B(2, p) = B(4, p)

- **Content.** Board + Lean. Statement: `(p : I) (n m : ℕ) : (do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m)`. Proves `binom_add`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`); ℝ≥0∞ 2 (`add_zero`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 3 (`bind_dirac`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 7 (`induction'`); Binomial 8 (`binom_succ'`).
- **Needed by.** Nothing: `binom_add` is never used later.
- **Why.** Counts add: `binom_add`. Not used later.

### Binomial 10. At its point

- **Content.** Lean only. Statement: `{α : Type} [DecidableEq α] (a : α) : dirac a {a} = 1`. Proves `dirac_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Bool 5 (`Bool.cond_true`); Bool 11 (`beq_self_eq_true`); Discrete 9 (`dirac_apply`); Discrete 15 (`simp`).
- **Needed by.** `dirac_self`: Binomial 11, Binomial 15, Binomial 17, Hypergeometric 15.
- **Why.** Used in Binomial 11, 15, 17.

### Binomial 11. No trial

- **Content.** Lean only. Statement: `(p : I) (k : ℕ) : binom p 0 {0} = ⟦1⟧ ∧ binom p 0 {k + 1} = ⟦0⟧`. 2 gaps. New rule (given): `dirac_zero_succ`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`rw`); Discrete 15 (`simp`); Binomial 1 (`binom_zero`); Binomial 10 (`dirac_self`).
- **Needed by.** `dirac_zero_succ`: Binomial 16.
- **Why.** The masses with no trial. `dirac_zero_succ` is used in Binomial 16.

### Binomial 12. One more

- **Content.** Lean only. Statement: `(P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {k + 1} + (do_rand let Y ← P; dirac (1 + Y)) {0} = P {k}`. New rules (given): `shift_succ`, `shift_zero`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 15 (`simp`).
- **Needed by.** `shift_succ`: Binomial 14, Hypergeometric 4, Hypergeometric 15; `shift_zero`: Binomial 13.
- **Why.** Shifting a count by one. Used in Binomial 13, 14 and Hypergeometric 4.

### Binomial 13. No true in one trial more

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binom p (n + 1) {0} = ↑(σ p) * binom p n {0}`. Proves `binom_succ_zero`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_zero`, `zero_add`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 3 (`bind_dirac`); Counting 1 (`Bool.toNat_true`, `Bool.toNat_false`); Counting 3 (`Ber_bind_apply`); Binomial 2 (`binom_succ`); Binomial 12 (`shift_zero`).
- **Needed by.** `binom_succ_zero`: Binomial 15.
- **Why.** A recursion of the masses. Needed by Binomial 15.

### Binomial 14. Pascal for masses

- **Content.** Lean only. Statement: `(p : I) (n k : ℕ) : binom p (n + 1) {k + 1} = ↑p * binom p n {k} + ↑(σ p) * binom p n {k + 1}`. Proves `binom_succ_succ`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 3 (`bind_dirac`); Counting 1 (`Bool.toNat_true`, `Bool.toNat_false`); Counting 3 (`Ber_bind_apply`); Binomial 2 (`binom_succ`); Binomial 12 (`shift_succ`).
- **Needed by.** `binom_succ_succ`: Binomial 16, Binomial 17, Binomial 19.
- **Why.** Pascal's rule for masses, the main step to the formula. Used in Binomial 16, 17, 19.

### Binomial 15. All false

- **Content.** Board + Lean. Statement: `(p : I) (n : ℕ) : binom p n {0} = ↑(σ p) ^ n`. Proves `binom_all_false`. New rules (given): `pow_zero`, `pow_succ`, `pow_succ'`, `mul_assoc`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Binomial 1 (`binom_zero`); Binomial 7 (`induction'`); Binomial 10 (`dirac_self`); Binomial 13 (`binom_succ_zero`).
- **Needed by.** `binom_all_false`: Binomial 19; `pow_zero`: Binomial 17, Binomial 19, Sequences 4, Sequences 6; `pow_succ`: Binomial 17; `pow_succ'`: Binomial 17; `mul_assoc`: nothing.
- **Why.** An edge of the triangle; brings `pow_zero` and `pow_succ` (also used by Binomial 17, 19). Needed by the boss.

### Binomial 16. Never more true than trials

- **Content.** Lean only. Statement: `(p : I) (n k : ℕ) : binom p n {n + k + 1} = 0`. Proves `binom_above`. New rule (given): `add_right_comm`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`, `mul_zero`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); Discrete 15 (`simp`); Binomial 1 (`binom_zero`); Binomial 7 (`induction'`); Binomial 11 (`dirac_zero_succ`); Binomial 14 (`binom_succ_succ`).
- **Needed by.** `binom_above`: Binomial 17; `add_right_comm`: Binomial 19, Hypergeometric 8.
- **Why.** An edge of the triangle. Needed by Binomial 17; `add_right_comm` also by the boss and Hypergeometric 8.

### Binomial 17. All true

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binom p n {n} = ↑p ^ n`. Proves `binom_diag`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_zero`, `mul_comm`); ℝ≥0∞ 2 (`add_zero`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Binomial 1 (`binom_zero`); Binomial 7 (`induction'`); Binomial 10 (`dirac_self`); Binomial 14 (`binom_succ_succ`); Binomial 15 (`pow_zero`, `pow_succ`, `pow_succ'`); Binomial 16 (`binom_above`).
- **Needed by.** `binom_diag`: Binomial 19.
- **Why.** An edge of the triangle. Needed by the boss.

### Binomial 18. Pascal's triangle

- **Content.** Lean only. `n.choose 0 = 1`, `n.choose n = 1` and `(n + 1).choose (k + 1) = n.choose ⟦k⟧ + n.choose (k + 1)`, all cast to `ℝ≥0∞`. 1 gap. New rules (given): `Nat.choose_zero_right`, `Nat.choose_self`, `Nat.cast_one`, `Nat.choose_succ_succ'`, `Nat.cast_add`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`rw`); [0, 1] 1 (`push_cast`).
- **Needed by.** `Nat.choose_zero_right`: Binomial 19; `Nat.choose_self`: Binomial 19; `Nat.cast_one`: Binomial 19, Hypergeometric 9, Hypergeometric 13; `Nat.choose_succ_succ'`: Binomial 19; `Nat.cast_add`: Binomial 19, Hypergeometric 9, Hypergeometric 13.
- **Why.** Pascal's triangle of the numbers `choose`. Its rules are needed by the boss (and `Nat.cast_*` by Hypergeometric 9, 13).

### Binomial 19. The end, for now

- **Content.** Lean only. Statement: `(p : I) (k m : ℕ) : binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)`. Proves `binom_formula`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`, `zero_add`, `add_assoc`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`one_mul`); Discrete 15 (`simp`); [0, 1] 1 (`push_cast`); Several Trials 8 (`ring`); Binomial 7 (`induction'`); Binomial 14 (`binom_succ_succ`); Binomial 15 (`pow_zero`, `binom_all_false`); Binomial 16 (`add_right_comm`); Binomial 17 (`binom_diag`); Binomial 18 (`Nat.choose_self`, `Nat.cast_one`, `Nat.choose_zero_right`, `Nat.choose_succ_succ'`, `Nat.cast_add`).
- **Needed by.** Nothing: `binom_formula` is never used later.
- **Why.** The boss and the end of the game: the binomial formula. Nothing builds on it.

## 10. Hypergeometric (15 levels)

*File `ProbGame/Worlds/09-Hypergeometric.lean`. After Multi-Stage Experiments. End of a side way.*

**Goal.** Drawing without putting back: `hyper w b n`, ball by ball, each draw depending on the ones before. Boss: when the white ball comes (its place is uniform). Tactic: `field_simp`.

### Hypergeometric 1. No draw

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b 0 = dirac 0`. Proves `hyper_zero`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `hyper_zero`: Hypergeometric 3, Hypergeometric 6, Hypergeometric 7.
- **Why.** The definition of `hyper`, first case. Used in Hypergeometric 3, 6, 7.

### Hypergeometric 2. One ball after the other

- **Content.** Lean only. Statement: `(w b n : ℕ) : hyper w b (n + 1) = (do_rand let X ← Ber (frac w b); bif X then (do_rand let Y ← hyper ⟦w - 1⟧ ⟦b⟧ n; dirac (1 + Y)) else hyper w (b - 1) n)`. 2 gaps. Proves `hyper_succ`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `hyper_succ`: Hypergeometric 3, Hypergeometric 4, Hypergeometric 6, Hypergeometric 7, Hypergeometric 8, Hypergeometric 15.
- **Why.** The definition of `hyper`, second case. Used in Hypergeometric 3, 4, 6, 7, 8.

### Hypergeometric 3. One draw

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b 1 {1} = ⟦↑(frac w b)⟧ ∧ hyper w b 1 {0} = ⟦↑(σ (frac w b))⟧`. 2 gaps. Proves `hyper_one_one`, `hyper_one_zero`. New rule (given): `dirac_one_zero`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Bool 6 (`<;>`); Discrete 15 (`simp`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`).
- **Needed by.** `hyper_one_one`: Hypergeometric 4, Hypergeometric 15; `hyper_one_zero`: Hypergeometric 4; `dirac_one_zero`: nothing.
- **Why.** Needed by Hypergeometric 4 only.

### Hypergeometric 4. One of each

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b 2 {1} = (⟦↑(frac w b) * ↑(σ (frac (w - 1) b)) + ↑(σ (frac w b)) * ↑(frac w (b - 1))⟧ : ℝ≥0∞)`. 1 gap.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Discrete 15 (`simp`); Counting 3 (`Ber_bind_apply`); Binomial 12 (`shift_succ`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 3 (`hyper_one_zero`, `hyper_one_one`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Two draws, the second from another urn. Nothing builds on it.

### Hypergeometric 5. No white ball, no black ball

- **Content.** Lean only. Statement: `(w b : ℕ) : Ber (frac 0 b) = dirac false ∧ Ber (frac (w + 1) 0) = dirac true`. New rules (given): `frac_zero`, `frac_white`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Discrete 15 (`simp`); Bernoulli 5 (`Ber_one`); Binomial 7 (`Ber_zero`).
- **Needed by.** `frac_zero`: Hypergeometric 6; `frac_white`: Hypergeometric 7.
- **Why.** Needed by Hypergeometric 6 and 7.

### Hypergeometric 6. Only black

- **Content.** Lean only. Statement: `(b n : ℕ) : hyper 0 b n = dirac 0`. Proves `hyper_black`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`); ℝ≥0∞ 8 (`exact`); Discrete 15 (`simp`); Several Trials 9 (`dirac_bind`); Binomial 7 (`Ber_zero`, `induction'`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 5 (`frac_zero`).
- **Needed by.** `hyper_black`: Hypergeometric 8, Hypergeometric 15.
- **Why.** Needed by Hypergeometric 8 only.

### Hypergeometric 7. Only white

- **Content.** Lean only. Statement: `(w : ℕ) : hyper w 0 w = dirac w`. Proves `hyper_white`. New rule (given): `Nat.add_sub_cancel`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Bool 5 (`Bool.cond_true`); ℝ≥0∞ 1 (`add_comm`); Discrete 15 (`simp`); Bernoulli 5 (`Ber_one`); Several Trials 9 (`dirac_bind`); Binomial 7 (`induction'`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 5 (`frac_white`).
- **Needed by.** `hyper_white`: Hypergeometric 8; `Nat.add_sub_cancel`: Hypergeometric 8, Hypergeometric 15.
- **Why.** Needed by Hypergeometric 8 only.

### Hypergeometric 8. Drawing all the balls

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b (w + b) = dirac w`. Proves `hyper_all`.
- **Depends on.** Bool 3 (`rw`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); Discrete 14 (`simp_rw`); Several Trials 9 (`dirac_bind`); Several Trials 13 (`Ber_unused`); Binomial 7 (`induction'`); Binomial 16 (`add_right_comm`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 6 (`hyper_black`); Hypergeometric 7 (`hyper_white`, `Nat.add_sub_cancel`).
- **Needed by.** Nothing: `hyper_all` is never used later.
- **Why.** Induction practice: `hyper_all` is never used. The boss does not use `hyper` at all, so Hypergeometric 1–8 describe `hyper` but do not lead to the boss.

### Hypergeometric 9. The share of black

- **Content.** Lean only. Statement: `(w b : ℕ) : 1 - ((frac (w + 1) b : I) : ℝ) = (b : ℝ) / ((w : ℝ) + 1 + b)`. New tactic: `field_simp`. New rule (given): `frac_real`.
- **Depends on.** Bool 3 (`rw`); Discrete 15 (`simp`); [0, 1] 1 (`push_cast`); Several Trials 8 (`ring`); Binomial 18 (`Nat.cast_add`, `Nat.cast_one`).
- **Needed by.** `frac_real`: Hypergeometric 13, Hypergeometric 15; `field_simp`: Hypergeometric 13, Hypergeometric 15.
- **Why.** Fractions in `ℝ`, with `field_simp`. Needed by the boss.

### Hypergeometric 10. Put back

- **Content.** Lean only. Statement: `(w b : ℕ) : (do_rand let X ← Ber (frac w b); bif X then Ber (frac w b) else Ber (frac w b)) = Ber (frac w b)`.
- **Depends on.** Bool 3 (`rw`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`mul_comm`); ℝ≥0∞ 10 (`apply`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Several Trials 13 (`Ber_unused`); Multi-Stage 9 (`Ber_stays`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A warm-up for `Ber_stays`, which the boss applies. Nothing builds on it.

### Hypergeometric 11. Put back: two colours

- **Content.** Lean only. Statement: `(x y : ℝ) (h : x + y = 1) : x * y + y * x = ⟦2 * x * (1 - x)⟧`. 1 gap.
- **Depends on.** Bool 3 (`rw`); Several Trials 8 (`ring`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A `ring` exercise in `ℝ`. Only loosely tied to the boss; nothing builds on it.

### Hypergeometric 12. From `ℝ` to the masses

- **Content.** Lean only. Statement: `(p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)`. Proves `balance_of_real`. New rules (given): `mass_mul_real`, `symm_real`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `balance_of_real`: Hypergeometric 13; `mass_mul_real`: nothing; `symm_real`: Hypergeometric 14.
- **Why.** From a balance in `ℝ` to masses. Needed by the boss.

### Hypergeometric 13. The second ball

- **Content.** Lean only. First ball from an urn with `w + 1` white and `b + 1` black balls, the second from what is left: the second ball is `Ber (frac (w + 1) (b + 1))`, like the first. 1 gap.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 10 (`apply`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); [0, 1] 1 (`push_cast`); Several Trials 8 (`ring`); Multi-Stage 9 (`Ber_stays`); Binomial 18 (`Nat.cast_add`, `Nat.cast_one`); Hypergeometric 9 (`frac_real`, `field_simp`); Hypergeometric 12 (`balance_of_real`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss until 2026-12-06. It uses `Ber_stays` (Multi-Stage 9) and the fractions of Hypergeometric 9 and 12, not `hyper`.

### Hypergeometric 14. A mixture of masses

- **Content.** Lean only. Statement: `(p q r : I) (h : (p : ℝ) + (1 - p) * q = r) : ↑p + ↑(σ p) * ↑q = (↑r : ℝ≥0∞)`. Proves `mix_of_real`. New rule (given): `mass_add_mul_real`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Hypergeometric 12 (`symm_real`).
- **Needed by.** `mix_of_real`: Hypergeometric 15; `mass_add_mul_real`: nothing.
- **Why.** As Hypergeometric 12, but for a sum: a first stage that decides surely or passes on. Needed by the boss.

### Hypergeometric 15. Boss: when the white ball comes

- **Content.** Lean only. One white and `m + n` black balls: the white ball is among the first `n + 1` draws with chance `frac (n + 1) m`, so its place is uniform. 1 gap.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`, `mul_one`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 7 (`tsub_self`); ℝ≥0∞ 10 (`apply`); Discrete 15 (`simp`); [0, 1] 1 (`push_cast`); Several Trials 8 (`ring`); Counting 3 (`Ber_bind_apply`); Binomial 7 (`induction'`); Binomial 10 (`dirac_self`); Binomial 12 (`shift_succ`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 3 (`hyper_one_one`); Hypergeometric 6 (`hyper_black`); Hypergeometric 7 (`Nat.add_sub_cancel`); Hypergeometric 9 (`frac_real`, `field_simp`); Hypergeometric 14 (`mix_of_real`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss of the world: an induction on `hyper` itself, with an answer one sees at once (the uniform distribution, as the case of one white ball).

## 11. Sequences (7 levels)

*File `ProbGame/Worlds/10-Sequences.lean`. Side world after Binomial. End of a side way.*

**Goal.** `n` trials as a list: its mass depends only on its counts (`seq_mass`), and `binom p n` counts the `true` in it (`binom_eq_count`).

### Sequences 1. One trial, as a list

- **Content.** Lean only. Statement: `(p : I) : iidSequence 1 (Ber p) = (do_rand let y ← Ber p; dirac [y])`. New rules (given): `seq_zero`, `seq_succ`.
- **Depends on.** Bool 3 (`rw`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Several Trials 9 (`dirac_bind`).
- **Needed by.** `seq_zero`: Sequences 7; `seq_succ`: Sequences 7.
- **Why.** `n` trials as a list. Its rules are used in Sequences 7.

### Sequences 2. The mass of a sequence

- **Content.** Lean only. Statement: `(p : I) : iidSequence 2 (Ber p) {[true, false]} = ⟦↑p * ↑(σ p)⟧`. 1 gap. New rules (given): `seq_succ_apply`, `seq_zero_nil`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`).
- **Needed by.** `seq_succ_apply`: Sequences 6; `seq_zero_nil`: Sequences 4, Sequences 6.
- **Why.** The mass of one list. Its rules are used in Sequences 4 and 6.

### Sequences 3. Counting true and false

- **Content.** Lean only. Statement: `(l : List Bool) : (true :: l).count true = 1 + l.count true ∧ (true :: l).count false = l.count false`. New rules (given): `count_true_cons`, `count_false_cons`.
- **Depends on.** Bool 2 (`Bool.not_true`, `constructor`); Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`); Discrete 15 (`simp`); Counting 1 (`Bool.toNat_true`, `Bool.toNat_false`).
- **Needed by.** `count_true_cons`: Sequences 5, Sequences 6, Sequences 7; `count_false_cons`: Sequences 5, Sequences 6.
- **Why.** Counting in a list. Used in Sequences 5, 6, 7.

### Sequences 4. The empty list

- **Content.** Lean only. Statement: `(p : I) : iidSequence ([] : List Bool).length (Ber p) {[]} = ↑p ^ ([] : List Bool).count true * ↑(σ p) ^ ([] : List Bool).count false`. New rules (given): `List.length_nil`, `List.count_nil`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Binomial 15 (`pow_zero`); Sequences 2 (`seq_zero_nil`).
- **Needed by.** `List.length_nil`: Sequences 6; `List.count_nil`: Sequences 6, Sequences 7.
- **Why.** The base case of `seq_mass`.

### Sequences 5. One more in front

- **Content.** Lean only. Statement: `(p : I) (y : Bool) (l : List Bool) : Ber p {y} * (↑p ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false`. Proves `mass_cons`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Discrete 15 (`simp`); Bernoulli 1 (`Ber_true`); Bernoulli 2 (`Ber_false`); Several Trials 8 (`ring`); Counting 1 (`Bool.toNat_false`, `Bool.toNat_true`); Sequences 3 (`count_true_cons`, `count_false_cons`).
- **Needed by.** `mass_cons`: Sequences 6.
- **Why.** The step of `seq_mass`. Needed only by Sequences 6.

### Sequences 6. The mass of a list

- **Content.** Lean only. Statement: `(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false`. Proves `seq_mass`. New rule (given): `List.length_cons`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`mul_one`); Discrete 15 (`simp`); Several Trials 8 (`ring`); Binomial 7 (`induction'`); Binomial 15 (`pow_zero`); Sequences 2 (`seq_zero_nil`, `seq_succ_apply`); Sequences 3 (`count_true_cons`, `count_false_cons`); Sequences 4 (`List.length_nil`, `List.count_nil`); Sequences 5 (`mass_cons`).
- **Needed by.** Nothing: `seq_mass`, `List.length_cons` are never used later.
- **Why.** The mass of a list depends only on its counts: part of the goal. But `seq_mass` is never used: the formula comes from the recursion, not from the lists (an open point in WORLDS.md).

### Sequences 7. Boss: binom counts

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binom p n = (iidSequence n (Ber p)).map (fun l => l.count true)`. Proves `binom_eq_count`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Discrete 14 (`simp_rw`); Discrete 15 (`simp`); Discrete 18 (`map_dirac`); Several Trials 4 (`bind_dirac_eq_map`); Several Trials 9 (`dirac_bind`); Several Trials 10 (`bind_bind`); Several Trials 11 (`bind_map`); Several Trials 12 (`map_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`); Binomial 7 (`induction'`); Sequences 1 (`seq_zero`, `seq_succ`); Sequences 3 (`count_true_cons`); Sequences 4 (`List.count_nil`).
- **Needed by.** Nothing: `binom_eq_count` is never used later.
- **Why.** The boss of the side world: `binom p n` counts the `true` in `n` trials. Nothing builds on it.
