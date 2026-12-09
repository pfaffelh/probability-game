# The levels: content and dependencies (state of 2026-12-06)

Every level of the game, world by world in game order: 115 levels in 8 worlds. For each level: what it asks and brings, which earlier levels its solutions build on, which later levels build on it, and whether it serves the goal of its world. See WORLDS.md for the worlds themselves.

## How the dependencies were computed

- **Levels.** A level is a directive block `::::circuit`, `::::leanonly` or `::::quiz` (any number of colons ≥ 3) in `ProbGame/Worlds/*.lean`. They are numbered 1, 2, … in file order, as in the game; quizzes count.
- **Kinds.** *board + Lean*: a circuit board, then the proof (`::::circuit`). *fill board + Lean*: a `::::leanonly` level with a board to fill in (`board := "maps"` or `"bind"`). *Lean only*: `::::leanonly`. *quiz*: `::::quiz`, which statements a tactic proves.
- **Statements.** `⟦a⟧` marks a gap; `a` is its correct answer (the choices are left out).
- **Items a level uses.** The entries of its `uses` attribute (written by `tests/uses.py` from *all* its `:::solution` blocks, not only the first) that actually occur in one of its solutions. `uses.py` also adds the *partners* of a theorem (for example `Ber_total` beside `mass_total`) and up to four more statements that sound right (see INVENTORY.md), so that the inventory offers a choice; these are shown, not used, and are left out here. (Without this filter, Discrete 4 would depend on Bernoulli 3.) For a quiz, the items are the theorems and tactics in its `tactic` attribute. `-x` in `uses` (the level takes `x` away) is noted, not counted.
- **Where an item comes from.** The first level in game order that has the item in `lemma` (proved there) or `new` (a tactic or a given rule shown there for the first time). Every used item has such a level: rules from Mathlib or `Lean/Rules.lean` enter the inventory through the `new` of a level (for example ℝ≥0∞ 1 brings `zero_add`, `add_comm`, …). So no item is "given" without a level, and no level uses an item before the level that brings it.
- **Depends on** lists, for each earlier level, the items of it that the solutions use. **Needed by** lists, for each item a level brings, the later levels (any world) that use it; long lists are counted per world.
- **Not counted.** Uses that no solution names: `simp` uses the simp-marked rules of the inventory (`SIMP_ITEMS` in game.js) without naming them, `push_cast` the rules tagged `push_cast` (`mass_mul`, `mass_zero`, `mass_one`, `symm_twice`, `mass_pow`), and `IsProbabilityMeasure` instances come from Mathlib, not from the lemmas `prob_dirac`, `prob_map`, `prob_Ber`. Such items are marked where they occur. Syntax such as `←` is no inventory item. Hint texts are not read.
- **Map** (`PREDS` in game.js): Bool → Discrete ← ℝ≥0∞; Discrete → Bernoulli ← [0, 1]; Bernoulli → Binomial; Bernoulli → Multi-Stage Experiments → Hypergeometric. ℝ≥0∞ and [0, 1] are side worlds with no way in; Multi-Stage Experiments with Hypergeometric is a side way (third column, after Binomial in the file order). The sections below are in file order (Multi-Stage Experiments before Binomial, Hypergeometric after it). Dependencies follow the file order, not the map: ℝ≥0∞ uses `rw` from Bool 3, and [0, 1] uses `exact` and `apply` from ℝ≥0∞, although the map has no way from Bool into ℝ≥0∞ or from ℝ≥0∞ into [0, 1].

## Levels that nothing later depends on

**A. Levels that bring a lemma or a new item, none of which any later level uses (11).** The first candidates for cutting (bosses among them are the end of their world, not candidates).

- Bool 4, *Always true, without always true*: `Bool.or_not_self` (in the game's simp set)
- Bool 7, *Never both*: `Bool.and_not_self` (in the game's simp set)
- Bool 10, *bif with !c*: `Bool.cond_not`
- Discrete 13, *Where does the mass go?*: `map_not_true`
- Discrete 15, *Always the same*: `map_const`
- Discrete 16, *Two moves are one*: `map_map`
- [0, 1] 4, *What is left to one*: `eq_symm_of_add`
- [0, 1] 5, *Taken and divided away*: `mass_mul_div`, `mass_ne_zero`, `ENNReal.mul_div_cancel_right`
- [0, 1] 7, *Boss, part 2: the rest of the rest*: `one_sub_symm`
- Hypergeometric 9, *Drawing all the balls*: `hyper_all`
- Hypergeometric 21, *The end, for now*: `hyper_formula`, `urn_count_apply`, `Finset.sum_mul`, `hyper_choose`

**B. Levels that bring nothing (no lemma, no new item), so nothing can depend on them (27).** Quizzes, practice levels and bosses. Whether they are worth their place is a question of the world's goal, not of dependencies.

- Bool: 14 (*Quiz: what `revert f b; decide` proves*), 15 (*Quiz: what `cases x <;> rfl` proves*), 17 (*The boss: exactly one*)
- ℝ≥0∞: 3 (*Brackets, and `←`*), 4 (*Quiz: where `rw [add_comm]` rewrites*), 6 (*Multiplying out*), 11 (*Boss*)
- Discrete: 2 (*Quiz: what `exact mass_total _` proves*), 17 (*Two steps: `bind`*)
- Bernoulli: 6 (*The majority of three*), 9 (*Boss: two coins, counted*)
- Multi-Stage: 1 (*A gate of your own*), 2 (*Only after true*), 3 (*One more try*), 4 (*A `Ber` that remembers*), 5 (*A chain: flip, and flip back*), 6 (*One step forward*), 7 (*A distribution that stays*), 9 (*A chain that forgets*), 10 (*Boss: three tries*)
- Binomial: 4 (*The number of `true`*), 12 (*Which lists?*)
- Hypergeometric: 5 (*One of each*), 11 (*Put back*), 12 (*Put back: two colours*), 14 (*The second ball*), 16 (*Mid-boss: when the white ball comes*)

**C. Levels where part of what they bring is never used later (19).** The level is needed, the listed items are not.

- Bool 6: `Bool.and_self` (in the game's simp set)
- Bool 13: `Bool.apply_apply_apply`
- ℝ≥0∞ 7: `tsub_zero` (in the game's simp set)
- ℝ≥0∞ 9: `top_add`, `add_top`
- [0, 1] 1: `mass_mul` (a `push_cast` rule), `mass_zero` (in the game's simp set; a `push_cast` rule), `mass_pow` (a `push_cast` rule)
- [0, 1] 2: `mass_le_mass`, `le_one_I`
- [0, 1] 3: `symm_twice` (a `push_cast` rule)
- Bernoulli 3: `prob_Ber` (Lean takes the instance from Mathlib)
- Bernoulli 7: `map_add`, `map_smul`
- Binomial 5: `binom_add`
- Binomial 9: `seq_zero_nil`, `pow_zero` (in the game's simp set), `seq_succ_apply`
- Binomial 13: `card_lists_zero_zero`, `card_lists_zero_succ`, `card_lists_succ_zero`, `card_lists_succ_succ`, `Nat.choose_zero_right` (in the game's simp set), `Nat.choose_zero_succ`, `Nat.choose_succ_succ'`
- Binomial 15: `binom_formula`, `seq_count_apply`
- Hypergeometric 3: `dirac_one_zero`, `dirac_zero_succ` (in the game's simp set)
- Hypergeometric 4: `shift_zero` (in the game's simp set)
- Hypergeometric 13: `mass_mul_real`
- Hypergeometric 15: `mass_add_mul_real`
- Hypergeometric 18: `bind_bool_congr`
- Hypergeometric 19: `urn_zero_nil`, `urn_white`, `urn_black`, `urn_white_none`, `urn_black_none`, `Nat.descFactorial_zero`, `Nat.zero_descFactorial_succ`, `Nat.succ_descFactorial_succ`, `Nat.cast_zero`

## 1. Bool (17 levels)

*File `ProbGame/Worlds/01-Bool.lean`, page "Circuits". Start of the game. Leads to Discrete.*

**Goal.** A circuit is a function, and a function on `Bool` is its truth table: two circuits are equal when all rows agree. Tactics: `rfl`, `rw`, `cases`, `<;>`, `revert`, `decide`.

### Bool 1. A wire

- **Content.** Board + Lean. Statement: `(x : Bool) : x = x`. New tactic: `rfl`.
- **Depends on.** Nothing.
- **Needed by.** `rfl`: 27 levels: 13 in Bool, 3 in Discrete, 1 in Multi-Stage, 5 in Binomial, 5 in Hypergeometric.
- **Why.** The entry point: the board and Lean on the trivial circuit. It brings `rfl`, which 32 later levels use.

### Bool 2. Not

- **Content.** Board + Lean. Statement: `(!true) = false ∧ (!false) = true`. Proves `Bool.not_true`, `Bool.not_false`. New tactic: `constructor`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `Bool.not_true`: 13 levels: 6 in Bool, 4 in Discrete, 2 in Binomial, 1 in Hypergeometric; `Bool.not_false`: 13 levels: 6 in Bool, 4 in Discrete, 2 in Binomial, 1 in Hypergeometric; `constructor`: Bool 5, Bool 8, Bool 11, ℝ≥0∞ 5, Discrete 7, Bernoulli 2, Multi-Stage 6, Hypergeometric 3, Hypergeometric 6.
- **Why.** The truth table of `not` as two rules, proved by computing. They are used in 15 later levels, so this level carries weight.

### Bool 3. Flipped twice

- **Content.** Board + Lean. Statement: `(x : Bool) : (!(!x)) = x`. Proves `Bool.not_not`. New tactics: `cases`, `rw`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`).
- **Needed by.** `Bool.not_not`: Discrete 11, Discrete 12; `cases`: 33 levels: 12 in Bool, 14 in Discrete, 2 in Bernoulli, 1 in Multi-Stage, 3 in Binomial, 1 in Hypergeometric; `rw`: 92 levels: 7 in Bool, 10 in ℝ≥0∞, 21 in Discrete, 6 in [0, 1], 8 in Bernoulli, 9 in Multi-Stage, 12 in Binomial, 19 in Hypergeometric.
- **Why.** The first equality of circuits proved row by row (`cases`): exactly the goal of the world. It brings `cases` and `rw`, used all through the game.

### Bool 4. Always true, without always true

- **Content.** Board + Lean. Statement: `(x : Bool) : (x || !x) = true`. Proves `Bool.or_not_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`).
- **Needed by.** Nothing: `Bool.or_not_self` (in the game's simp set) is never used later.
- **Why.** Practice of `cases` on one input, on the board too. The lemma is never named later; it is in the game's simp set, so a later `simp` may use it silently. Close to Bool 7.

### Bool 5. bif with true and with false

- **Content.** Lean only. Statement: `(a b : Bool) : (bif true then a else b) = ⟦a⟧ ∧ (bif false then a else b) = ⟦b⟧`. 2 gaps. Proves `Bool.cond_true`, `Bool.cond_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`).
- **Needed by.** `Bool.cond_true`: 23 levels: 3 in Bool, 9 in Discrete, 2 in Bernoulli, 5 in Multi-Stage, 4 in Hypergeometric; `Bool.cond_false`: 22 levels: 3 in Bool, 8 in Discrete, 2 in Bernoulli, 5 in Multi-Stage, 4 in Hypergeometric.
- **Why.** Not about circuits, but the `bif` rules are used in 26 later levels (maps, `bind` with `bif`). It serves the game more than this world.

### Bool 6. Twice the same

- **Content.** Board + Lean. Statement: `(x : Bool) : (x && x) = x`. Proves `Bool.and_self`. New tactic: `<;>`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`).
- **Needed by.** `Bool.and_self`: nothing (in the game's simp set); `<;>`: 26 levels: 9 in Bool, 10 in Discrete, 2 in Bernoulli, 2 in Multi-Stage, 2 in Binomial, 1 in Hypergeometric.
- **Why.** Brings `<;>`, used in 26 later levels. The lemma `Bool.and_self` is never named later (only in the simp set).

### Bool 7. Never both

- **Content.** Board + Lean. Statement: `(x : Bool) : (x && !x) = false`. Proves `Bool.and_not_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`).
- **Needed by.** Nothing: `Bool.and_not_self` (in the game's simp set) is never used later.
- **Why.** Practice of `cases` with `<;>`. The lemma is never named later (only in the simp set). Close to Bool 4: one of the two could go.

### Bool 8. The tables of `&&` and `||`, as rules

- **Content.** Lean only. Statement: `(x : Bool) : (true && x) = ⟦x⟧ ∧ (false && x) = ⟦false⟧ ∧ (true || x) = ⟦true⟧ ∧ (false || x) = ⟦x⟧`. 4 gaps. Proves `Bool.true_and`, `Bool.false_and`, `Bool.true_or`, `Bool.false_or`. New tactic: `decide`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`); Bool 6 (`<;>`).
- **Needed by.** `Bool.true_and`: Bool 16, Bool 17; `Bool.false_and`: Bool 16, Bool 17; `Bool.true_or`: Bool 16, Bool 17; `Bool.false_or`: Bool 16, Bool 17; `decide`: Bool 11, Bool 13, Bool 14, Bool 16, Bool 17, Multi-Stage 1, Binomial 12.
- **Why.** The truth tables of `&&` and `||` as rules, proved before they are used (De Morgan, the boss, Bernoulli 7, Bernoulli 9, Bernoulli 19). Brings `decide`.

### Bool 9. bif with the same twice (no title in the source)

- **Content.** Lean only. Statement: `(c a : Bool) : (bif c then a else a) = ⟦a⟧`. 1 gap. Proves `Bool.cond_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`).
- **Needed by.** `Bool.cond_self`: Discrete 14, Multi-Stage 9, Hypergeometric 9, Hypergeometric 11, Hypergeometric 17.
- **Why.** A `bif` rule used later in Discrete 14, Multi-Stage 9 and Hypergeometric 9, 11 (chains that forget). It serves later worlds more than this one.

### Bool 10. bif with !c

- **Content.** Lean only. Statement: `(c a b : Bool) : (bif !c then a else b) = ⟦bif c then b else a⟧`. 1 gap. Proves `Bool.cond_not`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 6 (`<;>`).
- **Needed by.** Nothing: `Bool.cond_not` is never used later.
- **Why.** Practice of `cases` with the `bif` rules. Nothing later uses `Bool.cond_not`: a candidate for cutting.

### Bool 11. Tests

- **Content.** Lean only. Statement: `(b : Bool) : (b == b) = ⟦true⟧ ∧ (b == true) = ⟦b⟧ ∧ (true == b) = ⟦b⟧ ∧ (false == b) = ⟦!b⟧ ∧ (b == false) = ⟦!b⟧`. 5 gaps. Proves `beq_self_eq_true`, `beq_true`, `Bool.true_beq`, `Bool.false_beq`, `beq_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`).
- **Needed by.** `beq_self_eq_true`: Discrete 8, Discrete 12; `beq_true`: Discrete 7, Discrete 10, Discrete 13, Discrete 14, Discrete 15, Discrete 20; `Bool.true_beq`: Discrete 10; `Bool.false_beq`: Discrete 10; `beq_false`: Discrete 7.
- **Why.** The point tests `==`, which later appear in `map_apply` and `dirac_apply` (Discrete 7, 10, 12, 13, Bernoulli 5, Binomial 10). It serves Discrete more than Bool.

### Bool 12. A sum over Bool

- **Content.** Lean only. Statement: `(x y : ℕ) : ∑ a, (bif a then x else y) = x + y`. New rule (given): `Fintype.sum_bool`. Takes away `rfl`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`).
- **Needed by.** `Fintype.sum_bool`: 18 levels: 10 in Discrete, 4 in Bernoulli, 4 in Multi-Stage.
- **Why.** Prepares the sums behind masses (`prob_iff`, `bind_apply`); `Fintype.sum_bool` is used in 15 later levels. Not about circuits. `rfl` is taken away so that the rules are used.

### Bool 13. Three times

- **Content.** Lean only. Statement: `(f : Bool → Bool) (b : Bool) : f (f (f b)) = ⟦f b⟧`. 1 gap. Proves `Bool.apply_apply_apply`. New tactic: `revert`.
- **Depends on.** Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`).
- **Needed by.** `Bool.apply_apply_apply`: nothing; `revert`: Bool 14, Bool 16, Bool 17, Multi-Stage 1.
- **Why.** Shows that there are only four maps `Bool → Bool`, so `revert` + `decide` can check all of them. The lemma is never used later; `revert` is used in Bool 14, Multi-Stage 1, Bernoulli 15.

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
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_and`, `Bool.true_or`, `Bool.true_and`, `Bool.false_or`, `decide`); Bool 13 (`revert`).
- **Needed by.** `Bool.not_and`: Bool 17.
- **Why.** Two inputs, four rows. The lemma `Bool.not_and` is used only in one of the boss's solutions (the 4th).

### Bool 17. The boss: exactly one (no title in the source)

- **Content.** Board + Lean. Statement: `(x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y)`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_or`, `Bool.false_and`, `Bool.true_or`, `Bool.true_and`, `decide`); Bool 13 (`revert`); Bool 16 (`Bool.not_and`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The goal in full: two circuits with two inputs are equal by their table. WORLDS.md notes that its proof line is the same as for De Morgan.

## 2. ℝ≥0∞ (11 levels)

*File `ProbGame/Worlds/02-ENNReal.lean`. Side world (training world): no way leads in, one way out, to Discrete.*

**Goal.** Computing with masses, numbers in `[0, ∞]`, where taking away stops at 0 and `∞` swallows. Tactics: `rw` (with `←`), `exact`, `apply`.

### ℝ≥0∞ 1. Adding

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : 0 + (a + b) = b + a`. New rules (given): `zero_add`, `add_comm`, `add_assoc`, `mul_one`, `mul_zero`, `mul_comm`, `add_mul`, `mul_add`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `zero_add`: 15 levels: 2 in ℝ≥0∞, 6 in Discrete, 2 in Bernoulli, 1 in Binomial, 4 in Hypergeometric; `add_comm`: 17 levels: 7 in ℝ≥0∞, 5 in Discrete, 1 in [0, 1], 1 in Binomial, 3 in Hypergeometric; `add_assoc`: ℝ≥0∞ 3, ℝ≥0∞ 6, ℝ≥0∞ 11, Binomial 5, Hypergeometric 9, Hypergeometric 16; `mul_one`: 14 levels: 2 in ℝ≥0∞, 3 in Discrete, 1 in [0, 1], 3 in Bernoulli, 2 in Multi-Stage, 1 in Binomial, 2 in Hypergeometric; `mul_zero`: ℝ≥0∞ 5, Discrete 12, Discrete 19, Discrete 20, Bernoulli 1, Bernoulli 2, Multi-Stage 2, Hypergeometric 19; `mul_comm`: ℝ≥0∞ 5, [0, 1] 1, [0, 1] 5, Bernoulli 5, Hypergeometric 11; `add_mul`: ℝ≥0∞ 6, Bernoulli 5, Multi-Stage 9; `mul_add`: ℝ≥0∞ 6, Bernoulli 5, Multi-Stage 8.
- **Why.** Brings the basic rules of computing (`zero_add` alone is used in 21 later levels). First `rw` with given rules.

### ℝ≥0∞ 2. Zero on the right

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) : a + 0 = ⟦a⟧`. 1 gap. Proves `add_zero`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`, `zero_add`).
- **Needed by.** `add_zero`: 17 levels: 1 in ℝ≥0∞, 6 in Discrete, 1 in [0, 1], 2 in Bernoulli, 1 in Multi-Stage, 2 in Binomial, 4 in Hypergeometric.
- **Why.** Proved before used: `add_zero` from `add_comm` and `zero_add`. Used in 24 later levels.

### ℝ≥0∞ 3. Brackets, and `←` (no title in the source)

- **Content.** Lean only. Statement: `(a b c : ℝ≥0∞) : a + (b + c) = c + (a + b)`. Also new (in a hint, not an inventory item, so not counted): `rw [← h]`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`, `add_comm`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Brings `rw [← …]`, used in many later chains (Discrete 3, 5, Hypergeometric 9, …). It proves no lemma.

### ℝ≥0∞ 4. Quiz: where `rw [add_comm]` rewrites (no title in the source)

- **Content.** Quiz. Which of 5 statements does `rw [add_comm]` prove? Right: 1, 2, 4 (`a + b = b + a`; `a + b + c = c + (a + b)`; `0 + a = a + 0`).
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`).
- **Needed by.** Nothing (a quiz).
- **Why.** Teaches which sum `rw` turns round; this matters for every later `rw` chain. Nothing builds on it by name.

### ℝ≥0∞ 5. One and zero on the left (no title in the source)

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) : 1 * a = ⟦a⟧ ∧ 0 * a = ⟦0⟧`. 2 gaps. Proves `one_mul`, `zero_mul`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`, `mul_one`, `mul_zero`).
- **Needed by.** `one_mul`: Discrete 22, Bernoulli 5, Multi-Stage 9; `zero_mul`: ℝ≥0∞ 11, Discrete 22, Hypergeometric 19.
- **Why.** Proved before used: `one_mul` and `zero_mul` from `mul_comm`. Used in 4 and 2 later levels.

### ℝ≥0∞ 6. Multiplying out

- **Content.** Lean only. Statement: `(a b c d : ℝ≥0∞) : (a + b) * (c + d) = a * c + a * d + (b * c + b * d)`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_mul`, `mul_add`, `add_assoc`, `add_comm`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Practice of `add_mul` and `mul_add`. No lemma; nothing builds on the level itself.

### ℝ≥0∞ 7. Subtracting masses

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : ⟦a - a + b⟧ = b`. 1 gap. New rules (given): `tsub_self`, `tsub_zero`, `ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`, `add_tsub_cancel_of_le`, `ENNReal.sub_sub_cancel`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`).
- **Needed by.** `tsub_self`: Hypergeometric 16; `tsub_zero`: nothing (in the game's simp set); `ENNReal.add_sub_cancel_left`: ℝ≥0∞ 8, ℝ≥0∞ 11, Discrete 5, [0, 1] 4; `ENNReal.add_sub_cancel_right`: ℝ≥0∞ 8, ℝ≥0∞ 11, Discrete 5, [0, 1] 4, [0, 1] 7; `add_tsub_cancel_of_le`: [0, 1] 6; `ENNReal.sub_sub_cancel`: [0, 1] 7.
- **Why.** The heart of the world: taking away stops at 0. Its rules are used in ℝ≥0∞ 8, 11, Discrete 5 and [0, 1] 4, 6, 7. `tsub_self` and `tsub_zero` are never named later (both in the simp set).

### ℝ≥0∞ 8. Taking back

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) (h : a ≠ ∞) : a + b - a = b`. New tactic: `exact`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`).
- **Needed by.** `exact`: 17 levels: 3 in ℝ≥0∞, 7 in Discrete, 2 in [0, 1], 3 in Bernoulli, 1 in Multi-Stage, 1 in Hypergeometric.
- **Why.** The condition `a ≠ ∞` is the point of the world. Brings `exact`, used in 20 later levels.

### ℝ≥0∞ 9. At most

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : a ≤ b + a`. New rules (given): `le_self_add`, `top_add`, `add_top`, `ne_top_of_le_ne_top`, `ENNReal.one_ne_top`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 8 (`exact`).
- **Needed by.** `le_self_add`: ℝ≥0∞ 11, Discrete 3; `top_add`: nothing; `add_top`: nothing; `ne_top_of_le_ne_top`: ℝ≥0∞ 10, Discrete 4; `ENNReal.one_ne_top`: ℝ≥0∞ 10, Discrete 4, [0, 1] 7.
- **Why.** `≤` for masses, needed for Discrete 3 and the boss. Of its new rules, `top_add` and `add_top` are never used.

### ℝ≥0∞ 10. Finite

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ⟦∞⟧`. 1 gap. Proves `ne_top_of_le_one`. New tactic: `apply`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`ne_top_of_le_ne_top`, `ENNReal.one_ne_top`).
- **Needed by.** `ne_top_of_le_one`: ℝ≥0∞ 11, Discrete 4, Discrete 5, [0, 1] 3; `apply`: 24 levels: 1 in ℝ≥0∞, 12 in Discrete, 2 in [0, 1], 1 in Bernoulli, 2 in Multi-Stage, 6 in Hypergeometric.
- **Why.** Brings `apply` (20 later levels); its lemma is used in the boss and in [0, 1] 3.

### ℝ≥0∞ 11. Boss

- **Content.** Lean only. Statement: `(a b c : ℝ≥0∞) (h : a ≤ 1) : b ≤ (c + (b + a)) * 1 - a + 0 * c`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`, `add_assoc`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`zero_mul`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_right`, `ENNReal.add_sub_cancel_left`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`le_self_add`); ℝ≥0∞ 10 (`ne_top_of_le_one`, `apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss: the rules of the world together. It is the goal; nothing builds on it.

## 3. Discrete (25 levels)

*File `ProbGame/Worlds/03-Discrete.lean`. After Bool and ℝ≥0∞. Leads to Bernoulli.*

**Goal.** A distribution on `Bool` is two masses that add up to one; one of them fixes it (`bool_ext`); a move carries each mass to its image (`map_bool`). Then trials one after the other, for any `P`: a `do_rand` block is a `bind`, its mass at `true` comes two ways (`bind_true`), and the laws of `do_rand` (`dirac_bind`, `bind_bind`, `bind_map`, boss `map_bind`). Tactics: `ext`, `simp_rw`, `simp`, `ring`.

### Discrete 1. What a distribution is

- **Content.** Lean only. Statement: `(P : Measure Bool) [h : IsProbabilityMeasure P] : P {true} + P {false} = 1`. Proves `mass_total`. New rule (given): `prob_iff`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`).
- **Needed by.** `mass_total`: Discrete 2, Discrete 3, Discrete 5, Discrete 15, Bernoulli 5; `prob_iff`: Bernoulli 3.
- **Why.** The definition of the world: `prob_iff` (used again in Bernoulli 3), and from it `mass_total`, "two masses that add up to 1", the first half of the goal. Used in 6 later levels. Since 2026-12-07 one level; before, `prob_bool` came first.

### Discrete 2. Quiz: what `exact mass_total _` proves (no title in the source)

- **Content.** Quiz. Which of 5 statements does `exact mass_total _` prove? Right: 1, 4 (`P {true} + P {false} = 1`; `Q {true} + Q {false} = 1`).
- **Depends on.** ℝ≥0∞ 8 (`exact`); Discrete 1 (`mass_total`).
- **Needed by.** Nothing (a quiz).
- **Why.** Checks that `exact` needs the exact form. Nothing builds on it.

### Discrete 3. At most one

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1`. Proves `mass_le_one`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`le_self_add`); Discrete 1 (`mass_total`).
- **Needed by.** `mass_le_one`: Discrete 4, Discrete 5.
- **Why.** A step on the way to `bool_ext`: needed only by Discrete 4.

### Discrete 4. Finite

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≠ ⟦∞⟧`. 1 gap. Proves `mass_ne_top`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`ne_top_of_le_ne_top`, `ENNReal.one_ne_top`); ℝ≥0∞ 10 (`ne_top_of_le_one`, `apply`); Discrete 3 (`mass_le_one`).
- **Needed by.** `mass_ne_top`: Discrete 5.
- **Why.** A step on the way to `bool_ext`: needed only by Discrete 5.

### Discrete 5. The rest of the mass

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = ⟦1 - P {!b}⟧`. 1 gap. Proves `mass_not`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`ne_top_of_le_one`, `apply`); Discrete 1 (`mass_total`); Discrete 3 (`mass_le_one`); Discrete 4 (`mass_ne_top`).
- **Needed by.** `mass_not`: Discrete 6.
- **Why.** A step on the way to `bool_ext`: needed only by Discrete 6.

### Discrete 6. One bar is enough

- **Content.** Lean only. Statement: `(P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {⟦true⟧}) : P = Q`. 1 gap. Proves `bool_ext`. New tactic: `ext`.
- **Depends on.** Bool 2 (`Bool.not_false`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 8 (`exact`); Discrete 5 (`mass_not`).
- **Needed by.** `bool_ext`: 13 levels: 10 in Discrete, 1 in Bernoulli, 2 in Multi-Stage; `ext`: 13 levels: 9 in Discrete, 4 in Bernoulli.
- **Why.** "One mass fixes the distribution", central to the goal. `bool_ext` is used in 13 later levels; `ext` in 10.

### Discrete 7. Surely `b`

- **Content.** Lean only. Statement: `(b : Bool) : dirac b {true} = (bif b then ⟦1⟧ else ⟦0⟧) ∧ dirac b {false} = (bif b then ⟦0⟧ else ⟦1⟧)`. 4 gaps. Proves `dirac_true`, `dirac_false`. New rule (given): `dirac_apply`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 11 (`beq_true`, `beq_false`).
- **Needed by.** `dirac_true`: Discrete 8, Discrete 14, Discrete 15, Discrete 19, Discrete 20, Discrete 22, Bernoulli 1, Bernoulli 2, Multi-Stage 2, Multi-Stage 3; `dirac_false`: Discrete 8, Discrete 12, Discrete 14, Discrete 22, Bernoulli 1, Bernoulli 2; `dirac_apply`: Discrete 8, Discrete 20, Bernoulli 7, Bernoulli 9.
- **Why.** The sure distribution `dirac b`. `dirac_true` is used in 11 later levels.

### Discrete 8. At its point

- **Content.** Lean only. Statement: `(b : Bool) : dirac b {b} = 1`. Proves `dirac_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`); Bool 11 (`beq_self_eq_true`); Discrete 7 (`dirac_apply`, `dirac_false`, `dirac_true`).
- **Needed by.** `dirac_self`: Hypergeometric 16.
- **Why.** `dirac_self`, proved on `Bool`, unlocked for every type (since 2026-12-07; it was Binomial 10). Used in Binomial 10, 14, 16 and Hypergeometric 16.

### Discrete 9. Where the mass goes

- **Content.** Fill board (maps) + Lean. Statement: `(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then ⟦P {true}⟧ else 0) + (bif f false == b then ⟦P {false}⟧ else 0)`. 2 gaps. Proves `map_bool`. New rules (given): `map_apply`, `sum_with`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`).
- **Needed by.** `map_bool`: Discrete 10, Discrete 13, Discrete 14, Discrete 15, Discrete 16, Discrete 20, Discrete 23, Discrete 24; `map_apply`: Discrete 10, Bernoulli 7; `sum_with`: Discrete 10, Bernoulli 7.
- **Why.** The image measure on `Bool`, the "move" half of the goal. `map_bool` is used in 8 later levels.

### Discrete 10. Doing nothing

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] : P.map (fun x => x) = ⟦P⟧`. 1 gap. Proves `map_id`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 11 (`beq_true`, `Bool.true_beq`, `Bool.false_beq`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`zero_add`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`, `map_apply`, `sum_with`).
- **Needed by.** `map_id`: Discrete 11.
- **Why.** Used in Discrete 11 only.

### Discrete 11. Turned over twice, in one move

- **Content.** Lean only. Statement: `(P : Measure Bool) : P.map (fun x => !(!x)) = ⟦P⟧`. 1 gap. New tactic: `simp_rw`.
- **Depends on.** Bool 3 (`Bool.not_not`, `rw`); Discrete 10 (`map_id`).
- **Needed by.** `simp_rw`: 18 levels: 5 in Discrete, 1 in Bernoulli, 1 in Multi-Stage, 5 in Binomial, 6 in Hypergeometric.
- **Why.** Shows that `rw` does not reach under `fun`, and brings `simp_rw` (19 later levels). The level itself proves no lemma.

### Discrete 12. The simplifier

- **Content.** Lean only. A long expression with `bif`, `==`, `!(!true)`, `* 0`, `* 1` and `dirac true {false}` equals `P {true} + P {false}`. New tactic: `simp`.
- **Depends on.** Bool 2 (`Bool.not_true`); Bool 3 (`Bool.not_not`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 11 (`beq_self_eq_true`); ℝ≥0∞ 1 (`mul_zero`, `mul_one`); ℝ≥0∞ 2 (`add_zero`); Discrete 7 (`dirac_false`).
- **Needed by.** `simp`: 46 levels: 9 in Discrete, 9 in Bernoulli, 9 in Multi-Stage, 8 in Binomial, 11 in Hypergeometric.
- **Why.** Brings `simp` (52 later levels). It is a tactic level, not about distributions.

### Discrete 13. Where does the mass go?

- **Content.** Lean only. Statement: `(P : Measure Bool) : (P.map not) {true} = ⟦P {false}⟧`. 1 gap. Proves `map_not_true`.
- **Depends on.** Bool 2 (`Bool.not_true`, `Bool.not_false`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`zero_add`); Discrete 9 (`map_bool`).
- **Needed by.** Nothing: `map_not_true` is never used later.
- **Why.** The lemma `map_not_true` is never used later.

### Discrete 14. A sure thing, moved

- **Content.** Lean only. Statement: `(f : Bool → Bool) (b : Bool) : (dirac b).map f = ⟦dirac (f b)⟧`. 1 gap. Proves `map_dirac`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 9 (`Bool.cond_self`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`zero_add`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 7 (`dirac_true`, `dirac_false`); Discrete 9 (`map_bool`); Discrete 12 (`simp`).
- **Needed by.** `map_dirac`: Bernoulli 7, Binomial 7, Hypergeometric 18.
- **Why.** Used only in Binomial 9.

### Discrete 15. Always the same

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = ⟦dirac b⟧`. 1 gap. Proves `map_const`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 10 (`apply`); Discrete 1 (`mass_total`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_true`); Discrete 9 (`map_bool`); Discrete 12 (`simp`).
- **Needed by.** Nothing: `map_const` is never used later.
- **Why.** The lemma `map_const` is never used later.

### Discrete 16. Two moves are one

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map ⟦fun x => g (f x)⟧`. 1 gap. Proves `map_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`); Discrete 12 (`simp`).
- **Needed by.** Nothing: `map_map` is never used later.
- **Why.** Two moves are one (until 2026-12-07 the boss). The lemma `map_map` is never used later.

### Discrete 17. Two steps: `bind`

- **Content.** Board + Lean. Statement: `(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Introduces `bind` on the board (since 2026-12-07, from Multi-Stage, the user): `Ber p`, then a waiting trial with the fields T and F; in Lean `do_rand` is `bind` (`rfl`).

### Discrete 18. Two ways to true

- **Content.** Fill board (bind) + Lean. Statement: `(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true}`. Proves `bind_true`. New rule (given): `bind_apply`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`); Discrete 11 (`simp_rw`).
- **Needed by.** `bind_true`: 16 levels: 6 in Discrete, 1 in Bernoulli, 9 in Multi-Stage; `bind_apply`: 13 levels: 6 in Discrete, 3 in Bernoulli, 4 in Multi-Stage.
- **Why.** The core of the world: the mass at `true` comes two ways. `bind_true` is used in 15 later levels, `bind_apply` in 12.

### Discrete 19. Draw and give back

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; dirac x) = ⟦P⟧`. 1 gap. Proves `bind_dirac`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`, `Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_true`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`).
- **Needed by.** `bind_dirac`: Binomial 5.
- **Why.** A law of `do_rand`, used in Binomial 5, 12, 13.

### Discrete 20. A move is a `do_rand` block

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) : (do_rand let x ← P; ⟦dirac (f x)⟧) = P.map f`. 1 gap. Proves `bind_dirac_eq_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 11 (`beq_true`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_zero`, `mul_one`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_true`, `dirac_apply`); Discrete 9 (`map_bool`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`).
- **Needed by.** `bind_dirac_eq_map`: Bernoulli 7, Binomial 3, Binomial 4, Binomial 7, Hypergeometric 18.
- **Why.** A move is a `do_rand` block. Used in Binomial 9.

### Discrete 21. The same product twice

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : a * b + b * a = 2 * a * b`. New tactic: `ring`.
- **Depends on.** Nothing.
- **Needed by.** `ring`: 16 levels: 3 in Discrete, 1 in [0, 1], 2 in Bernoulli, 4 in Binomial, 6 in Hypergeometric.
- **Why.** Brings `ring` (15 later levels). A tactic level, not about trials.

### Discrete 22. A sure draw

- **Content.** Lean only. Statement: `(b : Bool) (f : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (f x)] : (do_rand let x ← dirac b; f x) = ⟦f b⟧`. 1 gap. Proves `dirac_bind`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`zero_mul`, `one_mul`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_true`, `dirac_false`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`).
- **Needed by.** `dirac_bind`: Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 7, Hypergeometric 3, Hypergeometric 7, Hypergeometric 8, Hypergeometric 9, Hypergeometric 17.
- **Why.** A law of `do_rand`, used in 9 later levels.

### Discrete 23. A move before a draw

- **Content.** Board + Lean. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) (g : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (g x)] : (do_rand let x ← P.map f; g x) = (do_rand let x ← P; ⟦g (f x)⟧)`. 1 gap. Proves `bind_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`); Discrete 21 (`ring`).
- **Needed by.** `bind_map`: Binomial 4, Binomial 7, Hypergeometric 18.
- **Why.** A law of `do_rand`, used only in Binomial 9.

### Discrete 24. A move after a draw

- **Content.** Board + Lean. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (g : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (g x)] (f : Bool → Bool) : (do_rand let x ← P; g x).map f = (do_rand let x ← P; ⟦(g x).map f⟧)`. 1 gap. Proves `map_bind`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`); Discrete 21 (`ring`).
- **Needed by.** `map_bind`: Binomial 7, Hypergeometric 18.
- **Why.** A law of `do_rand`, used only in Binomial 9.

### Discrete 25. Boss: a `do_rand` block in a `do_rand` block

- **Content.** Board + Lean. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (f g : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (f x)] [∀ x, IsProbabilityMeasure (g x)] : (do_rand let y ← (do_rand let x ← P; f x); g y) = (do_rand let x ← P; let y ← f x; ⟦g y⟧)`. 1 gap. Proves `bind_bind`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`); Discrete 21 (`ring`).
- **Needed by.** `bind_bind`: Binomial 4, Binomial 5, Binomial 7.
- **Why.** The boss of the world. A law of `do_rand`, used in 6 later levels.

## 4. [0, 1] (7 levels)

*File `ProbGame/Worlds/04-UnitInterval.lean`. Side world (training world): no way leads in, one way out, to Bernoulli.*

**Goal.** The rules of ℝ≥0∞, now for the masses `↑p` of probabilities `p : I`. Boss: `↑p + ↑(σ p) = 1` and `1 - ↑(σ p) = ↑p`. Tactic: `push_cast`.

### [0, 1] 1. Probabilities as masses

- **Content.** Lean only. Statement: `(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)`. New tactic: `push_cast`. New rules (given): `mass_mul`, `mass_zero`, `mass_one`, `mass_pow`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_one`, `mul_comm`); ℝ≥0∞ 2 (`add_zero`); Discrete 21 (`ring`).
- **Needed by.** `push_cast`: Hypergeometric 10, Hypergeometric 14, Hypergeometric 16, Hypergeometric 19; `mass_mul`: nothing (a `push_cast` rule); `mass_zero`: nothing (in the game's simp set; a `push_cast` rule); `mass_one`: [0, 1] 2; `mass_pow`: nothing (a `push_cast` rule).
- **Why.** Brings the casts and `push_cast` (6 later levels). `mass_zero` and `mass_pow` are never named later, but they carry the `push_cast` attribute, so `push_cast` may use them.

### [0, 1] 2. At most one

- **Content.** Lean only. Statement: `(p : I) : (↑p : ℝ≥0∞) ≤ 1`. Proves `mass_I_le_one`. New rules (given): `mass_le_mass`, `le_one_I`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); [0, 1] 1 (`mass_one`).
- **Needed by.** `mass_I_le_one`: [0, 1] 3, [0, 1] 6, [0, 1] 7; `mass_le_mass`: nothing; `le_one_I`: nothing.
- **Why.** Needed by [0, 1] 3, 6 and 7. Its two new rules are used only here.

### [0, 1] 3. A probability is finite

- **Content.** Lean only. Statement: `(p : I) : (↑p : ℝ≥0∞) ≠ ∞`. Proves `mass_finite`. New rules (given): `mass_symm`, `symm_twice`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`ne_top_of_le_one`, `apply`); [0, 1] 2 (`mass_I_le_one`).
- **Needed by.** `mass_finite`: [0, 1] 4, [0, 1] 5, [0, 1] 7; `mass_symm`: [0, 1] 4, [0, 1] 6, [0, 1] 7; `symm_twice`: nothing (a `push_cast` rule).
- **Why.** `mass_finite` is needed by [0, 1] 4 and 5; `mass_symm` by 4, 6, 7. `symm_twice` is never named (it is a `push_cast` rule).

### [0, 1] 4. What is left to one

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) (p : I) (h : a + ↑p = 1) : a = ↑(σ p)`. Proves `eq_symm_of_add`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_right`, `ENNReal.add_sub_cancel_left`); [0, 1] 3 (`mass_symm`, `mass_finite`).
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
- **Needed by.** `add_symm_eq_one`: [0, 1] 7, Bernoulli 3, Bernoulli 5, Multi-Stage 8, Multi-Stage 9.
- **Why.** The key fact of the world, used in Bernoulli 3, Bernoulli 7, Multi-Stage 8, 9 (and in the simp set).

### [0, 1] 7. Boss, part 2: the rest of the rest

- **Content.** Lean only. Statement: `(p : I) : 1 - (↑(σ p) : ℝ≥0∞) = ↑p`. Proves `one_sub_symm`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`ENNReal.sub_sub_cancel`, `ENNReal.add_sub_cancel_right`); ℝ≥0∞ 9 (`ENNReal.one_ne_top`); [0, 1] 2 (`mass_I_le_one`); [0, 1] 3 (`mass_symm`, `mass_finite`); [0, 1] 6 (`add_symm_eq_one`).
- **Needed by.** Nothing: `one_sub_symm` is never used later.
- **Why.** The second half of the boss. `one_sub_symm` is never used later: the boss states the goal, but nothing builds on it.

## 5. Bernoulli (9 levels)

*File `ProbGame/Worlds/05-Bernoulli.lean`. After Discrete and [0, 1]. Leads to Binomial, Multi-Stage Experiments and Hypergeometric.*

**Goal.** The Bernoulli trial `Ber p`: its two masses, every distribution on `Bool` is one (`eq_Ber`); then independent trials (`Ber_and`, `Ber_unused`, the majority of three) and the `true` among them counted with `Bool.toNat` (`Ber_bind_apply`). Boss: two coins, counted.

### Bernoulli 1. Two point masses

- **Content.** Board + Lean. Statement: `(p : I) : Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false`. Proves `Ber_def`. New rules (given): `Ber_apply_true`, `Ber_apply_false`, `add_apply`, `smul_apply`, `smul_eq_mul`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 1 (`mul_zero`, `mul_one`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 8 (`exact`); Discrete 6 (`ext`); Discrete 7 (`dirac_false`, `dirac_true`); Discrete 12 (`simp`).
- **Needed by.** `Ber_def`: Bernoulli 2, Bernoulli 7; `Ber_apply_true`: Bernoulli 3; `Ber_apply_false`: Bernoulli 3; `add_apply`: Bernoulli 2, Bernoulli 7, Bernoulli 9; `smul_apply`: Bernoulli 2, Bernoulli 7, Bernoulli 9; `smul_eq_mul`: Bernoulli 2, Bernoulli 7, Bernoulli 9.
- **Why.** A trial as two point masses (`Ber_def`), on the first board with a trial. Used only in Bernoulli 2.

### Bernoulli 2. The masses at true and at false

- **Content.** Lean only. Statement: `(p : I) : Ber p {true} = p ∧ Ber p {false} = σ p`. Proves `Ber_true`, `Ber_false`. Takes away `Ber_apply_true`, `Ber_apply_false`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); Discrete 7 (`dirac_true`, `dirac_false`); Discrete 12 (`simp`); Bernoulli 1 (`Ber_def`, `add_apply`, `smul_apply`, `smul_eq_mul`).
- **Needed by.** `Ber_true`: 11 levels: 5 in Bernoulli, 5 in Multi-Stage, 1 in Binomial; `Ber_false`: Bernoulli 3, Bernoulli 5, Bernoulli 7, Bernoulli 8, Multi-Stage 2, Multi-Stage 3, Multi-Stage 4, Multi-Stage 7, Binomial 8.
- **Why.** The two masses, from Bernoulli 1. `Ber_true` is used in 13 later levels, `Ber_false` in 9, on the way to the boss of Binomial.

### Bernoulli 3. `Ber p` is a distribution

- **Content.** Lean only. Statement: `(p : I) : IsProbabilityMeasure (Ber p)`. Proves `Ber_total`, `prob_Ber`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`); Discrete 1 (`prob_iff`); Discrete 12 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 1 (`Ber_apply_true`, `Ber_apply_false`); Bernoulli 2 (`Ber_true`, `Ber_false`).
- **Needed by.** `Ber_total`: Bernoulli 5, Multi-Stage 9; `prob_Ber`: nothing (Lean takes the instance from Mathlib).
- **Why.** `Ber_total` is used in Bernoulli 5 and Multi-Stage 9. `prob_Ber` is never used (Mathlib's instance).

### Bernoulli 4. Every distribution is a `Ber`

- **Content.** Lean only. Statement: `(P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = p) : P = Ber ⟦p⟧`. 1 gap. Proves `eq_Ber`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 12 (`simp`); Bernoulli 2 (`Ber_true`).
- **Needed by.** `eq_Ber`: Multi-Stage 7, Multi-Stage 8.
- **Why.** The goal of the world: every distribution on `Bool` is a `Ber`. Used in Multi-Stage 7, 8.

### Bernoulli 5. An unused `Ber p`

- **Content.** Lean only. Statement: `(p : I) (Q : Measure Bool) : (do_rand let _ ← Ber p; Q) = ⟦Q⟧`. 1 gap. Proves `Ber_unused`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`add_mul`, `mul_comm`, `mul_add`, `mul_one`); ℝ≥0∞ 5 (`one_mul`); Discrete 1 (`mass_total`); Discrete 6 (`ext`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 2 (`Ber_true`, `Ber_false`); Bernoulli 3 (`Ber_total`).
- **Needed by.** `Ber_unused`: Multi-Stage 9, Hypergeometric 9, Hypergeometric 11.
- **Why.** `Ber_unused` is used in Multi-Stage 9 and Hypergeometric 9, 11.

### Bernoulli 6. The majority of three

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac ((x && y) || (x && z) || (y && z))) {true} = (↑p ^ 2 + 2 * ↑p ^ 2 * ↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`); Discrete 21 (`ring`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The majority of three on the board, and its mass at `true`: three draws in one `do_rand` block. Nothing builds on it.

### Bernoulli 7. From sides to numbers

- **Content.** Board + Lean. Statement: `(p : I) : (Ber p).map Bool.toNat = (↑p : ℝ≥0∞) • dirac 1 + (↑(σ p) : ℝ≥0∞) • dirac 0`. New rules (given): `Bool.toNat_true`, `Bool.toNat_false`, `map_add`, `map_smul`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); Discrete 6 (`ext`); Discrete 7 (`dirac_apply`); Discrete 9 (`map_apply`, `sum_with`); Discrete 12 (`simp`); Discrete 14 (`map_dirac`); Discrete 18 (`bind_apply`); Discrete 20 (`bind_dirac_eq_map`); Bernoulli 1 (`Ber_def`, `add_apply`, `smul_apply`, `smul_eq_mul`); Bernoulli 2 (`Ber_true`, `Ber_false`).
- **Needed by.** `Bool.toNat_true`: Bernoulli 9, Binomial 8, Binomial 10, Hypergeometric 18, Hypergeometric 19; `Bool.toNat_false`: Bernoulli 9, Binomial 8, Binomial 10, Hypergeometric 18, Hypergeometric 19; `map_add`: nothing; `map_smul`: nothing.
- **Why.** From `Bool` to numbers (`Bool.toNat`), on the board; Lean via `bind_dirac_eq_map` backwards. Nothing builds on it.

### Bernoulli 8. `Ber p` first

- **Content.** Lean only. Statement: `{β : Type} (p : I) (f : Bool → Measure β) (x : β) : (do_rand let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x}`. Proves `Ber_bind_apply`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`); Bernoulli 2 (`Ber_true`, `Ber_false`).
- **Needed by.** `Ber_bind_apply`: Bernoulli 9, Multi-Stage 2, Multi-Stage 3, Multi-Stage 4, Hypergeometric 5, Hypergeometric 16.
- **Why.** `bind_true` at any point. Used in Bernoulli 9, Binomial 12, 13 and Hypergeometric 5, 16.

### Bernoulli 9. Boss: two coins, counted

- **Content.** Board + Lean. Statement: `(do_rand let x ← Ber p; let y ← Ber q; dirac (x.toNat + y.toNat)) = (σ p * σ q : ℝ≥0∞) • dirac 0 + (p * σ q + σ p * q : ℝ≥0∞) • dirac 1 + (p * q : ℝ≥0∞) • dirac 2`.
- **Depends on.** Bool 3 (`rw`); Discrete 6 (`ext`); Discrete 7 (`dirac_apply`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 1 (`add_apply`, `smul_apply`, `smul_eq_mul`); Bernoulli 7 (`Bool.toNat_true`, `Bool.toNat_false`); Bernoulli 8 (`Ber_bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss: two coins of their own, counted. Brings `Bool.toNat_true` and `Bool.toNat_false` (Binomial 12, 13, Binomial 6, 7). `simp` computes with numbers here.

## 6. Multi-Stage Experiments (10 levels)

*File `ProbGame/Worlds/06-MultiStage.lean`. Side world after Bernoulli (and Binomial in the file order). Leads to Hypergeometric.*

**Goal.** A second stage that depends on the first (total probability); chains that keep a distribution or forget their start. Binomial does not need it.

### Multi-Stage 1. A gate of your own

- **Content.** Board + Lean. Statement: `(x y : Bool) : (bif x then !y else y) = (x ^^ y)`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`); Bool 13 (`revert`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The `bind` gate on `Bool`: a statement about `Bool`, not about measures. It prepares the board, nothing builds on it.

### Multi-Stage 2. Only after true

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else dirac false)) {true} = (↑p * ↑p : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_zero`); ℝ≥0∞ 2 (`add_zero`); Discrete 7 (`dirac_true`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`); Bernoulli 2 (`Ber_true`, `Ber_false`); Bernoulli 8 (`Ber_bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A first dependent second stage. Serves the goal; nothing builds on it.

### Multi-Stage 3. One more try

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then dirac true else Ber p)) {true} = (↑p + ↑(σ p) * ↑p : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_one`); Discrete 7 (`dirac_true`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`); Bernoulli 2 (`Ber_true`, `Ber_false`); Bernoulli 8 (`Ber_bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Total probability with a sure branch. Serves the goal; nothing builds on it.

### Multi-Stage 4. A `Ber` that remembers

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else Ber (σ p))) {true} = (↑p * ↑p + ↑(σ p) * ↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 12 (`Fintype.sum_bool`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`); Bernoulli 2 (`Ber_true`, `Ber_false`); Bernoulli 8 (`Ber_bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Two different trials in the two branches. Serves the goal; nothing builds on it.

### Multi-Stage 5. A chain: flip, and flip back

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac false else dirac true); (bif y then dirac false else dirac true)) {true} = (↑p : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A first chain of three stages; brings `simp [h]`. Nothing builds on it.

### Multi-Stage 6. One step forward

- **Content.** Lean only. One step of a chain from `Ber p`, with `Ber q` after `true` and `Ber r` after `false`: mass `p q + (1 - p) r` at `true` and `p (1 - q) + (1 - p)(1 - r)` at `false`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); Discrete 12 (`simp`); Discrete 18 (`bind_true`, `bind_apply`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Total probability, stated in general. Nothing builds on it.

### Multi-Stage 7. A distribution that stays

- **Content.** Lean only. Statement: `(p q r : I) (h : ↑p * ↑q + ↑(σ p) * ↑r = (↑p : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 12 (`simp`); Discrete 18 (`bind_true`); Bernoulli 2 (`Ber_true`, `Ber_false`); Bernoulli 4 (`eq_Ber`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A stationary distribution. Nothing builds on it; Multi-Stage 8 is the form that is used.

### Multi-Stage 8. A balance that stays

- **Content.** Lean only. Statement: `(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p`. Proves `Ber_stays`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_add`, `mul_one`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 12 (`simp`); Discrete 18 (`bind_true`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 4 (`eq_Ber`).
- **Needed by.** `Ber_stays`: Hypergeometric 11, Hypergeometric 14.
- **Why.** The balance form of Multi-Stage 7. `Ber_stays` is used in Hypergeometric 11 and 14.

### Multi-Stage 9. A chain that forgets

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; (bif x then Ber (σ p) else Ber (σ p))) {true} = (↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`add_mul`); ℝ≥0∞ 5 (`one_mul`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 2 (`Ber_true`); Bernoulli 3 (`Ber_total`); Bernoulli 5 (`Ber_unused`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A chain that forgets its start. Nothing builds on it.

### Multi-Stage 10. Boss: three tries

- **Content.** Board + Lean. Try `Ber p` up to three times until `true` comes: mass `p + (1 - p)(p + (1 - p) p)` at `true`.
- **Depends on.** Bool 3 (`rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss of the world. Nothing builds on it.

## 7. Binomial (15 levels)

*File `ProbGame/Worlds/08-Binomial.lean`. After Bernoulli. End of the main way.*

**Goal.** `binom p n`, the number of `true` among `n` trials, defined at the start of the world; the first induction (`binom_succ'`); counts add (`binom_add`); `n` trials as a list (`seq_mass`, `binom_eq_count`; until 2026-12-07 the world Sequences); its masses, up to the binomial formula (the boss).

### Binomial 1. No trial

- **Content.** Lean only. Statement: `(p : I) : binom p 0 = dirac 0`. Proves `binom_zero`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `binom_zero`: Binomial 3, Binomial 4, Binomial 5, Binomial 7.
- **Why.** The definition of `binom`, first case. Used in 8 later levels.

### Binomial 2. One trial more

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binom p (n + 1) = (do_rand let X ← Ber p; let Y ← binom p n; dirac ⟦X.toNat + Y⟧)`. 1 gap. Proves `binom_succ`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `binom_succ`: Binomial 3, Binomial 4, Binomial 5, Binomial 7.
- **Why.** The definition of `binom`, second case. Used in 5 later levels.

### Binomial 3. One trial, counted

- **Content.** Lean only. Statement: `(p : I) : binom p 1 = (Ber p).map Bool.toNat`. Proves `binom_one`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 20 (`bind_dirac_eq_map`); Discrete 22 (`dirac_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** `binom_one`: Binomial 4.
- **Why.** `binom p 1` is the move `toNat` of `Ber p`: Bernoulli 7 and `binom` joined. Nothing builds on it.

### Binomial 4. The number of `true`

- **Content.** Board + Lean. Statement: `(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binom p 2`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 20 (`bind_dirac_eq_map`); Discrete 22 (`dirac_bind`); Discrete 23 (`bind_map`); Discrete 25 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`); Binomial 3 (`binom_one`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** `binom p 2` is two counted trials, on the board. Serves the goal; nothing builds on it.

### Binomial 5. B(2, p) * B(2, p) = B(4, p)

- **Content.** Board + Lean. Statement: `(p : I) (n m : ℕ) : (do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m)`. Proves `binom_add`. New tactic: `induction'`. New rule (given): `add_right_comm`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`, `add_comm`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 19 (`bind_dirac`); Discrete 22 (`dirac_bind`); Discrete 25 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`).
- **Needed by.** `binom_add`: nothing; `induction'`: Binomial 7, Binomial 9, Binomial 10, Binomial 13, Hypergeometric 7, Hypergeometric 8, Hypergeometric 9, Hypergeometric 16, Hypergeometric 18, Hypergeometric 19; `add_right_comm`: Hypergeometric 9.
- **Why.** Counts add: `binom_add`. Not used later.

### Binomial 6. One trial, as a list

- **Content.** Lean only. Statement: `(p : I) : iidSequence 1 (Ber p) = (do_rand let y ← Ber p; dirac [y])`. New rules (given): `seq_zero`, `seq_succ`.
- **Depends on.** Bool 3 (`rw`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 22 (`dirac_bind`).
- **Needed by.** `seq_zero`: Binomial 7, Binomial 9; `seq_succ`: Binomial 7.
- **Why.** `n` trials as a list. Its rules are used in Binomial 9.

### Binomial 7. Mid-boss: binom counts

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binom p n = (iidSequence n (Ber p)).map (fun l => l.count true)`. Proves `binom_eq_count`. New rules (given): `count_true_cons`, `List.count_nil`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 14 (`map_dirac`); Discrete 20 (`bind_dirac_eq_map`); Discrete 22 (`dirac_bind`); Discrete 23 (`bind_map`); Discrete 24 (`map_bind`); Discrete 25 (`bind_bind`); Binomial 1 (`binom_zero`); Binomial 2 (`binom_succ`); Binomial 5 (`induction'`); Binomial 6 (`seq_zero`, `seq_succ`).
- **Needed by.** `binom_eq_count`: Binomial 15; `count_true_cons`: Binomial 8, Binomial 9, Binomial 10, Hypergeometric 18, Hypergeometric 19; `List.count_nil`: Binomial 9, Hypergeometric 18, Hypergeometric 19.
- **Why.** The step of `seq_mass`. Needed only by Binomial 8.

### Binomial 8. One more in front

- **Content.** Lean only. Statement: `(p : I) (y : Bool) (l : List Bool) : Ber p {y} * (↑p ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false`. Proves `mass_cons`. New rule (given): `count_false_cons`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 2 (`Ber_false`, `Ber_true`); Bernoulli 7 (`Bool.toNat_false`, `Bool.toNat_true`); Binomial 7 (`count_true_cons`).
- **Needed by.** `mass_cons`: Binomial 9; `count_false_cons`: Binomial 9, Binomial 10, Hypergeometric 19.
- **Why.** The mass of a list depends only on its counts: part of the goal. But `seq_mass` is never used: the formula comes from the recursion, not from the lists (an open point in WORLDS.md).

### Binomial 9. binom counts

- **Content.** Lean only. Statement: `(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false`. Proves `seq_mass`. New rules (given): `seq_zero_nil`, `List.length_nil`, `pow_zero`, `seq_succ_apply`, `List.length_cons`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`mul_one`); Discrete 12 (`simp`); Discrete 21 (`ring`); Binomial 5 (`induction'`); Binomial 6 (`seq_zero`); Binomial 7 (`List.count_nil`, `count_true_cons`); Binomial 8 (`mass_cons`, `count_false_cons`).
- **Needed by.** `seq_mass`: Binomial 14; `seq_zero_nil`: nothing; `List.length_nil`: Hypergeometric 19; `pow_zero`: nothing (in the game's simp set); `seq_succ_apply`: nothing; `List.length_cons`: Binomial 10, Hypergeometric 19.
- **Why.** `binom p n` counts the `true` in `n` trials (until 2026-12-07 the boss of Sequences). Nothing builds on it.

### Binomial 10. True or false

- **Content.** Lean only. Statement: `(l : List Bool) : l.count true + l.count false = l.length`. Proves `count_add`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 7 (`Bool.toNat_false`, `Bool.toNat_true`); Binomial 5 (`induction'`); Binomial 7 (`count_true_cons`); Binomial 8 (`count_false_cons`); Binomial 9 (`List.length_cons`).
- **Needed by.** `count_add`: Binomial 11.
- **Why.** Each trial is true or false. Needed by Binomial 11.

### Binomial 11. The rest is `false`

- **Content.** Lean only. Statement: `(l : List Bool) : l.count false = l.length - l.count true`. Proves `count_false_eq`. New rule (given): `Nat.add_sub_cancel_left`.
- **Depends on.** Bool 3 (`rw`); Binomial 10 (`count_add`).
- **Needed by.** `count_false_eq`: Binomial 14, Hypergeometric 20; `Nat.add_sub_cancel_left`: Binomial 14, Hypergeometric 20.
- **Why.** The rest is false. Needed by Binomial 14.

### Binomial 12. Which lists?

- **Content.** Lean only. Statement: `lists 2 1 = ⟦{[true, false], [false, true]}⟧`. 1 gap.
- **Depends on.** Bool 1 (`rfl`); Bool 8 (`decide`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Which lists are `lists 2 1`: a gap. Nothing builds on it.

### Binomial 13. Counting

- **Content.** Lean only. Statement: `(n k : ℕ) : (lists n k).card = n.choose k`. Proves `card_lists`. New rules (given): `card_lists_zero_zero`, `card_lists_zero_succ`, `card_lists_succ_zero`, `card_lists_succ_succ`, `Nat.choose_zero_right`, `Nat.choose_zero_succ`, `Nat.choose_succ_succ'`.
- **Depends on.** Bool 3 (`rw`); Binomial 5 (`induction'`).
- **Needed by.** `card_lists`: Binomial 15, Hypergeometric 21; `card_lists_zero_zero`: nothing; `card_lists_zero_succ`: nothing; `card_lists_succ_zero`: nothing; `card_lists_succ_succ`: nothing; `Nat.choose_zero_right`: nothing (in the game's simp set); `Nat.choose_zero_succ`: nothing; `Nat.choose_succ_succ'`: nothing.
- **Why.** Counting the lists: needed by the boss.

### Binomial 14. All the same

- **Content.** Lean only. Statement: `(p : I) (k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : iidSequence (k + m) (Ber p) {l} = ↑p ^ k * ↑(σ p) ^ m`. Proves `mass_of_count`.
- **Depends on.** Bool 3 (`rw`); Binomial 9 (`seq_mass`); Binomial 11 (`count_false_eq`, `Nat.add_sub_cancel_left`).
- **Needed by.** `mass_of_count`: Binomial 15.
- **Why.** All lists with k times true have the same mass: needed by the boss.

### Binomial 15. The end, for now

- **Content.** Lean only. Statement: `(p : I) (k m : ℕ) : binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)`. Proves `binom_formula`. New rules (given): `seq_count_apply`, `sum_lists`.
- **Depends on.** Bool 3 (`rw`); Discrete 21 (`ring`); Binomial 7 (`binom_eq_count`); Binomial 13 (`card_lists`); Binomial 14 (`mass_of_count`).
- **Needed by.** `binom_formula`: nothing; `seq_count_apply`: nothing; `sum_lists`: Hypergeometric 21.
- **Why.** The boss and the end of the game: the binomial formula, by counting. Nothing builds on it.

## 8. Hypergeometric (21 levels)

*File `ProbGame/Worlds/09-Hypergeometric.lean`. After Multi-Stage Experiments. End of a side way.*

**Goal.** Drawing without putting back: `hyper w b n`, ball by ball, each draw depending on the ones before. Boss: when the white ball comes (its place is uniform). Tactics: `induction'`, `field_simp`. Needs nothing from Binomial (since 2026-12-07); a multi-stage experiment itself.

### Hypergeometric 1. No draw

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b 0 = dirac 0`. Proves `hyper_zero`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `hyper_zero`: Hypergeometric 3, Hypergeometric 7, Hypergeometric 8, Hypergeometric 18.
- **Why.** The definition of `hyper`, first case. Used in Hypergeometric 3, 7, 8.

### Hypergeometric 2. One ball after the other

- **Content.** Lean only. Statement: `(w b n : ℕ) : hyper w b (n + 1) = (do_rand let X ← Ber (frac w b); bif X then (do_rand let Y ← hyper ⟦w - 1⟧ ⟦b⟧ n; dirac (1 + Y)) else hyper w (b - 1) n)`. 2 gaps. Proves `hyper_succ`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `hyper_succ`: Hypergeometric 3, Hypergeometric 5, Hypergeometric 7, Hypergeometric 8, Hypergeometric 9, Hypergeometric 16, Hypergeometric 18.
- **Why.** The definition of `hyper`, second case. Used in Hypergeometric 3, 5, 7, 8, 9, 16.

### Hypergeometric 3. One draw

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b 1 {1} = ⟦↑(frac w b)⟧ ∧ hyper w b 1 {0} = ⟦↑(σ (frac w b))⟧`. 2 gaps. Proves `hyper_one_one`, `hyper_one_zero`. New rules (given): `dirac_one_zero`, `dirac_zero_succ`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Bool 6 (`<;>`); Discrete 12 (`simp`); Discrete 22 (`dirac_bind`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`).
- **Needed by.** `hyper_one_one`: Hypergeometric 5, Hypergeometric 16; `hyper_one_zero`: Hypergeometric 5; `dirac_one_zero`: nothing; `dirac_zero_succ`: nothing (in the game's simp set).
- **Why.** `hyper_one_one` is used in Hypergeometric 5 and the boss, `hyper_one_zero` in Hypergeometric 5. Brings `dirac_one_zero` and `dirac_zero_succ` (given).

### Hypergeometric 4. One more

- **Content.** Lean only. Statement: `(P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {k + 1} + (do_rand let Y ← P; dirac (1 + Y)) {0} = P {k}`. New rules (given): `shift_succ`, `shift_zero`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 12 (`simp`).
- **Needed by.** `shift_succ`: Hypergeometric 5, Hypergeometric 16; `shift_zero`: nothing (in the game's simp set).
- **Why.** Brings `shift_succ` and `shift_zero` (given; until 2026-12-07 from Binomial). `shift_succ` is used in Hypergeometric 5 and the boss.

### Hypergeometric 5. One of each

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b 2 {1} = (⟦↑(frac w b) * ↑(σ (frac (w - 1) b)) + ↑(σ (frac w b)) * ↑(frac w (b - 1))⟧ : ℝ≥0∞)`. 1 gap.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); Discrete 12 (`simp`); Bernoulli 8 (`Ber_bind_apply`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 3 (`hyper_one_zero`, `hyper_one_one`); Hypergeometric 4 (`shift_succ`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** Two draws, the second from another urn. Nothing builds on it.

### Hypergeometric 6. No white ball, no black ball

- **Content.** Lean only. Statement: `(w b : ℕ) : Ber (frac 0 b) = dirac false ∧ Ber (frac (w + 1) 0) = dirac true`. New rules (given): `frac_zero`, `frac_white`, `Ber_zero`, `Ber_one`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Discrete 12 (`simp`).
- **Needed by.** `frac_zero`: Hypergeometric 7; `frac_white`: Hypergeometric 8; `Ber_zero`: Hypergeometric 7; `Ber_one`: Hypergeometric 8.
- **Why.** Brings `Ber_zero` (given; also used in Hypergeometric 7). Needed by Hypergeometric 7 and 8.

### Hypergeometric 7. Only black

- **Content.** Lean only. Statement: `(b n : ℕ) : hyper 0 b n = dirac 0`. Proves `hyper_black`. New tactic: `induction'`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 12 (`simp`); Discrete 22 (`dirac_bind`); Binomial 5 (`induction'`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 6 (`frac_zero`, `Ber_zero`).
- **Needed by.** `hyper_black`: Hypergeometric 9, Hypergeometric 16.
- **Why.** Brings `induction'` (since 2026-12-07; it was in Binomial). `hyper_black` is used in Hypergeometric 9 and the boss.

### Hypergeometric 8. Only white

- **Content.** Lean only. Statement: `(w : ℕ) : hyper w 0 w = dirac w`. Proves `hyper_white`. New rule (given): `Nat.add_sub_cancel`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Bool 5 (`Bool.cond_true`); ℝ≥0∞ 1 (`add_comm`); Discrete 12 (`simp`); Discrete 22 (`dirac_bind`); Binomial 5 (`induction'`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 6 (`frac_white`, `Ber_one`).
- **Needed by.** `hyper_white`: Hypergeometric 9; `Nat.add_sub_cancel`: Hypergeometric 9, Hypergeometric 16.
- **Why.** `hyper_white` is used in Hypergeometric 9; `Nat.add_sub_cancel` also in the boss.

### Hypergeometric 9. Drawing all the balls

- **Content.** Lean only. Statement: `(w b : ℕ) : hyper w b (w + b) = dirac w`. Proves `hyper_all`. New rule (given): `add_right_comm`.
- **Depends on.** Bool 3 (`rw`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`, `add_comm`); ℝ≥0∞ 2 (`add_zero`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 22 (`dirac_bind`); Bernoulli 5 (`Ber_unused`); Binomial 5 (`add_right_comm`, `induction'`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 7 (`hyper_black`); Hypergeometric 8 (`hyper_white`, `Nat.add_sub_cancel`).
- **Needed by.** Nothing: `hyper_all` is never used later.
- **Why.** Induction practice: `hyper_all` is never used. Brings `add_right_comm` (given).

### Hypergeometric 10. The share of black

- **Content.** Lean only. Statement: `(w b : ℕ) : 1 - ((frac (w + 1) b : I) : ℝ) = (b : ℝ) / ((w : ℝ) + 1 + b)`. New tactic: `field_simp`. New rules (given): `frac_real`, `Nat.cast_add`, `Nat.cast_one`.
- **Depends on.** Bool 3 (`rw`); Discrete 12 (`simp`); Discrete 21 (`ring`); [0, 1] 1 (`push_cast`).
- **Needed by.** `frac_real`: Hypergeometric 14, Hypergeometric 16; `field_simp`: Hypergeometric 14, Hypergeometric 16; `Nat.cast_add`: Hypergeometric 14; `Nat.cast_one`: Hypergeometric 14, Hypergeometric 19.
- **Why.** Fractions in `ℝ`, with `field_simp`; brings `Nat.cast_add`, `Nat.cast_one` (given). `frac_real` is used in Hypergeometric 14 and the boss.

### Hypergeometric 11. Put back

- **Content.** Lean only. Statement: `(w b : ℕ) : (do_rand let X ← Ber (frac w b); bif X then Ber (frac w b) else Ber (frac w b)) = Ber (frac w b)`.
- **Depends on.** Bool 3 (`rw`); Bool 9 (`Bool.cond_self`); ℝ≥0∞ 1 (`mul_comm`); ℝ≥0∞ 10 (`apply`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 5 (`Ber_unused`); Multi-Stage 8 (`Ber_stays`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A warm-up for `Ber_stays` (from Multi-Stage Experiments). Nothing builds on it.

### Hypergeometric 12. Put back: two colours

- **Content.** Lean only. Statement: `(x y : ℝ) (h : x + y = 1) : x * y + y * x = ⟦2 * x * (1 - x)⟧`. 1 gap.
- **Depends on.** Bool 3 (`rw`); Discrete 21 (`ring`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** A `ring` exercise in `ℝ`. Nothing builds on it.

### Hypergeometric 13. From `ℝ` to the masses

- **Content.** Lean only. Statement: `(p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)`. Proves `balance_of_real`. New rules (given): `mass_mul_real`, `symm_real`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `balance_of_real`: Hypergeometric 14; `mass_mul_real`: nothing; `symm_real`: Hypergeometric 15.
- **Why.** `balance_of_real` is used in Hypergeometric 14, `symm_real` in Hypergeometric 15.

### Hypergeometric 14. The second ball

- **Content.** Lean only. First ball from an urn with `w + 1` white and `b + 1` black balls, the second from what is left: the second ball is `Ber (frac (w + 1) (b + 1))`, like the first. 1 gap.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 10 (`apply`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 21 (`ring`); [0, 1] 1 (`push_cast`); Multi-Stage 8 (`Ber_stays`); Hypergeometric 10 (`frac_real`, `Nat.cast_add`, `Nat.cast_one`, `field_simp`); Hypergeometric 13 (`balance_of_real`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss until 2026-12-06. It uses `Ber_stays` (Multi-Stage 8) and the fractions of Hypergeometric 10 and 13, not `hyper`.

### Hypergeometric 15. A mixture of masses

- **Content.** Lean only. Statement: `(p q r : I) (h : (p : ℝ) + (1 - p) * q = r) : ↑p + ↑(σ p) * ↑q = (↑r : ℝ≥0∞)`. Proves `mix_of_real`. New rule (given): `mass_add_mul_real`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Hypergeometric 13 (`symm_real`).
- **Needed by.** `mix_of_real`: Hypergeometric 16; `mass_add_mul_real`: nothing.
- **Why.** As Hypergeometric 13, but for a sum: a first stage that decides surely or passes on. Needed by the boss.

### Hypergeometric 16. Mid-boss: when the white ball comes

- **Content.** Lean only. One white and `m + n` black balls: the white ball is among the first `n + 1` draws with chance `frac (n + 1) m`, so its place is uniform. 1 gap.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 1 (`zero_add`, `add_assoc`, `mul_one`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 7 (`tsub_self`); ℝ≥0∞ 10 (`apply`); Discrete 8 (`dirac_self`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 21 (`ring`); [0, 1] 1 (`push_cast`); Bernoulli 8 (`Ber_bind_apply`); Binomial 5 (`induction'`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 3 (`hyper_one_one`); Hypergeometric 4 (`shift_succ`); Hypergeometric 7 (`hyper_black`); Hypergeometric 8 (`Nat.add_sub_cancel`); Hypergeometric 10 (`frac_real`, `field_simp`); Hypergeometric 15 (`mix_of_real`).
- **Needed by.** Nothing (it brings no lemma and nothing new).
- **Why.** The boss of the world: an induction on `hyper` itself, with an answer one sees at once (the uniform distribution, as the case of one white ball).

### Hypergeometric 17. The draws as a list

- **Content.** Lean only. Statement: `(w b : ℕ) : urnSeq w b 1 = (do_rand let X ← Ber (frac w b); dirac [X])`. New rules (given): `urn_zero`, `urn_succ`.
- **Depends on.** Bool 3 (`rw`); Bool 9 (`Bool.cond_self`); Discrete 11 (`simp_rw`); Discrete 22 (`dirac_bind`).
- **Needed by.** `urn_zero`: Hypergeometric 18; `urn_succ`: Hypergeometric 18.
- **Why.** The draws as a list (`urnSeq`). Its rules are used in Hypergeometric 18, 19.

### Hypergeometric 18. Mid-boss: hyper counts

- **Content.** Lean only. Statement: `(w b n : ℕ) : hyper w b n = (urnSeq w b n).map (fun l => l.count true)`. Proves `hyper_eq_count`. New rule (given): `bind_bool_congr`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_true`, `Bool.cond_false`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 10 (`apply`); Discrete 11 (`simp_rw`); Discrete 14 (`map_dirac`); Discrete 20 (`bind_dirac_eq_map`); Discrete 23 (`bind_map`); Discrete 24 (`map_bind`); Bernoulli 7 (`Bool.toNat_true`, `Bool.toNat_false`); Binomial 5 (`induction'`); Binomial 7 (`List.count_nil`, `count_true_cons`); Hypergeometric 1 (`hyper_zero`); Hypergeometric 2 (`hyper_succ`); Hypergeometric 17 (`urn_zero`, `urn_succ`).
- **Needed by.** `hyper_eq_count`: Hypergeometric 21; `bind_bool_congr`: nothing.
- **Why.** Mid-boss: hyper counts. Needed by the boss.

### Hypergeometric 19. The order does not matter

- **Content.** Lean only. Statement: `urnSeq w b l.length {l} * ((w + b).descFactorial l.length : ℝ≥0∞) = (w.descFactorial (l.count true) : ℝ≥0∞) * (b.descFactorial (l.count false) : ℝ≥0∞)`. Proves `urn_mass`. New rules (given): `urn_zero_nil`, `urn_white`, `urn_black`, `urn_white_none`, `urn_black_none`, `Nat.descFactorial_zero`, `Nat.zero_descFactorial_succ`, `Nat.succ_descFactorial_succ`, `Nat.cast_zero`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 1 (`mul_one`, `zero_add`, `add_comm`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`zero_mul`); Discrete 21 (`ring`); [0, 1] 1 (`push_cast`); Bernoulli 7 (`Bool.toNat_false`, `Bool.toNat_true`); Binomial 5 (`induction'`); Binomial 7 (`List.count_nil`, `count_true_cons`); Binomial 8 (`count_false_cons`); Binomial 9 (`List.length_nil`, `List.length_cons`); Hypergeometric 10 (`Nat.cast_one`).
- **Needed by.** `urn_mass`: Hypergeometric 20; `urn_zero_nil`: nothing; `urn_white`: nothing; `urn_black`: nothing; `urn_white_none`: nothing; `urn_black_none`: nothing; `Nat.descFactorial_zero`: nothing; `Nat.zero_descFactorial_succ`: nothing; `Nat.succ_descFactorial_succ`: nothing; `Nat.cast_zero`: nothing.
- **Why.** The order does not matter: the core of the formula. Needed by Hypergeometric 20.

### Hypergeometric 20. All the same

- **Content.** Lean only. Statement: `urnSeq w b (k + m) {l} * ((w + b).descFactorial (k + m) : ℝ≥0∞) = (w.descFactorial k : ℝ≥0∞) * (b.descFactorial m : ℝ≥0∞)`. Proves `urn_mass_of_count`.
- **Depends on.** Bool 3 (`rw`); Binomial 11 (`count_false_eq`, `Nat.add_sub_cancel_left`); Hypergeometric 19 (`urn_mass`).
- **Needed by.** `urn_mass_of_count`: Hypergeometric 21.
- **Why.** All lists the same: needed by the boss.

### Hypergeometric 21. The end, for now

- **Content.** Lean only. Statement: `(w b k m : ℕ) : hyper w b (k + m) {k} * ((w + b).choose (k + m) : ℝ≥0∞) = (w.choose k : ℝ≥0∞) * (b.choose m : ℝ≥0∞)`. Proves `hyper_formula`. New rules (given): `urn_count_apply`, `Finset.sum_mul`, `hyper_choose`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 10 (`apply`); Binomial 13 (`card_lists`); Binomial 15 (`sum_lists`); Hypergeometric 18 (`hyper_eq_count`); Hypergeometric 20 (`urn_mass_of_count`).
- **Needed by.** Nothing: `hyper_formula`, `urn_count_apply`, `Finset.sum_mul`, `hyper_choose` are never used later.
- **Why.** The boss and the end of the game: the hypergeometric formula, by counting.
