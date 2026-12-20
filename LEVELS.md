# The levels: content and dependencies (state of 2026-12-20)

Every level of the game, world by world in game order: 121 levels in 8 worlds. For each level: what it asks and brings, which earlier levels its solutions build on, and which later levels build on it. Written by `tests/levels_md.py` (the *Why.* lines by hand, kept where world and title are unchanged); the picture, LEVELS-graph.svg, by `tests/levels_graph.py`.

## How the dependencies were computed

- **Levels.** A level is a directive block `::::circuit`, `::::leanonly` or `::::quiz` (any number of colons ≥ 3) in `ProbGame/Worlds/*.lean`. They are numbered 1, 2, … in file order, as in the game; quizzes count.
- **Kinds.** *board + Lean*: a circuit board, then the proof (`::::circuit`). *fill board + Lean*: a `::::leanonly` level with a board to fill in (`board := "maps"` or `"bind"`). *Lean only*: `::::leanonly`. *quiz*: `::::quiz`, which statements a tactic proves.
- **Statements.** `⟦a⟧` marks a gap; `a` is its correct answer (the choices are left out).
- **Items a level uses.** The entries of its `uses` attribute (written by `tests/uses.py` from *all* its `:::solution` blocks, not only the first) that actually occur in one of its solutions. `uses.py` also adds the *partners* of a theorem (for example `Ber_total` beside `mass_total`) and up to four more statements that sound right (see INVENTORY.md), so that the inventory offers a choice; these are shown, not used, and are left out here. (Without this filter, Discrete 4 would depend on Bernoulli 3.) For a quiz, the items are the theorems and tactics in its `tactic` attribute. `-x` in `uses` (the level takes `x` away) is noted, not counted.
- **Where an item comes from.** The first level in game order that has the item in `lemma` (proved there) or `new` (a tactic or a given rule shown there for the first time). Every used item has such a level: rules from Mathlib or `Lean/Rules.lean` enter the inventory through the `new` of a level (for example ℝ≥0∞ 1 brings `zero_add`, `add_comm`, …). So no item is "given" without a level, and no level uses an item before the level that brings it.
- **Depends on** lists, for each earlier level, the items of it that the solutions use. **Needed by** lists, for each item a level brings, the later levels (any world) that use it; long lists are counted per world.
- **Not counted.** Uses that no solution names: `simp` uses the simp-marked rules of the inventory (`SIMP_ITEMS` in game.js) without naming them, `push_cast` the rules tagged `push_cast` (`mass_mul`, `mass_zero`, `mass_one`, `symm_twice`, `mass_pow`), and `IsProbabilityMeasure` instances come from Mathlib, not from the lemmas `prob_dirac`, `prob_map`, `prob_Ber`. Such items are marked where they occur. Syntax such as `←` is no inventory item. Hint texts are not read.

## Levels that nothing later depends on

Levels that bring a lemma or a new item, none of which any later level uses (13); bosses among them are the end of their world.

- Bool 4, *Always true, without always true*: `Bool.or_not_self`
- Bool 7, *Never both*: `Bool.and_not_self`
- Bool 10, *bif with !c*: `Bool.cond_not`
- Discrete 13, *Where does the mass go?*: `map_not_true`
- Discrete 15, *Always the same*: `map_const`
- [0, 1] 4, *If `a` and `p` add up to `1`, then `a` is the mass `σ p`, that is $`1 - p`*: `eq_symm_of_add`
- [0, 1] 5, *Taken and divided away*: `mass_mul_div`, `mass_ne_zero`, `ENNReal.mul_div_cancel_right`
- [0, 1] 7, *Boss, part 2: the rest of the rest*: `one_sub_symm`
- Bernoulli 5, *An unused `Ber p`*: `Ber_unused`
- Bernoulli 6, *First `Ber p`; after `true` a second trial `Ber q`, after `false` `Ber r`*: `Ber_stays`
- Binomial 17, *Congratulations!*: `binomial_formula`, `sum_lists`
- Hypergeometric 2, *Every ball is in the urn*: `mem_urn`, `Finset.mem_univ`
- Hypergeometric 26, *Congratulations!*: `Nat.descFactorial_eq_factorial_mul_choose`, `Nat.factorial_ne_zero`, `Nat.cast_mul`

## 1. Bool (17 levels)

### Bool 1. A wire

- **Content.** board + Lean. Statement: `(x : Bool) : x = x`. New: `rfl`.
- **Depends on.** Nothing.
- **Needed by.** `rfl`: Bool 2, Bool 3, Bool 4, Bool 5, Bool 6, Bool 7, Bool 8, Bool 9, Bool 10, Bool 11, Bool 15, Bool 16, Bool 17, Discrete 7, Discrete 8, Discrete 17, Bernoulli 1, Binomial 1, Binomial 2, Binomial 7, Binomial 9, Binomial 12, Hypergeometric 4, Hypergeometric 5, Hypergeometric 6, Hypergeometric 7, Hypergeometric 9, Hypergeometric 10, Hypergeometric 12, Hypergeometric 15, Hypergeometric 16, Hypergeometric 17, Hypergeometric 18, Hypergeometric 21.

### Bool 2. Not

- **Content.** board + Lean. Statement: `: (!true) = false ∧ (!false) = true`. Proves `Bool.not_true`, `Bool.not_false`. New: `constructor`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `Bool.not_true`: Bool 3, Bool 4, Bool 7, Bool 10, Bool 16, Bool 17, Discrete 5, Discrete 10, Discrete 12, Discrete 13, Binomial 8, Binomial 9, Hypergeometric 19; `Bool.not_false`: Bool 3, Bool 4, Bool 7, Bool 10, Bool 16, Bool 17, Discrete 5, Discrete 6, Discrete 10, Discrete 13, Binomial 8, Binomial 9, Hypergeometric 19; `constructor`: Bool 5, Bool 8, Bool 11, ℝ≥0∞ 5, Discrete 7, Bernoulli 2, Hypergeometric 10.

### Bool 3. `rw [h]` rewrites the goal with a theorem `h 

- **Content.** board + Lean. Statement: `(x : Bool) : (!(!x)) = x`. Proves `Bool.not_not`. New: `cases`, `rw`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`).
- **Needed by.** `Bool.not_not`: Discrete 11, Discrete 12; `cases`: Bool 4, Bool 5, Bool 6, Bool 7, Bool 8, Bool 9, Bool 10, Bool 11, Bool 13, Bool 15, Bool 16, Bool 17, Discrete 3, Discrete 5, Discrete 6, Discrete 7, Discrete 8, Discrete 10, Discrete 14, Discrete 15, Discrete 16, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Bernoulli 8, Binomial 8, Binomial 9, Binomial 11, Hypergeometric 3, Hypergeometric 9, Hypergeometric 19; `rw`: Bool 4, Bool 7, Bool 9, Bool 10, Bool 12, Bool 16, Bool 17, ℝ≥0∞ 1, ℝ≥0∞ 2, ℝ≥0∞ 3, ℝ≥0∞ 4, ℝ≥0∞ 5, ℝ≥0∞ 6, ℝ≥0∞ 7, ℝ≥0∞ 8, ℝ≥0∞ 9, ℝ≥0∞ 11, Discrete 1, Discrete 3, Discrete 5, Discrete 6, Discrete 7, Discrete 8, Discrete 9, Discrete 10, Discrete 11, Discrete 12, Discrete 13, Discrete 14, Discrete 15, Discrete 16, Discrete 18, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, [0, 1] 1, [0, 1] 2, [0, 1] 4, [0, 1] 5, [0, 1] 6, [0, 1] 7, Bernoulli 2, Bernoulli 3, Bernoulli 4, Bernoulli 5, Bernoulli 6, Bernoulli 8, Bernoulli 9, Bernoulli 10, Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 7, Binomial 8, Binomial 9, Binomial 10, Binomial 11, Binomial 13, Binomial 14, Binomial 15, Binomial 16, Binomial 17, Uniform 1, Uniform 2, Uniform 3, Uniform 4, Uniform 5, Uniform 6, Uniform 7, Uniform 8, Hypergeometric 1, Hypergeometric 2, Hypergeometric 3, Hypergeometric 4, Hypergeometric 5, Hypergeometric 6, Hypergeometric 7, Hypergeometric 9, Hypergeometric 10, Hypergeometric 11, Hypergeometric 12, Hypergeometric 13, Hypergeometric 14, Hypergeometric 15, Hypergeometric 16, Hypergeometric 17, Hypergeometric 18, Hypergeometric 19, Hypergeometric 20, Hypergeometric 21, Hypergeometric 22, Hypergeometric 23, Hypergeometric 24, Hypergeometric 25, Hypergeometric 26.

### Bool 4. Always true, without always true

- **Content.** board + Lean. Statement: `(x : Bool) : (x || !x) = true`. Proves `Bool.or_not_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`).
- **Needed by.** `Bool.or_not_self`: nothing.

### Bool 5. `bif` is Lean's *Boolean if*

- **Content.** Lean only. Statement: `(a b : Bool) : (bif true then a else b) = (a) ∧ (bif false then a else b) = (b)`. Proves `Bool.cond_true`, `Bool.cond_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`).
- **Needed by.** `Bool.cond_true`: Bool 9, Bool 10, Bool 12, Discrete 8, Discrete 10, Discrete 12, Discrete 13, Discrete 14, Discrete 15, Discrete 19, Discrete 20, Discrete 22, Bernoulli 2; `Bool.cond_false`: Bool 9, Bool 10, Bool 12, Discrete 10, Discrete 12, Discrete 13, Discrete 14, Discrete 15, Discrete 19, Discrete 20, Discrete 22, Bernoulli 2.

### Bool 6. `&&` is Boolean *and*

- **Content.** board + Lean. Statement: `(x : Bool) : (x && x) = x`. Proves `Bool.and_self`. New: `<;>`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`).
- **Needed by.** `Bool.and_self`: nothing; `<;>`: Bool 7, Bool 8, Bool 9, Bool 10, Bool 11, Bool 13, Bool 15, Bool 16, Bool 17, Discrete 3, Discrete 7, Discrete 14, Discrete 15, Discrete 16, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Bernoulli 2, Bernoulli 8, Binomial 8, Binomial 11.

### Bool 7. Never both

- **Content.** board + Lean. Statement: `(x : Bool) : (x && !x) = false`. Proves `Bool.and_not_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`).
- **Needed by.** `Bool.and_not_self`: nothing.

### Bool 8. The tables of `&&` and `||`, as rules

- **Content.** Lean only. Statement: `(x : Bool) : (true && x) = (x) ∧ (false && x) = (false) ∧ (true || x) = (true) ∧ (false || x) = (x)`. Proves `Bool.true_and`, `Bool.false_and`, `Bool.true_or`, `Bool.false_or`. New: `decide`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`); Bool 6 (`<;>`).
- **Needed by.** `Bool.true_and`: Bool 16, Bool 17; `Bool.false_and`: Bool 16, Bool 17; `Bool.true_or`: Bool 16, Bool 17; `Bool.false_or`: Bool 16, Bool 17; `decide`: Bool 11, Bool 13, Bool 14, Bool 16, Bool 17, Binomial 12.

### Bool 9. Both branches the same

- **Content.** Lean only. Statement: `(c a : Bool) : (bif c then a else a) = (a)`. Proves `Bool.cond_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`).
- **Needed by.** `Bool.cond_self`: Discrete 14.

### Bool 10. bif with !c

- **Content.** Lean only. Statement: `(c a b : Bool) : (bif !c then a else b) = (bif c then b else a)`. Proves `Bool.cond_not`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`).
- **Needed by.** `Bool.cond_not`: nothing.

### Bool 11. Tests

- **Content.** Lean only. Statement: `(b : Bool) : (b == b) = (true) ∧ (b == true) = (b) ∧ (true == b) = (b) ∧ (false == b) = (!b) ∧ (b == false) = (!b)`. Proves `beq_self_eq_true`, `beq_true`, `Bool.true_beq`, `Bool.false_beq`, `beq_false`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`).
- **Needed by.** `beq_self_eq_true`: Discrete 8, Discrete 12; `beq_true`: Discrete 7, Discrete 10, Discrete 13, Discrete 14, Discrete 15, Discrete 20; `Bool.true_beq`: Discrete 10; `Bool.false_beq`: Discrete 10; `beq_false`: Discrete 7.

### Bool 12. Occasionally, we provide new results without showing them

- **Content.** Lean only. Statement: `(x y : ℕ) : ∑ a, (bif a then x else y) = x + y`. New: `Fintype.sum_bool`.
- **Depends on.** Bool 3 (`rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`).
- **Needed by.** `Fintype.sum_bool`: Discrete 1, Discrete 9, Discrete 10, Discrete 18, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, Bernoulli 3, Bernoulli 5, Bernoulli 8, Bernoulli 9.

### Bool 13. `f 

- **Content.** Lean only. Statement: `(f : Bool → Bool) (b : Bool) : f (f (f b)) = (f b)`. Proves `Bool.apply_apply_apply`. New: `revert`.
- **Depends on.** Bool 3 (`cases`); Bool 6 (`<;>`); Bool 8 (`decide`).
- **Needed by.** `Bool.apply_apply_apply`: nothing; `revert`: Bool 14, Bool 16, Bool 17.

### Bool 14. 

- **Content.** quiz. Tactic `revert f b; decide` on 5 statements.
- **Depends on.** Bool 8 (`decide`); Bool 13 (`revert`).

### Bool 15. 

- **Content.** quiz. Tactic `cases x <;> rfl` on 6 statements.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`); Bool 6 (`<;>`).

### Bool 16. De Morgan

- **Content.** board + Lean. Statement: `(x y : Bool) : (!(x && y)) = (!x || !y)`. Proves `Bool.not_and`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_and`, `Bool.false_or`, `Bool.true_and`, `Bool.true_or`, `decide`); Bool 13 (`revert`).
- **Needed by.** `Bool.not_and`: Bool 17.

### Bool 17. Exactly one

- **Content.** board + Lean. Statement: `(x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y)`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 8 (`Bool.false_and`, `Bool.false_or`, `Bool.true_and`, `Bool.true_or`, `decide`); Bool 13 (`revert`); Bool 16 (`Bool.not_and`).


## 2. ℝ≥0∞ (11 levels)

### ℝ≥0∞ 1. Adding

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : 0 + (a + b) = b + a`. New: `zero_add`, `add_comm`, `add_assoc`, `mul_one`, `mul_zero`, `mul_comm`, `add_mul`, `mul_add`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `zero_add`: ℝ≥0∞ 2, ℝ≥0∞ 7, Discrete 10, Discrete 13, Discrete 14, Discrete 15, Discrete 20, Discrete 22, Bernoulli 2, Binomial 5, Binomial 15, Hypergeometric 19; `add_comm`: ℝ≥0∞ 2, ℝ≥0∞ 3, ℝ≥0∞ 4, ℝ≥0∞ 6, ℝ≥0∞ 8, ℝ≥0∞ 9, ℝ≥0∞ 11, Discrete 3, Discrete 5, Discrete 10, Discrete 14, Discrete 16, [0, 1] 4, Binomial 5, Hypergeometric 19; `add_assoc`: ℝ≥0∞ 3, ℝ≥0∞ 6, ℝ≥0∞ 11, Binomial 5; `mul_one`: ℝ≥0∞ 5, ℝ≥0∞ 11, Discrete 12, Discrete 19, Discrete 20, [0, 1] 1, Bernoulli 2, Bernoulli 5, Bernoulli 6, Binomial 11; `mul_zero`: ℝ≥0∞ 5, Discrete 12, Discrete 19, Discrete 20, Bernoulli 2; `mul_comm`: ℝ≥0∞ 5, [0, 1] 1, [0, 1] 5, Bernoulli 5, Hypergeometric 18; `add_mul`: ℝ≥0∞ 6, Bernoulli 5; `mul_add`: ℝ≥0∞ 6, Bernoulli 5, Bernoulli 6.

### ℝ≥0∞ 2. Zero on the right

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) : a + 0 = (a)`. Proves `add_zero`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`, `zero_add`).
- **Needed by.** `add_zero`: ℝ≥0∞ 11, Discrete 10, Discrete 12, Discrete 14, Discrete 19, Discrete 20, Discrete 22, [0, 1] 1, Bernoulli 2, Binomial 3, Binomial 4.

### ℝ≥0∞ 3. Backwards

- **Content.** Lean only. Statement: `(a b c : ℝ≥0∞) : a + (b + c) = c + (a + b)`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`, `add_comm`).

### ℝ≥0∞ 4. `rw [add_comm]` turns round the *first* sum it finds, reading from the left, and then every copy of
exactly that sum

- **Content.** quiz. Tactic `rw [add_comm]` on 5 statements.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`).

### ℝ≥0∞ 5. One times, zero times

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) : 1 * a = (a) ∧ 0 * a = (0)`. Proves `one_mul`, `zero_mul`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`, `mul_one`, `mul_zero`).
- **Needed by.** `one_mul`: Discrete 22, Bernoulli 5; `zero_mul`: ℝ≥0∞ 11, Discrete 22, Hypergeometric 3.

### ℝ≥0∞ 6. Recall that `add_mul 

- **Content.** Lean only. Statement: `(a b c d : ℝ≥0∞) : (a + b) * (c + d) = a * c + a * d + (b * c + b * d)`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`, `add_comm`, `add_mul`, `mul_add`).

### ℝ≥0∞ 7. In Lean, masses are numbers in `ℝ≥0∞ = [0, ∞]` (`ENNReal`)

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : (a - a + b) = b`. New: `tsub_self`, `tsub_zero`, `ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`, `add_tsub_cancel_of_le`, `ENNReal.sub_sub_cancel`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`).
- **Needed by.** `tsub_self`: nothing; `tsub_zero`: nothing; `ENNReal.add_sub_cancel_left`: ℝ≥0∞ 8, ℝ≥0∞ 11, Discrete 5, [0, 1] 4; `ENNReal.add_sub_cancel_right`: ℝ≥0∞ 8, ℝ≥0∞ 11, Discrete 5, [0, 1] 4, [0, 1] 7; `add_tsub_cancel_of_le`: [0, 1] 6; `ENNReal.sub_sub_cancel`: [0, 1] 7.

### ℝ≥0∞ 8. An assumption with the name `h`

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) (h : a ≠ ∞) : a + b - a = b`. New: `exact`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`).
- **Needed by.** `exact`: ℝ≥0∞ 9, ℝ≥0∞ 10, ℝ≥0∞ 11, Discrete 1, Discrete 2, Discrete 3, Discrete 4, Discrete 5, Discrete 6, Discrete 18, [0, 1] 2, [0, 1] 3, Bernoulli 3, Bernoulli 4, Hypergeometric 2, Hypergeometric 4, Hypergeometric 5, Hypergeometric 7, Hypergeometric 8, Hypergeometric 9, Hypergeometric 10, Hypergeometric 13, Hypergeometric 14, Hypergeometric 16, Hypergeometric 17, Hypergeometric 18, Hypergeometric 20, Hypergeometric 21, Hypergeometric 25.

### ℝ≥0∞ 9. `≤` on masses

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : a ≤ b + a`. New: `le_self_add`, `top_add`, `add_top`, `ne_top_of_le_ne_top`, `ENNReal.one_ne_top`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 8 (`exact`).
- **Needed by.** `le_self_add`: ℝ≥0∞ 11, Discrete 3; `top_add`: nothing; `add_top`: nothing; `ne_top_of_le_ne_top`: ℝ≥0∞ 10, Discrete 4; `ENNReal.one_ne_top`: ℝ≥0∞ 10, Discrete 4, [0, 1] 7.

### ℝ≥0∞ 10. `apply` works backwards

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) (h : a ≤ 1) : a ≠ (∞)`. Proves `ne_top_of_le_one`. New: `apply`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`ENNReal.one_ne_top`, `ne_top_of_le_ne_top`).
- **Needed by.** `ne_top_of_le_one`: ℝ≥0∞ 11, Discrete 4, Discrete 5, [0, 1] 3; `apply`: ℝ≥0∞ 11, Discrete 4, Discrete 5, Discrete 10, Discrete 14, Discrete 15, Discrete 16, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, [0, 1] 2, [0, 1] 3, Bernoulli 4, Bernoulli 6, Hypergeometric 2, Hypergeometric 4, Hypergeometric 5, Hypergeometric 6, Hypergeometric 10, Hypergeometric 14, Hypergeometric 16, Hypergeometric 17, Hypergeometric 18, Hypergeometric 20, Hypergeometric 21, Hypergeometric 22.

### ℝ≥0∞ 11. Boss

- **Content.** Lean only. Statement: `(a b c : ℝ≥0∞) (h : a ≤ 1) : b ≤ (c + (b + a)) * 1 - a + 0 * c`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`, `add_comm`, `mul_one`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`zero_mul`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`le_self_add`); ℝ≥0∞ 10 (`apply`, `ne_top_of_le_one`).


## 3. Discrete (25 levels)

### Discrete 1. What a distribution is

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] : P {true} + P {false} = 1`. Proves `mass_total`. New: `prob_iff`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`).
- **Needed by.** `mass_total`: Discrete 2, Discrete 3, Discrete 5, Discrete 15, Bernoulli 5; `prob_iff`: Bernoulli 3.

### Discrete 2. `exact` does not turn round

- **Content.** quiz. Tactic `exact mass_total _` on 5 statements.
- **Depends on.** ℝ≥0∞ 8 (`exact`); Discrete 1 (`mass_total`).

### Discrete 3. At most one

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1`. Proves `mass_le_one`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`le_self_add`); Discrete 1 (`mass_total`).
- **Needed by.** `mass_le_one`: Discrete 4, Discrete 5.

### Discrete 4. Finite

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P {b} ≠ (∞)`. Proves `mass_ne_top`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 9 (`ENNReal.one_ne_top`, `ne_top_of_le_ne_top`); ℝ≥0∞ 10 (`apply`, `ne_top_of_le_one`); Discrete 3 (`mass_le_one`).
- **Needed by.** `mass_ne_top`: Discrete 5.

### Discrete 5. The rest of the mass

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P {b} = (1 - P {!b})`. Proves `mass_not`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`, `ne_top_of_le_one`); Discrete 1 (`mass_total`); Discrete 3 (`mass_le_one`); Discrete 4 (`mass_ne_top`).
- **Needed by.** `mass_not`: Discrete 6.

### Discrete 6. One bar is enough

- **Content.** Lean only. Statement: `(P Q : Measure Bool) [hP : IsProbabilityMeasure P] [hQ : IsProbabilityMeasure Q] (h : P {true} = Q {(true)}) : P = Q`. Proves `bool_ext`. New: `ext`.
- **Depends on.** Bool 2 (`Bool.not_false`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 8 (`exact`); Discrete 5 (`mass_not`).
- **Needed by.** `bool_ext`: Discrete 10, Discrete 14, Discrete 15, Discrete 16, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, Bernoulli 4, Bernoulli 6; `ext`: Discrete 10, Discrete 15, Discrete 16, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, Bernoulli 5, Bernoulli 8, Bernoulli 10.

### Discrete 7. `dirac b` describes an experiment with a sure outcome

- **Content.** Lean only. Statement: `(b : Bool) : dirac b {true} = (bif b then (1) else (0)) ∧ dirac b {false} = (bif b then (0) else (1))`. Proves `dirac_true`, `dirac_false`. New: `dirac_apply`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 11 (`beq_false`, `beq_true`).
- **Needed by.** `dirac_true`: Discrete 8, Discrete 14, Discrete 15, Discrete 19, Discrete 20, Discrete 22, Bernoulli 2; `dirac_false`: Discrete 8, Discrete 12, Discrete 14, Discrete 22, Bernoulli 2; `dirac_apply`: Discrete 8, Discrete 20, Bernoulli 8, Bernoulli 10.

### Discrete 8. At its point

- **Content.** Lean only. Statement: `(b : Bool) : dirac b {b} = 1`. Proves `dirac_self`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_true`); Bool 11 (`beq_self_eq_true`); Discrete 7 (`dirac_apply`, `dirac_false`, `dirac_true`).
- **Needed by.** `dirac_self`: Binomial 11, Binomial 16.

### Discrete 9. For a probability measure `P` and a map `f`, `P.map f` describes

- **Content.** fill board + Lean. Statement: `(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then (P {true}) else 0) + (bif f false == b then (P {false}) else 0)`. Proves `map_bool`. New: `map_apply`, `sum_with`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`).
- **Needed by.** `map_bool`: Discrete 10, Discrete 13, Discrete 14, Discrete 15, Discrete 16, Discrete 20, Discrete 23, Discrete 24; `map_apply`: Discrete 10, Bernoulli 8; `sum_with`: Discrete 10, Bernoulli 8.

### Discrete 10. Doing nothing

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] : P.map (fun x => x) = (P)`. Proves `map_id`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 11 (`Bool.false_beq`, `Bool.true_beq`, `beq_true`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`add_comm`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_apply`, `map_bool`, `sum_with`).
- **Needed by.** `map_id`: Discrete 11.

### Discrete 11. Turned over twice, in one move

- **Content.** Lean only. Statement: `(P : Measure Bool) : P.map (fun x => !(!x)) = (P)`. New: `simp_rw`.
- **Depends on.** Bool 3 (`Bool.not_not`, `rw`); Discrete 10 (`map_id`).
- **Needed by.** `simp_rw`: Discrete 18, Discrete 20, Discrete 23, Discrete 24, Discrete 25, Bernoulli 7, Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 7, Binomial 15, Binomial 16, Uniform 2, Uniform 3, Uniform 7, Hypergeometric 6, Hypergeometric 13.

### Discrete 12. `simp`

- **Content.** Lean only. Statement: `(P : Measure Bool) (b : Bool) : ((bif (b == b) then P {!(!true)} + P {false} * 0 else 1) + (bif !true then P {true} else P {false}) * 1) + dirac true {false} = P {true} + P {false}`. New: `simp`.
- **Depends on.** Bool 2 (`Bool.not_true`); Bool 3 (`Bool.not_not`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 11 (`beq_self_eq_true`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); Discrete 7 (`dirac_false`).
- **Needed by.** `simp`: Discrete 14, Discrete 15, Discrete 16, Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, Bernoulli 2, Bernoulli 3, Bernoulli 4, Bernoulli 5, Bernoulli 6, Bernoulli 7, Bernoulli 8, Bernoulli 9, Bernoulli 10, Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 7, Binomial 8, Binomial 9, Binomial 11, Hypergeometric 7, Hypergeometric 8, Hypergeometric 9, Hypergeometric 12, Hypergeometric 13, Hypergeometric 19.

### Discrete 13. Where does the mass go?

- **Content.** Lean only. Statement: `(P : Measure Bool) : (P.map not) {true} = (P {false})`. Proves `map_not_true`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`zero_add`); Discrete 9 (`map_bool`).
- **Needed by.** `map_not_true`: nothing.

### Discrete 14. A sure thing, moved

- **Content.** Lean only. Statement: `(f : Bool → Bool) (b : Bool) : (dirac b).map f = (dirac (f b))`. Proves `map_dirac`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 9 (`Bool.cond_self`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`add_comm`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 7 (`dirac_false`, `dirac_true`); Discrete 9 (`map_bool`); Discrete 12 (`simp`).
- **Needed by.** `map_dirac`: Bernoulli 8, Binomial 7, Binomial 15, Binomial 16.

### Discrete 15. Always the same

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = (dirac b)`. Proves `map_const`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 11 (`beq_true`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 10 (`apply`); Discrete 1 (`mass_total`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_true`); Discrete 9 (`map_bool`); Discrete 12 (`simp`).
- **Needed by.** `map_const`: nothing.

### Discrete 16. Two moves are one

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map (fun x => g (f x))`. Proves `map_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`); Discrete 12 (`simp`).
- **Needed by.** `map_map`: Binomial 7.

### Discrete 17. Two steps: `bind`

- **Content.** board + Lean. Statement: `(P : Measure Bool) (κ : Bool → Measure Bool) : (do_draw let x ← P; κ x) = P.bind κ`.
- **Depends on.** Bool 1 (`rfl`).

### Discrete 18. Two ways to true

- **Content.** fill board + Lean. Statement: `(P : Measure Bool) (κ : Bool → Measure Bool) : (do_draw let x ← P; κ x) {true} = P {true} * κ true {true} + P {false} * κ false {true}`. Proves `bind_true`. New: `bind_apply`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`); Discrete 11 (`simp_rw`).
- **Needed by.** `bind_true`: Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, Bernoulli 6, Bernoulli 7; `bind_apply`: Discrete 19, Discrete 20, Discrete 22, Discrete 23, Discrete 24, Discrete 25, Bernoulli 5, Bernoulli 8, Bernoulli 9.

### Discrete 19. Draw and give back

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] : (do_draw let x ← P; dirac x) = (P)`. Proves `bind_dirac`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_true`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`).
- **Needed by.** `bind_dirac`: Binomial 5.

### Discrete 20. A move is a `do_draw` block

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (f : Bool → Bool) : (do_draw let x ← P; (dirac (f x))) = P.map f`. Proves `bind_dirac_eq_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 11 (`beq_true`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_apply`, `dirac_true`); Discrete 9 (`map_bool`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`).
- **Needed by.** `bind_dirac_eq_map`: Bernoulli 8, Binomial 3, Binomial 4, Binomial 7, Binomial 15, Uniform 8, Hypergeometric 11.

### Discrete 21. The same product twice

- **Content.** Lean only. Statement: `(a b : ℝ≥0∞) : a * b + b * a = 2 * a * b`. New: `ring`.
- **Depends on.** Nothing.
- **Needed by.** `ring`: Discrete 23, Discrete 24, Discrete 25, [0, 1] 1, Bernoulli 7, Bernoulli 10, Binomial 8, Binomial 9, Binomial 11, Binomial 17, Hypergeometric 19, Hypergeometric 24.

### Discrete 22. `hκ 

- **Content.** Lean only. Statement: `(b : Bool) (κ : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] : (do_draw let x ← dirac b; κ x) = (κ b)`. Proves `dirac_bind`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`zero_add`); ℝ≥0∞ 2 (`add_zero`); ℝ≥0∞ 5 (`one_mul`, `zero_mul`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 7 (`dirac_false`, `dirac_true`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`).
- **Needed by.** `dirac_bind`: Binomial 3, Binomial 4, Binomial 5, Binomial 6, Binomial 7.

### Discrete 23. A move before a draw

- **Content.** board + Lean. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (f : Bool → Bool) (κ : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] : (do_draw let x ← P.map f; κ x) = (do_draw let x ← P; (κ (f x)))`. Proves `bind_map`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`); Discrete 21 (`ring`).
- **Needed by.** `bind_map`: Binomial 4, Binomial 7.

### Discrete 24. A move after a draw

- **Content.** board + Lean. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (κ : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] (f : Bool → Bool) : (do_draw let x ← P; κ x).map f = (do_draw let x ← P; ((κ x).map f))`. Proves `map_bind`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 9 (`map_bool`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`); Discrete 21 (`ring`).
- **Needed by.** `map_bind`: Binomial 7, Binomial 15.

### Discrete 25. Boss: a `do_draw` block in a `do_draw` block

- **Content.** board + Lean. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (κ η : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] [hη : ∀ x, IsProbabilityMeasure (η x)] : (do_draw let y ← (do_draw let x ← P; κ x); η y) = (do_draw let x ← P; let y ← κ x; (η y))`. Proves `bind_bind`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`, `ext`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`, `bind_true`); Discrete 21 (`ring`).
- **Needed by.** `bind_bind`: Binomial 4, Binomial 5, Binomial 7.


## 4. [0, 1] (7 levels)

### [0, 1] 1. `↑` is a coercion

- **Content.** Lean only. Statement: `(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)`. New: `push_cast`, `mass_mul`, `mass_zero`, `mass_one`, `mass_pow`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`, `mul_one`); ℝ≥0∞ 2 (`add_zero`); Discrete 21 (`ring`).
- **Needed by.** `push_cast`: Hypergeometric 25; `mass_mul`: nothing; `mass_zero`: nothing; `mass_one`: [0, 1] 2; `mass_pow`: nothing.

### [0, 1] 2. A number of `I` is at most one, and so is its mass

- **Content.** Lean only. Statement: `(p : I) : (↑p : ℝ≥0∞) ≤ 1`. Proves `mass_I_le_one`. New: `mass_le_mass`, `le_one_I`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); [0, 1] 1 (`mass_one`).
- **Needed by.** `mass_I_le_one`: [0, 1] 3, [0, 1] 6, [0, 1] 7; `mass_le_mass`: nothing; `le_one_I`: nothing.

### [0, 1] 3. A probability is finite

- **Content.** Lean only. Statement: `(p : I) : (↑p : ℝ≥0∞) ≠ ∞`. Proves `mass_finite`. New: `mass_symm`, `symm_twice`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`, `ne_top_of_le_one`); [0, 1] 2 (`mass_I_le_one`).
- **Needed by.** `mass_finite`: [0, 1] 4, [0, 1] 5, [0, 1] 7; `mass_symm`: [0, 1] 4, [0, 1] 6, [0, 1] 7; `symm_twice`: nothing.

### [0, 1] 4. If `a` and `p` add up to `1`, then `a` is the mass `σ p`, that is $`1 - p`

- **Content.** Lean only. Statement: `(a : ℝ≥0∞) (p : I) (h : a + ↑p = 1) : a = ↑(σ p)`. Proves `eq_symm_of_add`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_comm`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_left`, `ENNReal.add_sub_cancel_right`); [0, 1] 3 (`mass_finite`, `mass_symm`).
- **Needed by.** `eq_symm_of_add`: nothing.

### [0, 1] 5. Taken and divided away

- **Content.** Lean only. Statement: `(p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a`. Proves `mass_mul_div`. New: `mass_ne_zero`, `ENNReal.mul_div_cancel_right`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`); [0, 1] 3 (`mass_finite`).
- **Needed by.** `mass_mul_div`: nothing; `mass_ne_zero`: nothing; `ENNReal.mul_div_cancel_right`: nothing.

### [0, 1] 6. Boss, part 1: p and its rest

- **Content.** Lean only. Statement: `(p : I) : (↑p + ↑(σ p) : ℝ≥0∞) = 1`. Proves `add_symm_eq_one`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`add_tsub_cancel_of_le`); [0, 1] 2 (`mass_I_le_one`); [0, 1] 3 (`mass_symm`).
- **Needed by.** `add_symm_eq_one`: [0, 1] 7, Bernoulli 3, Bernoulli 5, Bernoulli 6.

### [0, 1] 7. Boss, part 2: the rest of the rest

- **Content.** Lean only. Statement: `(p : I) : 1 - (↑(σ p) : ℝ≥0∞) = ↑p`. Proves `one_sub_symm`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 7 (`ENNReal.add_sub_cancel_right`, `ENNReal.sub_sub_cancel`); ℝ≥0∞ 9 (`ENNReal.one_ne_top`); [0, 1] 2 (`mass_I_le_one`); [0, 1] 3 (`mass_finite`, `mass_symm`); [0, 1] 6 (`add_symm_eq_one`).
- **Needed by.** `one_sub_symm`: nothing.


## 5. Bernoulli (10 levels)

### Bernoulli 1. Two point masses

- **Content.** board + Lean. Statement: `(p : I) : Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false`. Proves `Ber_def`. New: `add_apply`, `smul_apply`, `smul_eq_mul`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `Ber_def`: Bernoulli 2, Bernoulli 8; `add_apply`: Bernoulli 2, Bernoulli 8, Bernoulli 10; `smul_apply`: Bernoulli 2, Bernoulli 8, Bernoulli 10, Uniform 4; `smul_eq_mul`: Bernoulli 2, Bernoulli 8, Bernoulli 10, Uniform 4, Hypergeometric 18, Hypergeometric 21.

### Bernoulli 2. The masses at true and at false

- **Content.** Lean only. Statement: `(p : I) : Ber p {true} = p ∧ Ber p {false} = σ p`. Proves `Ber_true`, `Ber_false`.
- **Depends on.** Bool 2 (`constructor`); Bool 3 (`rw`); Bool 5 (`Bool.cond_false`, `Bool.cond_true`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`mul_one`, `mul_zero`, `zero_add`); ℝ≥0∞ 2 (`add_zero`); Discrete 7 (`dirac_false`, `dirac_true`); Discrete 12 (`simp`); Bernoulli 1 (`Ber_def`, `add_apply`, `smul_apply`, `smul_eq_mul`).
- **Needed by.** `Ber_true`: Bernoulli 3, Bernoulli 4, Bernoulli 5, Bernoulli 8, Bernoulli 9, Binomial 8, Binomial 16; `Ber_false`: Bernoulli 3, Bernoulli 5, Bernoulli 8, Bernoulli 9, Binomial 8, Binomial 16.

### Bernoulli 3. `Ber p` is a distribution

- **Content.** Lean only. Statement: `(p : I) : IsProbabilityMeasure (Ber p)`. Proves `Ber_total`, `prob_Ber`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 8 (`exact`); Discrete 1 (`prob_iff`); Discrete 12 (`simp`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 2 (`Ber_false`, `Ber_true`).
- **Needed by.** `Ber_total`: Bernoulli 5; `prob_Ber`: nothing.

### Bernoulli 4. Every distribution is a `Ber`

- **Content.** Lean only. Statement: `(P : Measure Bool) [hP : IsProbabilityMeasure P] (p : I) (h : P {true} = p) : P = Ber (p)`. Proves `eq_Ber`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 12 (`simp`); Bernoulli 2 (`Ber_true`).
- **Needed by.** `eq_Ber`: Bernoulli 6.

### Bernoulli 5. An unused `Ber p`

- **Content.** Lean only. Statement: `(p : I) (Q : Measure Bool) : (do_draw let _ ← Ber p; Q) = (Q)`. Proves `Ber_unused`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); ℝ≥0∞ 1 (`add_mul`, `mul_add`, `mul_comm`, `mul_one`); ℝ≥0∞ 5 (`one_mul`); Discrete 1 (`mass_total`); Discrete 6 (`ext`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 2 (`Ber_false`, `Ber_true`); Bernoulli 3 (`Ber_total`).
- **Needed by.** `Ber_unused`: nothing.

### Bernoulli 6. First `Ber p`; after `true` a second trial `Ber q`, after `false` `Ber r`

- **Content.** Lean only. Statement: `(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_draw let x ← Ber p; bif x then Ber q else Ber r) = Ber p`. Proves `Ber_stays`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_add`, `mul_one`); ℝ≥0∞ 10 (`apply`); Discrete 6 (`bool_ext`); Discrete 12 (`simp`); Discrete 18 (`bind_true`); [0, 1] 6 (`add_symm_eq_one`); Bernoulli 4 (`eq_Ber`).
- **Needed by.** `Ber_stays`: nothing.

### Bernoulli 7. The majority of three

- **Content.** board + Lean. Statement: `(p : I) : (do_draw let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac ((x && y) || (x && z) || (y && z))) {true} = (↑p ^ 2 + 2 * ↑p ^ 2 * ↑(σ p) : ℝ≥0∞)`.
- **Depends on.** Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 18 (`bind_true`); Discrete 21 (`ring`).

### Bernoulli 8. From sides to numbers

- **Content.** board + Lean. Statement: `(p : I) : (Ber p).map Bool.toNat = (↑p : ℝ≥0∞) • dirac 1 + (↑(σ p) : ℝ≥0∞) • dirac 0`. New: `Bool.toNat_true`, `Bool.toNat_false`, `map_add`, `map_smul`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Bool 12 (`Fintype.sum_bool`); Discrete 6 (`ext`); Discrete 7 (`dirac_apply`); Discrete 9 (`map_apply`, `sum_with`); Discrete 12 (`simp`); Discrete 14 (`map_dirac`); Discrete 18 (`bind_apply`); Discrete 20 (`bind_dirac_eq_map`); Bernoulli 1 (`Ber_def`, `add_apply`, `smul_apply`, `smul_eq_mul`); Bernoulli 2 (`Ber_false`, `Ber_true`).
- **Needed by.** `Bool.toNat_true`: Bernoulli 10, Binomial 8, Binomial 9, Binomial 15, Hypergeometric 19; `Bool.toNat_false`: Bernoulli 10, Binomial 8, Binomial 9, Binomial 15, Hypergeometric 19; `map_add`: nothing; `map_smul`: nothing.

### Bernoulli 9. `Ber p` first

- **Content.** Lean only. Statement: `{β : Type} (p : I) (κ : Bool → Measure β) (x : β) : (do_draw let b ← Ber p; κ b) {x} = ↑p * κ true {x} + ↑(σ p) * κ false {x}`. Proves `Ber_bind_apply`.
- **Depends on.** Bool 3 (`rw`); Bool 12 (`Fintype.sum_bool`); Discrete 12 (`simp`); Discrete 18 (`bind_apply`); Bernoulli 2 (`Ber_false`, `Ber_true`).
- **Needed by.** `Ber_bind_apply`: Bernoulli 10, Binomial 15.

### Bernoulli 10. `ring` takes the point masses `dirac k {n}` as unknowns

- **Content.** board + Lean. Statement: `(p q : I) : (do_draw let x ← Ber p; let y ← Ber q; dirac (x.toNat + y.toNat)) = (σ p * σ q : ℝ≥0∞) • dirac 0 + (p * σ q + σ p * q : ℝ≥0∞) • dirac 1 + (p * q : ℝ≥0∞) • dirac 2`.
- **Depends on.** Bool 3 (`rw`); Discrete 6 (`ext`); Discrete 7 (`dirac_apply`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 1 (`add_apply`, `smul_apply`, `smul_eq_mul`); Bernoulli 8 (`Bool.toNat_false`, `Bool.toNat_true`); Bernoulli 9 (`Ber_bind_apply`).


## 6. Binomial (17 levels)

### Binomial 1. The first two levels only deal with the definition

- **Content.** Lean only. Statement: `(p : I) : binomial p 0 = dirac 0`. Proves `binomial_zero`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `binomial_zero`: Binomial 3, Binomial 4, Binomial 5, Binomial 7.

### Binomial 2. One trial more

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binomial p (n + 1) = (do_draw let X ← Ber p; let Y ← binomial p n; dirac (X.toNat + Y))`. Proves `binomial_succ`.
- **Depends on.** Bool 1 (`rfl`).
- **Needed by.** `binomial_succ`: Binomial 3, Binomial 4, Binomial 5, Binomial 7.

### Binomial 3. The goal of the next levels is to show the convolution property of the binomial distribution

- **Content.** Lean only. Statement: `(p : I) : binomial p 1 = (Ber p).map Bool.toNat`. Proves `binomial_one`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 20 (`bind_dirac_eq_map`); Discrete 22 (`dirac_bind`); Binomial 1 (`binomial_zero`); Binomial 2 (`binomial_succ`).
- **Needed by.** `binomial_one`: Binomial 4.

### Binomial 4. The number of `true`

- **Content.** board + Lean. Statement: `(p : I) : (do_draw let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binomial p 2`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 2 (`add_zero`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 20 (`bind_dirac_eq_map`); Discrete 22 (`dirac_bind`); Discrete 23 (`bind_map`); Discrete 25 (`bind_bind`); Binomial 1 (`binomial_zero`); Binomial 2 (`binomial_succ`); Binomial 3 (`binomial_one`).

### Binomial 5. `induction' n with n ih` splits the goal

- **Content.** board + Lean. Statement: `(p : I) (n m : ℕ) : (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m)`. Proves `binomial_add`. New: `induction'`, `add_right_comm`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`add_assoc`, `add_comm`, `zero_add`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 19 (`bind_dirac`); Discrete 22 (`dirac_bind`); Discrete 25 (`bind_bind`); Binomial 1 (`binomial_zero`); Binomial 2 (`binomial_succ`).
- **Needed by.** `binomial_add`: nothing; `induction'`: Binomial 7, Binomial 9, Binomial 11, Binomial 13, Binomial 16, Hypergeometric 3, Hypergeometric 6, Hypergeometric 7, Hypergeometric 9, Hypergeometric 10, Hypergeometric 13, Hypergeometric 19; `add_right_comm`: nothing.

### Binomial 6. In the next few levels, we will show that `binomial p n` arises via the number of `true` in a sequence
of independent `Ber p` trials

- **Content.** Lean only. Statement: `(p : I) : iidSequence 1 (Ber p) = (do_draw let y ← Ber p; dirac [y])`. New: `iidSequence_zero`, `iidSequence_succ`.
- **Depends on.** Bool 3 (`rw`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 22 (`dirac_bind`).
- **Needed by.** `iidSequence_zero`: Binomial 7, Binomial 11, Binomial 16; `iidSequence_succ`: Binomial 7, Binomial 15.

### Binomial 7. `binomial p n` was defined by recursion, one trial and then the rest

- **Content.** Lean only. Statement: `(p : I) (n : ℕ) : binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)`. Proves `binomial_eq_count`. New: `count_true_cons`, `List.count_nil`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Discrete 14 (`map_dirac`); Discrete 16 (`map_map`); Discrete 20 (`bind_dirac_eq_map`); Discrete 22 (`dirac_bind`); Discrete 23 (`bind_map`); Discrete 24 (`map_bind`); Discrete 25 (`bind_bind`); Binomial 1 (`binomial_zero`); Binomial 2 (`binomial_succ`); Binomial 5 (`induction'`); Binomial 6 (`iidSequence_succ`, `iidSequence_zero`).
- **Needed by.** `binomial_eq_count`: Binomial 17; `count_true_cons`: Binomial 8, Binomial 9, Binomial 11, Binomial 15, Hypergeometric 19; `List.count_nil`: Binomial 11, Binomial 16, Hypergeometric 13, Hypergeometric 19.

### Binomial 8. The next levels prove the binomial formula by counting

- **Content.** Lean only. Statement: `(p : I) (y : Bool) (l : List Bool) : Ber p {y} * (↑p ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false`. Proves `mass_cons`. New: `count_false_cons`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 2 (`Ber_false`, `Ber_true`); Bernoulli 8 (`Bool.toNat_false`, `Bool.toNat_true`); Binomial 7 (`count_true_cons`).
- **Needed by.** `mass_cons`: Binomial 11; `count_false_cons`: Binomial 9, Binomial 11, Hypergeometric 19.

### Binomial 9. True or false

- **Content.** Lean only. Statement: `(l : List Bool) : l.count true + l.count false = l.length`. Proves `count_add`. New: `List.length_nil`, `List.length_cons`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 8 (`Bool.toNat_false`, `Bool.toNat_true`); Binomial 5 (`induction'`); Binomial 7 (`count_true_cons`); Binomial 8 (`count_false_cons`).
- **Needed by.** `count_add`: Binomial 10; `List.length_nil`: Binomial 11, Hypergeometric 7, Hypergeometric 19; `List.length_cons`: Binomial 11, Hypergeometric 7.

### Binomial 10. The rest is `false`

- **Content.** Lean only. Statement: `(l : List Bool) : l.count false = l.length - l.count true`. Proves `count_false_eq`. New: `Nat.add_sub_cancel_left`.
- **Depends on.** Bool 3 (`rw`); Binomial 9 (`count_add`).
- **Needed by.** `count_false_eq`: Binomial 14, Hypergeometric 22; `Nat.add_sub_cancel_left`: Binomial 14, Hypergeometric 22, Hypergeometric 24.

### Binomial 11. Induction over the list

- **Content.** Lean only. Statement: `(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false`. Proves `iidSequence_Ber_apply`. New: `iidSequence_zero_apply_nil`, `pow_zero`, `iidSequence_succ_apply_cons`.
- **Depends on.** Bool 3 (`cases`, `rw`); Bool 6 (`<;>`); ℝ≥0∞ 1 (`mul_one`); Discrete 8 (`dirac_self`); Discrete 12 (`simp`); Discrete 21 (`ring`); Binomial 5 (`induction'`); Binomial 6 (`iidSequence_zero`); Binomial 7 (`List.count_nil`, `count_true_cons`); Binomial 8 (`count_false_cons`, `mass_cons`); Binomial 9 (`List.length_cons`, `List.length_nil`).
- **Needed by.** `iidSequence_Ber_apply`: Binomial 14; `iidSequence_zero_apply_nil`: Binomial 16; `pow_zero`: nothing; `iidSequence_succ_apply_cons`: Binomial 16.

### Binomial 12. We are on the final stretch to prove the formula for the binomial distribution

- **Content.** Lean only. Statement: `: lists 2 1 = ({[true, false], [false, true]})`.
- **Depends on.** Bool 1 (`rfl`); Bool 8 (`decide`).

### Binomial 13. When proving a statement `P n k` by `induction' n with n ih generalizing k`, this means that we are
using induction on the statement `∀ k, P n k`, i.e

- **Content.** Lean only. Statement: `(n k : ℕ) : (lists n k).card = n.choose k`. Proves `card_lists`. New: `card_lists_zero_zero`, `card_lists_zero_succ`, `card_lists_succ_zero`, `card_lists_succ_succ`, `Nat.choose_zero_right`, `Nat.choose_zero_succ`, `Nat.choose_succ_succ'`.
- **Depends on.** Bool 3 (`rw`); Binomial 5 (`induction'`).
- **Needed by.** `card_lists`: Binomial 17, Hypergeometric 22; `card_lists_zero_zero`: nothing; `card_lists_zero_succ`: nothing; `card_lists_succ_zero`: nothing; `card_lists_succ_succ`: nothing; `Nat.choose_zero_right`: nothing; `Nat.choose_zero_succ`: nothing; `Nat.choose_succ_succ'`: nothing.

### Binomial 14. All the same

- **Content.** Lean only. Statement: `(p : I) (k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : iidSequence (k + m) (Ber p) {l} = ↑p ^ k * ↑(σ p) ^ m`. Proves `mass_of_count`.
- **Depends on.** Bool 3 (`rw`); Binomial 10 (`Nat.add_sub_cancel_left`, `count_false_eq`); Binomial 11 (`iidSequence_Ber_apply`).
- **Needed by.** `mass_of_count`: Binomial 17.

### Binomial 15. One trial more

- **Content.** Lean only. Statement: `(p : I) (n k : ℕ) : (iidSequence (n + 1) (Ber p)).map (fun l => l.count true) {k + 1} = ↑p * (iidSequence n (Ber p)).map (fun l => l.count true) {k} + ↑(σ p) * (iidSequence n (Ber p)).map (fun l => l.count true) {k + 1}`. Proves `iidSequence_map_count_succ_succ`. New: `map_one_add_apply_succ`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 1 (`zero_add`); Discrete 11 (`simp_rw`); Discrete 14 (`map_dirac`); Discrete 20 (`bind_dirac_eq_map`); Discrete 24 (`map_bind`); Bernoulli 8 (`Bool.toNat_false`, `Bool.toNat_true`); Bernoulli 9 (`Ber_bind_apply`); Binomial 6 (`iidSequence_succ`); Binomial 7 (`count_true_cons`).
- **Needed by.** `iidSequence_map_count_succ_succ`: Binomial 16; `map_one_add_apply_succ`: nothing.

### Binomial 16. Adding up

- **Content.** Lean only. Statement: `(p : I) (n k : ℕ) : (iidSequence n (Ber p)).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, iidSequence n (Ber p) {l}`. Proves `iidSequence_map_count_apply`. New: `sum_lists_zero_zero`, `sum_lists_zero_succ`, `sum_lists_succ_zero`, `sum_lists_succ_succ`, `Finset.mul_sum`, `dirac_zero_succ`, `iidSequence_map_count_succ_zero`.
- **Depends on.** Bool 3 (`rw`); Discrete 8 (`dirac_self`); Discrete 11 (`simp_rw`); Discrete 14 (`map_dirac`); Bernoulli 2 (`Ber_false`, `Ber_true`); Binomial 5 (`induction'`); Binomial 6 (`iidSequence_zero`); Binomial 7 (`List.count_nil`); Binomial 11 (`iidSequence_succ_apply_cons`, `iidSequence_zero_apply_nil`); Binomial 15 (`iidSequence_map_count_succ_succ`).
- **Needed by.** `iidSequence_map_count_apply`: Binomial 17; `sum_lists_zero_zero`: nothing; `sum_lists_zero_succ`: nothing; `sum_lists_succ_zero`: nothing; `sum_lists_succ_succ`: nothing; `Finset.mul_sum`: nothing; `dirac_zero_succ`: nothing; `iidSequence_map_count_succ_zero`: nothing.

### Binomial 17. Congratulations!

- **Content.** Lean only. Statement: `(p : I) (k m : ℕ) : binomial p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)`. Proves `binomial_formula`. New: `sum_lists`.
- **Depends on.** Bool 3 (`rw`); Discrete 21 (`ring`); Binomial 7 (`binomial_eq_count`); Binomial 13 (`card_lists`); Binomial 14 (`mass_of_count`); Binomial 16 (`iidSequence_map_count_apply`).
- **Needed by.** `binomial_formula`: nothing; `sum_lists`: nothing.


## 7. Uniform (8 levels)

### Uniform 1. The uniform distribution on `S 

- **Content.** Lean only. Statement: `{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S : Finset α) : uniformOn S = (#S : ℝ≥0∞)⁻¹ • ∑ a ∈ S, dirac a`. Proves `uniformOn_eq_sum`. New: `uniformOn_def`, `Measure.count_apply_finset`, `count_restrict_finset`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `uniformOn_eq_sum`: Uniform 4; `uniformOn_def`: nothing; `Measure.count_apply_finset`: nothing; `count_restrict_finset`: nothing.

### Uniform 2. For `a 

- **Content.** Lean only. Statement: `{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (a : α) (T : Finset α) : dirac a T = if a ∈ T then 1 else 0`. Proves `dirac_apply_finset`. New: `Measure.dirac_apply`, `Set.indicator_apply`, `Pi.one_apply`, `Finset.mem_coe`.
- **Depends on.** Bool 3 (`rw`); Discrete 11 (`simp_rw`).
- **Needed by.** `dirac_apply_finset`: Uniform 3; `Measure.dirac_apply`: nothing; `Set.indicator_apply`: nothing; `Pi.one_apply`: nothing; `Finset.mem_coe`: Uniform 7.

### Uniform 3. The sum of the diracs of `S 

- **Content.** Lean only. Statement: `{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S T : Finset α) : (∑ a ∈ S, dirac a) T = #(S ∩ T)`. Proves `sum_dirac_apply`. New: `sum_apply`, `Finset.sum_boole`, `Finset.filter_mem_eq_inter`.
- **Depends on.** Bool 3 (`rw`); Discrete 11 (`simp_rw`); Uniform 2 (`dirac_apply_finset`).
- **Needed by.** `sum_dirac_apply`: Uniform 4; `sum_apply`: nothing; `Finset.sum_boole`: nothing; `Finset.filter_mem_eq_inter`: nothing.

### Uniform 4. Mathlib's rule for the uniform distribution on a finite set `S 

- **Content.** Lean only. Statement: `{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S T : Finset α) : uniformOn S (T : Set α) = #(S ∩ T) / #S`. Proves `uniformOn_apply_finset`. New: `ENNReal.div_eq_inv_mul`.
- **Depends on.** Bool 3 (`rw`); Bernoulli 1 (`smul_apply`, `smul_eq_mul`); Uniform 1 (`uniformOn_eq_sum`); Uniform 3 (`sum_dirac_apply`).
- **Needed by.** `uniformOn_apply_finset`: Uniform 5, Uniform 8, Hypergeometric 11; `ENNReal.div_eq_inv_mul`: nothing.

### Uniform 5. One point

- **Content.** Lean only. Statement: `{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S : Finset α) (b : α) (hb : b ∈ S) : uniformOn S {b} = 1 / #S`. Proves `uniformOn_apply_singleton`. New: `Finset.coe_singleton`, `Finset.inter_singleton_of_mem`, `Finset.card_singleton`, `Nat.cast_one`.
- **Depends on.** Bool 3 (`rw`); Uniform 4 (`uniformOn_apply_finset`).
- **Needed by.** `uniformOn_apply_singleton`: nothing; `Finset.coe_singleton`: nothing; `Finset.inter_singleton_of_mem`: nothing; `Finset.card_singleton`: Hypergeometric 6, Hypergeometric 19; `Nat.cast_one`: nothing.

### Uniform 6. `{a ∈ S | p a}` are the points of `S` with the property `p 

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] (S : Finset α) (p : α → Prop) [decp : DecidablePred p] : S ∩ {a ∈ S | p a} = {a ∈ S | p a}`. Proves `inter_filter_self`. New: `Finset.inter_filter`, `Finset.inter_self`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `inter_filter_self`: Uniform 8, Hypergeometric 11; `Finset.inter_filter`: nothing; `Finset.inter_self`: nothing.

### Uniform 7. The map `g` sends to `b` the mass of the points it sends to `b`, the preimage `g ⁻¹' {b}`

- **Content.** Lean only. Statement: `{α β : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [mβ : MeasurableSpace β] [sβ : MeasurableSingletonClass β] [decβ : DecidableEq β] (S : Finset α) (g : α → β) (b : β) : (uniformOn (S : Set α)).map g {b} = uniformOn (S : Set α) ↑{a ∈ S | g a = b}`. Proves `map_uniformOn_apply_singleton`. New: `map_apply_preimage`, `Set.preimage_singleton`, `uniformOn_inter_finset`, `Set.inter_ofPred_eq_sep`, `Finset.coe_filter`.
- **Depends on.** Bool 3 (`rw`); Discrete 11 (`simp_rw`); Uniform 2 (`Finset.mem_coe`).
- **Needed by.** `map_uniformOn_apply_singleton`: Uniform 8, Hypergeometric 11; `map_apply_preimage`: nothing; `Set.preimage_singleton`: nothing; `uniformOn_inter_finset`: nothing; `Set.inter_ofPred_eq_sep`: nothing; `Finset.coe_filter`: nothing.

### Uniform 8. Draw a point `a` of `S 

- **Content.** Lean only. Statement: `{α β : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] [mβ : MeasurableSpace β] [sβ : MeasurableSingletonClass β] [decβ : DecidableEq β] (S : Finset α) (g : α → β) (b : β) : (do_draw let a ← uniformOn S; dirac (g a)) {b} = #{a ∈ S | g a = b} / #S`. Proves `uniformOn_bind_dirac_apply`.
- **Depends on.** Bool 3 (`rw`); Discrete 20 (`bind_dirac_eq_map`); Uniform 4 (`uniformOn_apply_finset`); Uniform 6 (`inter_filter_self`); Uniform 7 (`map_uniformOn_apply_singleton`).
- **Needed by.** `uniformOn_bind_dirac_apply`: Hypergeometric 11.


## 8. Hypergeometric (26 levels)

### Hypergeometric 1. How many balls

- **Content.** Lean only. Statement: `(t f : ℕ) : #(urn t f) = t + f`. Proves `card_urn`. New: `urn_def`, `Finset.card_univ`, `Fintype.card_sum`, `Fintype.card_fin`.
- **Depends on.** Bool 3 (`rw`).
- **Needed by.** `card_urn`: Hypergeometric 11; `urn_def`: Hypergeometric 2; `Finset.card_univ`: nothing; `Fintype.card_sum`: nothing; `Fintype.card_fin`: nothing.

### Hypergeometric 2. Every ball is in the urn

- **Content.** Lean only. Statement: `{t f : ℕ} (a : Fin t ⊕ Fin f) : a ∈ urn t f`. Proves `mem_urn`. New: `Finset.mem_univ`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Hypergeometric 1 (`urn_def`).
- **Needed by.** `mem_urn`: nothing; `Finset.mem_univ`: nothing.

### Hypergeometric 3. We introduce the descending factorial, $`[n]_k := n \cdots (n - k + 1)` (with $`[n]_0 := 1`)

- **Content.** Lean only. Statement: `(n k : ℕ) : [n]_(k + 1) = n * [n - 1]_k`. Proves `descFactorial_succ_eq_mul`. New: `Nat.zero_descFactorial_succ`, `Nat.succ_descFactorial_succ`, `Nat.add_sub_cancel`.
- **Depends on.** Bool 3 (`cases`, `rw`); ℝ≥0∞ 5 (`zero_mul`); Binomial 5 (`induction'`).
- **Needed by.** `descFactorial_succ_eq_mul`: Hypergeometric 6; `Nat.zero_descFactorial_succ`: nothing; `Nat.succ_descFactorial_succ`: nothing; `Nat.add_sub_cancel`: nothing.

### Hypergeometric 4. An assumption `hl 

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] {s t : Finset (List α)} {a b : α} (hab : a ≠ b) : Disjoint (s.image (a :: ·)) (t.image (b :: ·))`. Proves `disjoint_image_cons`. New: `intro`, `Finset.disjoint_left`, `Finset.mem_image`, `obtain`, `List.cons.injEq`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`).
- **Needed by.** `disjoint_image_cons`: Hypergeometric 5; `intro`: Hypergeometric 5, Hypergeometric 6, Hypergeometric 10, Hypergeometric 13, Hypergeometric 14, Hypergeometric 16, Hypergeometric 17, Hypergeometric 18, Hypergeometric 20, Hypergeometric 21, Hypergeometric 22; `Finset.disjoint_left`: Hypergeometric 16; `Finset.mem_image`: Hypergeometric 7, Hypergeometric 9, Hypergeometric 10, Hypergeometric 16; `obtain`: Hypergeometric 7, Hypergeometric 9, Hypergeometric 10, Hypergeometric 13, Hypergeometric 15, Hypergeometric 16, Hypergeometric 21; `List.cons.injEq`: Hypergeometric 16, Hypergeometric 17.

### Hypergeometric 5. The first ball

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n)`. Proves `card_nodupLists_succ`. New: `nodupLists_succ`, `Finset.card_biUnion`, `Finset.sum_congr`, `Finset.card_image_of_injective`, `List.cons_injective`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Hypergeometric 4 (`disjoint_image_cons`, `intro`).
- **Needed by.** `card_nodupLists_succ`: Hypergeometric 6; `nodupLists_succ`: Hypergeometric 7, Hypergeometric 9, Hypergeometric 10; `Finset.card_biUnion`: Hypergeometric 17, Hypergeometric 20; `Finset.sum_congr`: Hypergeometric 17, Hypergeometric 18, Hypergeometric 21; `Finset.card_image_of_injective`: Hypergeometric 17; `List.cons_injective`: nothing.

### Hypergeometric 6. How many draws

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S n) = [#S]_n`. Proves `card_nodupLists`. New: `nodupLists_zero`, `Nat.descFactorial_zero`, `Finset.sum_const_nat`, `Finset.card_erase_of_mem`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 10 (`apply`); Discrete 11 (`simp_rw`); Binomial 5 (`induction'`); Uniform 5 (`Finset.card_singleton`); Hypergeometric 3 (`descFactorial_succ_eq_mul`); Hypergeometric 4 (`intro`); Hypergeometric 5 (`card_nodupLists_succ`).
- **Needed by.** `card_nodupLists`: Hypergeometric 11; `nodupLists_zero`: Hypergeometric 7, Hypergeometric 9, Hypergeometric 10, Hypergeometric 12; `Nat.descFactorial_zero`: Hypergeometric 19; `Finset.sum_const_nat`: Hypergeometric 18, Hypergeometric 21; `Finset.card_erase_of_mem`: nothing.

### Hypergeometric 7. The right length

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.length = n`. Proves `length_of_mem_nodupLists`. New: `Finset.mem_singleton`, `Finset.mem_biUnion`, `Nat.add_right_cancel_iff`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); Discrete 12 (`simp`); Binomial 5 (`induction'`); Binomial 9 (`List.length_cons`, `List.length_nil`); Hypergeometric 4 (`Finset.mem_image`, `obtain`); Hypergeometric 5 (`nodupLists_succ`); Hypergeometric 6 (`nodupLists_zero`).
- **Needed by.** `length_of_mem_nodupLists`: nothing; `Finset.mem_singleton`: Hypergeometric 9, Hypergeometric 10; `Finset.mem_biUnion`: Hypergeometric 9, Hypergeometric 10; `Nat.add_right_cancel_iff`: nothing.

### Hypergeometric 8. Nothing in the empty list

- **Content.** Lean only. Statement: `{α : Type} {x : α} (S : Finset α) (hx : x ∈ ([] : List α)) : x ∈ S`. New: `exfalso`, `List.not_mem_nil`.
- **Depends on.** ℝ≥0∞ 8 (`exact`); Discrete 12 (`simp`).
- **Needed by.** `exfalso`: Hypergeometric 9; `List.not_mem_nil`: Hypergeometric 9, Hypergeometric 13.

### Hypergeometric 9. Only points of `S`

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) {x : α} (hx : x ∈ l) : x ∈ S`. Proves `mem_of_mem_nodupLists`. New: `Finset.mem_of_mem_erase`, `List.mem_cons`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 8 (`exact`); Discrete 12 (`simp`); Binomial 5 (`induction'`); Hypergeometric 4 (`Finset.mem_image`, `obtain`); Hypergeometric 5 (`nodupLists_succ`); Hypergeometric 6 (`nodupLists_zero`); Hypergeometric 7 (`Finset.mem_biUnion`, `Finset.mem_singleton`); Hypergeometric 8 (`List.not_mem_nil`, `exfalso`).
- **Needed by.** `mem_of_mem_nodupLists`: Hypergeometric 10; `Finset.mem_of_mem_erase`: nothing; `List.mem_cons`: nothing.

### Hypergeometric 10. No ball twice

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.Nodup`. Proves `nodup_of_mem_nodupLists`. New: `Finset.notMem_erase`, `List.nodup_nil`, `List.nodup_cons`.
- **Depends on.** Bool 1 (`rfl`); Bool 2 (`constructor`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Binomial 5 (`induction'`); Hypergeometric 4 (`Finset.mem_image`, `intro`, `obtain`); Hypergeometric 5 (`nodupLists_succ`); Hypergeometric 6 (`nodupLists_zero`); Hypergeometric 7 (`Finset.mem_biUnion`, `Finset.mem_singleton`); Hypergeometric 9 (`mem_of_mem_nodupLists`).
- **Needed by.** `nodup_of_mem_nodupLists`: Hypergeometric 15; `Finset.notMem_erase`: nothing; `List.nodup_nil`: nothing; `List.nodup_cons`: Hypergeometric 13.

### Hypergeometric 11. Mid-boss: counting

- **Content.** Lean only. Statement: `(t f n k : ℕ) : hypergeometric t f n {k} = #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} / [t + f]_n`. Proves `hypergeometric_apply`. New: `hypergeometric_def`.
- **Depends on.** Bool 3 (`rw`); Discrete 20 (`bind_dirac_eq_map`); Uniform 4 (`uniformOn_apply_finset`); Uniform 6 (`inter_filter_self`); Uniform 7 (`map_uniformOn_apply_singleton`); Uniform 8 (`uniformOn_bind_dirac_apply`); Hypergeometric 1 (`card_urn`); Hypergeometric 6 (`card_nodupLists`).
- **Needed by.** `hypergeometric_apply`: Hypergeometric 23; `hypergeometric_def`: nothing.

### Hypergeometric 12. No draw, no colours

- **Content.** Lean only. Statement: `(t f : ℕ) : {l ∈ nodupLists (urn t f) 0 | l.map isLeft = []} = {[]}`. Proves `map_isLeft_eq_nil`. New: `Finset.filter_singleton`, `List.map_nil`, `ite_eq_left`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Discrete 12 (`simp`); Hypergeometric 6 (`nodupLists_zero`).
- **Needed by.** `map_isLeft_eq_nil`: Hypergeometric 19; `Finset.filter_singleton`: nothing; `List.map_nil`: Hypergeometric 13; `ite_eq_left`: nothing.

### Hypergeometric 13. Counting colours

- **Content.** Lean only. Statement: `{t f : ℕ} {l : List (Fin t ⊕ Fin f)} (hn : l.Nodup) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} = (l.map isLeft).count b`. Proves `card_isLeft_mem`. New: `and_false`, `Finset.filter_false`, `Finset.card_empty`, `card_isLeft_mem_cons`, `List.map_cons`, `List.count_cons`, `beq_iff_eq`, `Finset.card_eq_zero`, `Finset.filter_eq_empty_iff`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); Discrete 11 (`simp_rw`); Discrete 12 (`simp`); Binomial 5 (`induction'`); Binomial 7 (`List.count_nil`); Hypergeometric 4 (`intro`, `obtain`); Hypergeometric 8 (`List.not_mem_nil`); Hypergeometric 10 (`List.nodup_cons`); Hypergeometric 12 (`List.map_nil`).
- **Needed by.** `card_isLeft_mem`: Hypergeometric 15; `and_false`: nothing; `Finset.filter_false`: nothing; `Finset.card_empty`: nothing; `card_isLeft_mem_cons`: nothing; `List.map_cons`: nothing; `List.count_cons`: nothing; `beq_iff_eq`: nothing; `Finset.card_eq_zero`: nothing; `Finset.filter_eq_empty_iff`: nothing.

### Hypergeometric 14. The balls with Bool `b` not in a list

- **Content.** Lean only. Statement: `{t f : ℕ} (l : List (Fin t ⊕ Fin f)) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l}`. Proves `card_isLeft_notMem`. New: `Finset.filter_filter`, `Finset.filter_not`, `Finset.card_sdiff_of_subset`, `Finset.filter_subset`, `Finset.mem_filter`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Hypergeometric 4 (`intro`).
- **Needed by.** `card_isLeft_notMem`: Hypergeometric 15; `Finset.filter_filter`: nothing; `Finset.filter_not`: nothing; `Finset.card_sdiff_of_subset`: nothing; `Finset.filter_subset`: nothing; `Finset.mem_filter`: Hypergeometric 15.

### Hypergeometric 15. The balls left with Bool `b`

- **Content.** Lean only. Statement: `{t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - c.count b`. Proves `card_isLeft_notMem_eq_sub_count`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); Hypergeometric 4 (`obtain`); Hypergeometric 10 (`nodup_of_mem_nodupLists`); Hypergeometric 13 (`card_isLeft_mem`); Hypergeometric 14 (`Finset.mem_filter`, `card_isLeft_notMem`).
- **Needed by.** `card_isLeft_notMem_eq_sub_count`: Hypergeometric 18.

### Hypergeometric 16. Different rests

- **Content.** Lean only. Statement: `{α : Type} [decα : DecidableEq α] {s t : Finset α} {l l' : List α} (hll : l ≠ l') : Disjoint (s.image (· :: l)) (t.image (· :: l'))`. Proves `disjoint_image_cons'`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Hypergeometric 4 (`Finset.disjoint_left`, `Finset.mem_image`, `List.cons.injEq`, `intro`, `obtain`).
- **Needed by.** `disjoint_image_cons'`: Hypergeometric 17.

### Hypergeometric 17. One Bool more in front, counted

- **Content.** Lean only. Statement: `{t f : ℕ} (b : Bool) (c : List Bool) : #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ∑ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`. Proves `card_map_isLeft_eq_cons_eq_sum`. New: `map_isLeft_eq_cons`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Hypergeometric 4 (`List.cons.injEq`, `intro`); Hypergeometric 5 (`Finset.card_biUnion`, `Finset.card_image_of_injective`, `Finset.sum_congr`); Hypergeometric 16 (`disjoint_image_cons'`).
- **Needed by.** `card_map_isLeft_eq_cons_eq_sum`: Hypergeometric 18; `map_isLeft_eq_cons`: nothing.

### Hypergeometric 18. One ball more

- **Content.** Lean only. Statement: `{t f : ℕ} (b : Bool) (c : List Bool) : #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = (#{a ∈ urn t f | a.isLeft = b} - c.count b) * #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Proves `card_map_isLeft_eq_cons`. New: `Finset.sum_const`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 1 (`mul_comm`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Bernoulli 1 (`smul_eq_mul`); Hypergeometric 4 (`intro`); Hypergeometric 5 (`Finset.sum_congr`); Hypergeometric 6 (`Finset.sum_const_nat`); Hypergeometric 15 (`card_isLeft_notMem_eq_sub_count`); Hypergeometric 17 (`card_map_isLeft_eq_cons_eq_sum`).
- **Needed by.** `card_map_isLeft_eq_cons`: Hypergeometric 19; `Finset.sum_const`: Hypergeometric 21.

### Hypergeometric 19. Mid-boss: count the numbered lists

- **Content.** Lean only. Statement: `(t f : ℕ) (c : List Bool) : #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} = [t]_(c.count true) * [f]_(c.count false)`. Proves `card_map_isLeft_eq`. New: `card_isLeft_false`, `Nat.descFactorial_succ`, `mul_left_comm`, `card_isLeft_true`, `mul_assoc`.
- **Depends on.** Bool 2 (`Bool.not_false`, `Bool.not_true`); Bool 3 (`cases`, `rw`); ℝ≥0∞ 1 (`add_comm`, `zero_add`); Discrete 12 (`simp`); Discrete 21 (`ring`); Bernoulli 8 (`Bool.toNat_false`, `Bool.toNat_true`); Binomial 5 (`induction'`); Binomial 7 (`List.count_nil`, `count_true_cons`); Binomial 8 (`count_false_cons`); Binomial 9 (`List.length_nil`); Uniform 5 (`Finset.card_singleton`); Hypergeometric 6 (`Nat.descFactorial_zero`); Hypergeometric 12 (`map_isLeft_eq_nil`); Hypergeometric 18 (`card_map_isLeft_eq_cons`).
- **Needed by.** `card_map_isLeft_eq`: Hypergeometric 22; `card_isLeft_false`: nothing; `Nat.descFactorial_succ`: nothing; `mul_left_comm`: nothing; `card_isLeft_true`: nothing; `mul_assoc`: nothing.

### Hypergeometric 20. By Bools

- **Content.** Lean only. Statement: `(t f n k : ℕ) : #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ∑ c ∈ lists n k, #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Proves `card_count_eq_sum_card_map_isLeft_eq`. New: `filter_count_eq_biUnion`, `disjoint_filter_eq`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Hypergeometric 4 (`intro`); Hypergeometric 5 (`Finset.card_biUnion`).
- **Needed by.** `card_count_eq_sum_card_map_isLeft_eq`: Hypergeometric 22; `filter_count_eq_biUnion`: nothing; `disjoint_filter_eq`: nothing.

### Hypergeometric 21. A sum of equal terms

- **Content.** Lean only. Statement: `{n k : ℕ} {g : List Bool → ℕ} {x : ℕ} (h : ∀ l : List Bool, l.length = n → l.count true = k → g l = x) : ∑ l ∈ lists n k, g l = #(lists n k) * x`. Proves `sum_lists_nat`. New: `mem_lists_iff`.
- **Depends on.** Bool 1 (`rfl`); Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); ℝ≥0∞ 10 (`apply`); Bernoulli 1 (`smul_eq_mul`); Hypergeometric 4 (`intro`, `obtain`); Hypergeometric 5 (`Finset.sum_congr`); Hypergeometric 6 (`Finset.sum_const_nat`); Hypergeometric 18 (`Finset.sum_const`).
- **Needed by.** `sum_lists_nat`: Hypergeometric 22; `mem_lists_iff`: nothing.

### Hypergeometric 22. $`k` times `true`

- **Content.** Lean only. Statement: `(t f k m : ℕ) : #{l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k} = (k + m).choose k * ([t]_k * [f]_m)`. Proves `card_count_eq_choose_mul`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 10 (`apply`); Binomial 10 (`Nat.add_sub_cancel_left`, `count_false_eq`); Binomial 13 (`card_lists`); Hypergeometric 4 (`intro`); Hypergeometric 19 (`card_map_isLeft_eq`); Hypergeometric 20 (`card_count_eq_sum_card_map_isLeft_eq`); Hypergeometric 21 (`sum_lists_nat`).
- **Needed by.** `card_count_eq_choose_mul`: Hypergeometric 23.

### Hypergeometric 23. As in Binomial

- **Content.** Lean only. Statement: `(t f k m : ℕ) : hypergeometric t f (k + m) {k} = ↑((k + m).choose k * ([t]_k * [f]_m)) / ↑[t + f]_(k + m)`. Proves `hypergeometric_apply_eq_descFactorial`.
- **Depends on.** Bool 3 (`rw`); Hypergeometric 11 (`hypergeometric_apply`); Hypergeometric 22 (`card_count_eq_choose_mul`).
- **Needed by.** `hypergeometric_apply_eq_descFactorial`: Hypergeometric 26.

### Hypergeometric 24. Factorials

- **Content.** Lean only. Statement: `(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)`. Proves `add_choose_mul_factorials`. New: `Nat.choose_mul_factorial_mul_factorial`, `Nat.le_add_right`.
- **Depends on.** Bool 3 (`rw`); Discrete 21 (`ring`); Binomial 10 (`Nat.add_sub_cancel_left`).
- **Needed by.** `add_choose_mul_factorials`: Hypergeometric 26; `Nat.choose_mul_factorial_mul_factorial`: nothing; `Nat.le_add_right`: nothing.

### Hypergeometric 25. Cancel

- **Content.** Lean only. Statement: `{a : ℕ} (ha : a ≠ 0) (b c : ℕ) : (↑(a * b) : ℝ≥0∞) / ↑(a * c) = ↑b / ↑c`. Proves `cast_mul_div_cast_mul`. New: `ENNReal.mul_div_mul_left`, `Nat.cast_ne_zero`, `ENNReal.natCast_ne_top`.
- **Depends on.** Bool 3 (`rw`); ℝ≥0∞ 8 (`exact`); [0, 1] 1 (`push_cast`).
- **Needed by.** `cast_mul_div_cast_mul`: Hypergeometric 26; `ENNReal.mul_div_mul_left`: nothing; `Nat.cast_ne_zero`: nothing; `ENNReal.natCast_ne_top`: nothing.

### Hypergeometric 26. Congratulations!

- **Content.** Lean only. Statement: `(t f k m : ℕ) : hypergeometric t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)`. New: `Nat.descFactorial_eq_factorial_mul_choose`, `Nat.factorial_ne_zero`, `Nat.cast_mul`.
- **Depends on.** Bool 3 (`rw`); Hypergeometric 23 (`hypergeometric_apply_eq_descFactorial`); Hypergeometric 24 (`add_choose_mul_factorials`); Hypergeometric 25 (`cast_mul_div_cast_mul`).
- **Needed by.** `Nat.descFactorial_eq_factorial_mul_choose`: nothing; `Nat.factorial_ne_zero`: nothing; `Nat.cast_mul`: nothing.
