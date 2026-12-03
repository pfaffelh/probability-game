# The worlds: what each one is for (state of 2026-12-02)

The game has reached its aim when the player

- **masters the tactics**: uses them without being told the line, and
- **knows how the distributions come about and why**: can say from which coins and gates a
  distribution is built, and where its masses come from.

A world is measured against four questions.

1. Can its goal be said in one sentence?
2. Is the boss that goal (and the hardest level, and the last)?
3. Does every level lead to the boss?
4. Is each new tactic introduced on an easy statement, practised, and then used without help?

For each world: its goal, the tactics, how the levels get there, and what is open. The six
proposals of the first version of this file are carried out, and after them the thin tactics got
their levels (see the end); "open" is what is left. 15 worlds.

**Order and map.** Bool, ℝ≥0∞, DiscreteMeasure, [0, 1], Coins, Multi-Stage Experiments, Counting,
Conditioning, Sequences, Binomial, Geometric, Thinning, ℝ, Hypergeometric, Uniform (then the
Lexicon). On the map (`PREDS`, `COLUMN` in game.js) the three number worlds ℝ≥0∞, [0, 1] and ℝ are
side worlds: no way leads into them, and each has one way out, to the world that needs it
(ℝ≥0∞ → DiscreteMeasure, [0, 1] → Coins, ℝ → Hypergeometric).

## 1. Bool (16 levels)

**Goal.** A circuit is a function, and a function on `Bool` is its truth table: two circuits are
equal when all rows agree.

**Tactics.** `rfl`, `rw`, `cases`, `<;>`, `revert` and `decide`.

**Path.** One input, read off (`rfl`). Rewriting with what is already proved (`rw`). One input,
both cases (`cases`). The `bif` rules. The truth tables of `&&` and `||` as rules (`Bool.true_and`,
`Bool.false_and`, `Bool.true_or`, `Bool.false_or`). Tests (`==`): `beq_self_eq_true`, `beq_true`, `Bool.true_beq`, `Bool.false_beq`, for the point tests of `map_apply` in DiscreteMeasure. The sum over `Bool`: `Fintype.sum_bool`, for the masses later (DiscreteMeasure 1 takes `prob_iff`, the finite form of `Prob μ`). Three times `f` (`Bool.apply_apply_apply`, with `revert`; `decide` comes with the tables of `&&` and `||`), and a quiz: which statements hold for every `f` (`revert f b; decide`); a test `f true` is `true` or `false` (`cases f true`). A quiz on `cases x <;> rfl`. Two inputs, four
cases: De Morgan (`Bool.not_and`), then `or` from `and` (`or_eq`, also from De Morgan). Boss: xor
from `and`, `or`, `not`, with its table. Lemma levels whose lemma goes into simp later show
`@[simp] theorem`; Bool 2 says what it means.

**Open.** The boss has the same proof line as De Morgan before it; it is harder on the board only.

**Training worlds (ℝ≥0∞, [0, 1], ℝ).** Their levels show the whole inventory that the world brought so
far, not only what the solution uses (`TRAINING_WORLDS` in game.js); rules come in packages (one card
for four or more new items), and the texts do not name the rule to use: the player picks it. Each stays in one number type; facts at the border of two types are given
(cards "Given"), not levels. `decide` is not in them.

## 2. ℝ≥0∞ (ENNReal, 11 levels; side world, leads to DiscreteMeasure)

**Goal.** Computing with masses: numbers in `[0, ∞]` (`ℝ≥0∞`), where taking away stops at 0 and `∞`
swallows.

**Tactics.** `rw` (with `←`), `exact`, `apply` (both introduced here, on easy statements).

**Path.** `zero_add`, `add_comm`; `add_zero` (proved); `add_assoc` with `←`; a quiz: where does `rw [add_comm]` rewrite; `one_mul`, `zero_mul`
(proved, from `mul_one`, `mul_zero`, `mul_comm`); `add_mul`, `mul_add`; taking away (`tsub_self`,
`tsub_zero`); `ENNReal.add_sub_cancel_left` with a hypothesis `a ≠ ∞` (and `top_add`, why);
`a ≤ b + a` (`le_self_add`, `exact`); `a ≤ 1 → a ≠ ∞` (`apply ne_top_of_le_ne_top`; proved: `ne_top_of_le_one`); Boss: a computation with the rules of the world; it can be done by tapping only (a rule with a
condition goes into `rw` without its argument, the condition comes as a goal of its own).

## 3. DiscreteMeasure (20 levels)

**Goal.** A distribution on `Bool`, any `μ : DiscreteMeasure Bool` with `[Prob μ]`, is two masses that
add up to 1 (`prob_bool : Prob μ ↔ μ true + μ false = 1`); one of them fixes it (`bool_ext`); a map moves each mass to its image (`map_true`). No
coin in this world: the only concrete distribution is the sure one, `pure b`.

**Tactics.** `rw` in chains (practised here), `exact` and `apply` (from ENNReal), `ext`, `simp_rw`.

**Path.** What a distribution is (`prob_iff : Prob μ ↔ ∑ a, μ a = 1`, given, the one statement about `Prob`; on `Bool` the player proves `prob_bool`), then the whole mass (`mass_total`, from `[h : Prob μ]` by `rw [prob_bool] at h`), then a quiz on `exact mass_total _`: tips at `DiscreteMeasure` and `[Prob μ]`
(`:::hint (anchor := "word:…")`, at that word of the statement); nothing at `true`, all at `false` (`zero_add`). At most one, with a theorem with its
argument (`rw [← mass_total μ]`); finite. The rest of the mass (`mass_not`). One bar is enough (`bool_ext`). The sure distribution `pure b` (`pure_true`, `pure_false`), and it is a distribution (`prob_pure`). Where
the mass goes: on a board of its own (`board := "maps"`, game.js `Fill`, drawn as a circuit), `μ`
wired into the four maps `Bool → Bool` (their pictures, as in bind), the player fills in the mass at
true of each output by the choice μ true, μ false, 1, 0 (the one at false follows); in Lean
`map_apply`, then `map_true`. A quiz: where does `rw` fail (under `fun`)? After the answer it says why
(`:::hint (anchor := "solved")`). Flipped twice with `simp_rw`. A move is a distribution (`prob_map`,
`cases f true <;> cases f false`, four goals, `simp_rw`), then `map_id` (by `bool_ext`, one line).
`map_not_true : (μ.map not) true = μ false`, `map_pure`, `cond_add_cond` (two masses behind one test).
Boss: `map_map` (two moves are one; by `ext`, `map_bool`, `cases f true`, `cond_add_cond`).

## 4. [0, 1] (Unit-Interval, 6 levels; side world, leads to Coins)

**Goal.** The world stays in `ℝ≥0∞`: the rules of the world ℝ≥0∞, now for masses of `I`, as
DiscreteMeasure had them for `μ b`. No `ℝ`, no `ENNReal.ofReal`, no subtypes. Given (cards "Given"):
`mass_I_le_one : ↑p ≤ 1`, `mass_symm : ↑(σ p) = 1 - ↑p`, `symm_twice`. Levels: masses of products,
`0`, `1` and powers (`push_cast`); `mass_finite` (`ne_top_of_le_one`);
`eq_symm_of_add` (`ENNReal.add_sub_cancel_right`); `mass_mul_div` (`mass_ne_zero`); the boss in two
levels, `add_symm_eq_one` (`add_tsub_cancel_of_le`) and `one_sub_symm` (`ENNReal.sub_sub_cancel`).
The way through `ℝ` (until 2026-12-01 six levels here) is needed only for fractions: `coin_stays`
(Multi-Stage) asks for the balance of the masses `↑(σ p) * ↑r = ↑p * ↑(σ q)` (no ℝ, no `balance`);
Hypergeometric proves `balance_of_real` (given `mass_mul_real`, `symm_real`) for its urn; `frac_step`
in Uniform brings `ofReal_eq_mass`.

**No simp.** Each level is one or two lines `rw`/`exact`; `simp` comes in at One Coin (again since
2026-12-01). The pick list for simp (`SIMP_PICK` in game.js, `simp? only`, unused picks refused) stays
in the code, switched off. The switch "Types at the arrows" is gone.

**Normal form.** In Multi-Stage Experiments and Uniform the game rewrites after each line `ENNReal.ofReal ↑p`
back to the mass `↑p` (`try (repeat rw [← mass_eq_ofReal])`, `NORM_WORLDS` in game.js; `-norm` in
`uses` switches it off). `ENNReal.ofReal` stays only in front of a computation in `ℝ`.

## 5. Coins (19 levels)

**Goal.** The coin: its two masses, every distribution on `Bool` is a coin (`eq_coin`), a flipped coin
is the coin `σ p`. Then several coins: a circuit with a coin at each input is a `do` block; along a
row the masses multiply, over the rows they add (`bind_true`): both `true` is `coin (p * q)`.

**Tactics.** `apply bool_ext`, `simp` (the game's, new here), `ring` (new here, on `a * b + b * a = 2 * a * b`).

**Path.** The masses of the coin (the first board with a coin), `coin_total` (with `add_symm_eq_one`
from ENNReal), a coin is a distribution (`prob_coin`), `eq_coin`, `coin_one`, surely `false` on the board, `coin_not` on the board. One draw,
used twice (`bind_pure`). `do` is `bind`; `bind_true`, with a board of its own (`board := "bind"`):
`coin p`, then four second coins (T: a, F: b, fixed), the player fills in a and b in
`p · a + (1 − p) · b`, the mass at true. Two draws are a distribution (`prob_bind`, with the new
rule `add_add_add_comm`). The simplifier on a board and its quiz. A move is a `do`
block (`map_eq_pure_bind`), and on the board `(do let x ← coin p; pure (!x)) = coin (σ p)`.
`coin_and`. The same product twice (`ring`). Boss: exactly one `true`, its mass computed.

## 6. Multi-Stage Experiments (26 levels)

**Goal.** A circuit is rebuilt, not computed: laws between moves and draws, and a coin that is not
used. Then two-stage experiments: which coin is thrown second depends on the first; the mass of the
result is the sum over the two ways, `p · q + (1 − p) · r` (total probability).

**Tactics.** `congr` (new here); `cases f true <;> cases f false` for the laws; `simp_rw` under bound names;
`rw [bind_true]`, then `simp`: the standard computation of the game.

**Path.** First the laws (levels 1–14, before the world *Laws of `do`*): flipped twice, by `map_map`.
Each law (`pure_bind`, `bind_assoc`, `bind_map_left`, `map_bind`, `coin_unused`; `map_eq_pure_bind`
is in Coins), proved on `Bool` and then used on a board, in one line. `eq_symm_of_add`, at least one
`true`. Then the stages (levels 15–26, before the world of this name): the `bind` gate without coins,
waiting coins on the board, the same in general at `true` and at `false`, a distribution that stays, the same with a balance of the masses `↑(σ p) * ↑r = ↑p * ↑(σ q)` in `ℝ≥0∞` (`coin_stays`; no `ℝ`),
forgetting. Boss: three tries.

**Open.** Long; the two halves meet only through the laws. The boss has the same proof as *A chain*.

## 7. Counting (12 levels)

**Goal.** `binom p n` is the number of `true` among `n` coins, built one coin at a time; and
counts add: `B(n, p)` and `B(m, p)` give `B(n + m, p)`.

**Tactics.** `simp_rw` with `pure_bind`, `bind_assoc`; `induction'`.

**Path.** `toNat`. `binom_zero`, `binom_succ`. Two and three coins (with `pure_bind`, `bind_assoc`
from Multi-Stage Experiments; the levels that brought them and `add_zero`, `add_assoc` are gone since 2026-11-28) are `binom p 2`, `binom p 3`; a
quiz on which circuits are `binom`. The majority, counted (`majority_count`: at least two of three
`true`s, by `toNat` or by `&&` and `||`; `cases x <;> cases y <;> cases z <;> rfl`). The majority of
three, then one `simp_rw [map_bind, …, majority_count]` (until 2026-12-01 with `congr`, which in Lean
v4.36 computes the measures and runs out of time). A first induction with a one-line step:
a coin that never shows `true` (`binom_never`). The coin at the other end (`binom_succ'`). Boss:
`binom_add`.

**Open.** One level with a gap.

## 8. Conditioning (8 levels; on sets and finite spaces)

**Goal.** `cond μ A`, `μ` conditioned on an event `A : Set α`: `(if a ∈ A then μ a else 0) / μ.prob A`,
with `μ.prob A = ∑' a, if a ∈ A then μ a else 0` (`prob_def`; on a `Fintype` a finite sum,
`prob_fintype`). Boss: Bayes on the two-stage tree.

**Path.** The definition (`cond_apply`); outside the event (`ite_eq_right`); `cond μ univ = μ`
(`prob_univ`); again a distribution on a finite space (`ENNReal.sum_div`, `ENNReal.div_self`); the
product rule; the tree, `(tree p q r).prob {z | z.2 = true}` as four summands (`Fintype.sum_prod_type`,
`simp` decides membership); von Neumann on `{z | z.1 ≠ z.2}`; Bayes. The game's simp knows
`Set.mem_ofPred_eq`, `reduceIte` and a few Bool facts from here on; the rules' context opens
`Classical` for `if a ∈ A`. Memoryless (`cond (geom p) {j | n ≤ j}`, Geometric 11) and rejection
(`cond (unif (k + m + 1)) {i | i ≤ k + m}`, Uniform 7) use it.

## 9. Sequences (7 levels)

**Goal.** `n` throws are a list. Its mass depends only on its numbers of `true` and `false`
(`seq_mass`), and `binom p n` is the number of `true` in it (`binom_eq_count`).

**Tactics.** `induction'` over a list, `cases y`, `ring`.

**Path.** One throw as a list. The mass of `[true, false]` (a gap). Counting `true`, counting
`false`. The empty list. One more in front (`mass_cons`). The mass of a list (`seq_mass`). Boss:
`binom_eq_count`.

**Open.** `seq_mass` is the summit of the new levels, the boss is another statement; both stand.
The number of lists with `k` times `true` (`n.choose k`) is said in a text, not proved.

## 10. Binomial (14 levels)

**Goal.** The masses of `B(n, p)`: `binom p n k = n.choose k · p^k · (1 − p)^(n − k)`, from "one
coin more" (Pascal's rule for masses).

**Tactics.** `induction'` (also `generalizing`), long `rw` chains, `ring`, `constructor`.

**Path.** Tools (`coin_bind_apply`, `pure_self`, no throw, shift). The two recursions of the masses.
The edges. Pascal's triangle. Boss: the formula. Encore: `binom_symm`.

**Open.** It opens with tool levels before the question is posed.

## 11. Geometric (10 levels)

**Goal.** Waiting for the first `true`: mass `(1 − p)^k · p` at `k`, no memory, total mass 1; and
the `do` block that waits (`geom_first`).

**Tactics.** `rw [bind_true]` and `simp`, `induction'`, `ring`, sums of series (`tsum`).

**Path.** From the waiting coin: the first `true` at the second throw, at the third (gaps for the
masses). Then `geom_zero`, `geom_succ` with gaps: the player says the definition. Three tries are
`geom p 0 + geom p 1 + geom p 2`. The formula and no memory, with gaps. The series and the total
mass. Boss: `geom_first`.

**Open.** No board.

## 12. Thinning (9 levels)

**Goal.** Keeping each `true` only with probability `q` keeps the family: a coin stays a coin, a
geometric stays geometric, a binomial stays binomial (`binom_thin`).

**Tactics.** Everything so far, together; `bind_comm`.

**Open.** Clear; the place where both ways (*Counting*, *Multi-Stage Experiments*) meet.

## 13. ℝ (Real Numbers, 10 levels; side world, leads to Hypergeometric)

Packages: ℝ≥0∞ 1 (`zero_add`, `add_comm`, `add_assoc`, `mul_one`, `mul_zero`, `mul_comm`, `add_mul`,
`mul_add`), ℝ≥0∞ 7 (taking away: `tsub_self`, `tsub_zero`, `ENNReal.add_sub_cancel_left/right`,
`add_tsub_cancel_of_le`, `ENNReal.sub_sub_cancel`), ℝ≥0∞ 9 (`le_self_add`, `top_add`, `add_top`,
`ne_top_of_le_ne_top`, `ENNReal.one_ne_top`), ℝ 2 (`ENNReal.ofReal_add/mul/sub/one/zero/le_ofReal`,
`mul_nonneg`, `add_nonneg`). ℝ 6: quiz, which statements `ring` proves.

**Goal.** Numbers taken from `[0, ∞]` to `ℝ`, computed there, and back. No probability. `ℝ` is
needed only for fractions: in *Hypergeometric* (`balance_of_real`) and in *Uniform* (`frac_step`).

**Tactics.** `ring` (from Coins), `congr 1` (from Multi-Stage Experiments), `linarith`, `field_simp`
(both new here).

**Path.** `ring` in `ℝ`. The way from `ℝ≥0∞`: `ENNReal.ofReal_add`, `ofReal_mul`, `ofReal_sub` (with
`mul_nonneg`, `add_nonneg`), one level with `congr 1`. A quiz: which statements `ring` proves. With a
hypothesis (`rw [h]; ring`), two hypotheses (`linarith`, a gap). Fractions: shares add up to one
(`field_simp`), and a balance solved for `p` (a gap: `p = r / (r + 1 − q)`).

## 14. Hypergeometric (13 levels)

**Goal.** Drawing without putting back: each draw is a waiting coin whose chance is the share of
white balls left. And still the second ball is white as often as the first.

**Tactics.** `simp` with lemmas given by hand, `induction'` with `generalizing`, `field_simp`,
`apply coin_stays`, `rw [← h]; ring`.

**Path.** `hyper_zero`; `hyper_succ` with gaps for the urn after a white ball. One draw, white and
black. One of each: the first mass with both colours, as a gap. The edges: only black, only white,
all balls. The share of black (`frac_real`, `field_simp`). Put back: the second ball as the first
(`apply coin_stays`), and two colours (`rw [← h]; ring`, a gap). The balance from `ℝ`
(`balance_of_real`, with `mass_mul_real`, `symm_real` given). Boss: the second ball, not put back
(`apply coin_stays`, `apply balance_of_real`, then in `ℝ`).

**Open.** No board. The general mass (with binomial coefficients) is not there.

## 15. Uniform (7 levels; after Hypergeometric)

**Goal.** `unif n`, a ticket out of `0, …, n`, built as the tickets come in: ticket `n + 1` is taken
with chance `frac 1 (n + 1)`, else `unif n` stays (`unif_zero`, `unif_succ`). Boss: every ticket has
the same chance, `unif (k + m) k = frac 1 (k + m)` (`unif_apply`).

**Path.** `unif 0 0 = 1`; the two ways of a new ticket (`unif_succ_apply`); nothing above `n`
(`unif_above`, as `binom_above`); the newest ticket (`unif_top`, `cases n`); not taken, then taken
(`frac_step`, in `ℝ` with `field_simp`; `ofReal_eq_mass` given); boss by induction on the tickets after `k` (`pure_below`).
Encore: rejection, `cond (unif (k + m + 1)) (· ≤ k + m) k = unif (k + m) k` (rules `unif_tail`,
`symm_frac_ne_zero`, `mass_mul_div`).

**Open.** A board; a die (`unif 5`, shifted by one).

## Across the worlds

**Bosses.** Every world ends with its boss, and no boss has a tip.

**Tips are minimal.** The text of a proof is what 💡 shows, so it names the idea, a new rule with
its statement, or a new tactic and what it does: never the sequence of tactics, and never the
answer to a gap. No level has a folded *Tip* line any more (before: 29, and 113 of 129 before
that). A tactic is written with its arguments only in the level that introduces it.
A new tactic with a tip of its own shows only that tip, not the card of the tactic.

**One step more.** This is a learning game: one step more is good. A rule given only for
convenience is better shown as what it means, with the handy form proved by the player as a lemma
(`map_apply` as the image measure, `∑ a with f a = b, μ a`; `map_bool`, written out on `Bool`, is
yours). Where `rfl` would skip the rewriting to be learnt, the level takes it away (`-rfl` in `uses`).

**Proved before used.** As far as possible, a rule is proved by the player before it is in the
inventory: the truth tables of `&&` and `||` and De Morgan in Bool, `add_zero` in DiscreteMeasure (from
`add_comm` and `zero_add`), `one_mul` and `zero_mul` in Two Coins, the laws `pure_bind` and
`bind_assoc` in Laws of `do` (on `Bool`, then for every type). Given are only the basic rules of
computing (`zero_add`, `mul_one`, `mul_zero`, `mul_comm`, `add_mul`, …) and Mathlib's tools.

**The game's simp.** `simp` is `simp only` with the simp-marked rules that the player has: proved
or given, nothing else. A lemma level whose lemma later goes into simp shows `@[simp] theorem`.

**Several solutions.** Every level lists its natural solutions (several `:::solution`, 2–4): a
theorem or tactic is shown and allowed in a level only when one of them uses it.

**Tactics per world.** A world has the tactics that its levels use (their solutions and quizzes,
written into `uses` by `tests/uses.py`), as far as earned; `rfl`, `exact`, `rw`, `cases` and `ring`
stay in every world once earned. So `field_simp` is there only in ℝ, Hypergeometric and Uniform, `revert` and
`decide` only in Bool, Multi-Stage Experiments and Counting (not in the number worlds).

**Questions.** Levels with a gap in the statement, only in Lean levels (on a board the answer can be read
off the board): Bool 6, DiscreteMeasure 7, One Coin 6, Two Coins 1, Laws of `do` 5, Counting 1, Balance 3, Sequences 1, Binomial 2, Geometric 6, Thinning 2, Hypergeometric 6. Five quizzes.

**Tactics: three meetings.** A tactic is introduced (its text says what it does), practised in its world,
and used again in a later world. `python3 tests/tactics.py` counts, from the solutions, the levels
and worlds of each tactic, and fails when one occurs in fewer than three levels or in one world only.
Its table (world names of 2026-11-22: *Balance* is now ℝ, *One Coin*/*Two Coins* are Coins,
*Laws of `do`* is the first half of Multi-Stage Experiments):

| tactic | introduced | levels, by world | weak point |
|---|---|---|---|
| `rfl`, `rw`, `cases`, `<;>` | Bool | everywhere | none |
| `constructor` | Binomial | Binomial 1 | two levels, far from the others |
| `exact` | ℝ≥0∞ | DiscreteMeasure 3, Multi-Stage Experiments 1, Balance 1, Thinning 1 | none; a theorem with its argument only twice |
| `apply` | ℝ≥0∞ | One Coin 4, Hypergeometric 2, five worlds 1 each | mostly `bool_ext`; now also `balance`, `coin_stays` twice |
| `ext` | DiscreteMeasure | Laws of `do` 6, DiscreteMeasure 2, Counting 2, three worlds 1 | none |
| `revert`, `decide` | Bool | Bool 2, Multi-Stage Experiments 3, Counting 1 | not in the number worlds |
| `simp_rw` | DiscreteMeasure | Laws of `do` 4, DiscreteMeasure 3, Two Coins 1 | used on to the end; `simp only` is not given (it would do the same) |
| `simp` | Two Coins | 31 levels in 9 worlds | none |
| `congr` | Multi-Stage Experiments | Multi-Stage Experiments 2, ℝ 1, Thinning 1 | none |
| `ring` | Coins | 14 levels in 6 worlds | none |
| `induction'` | Counting | 15 levels in 6 worlds | none |
| `linear_combination` | Balance | Balance 3, Hypergeometric 1 | one world after its own; none other follows *Balance* |
| `field_simp` | Balance | Balance 2, Hypergeometric 2 | the same |

When which of the three that rewrite: the inventory says it at each (`rw`: not under bound names;
`simp_rw`: there, in the order given; `simp`: computing).

## What was done (2026-11-22)

1. Fading tips, and no tip in a boss.
2. Bosses: *DiscreteMeasure* `map_pure`; `eq_coin` before the boss in *One Coin*; `binom_add` the boss of
   *Counting*; *Building with Coins* split into *Two Coins* (boss: exactly one `true`) and
   *Laws of `do`* (boss: at least one `true`).
3. Gaps for the masses in *Multi-Stage Experiments*, *Geometric*, *Hypergeometric*.
4. *Geometric* from the waiting coin; *Hypergeometric* with one draw, one of each, and the boss
   *the second ball*.
5. A first, easy induction in *Counting* (`binom_never`); in *DiscreteMeasure* a quiz and a level for
   `cases f true`; a board for `map_map` in *Laws of `do`*.
6. *Sequences*: the mass of a list (`mass_cons`, `seq_mass`). *Real Numbers* is called *Balance*
   and is used by the boss of *Hypergeometric*.

Then, for the tactics that occurred too seldom:

7. *Balance*: two hypotheses for `linear_combination`; `field_simp` introduced here, on shares, and
   used for "which coin is in balance?"; the lemma `balance`, used by `apply` in the boss.
8. *Hypergeometric*: put back (`apply coin_stays`), two colours (`rw [← h]; ring`).
9. `constructor` introduced in *Binomial* 2, where `∧` is first needed; `exact` introduced on
   `mass_le_one` (`exact le_self_add`).
10. *DiscreteMeasure*: a quiz, where `rw` fails. `tests/tactics.py`: three meetings.
