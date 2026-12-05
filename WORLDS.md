# The worlds: what each one is for (state of 2026-12-05)

*Since 2026-12-04 the game runs on plain `Measure` (unbundled, as Mathlib's PR #34138): `P : Measure
Bool` with `[IsProbabilityMeasure P]`, masses `P {b}`, `dirac` for `pure`, `do_rand` blocks, Mathlib's
names for the laws (`dirac_bind`, `bind_bind`, `bind_dirac`, `map_dirac`, `bind_map`,
`bind_dirac_eq_map`), and Bernoulli trials `Ber p` for the coins (rules `Ber_true`, …; the world
Coins is Bernoulli). The descriptions below still use the old names in places.*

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
their levels; "open" is what is left. 9 worlds.

**The first version (since 2026-12-04)** goes up to Binomial. Conditioning and the worlds after
Binomial (Geometric, Thinning, ℝ, Hypergeometric, Uniform) are in the branch `later-worlds`, with
their sections of this file, for later. Remarks below on these worlds ("Across the worlds") refer
to that branch.

**Order and map.** Bool, ℝ≥0∞, Discrete, [0, 1], Bernoulli, Multi-Stage Experiments, Counting,
Binomial, Sequences (then the Lexicon). On the map (`PREDS`, `COLUMN` in game.js) the number worlds
ℝ≥0∞ and [0, 1] are side worlds: no way leads into them, and each has one way out, to the world that
needs it (ℝ≥0∞ → Discrete, [0, 1] → Bernoulli).

## 1. Bool (17 levels)

**Goal.** A circuit is a function, and a function on `Bool` is its truth table: two circuits are
equal when all rows agree.

**Tactics.** `rfl`, `rw`, `cases`, `<;>`, `revert` and `decide`.

**Path.** One input, read off (`rfl`). Rewriting with what is already proved (`rw`). One input,
both cases (`cases`). The `bif` rules. The truth tables of `&&` and `||` as rules (`Bool.true_and`,
`Bool.false_and`, `Bool.true_or`, `Bool.false_or`). Tests (`==`): `beq_self_eq_true`, `beq_true`, `Bool.true_beq`, `Bool.false_beq`, for the point tests of `map_apply` in DiscreteMeasure. The sum over `Bool`: `Fintype.sum_bool`, for the masses later (DiscreteMeasure 1 takes `prob_iff`, the finite form of `Prob P`). Three times `f` (`Bool.apply_apply_apply`, with `revert`; `decide` comes with the tables of `&&` and `||`), and a quiz: which statements hold for every `f` (`revert f b; decide`); a test `f true` is `true` or `false` (`cases f true`). A quiz on `cases x <;> rfl`. Two inputs, four
cases: De Morgan (`Bool.not_and`), then `or` from `and` (`or_eq`, also from De Morgan). Boss: xor
from `and`, `or`, `not`, with its table. Lemma levels whose lemma goes into simp later show
`@[simp] theorem`; Bool 2 says what it means.

**Open.** The boss has the same proof line as De Morgan before it; it is harder on the board only.

**Training worlds (ℝ≥0∞, [0, 1], ℝ).** Their levels show the whole inventory that the world brought so
far, not only what the solution uses (`TRAINING_WORLDS` in game.js); rules come in packages (one card
for four or more new items), and the texts do not name the rule to use: the player picks it. Each stays in one number type; facts at the border of two types are given
(cards "Given"), not levels. `decide` is not in them.

## 2. ℝ≥0∞ (ENNReal, 11 levels; side world, leads to Discrete)

**Goal.** Computing with masses: numbers in `[0, ∞]` (`ℝ≥0∞`), where taking away stops at 0 and `∞`
swallows.

**Tactics.** `rw` (with `←`), `exact`, `apply` (both introduced here, on easy statements).

**Path.** `zero_add`, `add_comm`; `add_zero` (proved); `add_assoc` with `←`; a quiz: where does `rw [add_comm]` rewrite; `one_mul`, `zero_mul`
(proved, from `mul_one`, `mul_zero`, `mul_comm`); `add_mul`, `mul_add`; taking away (`tsub_self`,
`tsub_zero`); `ENNReal.add_sub_cancel_left` with a hypothesis `a ≠ ∞` (and `top_add`, why);
`a ≤ b + a` (`le_self_add`, `exact`); `a ≤ 1 → a ≠ ∞` (`apply ne_top_of_le_ne_top`; proved: `ne_top_of_le_one`); Boss: a computation with the rules of the world; it can be done by tapping only (a rule with a
condition goes into `rw` without its argument, the condition comes as a goal of its own).

## 3. Discrete (formerly DiscreteMeasure, 20 levels)

**Goal.** A distribution on `Bool`, any `P : DiscreteMeasure Bool` with `[Prob P]`, is two masses that
add up to 1 (`prob_bool : Prob P ↔ P true + P false = 1`); one of them fixes it (`bool_ext`); a map moves each mass to its image (`map_true`). No
coin in this world: the only concrete distribution is the sure one, `pure b`.

**Tactics.** `rw` in chains (practised here), `exact` and `apply` (from ENNReal), `ext`, `simp_rw`.

**Path.** What a distribution is (`prob_iff : Prob P ↔ ∑ a, P a = 1`, given, the one statement about `Prob`; on `Bool` the player proves `prob_bool`), then the whole mass (`mass_total`, from `[h : Prob P]` by `rw [prob_bool] at h`), then a quiz on `exact mass_total _`: tips at `DiscreteMeasure` and `[Prob P]`
(`:::hint (anchor := "word:…")`, at that word of the statement); nothing at `true`, all at `false` (`zero_add`). At most one, with a theorem with its
argument (`rw [← mass_total P]`); finite. The rest of the mass (`mass_not`). One bar is enough (`bool_ext`). The sure distribution `pure b` (`pure_true`, `pure_false`), and it is a distribution (`prob_pure`). Where
the mass goes: on a board of its own (`board := "maps"`, game.js `Fill`, drawn as a circuit), `P`
wired into the four maps `Bool → Bool` (their pictures, as in bind), the player fills in the mass at
true of each output by the choice P true, P false, 1, 0 (the one at false follows); in Lean
`map_apply`, then `map_true`. A quiz: where does `rw` fail (under `fun`)? After the answer it says why
(`:::hint (anchor := "solved")`). Flipped twice with `simp_rw`. A move is a distribution (`prob_map`,
`cases f true <;> cases f false`, four goals, `simp_rw`), then `map_id` (by `bool_ext`, one line).
`map_not_true : (P.map not) true = P false`, `map_pure`, `cond_add_cond` (two masses behind one test).
Boss: `map_map` (two moves are one; by `ext`, `map_bool`, `cases f true`, `cond_add_cond`).

## 4. [0, 1] (Unit-Interval, 7 levels; side world, leads to Bernoulli)

**Goal.** The world stays in `ℝ≥0∞`: the rules of the world ℝ≥0∞, now for masses of `I`, as
DiscreteMeasure had them for `P b`. No `ℝ`, no `ENNReal.ofReal`, no subtypes. Given (cards "Given"):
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

## 5. Bernoulli (formerly Coins, 20 levels)

**Goal.** The Bernoulli trial: its two masses, every distribution on `Bool` is one (`eq_Ber`), a
flipped one is `Ber (σ p)`. Then several draws: a circuit with a trial at each input is a `do_rand`
block; along a row the masses multiply, over the rows they add (`bind_true`): both `true` is
`Ber (p * q)`.

**Tactics.** `apply bool_ext`, `simp` (the game's, new here), `ring` (new here, on `a * b + b * a = 2 * a * b`).

**Path** (order of 2026-12-05: moves, then `do_rand` = `bind`, then moves as `do_rand` blocks, then
circuits of several draws). The masses (the first board with a trial), `Ber_total` and `prob_Ber`,
`eq_Ber`, `Ber_one`. Moves: `Ber_not` on the board, surely `false` on the board, flipped twice
(`map_map`). `do_rand` is `bind` (`rfl`); `bind_true`, with a board of its own (`board := "bind"`):
`Ber p`, then four second trials (T, F fixed); each experiment is connected with its result (p, p²,
2p − p², 1 − p) from cards below. Two draws are a distribution (`prob_bind`, with the new rule
`add_add_add_comm`). `bind_dirac`, proved on `Bool` (draw and give back). A move is a `do_rand`
block (`bind_dirac_eq_map`), and on the board `(do_rand let x ← Ber p; dirac (!x)) = Ber (σ p)`.
One draw, used twice (`x && x`, with `bind_dirac`). At least one `true`; the simplifier and its
quiz. `Ber_and`. The same product twice (`ring`). Boss: exactly one `true`, its mass computed.

## 6. Multi-Stage Experiments (25 levels)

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

## 8. Binomial (14 levels)

**Goal.** The masses of `B(n, p)`: `binom p n k = n.choose k · p^k · (1 − p)^(n − k)`, from "one
coin more" (Pascal's rule for masses).

**Tactics.** `induction'` (also `generalizing`), long `rw` chains, `ring`, `constructor`.

**Path.** Tools (`coin_bind_apply`, `pure_self`, no throw, shift). The two recursions of the masses.
The edges. Pascal's triangle. Boss: the formula. Encore: `binom_symm`.

**Open.** It opens with tool levels before the question is posed.

## 9. Sequences (the last world) (7 levels)

**Goal.** `n` throws are a list. Its mass depends only on its numbers of `true` and `false`
(`seq_mass`), and `binom p n` is the number of `true` in it (`binom_eq_count`).

**Tactics.** `induction'` over a list, `cases y`, `ring`.

**Path.** One throw as a list. The mass of `[true, false]` (a gap). Counting `true`, counting
`false`. The empty list. One more in front (`mass_cons`). The mass of a list (`seq_mass`). Boss:
`binom_eq_count`.

**Open.** `seq_mass` is the summit of the new levels, the boss is another statement; both stand.
The number of lists with `k` times `true` (`n.choose k`) is said in a text, not proved.

## 8. Binomial (14 levels)

**Goal.** The masses of `B(n, p)`: `binom p n k = n.choose k · p^k · (1 − p)^(n − k)`, from "one
coin more" (Pascal's rule for masses).

**Tactics.** `induction'` (also `generalizing`), long `rw` chains, `ring`, `constructor`.

**Path.** Tools (`coin_bind_apply`, `pure_self`, no throw, shift). The two recursions of the masses.
The edges. Pascal's triangle. Boss: the formula. Encore: `binom_symm`.

**Open.** It opens with tool levels before the question is posed.

## Across the worlds

**Bosses.** Every world ends with its boss, and no boss has a tip.

**Tips are minimal.** The text of a proof is what 💡 shows, so it names the idea, a new rule with
its statement, or a new tactic and what it does: never the sequence of tactics, and never the
answer to a gap. No level has a folded *Tip* line any more (before: 29, and 113 of 129 before
that). A tactic is written with its arguments only in the level that introduces it.
A new tactic with a tip of its own shows only that tip, not the card of the tactic.

**One step more.** This is a learning game: one step more is good. A rule given only for
convenience is better shown as what it means, with the handy form proved by the player as a lemma
(`map_apply` as the image measure, `∑ a with f a = b, P a`; `map_bool`, written out on `Bool`, is
yours). Where `rfl` would skip the rewriting to be learnt, the level takes it away (`-rfl` in `uses`).

**Proved before used.** As far as possible, a rule is proved by the player before it is in the
inventory: the truth tables of `&&` and `||` and De Morgan in Bool, `add_zero` (from `add_comm` and
`zero_add`), `one_mul` and `zero_mul` in ℝ≥0∞, the laws `dirac_bind` and `bind_bind` in Multi-Stage
Experiments (on `Bool`, then for every type). Given are only the basic rules of
computing (`zero_add`, `mul_one`, `mul_zero`, `mul_comm`, `add_mul`, …) and Mathlib's tools.

**The game's simp.** `simp` is `simp only` with the simp-marked rules that the player has: proved
or given, nothing else. A lemma level whose lemma later goes into simp shows `@[simp] theorem`.

**Several solutions.** Every level lists its natural solutions (several `:::solution`, 2–4): a
theorem or tactic is shown and allowed in a level only when one of them uses it.

**Tactics per world.** A world has the tactics that its levels use (their solutions and quizzes,
written into `uses` by `tests/uses.py`), as far as earned; `rfl`, `exact`, `rw`, `cases` and `ring`
stay in every world once earned. So `revert` and `decide` are there only in Bool and Multi-Stage
Experiments (not in the number worlds).

**Questions.** Levels with a gap in the statement, only in Lean levels (on a board the answer can be read
off the board): Bool 6, ℝ≥0∞ 4, Discrete 12, Bernoulli 5, Multi-Stage Experiments 6, Counting 1, Binomial 2,
Sequences 1. Six quizzes: Bool 2, ℝ≥0∞, Discrete, Bernoulli and Counting 1 each.

**Tactics: three meetings.** A tactic is introduced (its text says what it does), practised in its world,
and used again in a later world. `python3 tests/tactics.py` counts, from the solutions, the levels
and worlds of each tactic, and fails when one occurs in fewer than three levels or in one world only.
Its table (2026-12-05; the first solution of each level counted):

| tactic | levels | levels, by world |
|---|---|---|
| `rfl` | 22 | Bool 11, Discrete 1, Bernoulli 1, Multi-Stage Experiments 2, Counting 6, Sequences 1 |
| `rw` | 94 | Bool 3, ℝ≥0∞ 10, Discrete 16, [0, 1] 6, Bernoulli 13, Multi-Stage Experiments 19, Counting 7, Binomial 13, Sequences 7 |
| `cases` | 26 | Bool 10, Discrete 9, Bernoulli 1, Multi-Stage Experiments 3, Counting 2, Sequences 1 |
| `exact` | 15 | ℝ≥0∞ 3, Discrete 6, [0, 1] 2, Bernoulli 3, Multi-Stage Experiments 1 |
| `apply` | 15 | ℝ≥0∞ 1, Discrete 5, [0, 1] 1, Bernoulli 4, Multi-Stage Experiments 4 |
| `constructor` | 10 | Bool 4, ℝ≥0∞ 1, Discrete 1, Multi-Stage Experiments 1, Binomial 2, Sequences 1 |
| `ext` | 8 | Discrete 1, Bernoulli 1, Multi-Stage Experiments 5, Counting 1 |
| `revert` | 3 | Bool 2, Multi-Stage Experiments 1 |
| `decide` | 3 | Bool 2, Multi-Stage Experiments 1 |
| `simp_rw` | 19 | Discrete 2, Bernoulli 3, Multi-Stage Experiments 7, Counting 5, Sequences 2 |
| `simp` | 24 | Discrete 2, Bernoulli 5, Multi-Stage Experiments 14, Counting 1, Binomial 2 |
| `push_cast` | 2 | [0, 1] 1, Bernoulli 1 | (thin: also in Binomial, in its other solutions)
| `congr` | 3 | Multi-Stage Experiments 2, Counting 1 |
| `ring` | 8 | Bernoulli 2, Multi-Stage Experiments 1, Binomial 3, Sequences 2 |
| `induction'` | 9 | Counting 3, Binomial 4, Sequences 2 |

When which of the three that rewrite: the inventory says it at each (`rw`: not under bound names;
`simp_rw`: there, in the order given; `simp`: computing).
