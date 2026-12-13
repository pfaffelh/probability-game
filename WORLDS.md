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
their levels; "open" is what is left. 8 worlds.

**The first version (since 2026-12-04)** goes up to Binomial. Conditioning and the worlds after
Binomial (Geometric, Thinning, ℝ, Hypergeometric, Uniform) are in the branch `later-worlds`, with
their sections of this file, for later. Remarks below on these worlds ("Across the worlds") refer
to that branch.

**Order and map.** Bool, ℝ≥0∞, Discrete, [0, 1], Bernoulli, Binomial, Multi-Stage Experiments,
Hypergeometric (then the Lexicon; since 2026-12-07: Several Trials, Counting and Sequences are
gone, their levels are in Discrete, Bernoulli and Binomial). 8 worlds. Since 2026-12-07 Multi-Stage
Experiments hangs directly on Bernoulli and Hypergeometric on Multi-Stage Experiments (both in the
third column, after Binomial in the file order): neither needs Binomial, and drawing without putting
back is a multi-stage experiment (each draw depends on the ones before; Hypergeometric 11 and 14 use
`Ber_stays`). Binomial follows Bernoulli in the left column. On the map (`PREDS`, `COLUMN` in game.js) the number worlds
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

## 3. Discrete (formerly DiscreteMeasure, 25 levels; with the trials of Several Trials since 2026-12-07)

**Goal.** A distribution on `Bool`, any `P : DiscreteMeasure Bool` with `[Prob P]`, is two masses that
add up to 1 (`mass_total : P true + P false = 1`, from `prob_iff`); one of them fixes it (`bool_ext`); a map moves each mass to its image (`map_bool`). No
coin in this world: the only concrete distribution is the sure one, `pure b`.

**Tactics.** `rw` in chains (practised here), `exact` and `apply` (from ENNReal), `ext`, `simp_rw`.

**Path.** What a distribution is: the whole mass (`mass_total`, from `[h : Prob P]` by `rw [prob_iff, Fintype.sum_bool] at h`; `prob_iff : Prob P ↔ ∑ a, P a = 1` is given, the one statement about `Prob`; `prob_bool` is gone since 2026-12-07, the user), then a quiz on `exact mass_total _`: tips at `DiscreteMeasure` and `[Prob P]`
(`:::hint (anchor := "word:…")`, at that word of the statement). (Nothing at `true`, all at `false`, was cut on 2026-12-07.) At most one, with a theorem with its
argument (`rw [← mass_total P]`); finite. The rest of the mass (`mass_not`). One bar is enough (`bool_ext`). The sure distribution `pure b` (`pure_true`, `pure_false`); at its point it has mass one (`dirac_self`, on `Bool`, unlocked for every type; since 2026-12-07, before Binomial 6). (That it is a distribution, `prob_dirac`, was cut on 2026-12-07, as was `prob_map`: nothing used them.) Where
the mass goes: on a board of its own (`board := "maps"`, game.js `Fill`, drawn as a circuit), `P`
wired into the four maps `Bool → Bool` (their pictures, as in bind), the player fills in the mass at
true of each output by the choice P true, P false, 1, 0 (the one at false follows); in Lean
`map_apply`, as `map_bool` (`map_true`, its case at `true`, was cut on 2026-12-07: `map_bool` always does it). A quiz: where does `rw` fail (under `fun`)? After the answer it says why
(`:::hint (anchor := "solved")`). Flipped twice with `simp_rw`, then `map_id` (by `bool_ext`, one line).
`map_not_true : (P.map not) true = P false`, `map_pure`, `cond_add_cond` (two masses behind one test).
Two moves are one (`map_map`, the boss until 2026-12-07).

**Trials one after the other** (from Several Trials, 2026-12-07; all for any `P`, no `Ber`: the
coins come in Bernoulli, but the boards show `Ber p`). `do_rand` is `bind` (a board with a waiting trial, from Multi-Stage since 2026-12-07; `rfl` in Lean); two ways to true (`bind_true`, a
board where each experiment is connected with its result); `bind_dirac`; a move is a `do_rand`
block (`bind_dirac_eq_map`); the same product twice (`ring`);
the laws `dirac_bind`, `bind_map`, `map_bind`. Boss: `bind_bind`, a draw after a two-stage draw (probability measures, so that `bool_ext` works).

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

## 5. Bernoulli (9 levels; with the trials of `Ber` and the start of Counting since 2026-12-07)

**Goal.** The Bernoulli trial: its two masses, every distribution on `Bool` is one (`eq_Ber`). Then
independent trials of `Ber`, and the `true` among them counted with `Bool.toNat`.

**Tactics.** `simp` (the game's; it also computes with numbers: `Nat.reduceAdd`, `Nat.reduceBEq`),
`ring`, `simp_rw`.

**Path.** The masses (the first board with a trial), `Ber_total` and `prob_Ber`, `eq_Ber`,
Trials: `Ber_unused`; the majority of three. Counting: `toNat`; `Ber_bind_apply` (a draw that starts with `Ber p`, at any
point). Boss: two coins `Ber p`, `Ber q`, counted: the mass of exactly one `true`. (Until 2026-12-07
also: `Ber_not` on the board, surely `false`, flipped twice, at least one `true`, the simplifier's
quiz, one `Ber p` too many, surely zero, and the boss exactly one `true` without counting; cut by
the user, nothing built on them. Cut 2026-12-08: `Ber_one`, given in Hypergeometric 6 now beside
`Ber_zero`, and `Ber_and`, used nowhere.)

## 6. Multi-Stage Experiments (gone since 2026-12-10, the user: its balance that stays, `Ber_stays`, is Bernoulli 6; the map is Bernoulli → Binomial → Hypergeometric)

**Goal.** A second stage that depends on the first: which trial comes second depends on what the
first showed. Total probability; chains that keep a distribution or forget their start. *Binomial*
does not need it.

**Path.** The `bind` gate on `Bool` (xor: `x` chooses one of four maps for `y`); only after true (the board with a waiting trial is
Discrete 17 since 2026-12-07); one more try; a `Ber` that remembers;
flip and flip back; one step forward; a distribution that stays; a balance that stays (`Ber_stays`,
which Hypergeometric needs); a chain that forgets. Boss: three tries.

## 7. Binomial (15 levels; with Sequences since 2026-12-07; the definition of `binomial` opens it, since 2026-12-06)

**Goal.** `binomial p n`, the number of `true` among `n` trials, built one trial at a time; counts add
(`binomial_add`); its masses: `binomial p n k = n.choose k · p^k · (1 − p)^(n − k)` (`binomial_formula`), from
"one trial more" (Pascal's rule for masses). The main way ends with the formula.

**Tactics.** `induction'` (also `generalizing`), long `rw` chains, `ring`, `constructor`, `push_cast`.

**Path.** `binomial_zero`, `binomial_succ` (the definition, given in the world text), `binomial_one` (one
trial counted is the move `toNat`, since 2026-12-08). Two trials
is `binomial p 2` (the binomial distribution in words). (Until 2026-12-07 also: a quiz on which
blocks are `binomial`, three times `Ber p`, and from Counting three coins of their own and the
majority; and a coin that never shows `true`, `binomial_never`; cut by the user, nothing built on
them.) The first induction, mid-boss 1: counts add (`binomial_add`, over `n`; `binomial_succ'`, the trial at the other end,
cut 2026-12-09; `Ber_zero` is now given in Hypergeometric). Then the four levels of Sequences (until
2026-12-07 a world of its own): one trial as a list; (the mass of `[true, false]` and counting `true`
and `false` cut 2026-12-09, their rules come new later; the empty list cut too, its rules and `pow_zero` come in `iidSequence_Ber_apply`); mid-boss 2, binomial counts (`binomial_eq_count`; until 2026-12-07 the boss of Sequences, a mid-boss since 2026-12-09). Then the boss by counting (since 2026-12-09, the user; Pascal's triangle for masses, 8 levels, cut): one more in front (`mass_cons`), the mass of a list (`iidSequence_Ber_apply`; both after the mid-boss since 2026-12-09), each trial is `true` or `false` (`count_add`), the rest is `false` (`count_false_eq`), which lists are `lists 2 1` (a gap), counting (`card_lists`, an induction with Pascal for `Nat.choose`), all lists with `k` times `true` have the same mass (`mass_of_count`). Boss: the formula, from `binomial_eq_count`, `iidSequence_map_count_apply` and `sum_lists` (given), with the closing text.

## 8. Hypergeometric (since 2026-12-11 not in main: in the branch `uniform_hyper`, at /hyper/, to be rebuilt on the uniform distribution; 21 levels; back since 2026-12-05; after Multi-Stage Experiments and, since 2026-12-10, Binomial: group `chance.count.hyper`, it keeps the counting of *Binomial*)

**Goal.** Drawing without putting back: `hypergeometric w b n`, the number of white balls in `n` draws from
an urn with `w` white and `b` black balls, ball by ball as a `do_rand` block, each draw a stage whose
chance depends on what was drawn before (the dependent case). Boss: the second ball is white as
often as the first.

**Tactics.** `induction'` (with `generalizing`), `simp_rw`, `field_simp` (new here), `ring`.

**Path.** No draw, one ball after the other (the definition), one draw (given `dirac_one_zero`,
`dirac_zero_succ`), one more (given `shift_succ`, `shift_zero`; before from Binomial), one of each; no
white or no black ball (given `Ber_zero`); only black (the first `induction'`), only white, drawing all the balls (`hypergeometric_all`, given `add_right_comm`); the share of black (in
`ℝ`, `frac_real`, given `Nat.cast_add`, `Nat.cast_one`); put back (`Ber_stays`); two colours put back; from `ℝ` to the masses
(`balance_of_real`, given `mass_mul_real`, `symm_real`). Mid-boss: when the white ball comes (the boss
until 2026-12-10). Then the formula by counting (since 2026-12-10, the user): the draws as a list
(`urnSeq`, a dependent sequence; given `urn_zero`, `urn_succ`); mid-boss, `hypergeometric` counts
(`hypergeometric_eq_count`, with `bind_bool_congr`); the order does not matter (`urn_mass`, by induction over the
list, with the given steps `urn_true`, `urn_false`, `urn_true_none`, `urn_false_none` and
`descFactorial`); all lists the same (`urn_mass_of_count`). Boss: the hypergeometric formula
`hypergeometric w b (k + m) {k} * (w + b).choose (k + m) = w.choose k * b.choose m` (multiplied out: no
division, no assumption), from `hypergeometric_choose`, `urn_count_apply`, `Finset.sum_mul` (given) and
`sum_lists`, `card_lists` from *Binomial*.

**Note.** Ported from the branch `later-worlds` (DiscreteMeasure) to `Measure`; `frac` and `hypergeometric`
are in `Lean/Rules.lean`. The world `ℝ` it needed is not back: its facts are given rules here.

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
off the board; 2026-12-07): Bool 6, ℝ≥0∞ 4, Discrete 18, Bernoulli 4, Binomial 4, Hypergeometric 6. Four quizzes: Bool 2, ℝ≥0∞ and Discrete 1 each.

**Tactics: three meetings.** A tactic is introduced (its text says what it does), practised in its world,
and used again in a later world. `python3 tests/tactics.py` counts, from the solutions, the levels
and worlds of each tactic, and fails when one occurs in fewer than three levels or in one world only.
Its table (2026-12-07; the first solution of each level counted; `field_simp` is below the
three meetings):

| tactic | levels | levels, by world |
|---|---|---|
| `rfl` | 22 | Bool 11, Discrete 3, Bernoulli 1, Binomial 3, Multi-Stage Experiments 1, Hypergeometric 3 |
| `rw` | 88 | Bool 3, ℝ≥0∞ 10, Discrete 22, [0, 1] 6, Bernoulli 6, Binomial 19, Multi-Stage Experiments 9, Hypergeometric 13 |
| `cases` | 24 | Bool 10, Discrete 12, Bernoulli 1, Binomial 1 |
| `exact` | 14 | ℝ≥0∞ 3, Discrete 6, [0, 1] 2, Bernoulli 2, Multi-Stage Experiments 1 |
| `apply` | 18 | ℝ≥0∞ 1, Discrete 8, [0, 1] 1, Bernoulli 3, Multi-Stage Experiments 2, Hypergeometric 3 |
| `constructor` | 12 | Bool 4, ℝ≥0∞ 1, Discrete 1, Binomial 3, Multi-Stage Experiments 1, Hypergeometric 2 |
| `ext` | 5 | Discrete 3, Bernoulli 2 |
| `revert` | 3 | Bool 2, Multi-Stage Experiments 1 |
| `decide` | 3 | Bool 2, Multi-Stage Experiments 1 |
| `simp_rw` | 13 | Discrete 5, Bernoulli 1, Binomial 5, Multi-Stage Experiments 1, Hypergeometric 1 |
| `simp` | 19 | Discrete 3, Bernoulli 3, Binomial 2, Multi-Stage Experiments 8, Hypergeometric 3 |
| `push_cast` | 3 | [0, 1] 1, Bernoulli 1, Hypergeometric 1 |
| `ring` | 11 | Discrete 2, Bernoulli 1, Binomial 3, Hypergeometric 5 |
| `induction'` | 12 | Binomial 8, Hypergeometric 4 |
| `field_simp` | 3 | Hypergeometric 3 |

When which of the three that rewrite: the inventory says it at each (`rw`: not under bound names;
`simp_rw`: there, in the order given; `simp`: computing).
