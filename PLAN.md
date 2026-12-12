# What is open (state of 2026-12-02)

What each world is for and how its levels go: [WORLDS.md](WORLDS.md). The plan of 2026-11-14 (worlds
1–4 and the diary of their building) is in the history of this file.

## New worlds, when wanted

- **Pólya's urn** (after Hypergeometric and Uniform): `polya w b n`, defined like `binom`, a draw by
  `coin (frac w (w + b))` and a ball of the drawn colour added. Boss: with one white and one black
  ball the number of white after `n` draws is uniform (a bridge to *Uniform*).
- **Ehrenfest's urn** (after Binomial): `N` balls in two urns, a ball chosen at random changes urn.
  Boss: `B(N, 1/2)` is invariant under one step (with `k/N · C(N, k) = C(N − 1, k − 1)`).

- **hyper over the uniform distribution** (plan of 2026-12-11, the user: closer to Mathlib). Built
  on 2026-12-11 in the branch `uniform_hyper` (at /hyper/): *Uniform* 6 levels, *Hypergeometric* 8,
  *Drawing One by One* 16 (the old world without its draw-by-draw `hyper`; boss `urn_eq_hyper`, at a
  point, not yet as measures). `hyper` is defined over `powersetCard n univ`, not `{s | #s = n}`.
  Same day, the user: the definition of `uniformOn` printed in the intro; the bosses divide
  (`uniform_map : (do_rand let a ← uniformOn ↑S; dirac (g a)) {b} = #{a ∈ S | g a = b} / #S`,
  `hyper_formula` as `… / (t + f).choose (k + m)`, no `k + m ≤ t + f`), written with `do_rand`;
  `uniform_mul_card`, `choices_nonempty`, `cancel_right` gone; texts say `{a ∈ S | p a}`, not filter.
  Then (the user): Uniform starts with `uniformOn_eq_sum : uniformOn ↑S = (#S)⁻¹ • ∑ a ∈ S, dirac a`
  (given `uniformOn_def`, `count_restrict_finset`), `dirac_apply_finset`, `sum_dirac_apply`, and the player
  proves Mathlib's `uniformOn_apply_finset`; then a point (`uniform_singleton`), the die, … (10 levels).
  Then Uniform cut to what its boss needs (6 levels), and a new world *The i-th Draw* (12-IthDraw, 9
  levels): `draw t f n := uniformOn ↑(univ : Finset (Fin n ↪ Urn t f))`, ordered draws without putting
  back; boss `draw_uniform`: the i-th draw is a uniform ball (swap two balls: `card_at` by `card_nbij'`,
  `card_fiberwise`). Next: the count of `true` balls of a draw is `hyper` (each choice comes from `n!`
  draws), and then Drawing One by One could go.
  Then (the user: slimmer, as in Binomial): Uniform (6) and Hypergeometric (14) only. `noRepSequence α n` for a
  Fintype α: the next ball uniform among those not yet drawn (a list, last first); `noRepSequence_mass`, the drawn
  set is uniform on `powersetCard n univ` (`set_uniform`, with given `orders s`, the n! orders of s);
  `hyper t f n := do_rand let s ← (noRepSequence (Urn t f) n).map List.toFinset; dirac #s.toLeft`; boss
  `hyper_formula`. Drawing One by One and The i-th Draw are gone from the branch (in git history).
  Then (the user: by induction, without powersetCard): Hypergeometric 9 levels: `hyper t f n :=
  (noRepSequence (Urn t f) n).map (fun l => (l.map Sum.isLeft).count true)`; next_mass, noRepSequence_mass, the numbered
  lists with the colours c counted by induction (`withColours`, `card_withColours = t.descFactorial k *
  f.descFactorial m`), then as in Binomial (`lists n k`, `card_lists`), factorials, boss `hyper_formula`. Mathlib has no hypergeometric distribution; this is how one would define it there:
  ```
  def hyper (t f n : ℕ) : Measure ℕ :=
    (uniformOn {s : Finset (Fin t ⊕ Fin f) | s.card = n}).map (fun s => s.toLeft.card)
  ```
  `n` of the `t + f` balls chosen at once (each choice the same chance), `hyper` counts the `true`
  balls (`Fin t`) among them. Checked in Lean on 2026-12-11: the definition and the whole formula
  proof go through ([plans/HyperUniform.lean](plans/HyperUniform.lean), plain Mathlib). Needed in
  Rules: `instance : MeasurableSpace (Finset α) := ⊤` and `DiscreteMeasurableSpace` (Mathlib has
  neither).
  1. **New world *Uniform*** (before Hypergeometric, ℝ≥0∞), about 6 levels: `uniformOn` on a
     `Finset` with `uniformOn_apply_finset` (Mathlib: `#(s ∩ t) / #s`) on small examples (a die,
     `{a, b, c}`); its Laplace form without division, `uniformOn ↑S ↑T * #S = #(S ∩ T)` (S not
     empty); boss: Laplace for a map, `(uniformOn ↑S).map g {b} * #S = #(S.filter (g · = b))`.
     The old draft (branch `later-worlds`, `15-Uniform.lean`, old DiscreteMeasure API) is not
     ported; at most its rejection-with-`cond` idea later as an encore.
  2. **Hypergeometric, new first part**, about 9 levels: the definition (`rfl`); the chosen sets as a
     Finset, `{s | s.card = n} = ↑(powersetCard n univ)`; all choices, `#(powersetCard n univ) =
     (t + f).choose n` (`card_powersetCard`, `Fintype.card_sum`, `Fintype.card_fin`); `toLeft`,
     `toRight`, `disjSum` on small examples, and `card_toLeft_add_card_toRight`; the favourable
     choices split into the `true` and the `false` part, as two levels (there and back), then the
     mid-boss `#{s ∈ powersetCard (k + m) univ | #s.toLeft = k} = t.choose k * f.choose m`
     (`card_nbij'` with `s ↦ (s.toLeft, s.toRight)` and `disjSum`); boss `hyper_formula`
     `(h : k + m ≤ t + f) : hyper t f (k + m) {k} * (t + f).choose (k + m) = t.choose k * f.choose m`
     (with `h` no case `choose = 0`). Counting needs `omega` or a given `Nat` rule for
     `#s.toLeft = k → #s = k + m → #s.toRight = m`; players have no `omega` so far.
  3. **Hypergeometric, second part: drawing one after the other** (the current world, from `urnSeq`
     on; the dependent bind stays there, in `urnSeq`). Out: `hyper_zero`, `hyper_succ`,
     `count_cons_false/true`, the mid-boss `hyper_eq_count` (5 levels). Stays: `urnSeq`,
     `urn_cons_*`, the `ways` levels, the sum (15 levels). New boss, about 3 levels with what it needs
     (`count ≤ length`, both sides 0 above `n`): `(h : n ≤ t + f) : (urnSeq t f n).map (·.count
     true) = hyper t f n`, by equal masses (`ext_points`): drawing one by one is choosing at once.
     Maybe its own world *Drawing one by one* after Hypergeometric.

  Count: Uniform +6, Hypergeometric +9, second part −5 +3: from 20 to about 33 levels, **about 13
  more**. Without the second part (only Uniform and the new Hypergeometric): 15 instead of 20.

## Levels, when wanted

- **Bool, in Lean only:** `x = true ∨ x = false` (`left`, `right`); boss: every `f : Bool → Bool` is
  one of the four maps (`cases h : f true`, `assumption`); `decide` has to be refused there.
- **Circuits as tables:** a statement with the table as hypotheses, `(h₁ : f true true = …) …`, proof
  `funext x y; cases x <;> cases y <;> assumption`.
- **More Lean-only statements:** `P true = 1 → P = pure true`; `∃ p, coin p = coin (σ p)`;
  `p * (1 − p) ≤ 1/4`.
- **ℝ≥0∞:** `add_tsub_cancel_of_le` and `ENNReal.sub_sub_cancel` only where [0, 1] needs them, not in
  the level *taking away*.

## Open in the worlds (from WORLDS.md)

- Bool: the boss has the same proof line as De Morgan before it.
- Multi-Stage Experiments: long; its two halves (laws, stages) meet only through the laws.
- Sequences: `n.choose k` is said in a text, not proved.
- Binomial: tool levels before the question is posed.
- Geometric, Hypergeometric: no board; the general hypergeometric mass is missing.
- Uniform: a board; a die (`unif 5`, shifted by one).
- The table of tactics in WORLDS.md: counted on 2026-11-22, to be counted again
  (`python3 tests/tactics.py`).
