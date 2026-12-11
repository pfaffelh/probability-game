import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Hypergeometric" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
An urn: the points of a finite type `α` are its balls. $`n` balls are drawn, one after the other,
without putting them back: each time a uniform ball among those not yet drawn. `drawn α n` is the list
of the drawn balls, the last one first. The urn of the *hypergeometric distribution* has $`t` `true`
and $`f` `false` balls, `Urn t f`, short for `Fin t ⊕ Fin f` (`⊕`: one or the other); `s.toLeft` are
the `true` balls of a set `s`. `hyper t f n` is the number of `true` balls among the drawn ones:
:::

:::de
Eine Urne: Die Punkte eines endlichen Typs `α` sind ihre Kugeln. $`n` Kugeln werden gezogen, eine nach
der anderen, ohne sie zurückzulegen: jedes Mal eine gleichverteilte Kugel unter denen, die noch nicht
gezogen sind. `drawn α n` ist die Liste der gezogenen Kugeln, die letzte zuerst. Die Urne der
*hypergeometrischen Verteilung* hat $`t` `true`- und $`f` `false`-Kugeln, `Urn t f`, kurz für
`Fin t ⊕ Fin f` (`⊕`: das eine oder das andere); `s.toLeft` sind die `true`-Kugeln einer Menge `s`.
`hyper t f n` ist die Anzahl der `true`-Kugeln unter den gezogenen:
:::

```
def drawn (α : Type) [Fintype α] : ℕ → Measure (List α)
  | 0 => dirac []
  | n + 1 => do_rand let l ← drawn α n; let a ← uniformOn ↑(univ \ l.toFinset); dirac (a :: l)

def hyper (t f n : ℕ) : Measure ℕ :=
  do_rand let s ← (drawn (Urn t f) n).map List.toFinset; dirac #s.toLeft

theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)
```
::::

:::en
First the mass of each list of draws; from it: the drawn balls, as a set, are a uniform choice of $`n`
balls (*Uniform*). Then count: all choices, and the favourable ones, by splitting a choice into its
`true` and its `false` balls. In Lean only.
:::

:::de
Zuerst die Masse jeder Liste von Zügen; daraus: Die gezogenen Kugeln, als Menge, sind eine
gleichverteilte Auswahl von $`n` Kugeln (*Gleichverteilung*). Dann zählen: alle Auswahlen, und die
günstigen, indem eine Auswahl in ihre `true`- und ihre `false`-Kugeln geteilt wird. Nur in Lean.
:::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (a : α) (l : List α) (h : l.Nodup) (ha : a ∉ l) : uniformOn ((univ \\ l.toFinset : Finset α) : Set α) {a} = 1 / (Fintype.card α - l.length : ℕ)") (lemma := "next_mass") (new := "Fintype.card, Finset.coe_singleton, Finset.inter_singleton_of_mem, Finset.card_singleton, Finset.card_sdiff_of_subset, Finset.subset_univ, Finset.card_univ, List.toFinset_card_of_nodup, Nat.cast_one, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_univ") (group := "chance.count.hyper") (uses := "Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem, Finset.card_singleton, Finset.card_sdiff_of_subset, Finset.subset_univ, Finset.card_univ, List.toFinset_card_of_nodup, Nat.cast_one, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_univ, uniformOn_def, Measure.count_apply_finset, count_restrict_finset, uniformOn_eq_sum, constructor, exact, rw")
:::en
*The next ball.* After the draws `l` (no ball twice, `l.Nodup`), a ball `a` not yet drawn comes next
with the chance one over the number of balls left.
:::

:::de
*Die nächste Kugel.* Nach den Zügen `l` (keine Kugel zweimal, `l.Nodup`) kommt eine noch nicht
gezogene Kugel `a` als nächste mit der Chance eins durch die Anzahl der übrigen Kugeln.
:::

:::proofen
`uniformOn_apply_finset`, after `{a}` is made a `Finset` (`Finset.coe_singleton` backwards). `Finset.card_sdiff_of_subset : s ⊆ t → #(t \ s) = #t - #s`; `List.toFinset_card_of_nodup : l.Nodup → #l.toFinset = l.length`. Last, that `a` is one of the balls left: `Finset.mem_sdiff`, `List.mem_toFinset`.
:::

:::proofde
`uniformOn_apply_finset`, nachdem `{a}` zum `Finset` gemacht ist (`Finset.coe_singleton` rückwärts). `Finset.card_sdiff_of_subset : s ⊆ t → #(t \ s) = #t - #s`; `List.toFinset_card_of_nodup : l.Nodup → #l.toFinset = l.length`. Zuletzt, dass `a` eine der übrigen Kugeln ist: `Finset.mem_sdiff`, `List.mem_toFinset`.
:::
:::solution
```
rw [← Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem, Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, List.toFinset_card_of_nodup h, Nat.cast_one]
rw [Finset.mem_sdiff, List.mem_toFinset]
constructor
exact Finset.mem_univ a
exact ha
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (l : List α) (h : l.Nodup) : drawn α l.length {l} = 1 / ((Fintype.card α).descFactorial l.length : ℕ)") (lemma := "drawn_mass") (new := "drawn_zero, drawn_succ_apply, List.nodup_cons, List.length_nil, List.length_cons, Nat.descFactorial_zero, Nat.descFactorial_succ, div_one, one_div_mul_one_div_nat") (group := "chance.count.hyper") (uses := "List.length_nil, drawn_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one, List.nodup_cons, List.length_cons, drawn_succ_apply, next_mass, one_div_mul_one_div_nat, Nat.descFactorial_succ, mul_comm, List.count_nil, List.toFinset_card_of_nodup, List.mem_toFinset, Measure.count_apply_finset, count_restrict_finset, induction', rw")
:::en
*The mass of a list.* Each list of draws without a ball twice has the same mass: one over
`(Fintype.card α).descFactorial l.length`, the number of ordered draws.
:::

:::de
*Die Masse einer Liste.* Jede Liste von Zügen ohne eine Kugel zweimal hat dieselbe Masse: eins durch
`(Fintype.card α).descFactorial l.length`, die Anzahl der geordneten Züge.
:::

:::proofen
Induction on `l`, as `seq_mass` in *Binomial*. `drawn_succ_apply : drawn α (n + 1) {a :: l} = drawn α n {l} * uniformOn ↑(univ \ l.toFinset) {a}`; `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `Nat.descFactorial_succ : n.descFactorial (k + 1) = (n - k) * n.descFactorial k`.
:::

:::proofde
Induktion über `l`, wie `seq_mass` in *Binomial*. `drawn_succ_apply : drawn α (n + 1) {a :: l} = drawn α n {l} * uniformOn ↑(univ \ l.toFinset) {a}`; `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `Nat.descFactorial_succ : n.descFactorial (k + 1) = (n - k) * n.descFactorial k`.
:::
:::solution
```
induction' l with a l ih
rw [List.length_nil, drawn_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one]
rw [List.nodup_cons] at h
rw [List.length_cons, drawn_succ_apply, ih h.2, next_mass a l h.2 h.1, one_div_mul_one_div_nat, Nat.descFactorial_succ, mul_comm]
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (n : ℕ) (s : Finset α) (h : #s = n) : (drawn α n).map List.toFinset {s} = (n.factorial : ℕ) / ((Fintype.card α).descFactorial n : ℕ)") (lemma := "set_mass") (new := "intro, map_toFinset_apply, sum_orders, card_orders, mem_orders, mul_one_div") (group := "chance.count.hyper") (uses := "map_toFinset_apply, sum_orders, Fintype.card, card_orders, mul_one_div, mem_orders, drawn_mass, drawn_zero, drawn_succ_apply, mul_comm, next_mass, intro, rw")
:::en
*The drawn set.* The drawn balls are a set `s` of $`n` balls when the list is one of the `n!` orders of
`s` (`orders s`); each has the mass of the level before.
:::

:::de
*Die gezogene Menge.* Die gezogenen Kugeln sind eine Menge `s` von $`n` Kugeln, wenn die Liste eine der
`n!` Reihenfolgen von `s` ist (`orders s`); jede hat die Masse aus dem Level davor.
:::

:::proofen
`map_toFinset_apply : (drawn α n).map List.toFinset {s} = ∑ l ∈ orders s, drawn α n {l}`; `sum_orders` with `(c := …)`, the mass of each order, leaves the goal that each term is `c`: `mem_orders : l ∈ orders s → l.Nodup ∧ l.length = #s`. `card_orders : #(orders s) = (#s)!`.
:::

:::proofde
`map_toFinset_apply : (drawn α n).map List.toFinset {s} = ∑ l ∈ orders s, drawn α n {l}`; `sum_orders` mit `(c := …)`, der Masse jeder Reihenfolge, lässt das Ziel, dass jeder Summand `c` ist: `mem_orders : l ∈ orders s → l.Nodup ∧ l.length = #s`. `card_orders : #(orders s) = (#s)!`.
:::
:::solution
```
rw [map_toFinset_apply, sum_orders (c := 1 / ((Fintype.card α).descFactorial n : ℕ)), card_orders, h, mul_one_div]
intro l hl
rw [← h, ← (mem_orders hl).2, drawn_mass l (mem_orders hl).1]
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (n : ℕ) (s : Finset α) (h : #s ≠ n) : (drawn α n).map List.toFinset {s} = 0") (lemma := "set_zero") (new := "Finset.sum_eq_zero, drawn_of_length_ne") (group := "chance.count.hyper") (uses := "map_toFinset_apply, Finset.sum_eq_zero, drawn_of_length_ne, mem_orders, drawn_zero, drawn_succ_apply, drawn_mass, set_mass, apply, exact, intro, rw")
:::en
*Never another size.* A set of another size than $`n` is never drawn.
:::

:::de
*Nie eine andere Größe.* Eine Menge einer anderen Größe als $`n` wird nie gezogen.
:::

:::proofen
`apply Finset.sum_eq_zero` leaves: each term is `0`. `drawn_of_length_ne : l.length ≠ n → drawn α n {l} = 0`.
:::

:::proofde
`apply Finset.sum_eq_zero` lässt: Jeder Summand ist `0`. `drawn_of_length_ne : l.length ≠ n → drawn α n {l} = 0`.
:::
:::solution
```
rw [map_toFinset_apply]
apply Finset.sum_eq_zero
intro l hl
apply drawn_of_length_ne
rw [(mem_orders hl).2]
exact h
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Finset α) (b : α) (hb : b ∈ S) : uniformOn (S : Set α) {b} = 1 / #S") (lemma := "uniform_singleton") (group := "chance.count.hyper") (uses := "Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem, Finset.card_singleton, Nat.cast_one, set_zero, set_mass, Nat.descFactorial_zero, Nat.descFactorial_succ, rw")
:::en
*A point.* Each point `b` of `S` has the chance $`1 / \#S` under `uniformOn S`.
:::

:::de
*Ein Punkt.* Jeder Punkt `b` von `S` hat unter `uniformOn S` die Chance $`1 / \#S`.
:::

:::proofen
As in the first level.
:::

:::proofde
Wie im ersten Level.
:::
:::solution
```
rw [← Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem hb, Finset.card_singleton, Nat.cast_one]
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (n : ℕ) : (drawn α n).map List.toFinset = uniformOn ((powersetCard n univ : Finset (Finset α)) : Set (Finset α))") (lemma := "set_uniform") (new := "by_cases, Nat.cast_mul, Nat.cast_ne_zero, ENNReal.natCast_ne_top, Measure.ext_iff_singleton, Finset.card_powersetCard, Nat.descFactorial_eq_factorial_mul_choose, self_div_mul, Nat.factorial_ne_zero, Finset.mem_powersetCard, Finset.inter_singleton_of_notMem, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div") (group := "chance.count.hyper") (uses := "Measure.ext_iff_singleton, set_mass, uniform_singleton, Finset.card_powersetCard, Finset.card_univ, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, self_div_mul, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top, Finset.mem_powersetCard, Finset.subset_univ, set_zero, Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_notMem, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, Nat.descFactorial_zero, Nat.descFactorial_succ, Nat.cast_one, Finset.card_sdiff_of_subset, by_cases, constructor, exact, intro, rw")
:::en
*Mid-boss: one by one is all at once.* The drawn balls, as a set, are a uniform choice of $`n` balls.
:::

:::de
*Zwischenboss: einzeln ist auf einmal.* Die gezogenen Kugeln, als Menge, sind eine gleichverteilte
Auswahl von $`n` Kugeln.
:::

:::proofen
Two distributions on a finite space are equal when they agree at each point: `Measure.ext_iff_singleton`, then `intro s`. `by_cases h : #s = n` gives two goals, one with `h : #s = n`, one with `h : ¬#s = n`. `Nat.descFactorial_eq_factorial_mul_choose : n.descFactorial k = k ! * n.choose k`; `self_div_mul : a ≠ 0 → a ≠ ∞ → a / (a * b) = 1 / b`.
:::

:::proofde
Zwei Verteilungen auf einem endlichen Raum sind gleich, wenn sie in jedem Punkt übereinstimmen: `Measure.ext_iff_singleton`, dann `intro s`. `by_cases h : #s = n` gibt zwei Ziele, eines mit `h : #s = n`, eines mit `h : ¬#s = n`. `Nat.descFactorial_eq_factorial_mul_choose : n.descFactorial k = k ! * n.choose k`; `self_div_mul : a ≠ 0 → a ≠ ∞ → a / (a * b) = 1 / b`.
:::
:::solution
```
rw [Measure.ext_iff_singleton]
intro s
by_cases h : #s = n
rw [set_mass n s h, uniform_singleton, Finset.card_powersetCard, Finset.card_univ, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, self_div_mul]
rw [Nat.cast_ne_zero]
exact Nat.factorial_ne_zero n
exact ENNReal.natCast_ne_top _
rw [Finset.mem_powersetCard]
constructor
exact Finset.subset_univ s
exact h
rw [set_zero n s h, ← Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_notMem, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
rw [Finset.mem_powersetCard]
intro hs
exact h hs.2
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) : hyper t f n = (do_rand let s ← uniformOn ((powersetCard n (univ : Finset (Urn t f)) : Finset _) : Set (Finset (Urn t f))); dirac #s.toLeft)") (lemma := "hyper_def") (group := "chance.count.hyper") (uses := "set_uniform, set_zero, set_mass, uniform_singleton, Nat.cast_mul, rfl, rw")
:::en
*Choosing at once.* So `hyper t f n` is the number of `true` balls in a uniform choice of $`n` balls.
:::

:::de
*Auf einmal wählen.* Also ist `hyper t f n` die Anzahl der `true`-Kugeln in einer gleichverteilten
Auswahl von $`n` Kugeln.
:::

:::proofen
The mid-boss, backwards; then the definition.
:::

:::proofde
Der Zwischenboss, rückwärts; dann die Definition.
:::
:::solution
```
rw [← set_uniform]
rfl
```
:::
::::

::::leanonly (proof := "(t k : ℕ) : #(powersetCard k (univ : Finset (Fin t))) = t.choose k") (lemma := "card_choose_fin") (new := "Fintype.card_fin") (group := "chance.count.hyper") (uses := "Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hyper_def, set_uniform, Nat.cast_mul, uniform_singleton, rw")
:::en
*Choices of one colour.* $`k` of $`t` balls: $`\binom{t}{k}` choices.
:::

:::de
*Auswahlen einer Farbe.* $`k` von $`t` Kugeln: $`\binom{t}{k}` Auswahlen.
:::

:::proofen
`Finset.card_powersetCard : #(powersetCard n s) = (#s).choose n`; then count `univ`.
:::

:::proofde
`Finset.card_powersetCard : #(powersetCard n s) = (#s).choose n`; dann `univ` zählen.
:::
:::solution
```
rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) : #(powersetCard n (univ : Finset (Urn t f))) = (t + f).choose n") (lemma := "card_choices") (new := "Fintype.card_sum") (group := "chance.count.hyper") (uses := "Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, card_choose_fin, hyper_def, Nat.cast_mul, set_uniform, rw")
:::en
*All choices.* $`n` of all $`t + f` balls.
:::

:::de
*Alle Auswahlen.* $`n` von allen $`t + f` Kugeln.
:::

:::proofen
`Fintype.card_sum`: the balls of both colours, counted.
:::

:::proofde
`Fintype.card_sum`: die Kugeln beider Farben, gezählt.
:::
:::solution
```
rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) (s : Finset (Urn t f)) (h : #s = k + m) (hk : #s.toLeft = k) : #s.toRight = m") (lemma := "card_toRight") (new := "Finset.card_toLeft_add_card_toRight, Nat.add_left_cancel") (group := "chance.count.hyper") (uses := "Finset.card_toLeft_add_card_toRight, Nat.add_left_cancel, Nat.cast_mul, card_choices, card_choose_fin, Nat.cast_ne_zero, exact, rw")
:::en
*The `false` part.* $`k + m` balls, $`k` of them `true`: the other $`m` are `false`.
:::

:::de
*Der `false`-Teil.* $`k + m` Kugeln, $`k` davon `true`: Die anderen $`m` sind `false`.
:::

:::proofen
`Finset.card_toLeft_add_card_toRight : #s.toLeft + #s.toRight = #s`, backwards in `h`; then `Nat.add_left_cancel : n + a = n + b → a = b`.
:::

:::proofde
`Finset.card_toLeft_add_card_toRight : #s.toLeft + #s.toRight = #s`, rückwärts in `h`; dann `Nat.add_left_cancel : n + a = n + b → a = b`.
:::
:::solution
```
rw [← Finset.card_toLeft_add_card_toRight, hk] at h
exact Nat.add_left_cancel h
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : Set.MapsTo (fun s : Finset (Urn t f) => (s.toLeft, s.toRight)) ↑{s ∈ powersetCard (k + m) (univ : Finset (Urn t f)) | #s.toLeft = k} ↑(powersetCard k (univ : Finset (Fin t)) ×ˢ powersetCard m (univ : Finset (Fin f)))") (lemma := "split_maps") (new := "Finset.mem_filter, Finset.mem_product") (group := "chance.count.hyper") (uses := "Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product, Finset.subset_univ, card_toRight, card_choices, card_choose_fin, card_orders, Finset.card_sdiff_of_subset, constructor, exact, intro, rw")
:::en
*Split by colour.* A favourable choice, $`k + m` balls with $`k` `true`, split into its `true` and its
`false` balls: a pair of a choice of $`k` `true` and one of $`m` `false` balls (`×ˢ`: all pairs).
`Set.MapsTo g A B` says: `g` sends every point of `A` into `B`.
:::

:::de
*Nach Farbe geteilt.* Eine günstige Auswahl, $`k + m` Kugeln mit $`k`-mal `true`, geteilt in ihre `true`-
und ihre `false`-Kugeln: ein Paar aus einer Auswahl von $`k` `true`- und einer von $`m` `false`-Kugeln
(`×ˢ`: alle Paare). `Set.MapsTo g A B` sagt: `g` schickt jeden Punkt von `A` nach `B`.
:::

:::proofen
`intro s hs` takes a point `s` and `hs : s ∈ A`. Then what membership means (`Finset.mem_…`), in `hs` and in the goal; `constructor` splits `∧`. From `h : A ∧ B`, `h.1` is the proof of `A`, `h.2` that of `B`. `Finset.subset_univ _ : s ⊆ univ`.
:::

:::proofde
`intro s hs` nimmt einen Punkt `s` und `hs : s ∈ A`. Dann, was Element-Sein heißt (`Finset.mem_…`), in `hs` und im Ziel; `constructor` teilt `∧`. Aus `h : A ∧ B` ist `h.1` der Beweis von `A`, `h.2` der von `B`. `Finset.subset_univ _ : s ⊆ univ`.
:::
:::solution
```
intro s hs
rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hs
rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
constructor
constructor
exact Finset.subset_univ _
exact hs.2
constructor
exact Finset.subset_univ _
exact card_toRight t f k m s hs.1.2 hs.2
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : Set.MapsTo (fun p : Finset (Fin t) × Finset (Fin f) => p.1.disjSum p.2) ↑(powersetCard k (univ : Finset (Fin t)) ×ˢ powersetCard m (univ : Finset (Fin f))) ↑{s ∈ powersetCard (k + m) (univ : Finset (Urn t f)) | #s.toLeft = k}") (lemma := "join_maps") (new := "Finset.card_disjSum, Finset.toLeft_disjSum") (group := "chance.count.hyper") (uses := "Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter, Finset.card_disjSum, Finset.toLeft_disjSum, Finset.subset_univ, Finset.card_sdiff_of_subset, split_maps, card_toRight, Nat.add_sub_cancel_left, constructor, exact, intro, rw")
:::en
*Joined again.* A choice of $`k` `true` and one of $`m` `false` balls, put together (`a.disjSum b`): a
favourable choice.
:::

:::de
*Wieder zusammengefügt.* Eine Auswahl von $`k` `true`- und eine von $`m` `false`-Kugeln,
zusammengelegt (`a.disjSum b`): eine günstige Auswahl.
:::

:::proofen
As in the level before. `Finset.card_disjSum : #(a.disjSum b) = #a + #b`, `Finset.toLeft_disjSum : (a.disjSum b).toLeft = a`.
:::

:::proofde
Wie im Level davor. `Finset.card_disjSum : #(a.disjSum b) = #a + #b`, `Finset.toLeft_disjSum : (a.disjSum b).toLeft = a`.
:::
:::solution
```
intro p hp
rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_disjSum, Finset.toLeft_disjSum]
constructor
constructor
exact Finset.subset_univ _
rw [hp.1.2, hp.2.2]
exact hp.1.2
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : #{s ∈ powersetCard (k + m) (univ : Finset (Urn t f)) | #s.toLeft = k} = t.choose k * f.choose m") (lemma := "card_fav") (new := "Finset.card_product, Finset.card_nbij', Finset.toLeft_disjSum_toRight, Finset.toRight_disjSum") (group := "chance.count.hyper") (uses := "card_choose_fin, Finset.card_product, Finset.card_nbij', split_maps, join_maps, Finset.toLeft_disjSum_toRight, Finset.toLeft_disjSum, Finset.toRight_disjSum, card_toRight, card_choices, card_orders, card_lists_zero_zero, apply, exact, intro, rw")
:::en
*Mid-boss: the favourable choices.* $`k + m` balls with $`k` `true`: $`\binom{t}{k} \binom{f}{m}` of them.
:::

:::de
*Zwischenboss: die günstigen Auswahlen.* $`k + m` Kugeln mit $`k`-mal `true`: $`\binom{t}{k} \binom{f}{m}`
davon.
:::

:::proofen
The right side as the number of pairs (`Finset.card_product : #(A ×ˢ B) = #A * #B`, your `card_choose_fin` backwards). Two sets have as many points when maps go there and back, each undoing the other: `apply Finset.card_nbij' g g'`, with your last two maps. Then four goals: there, back, and undone both ways (`intro`, then `Finset.toLeft_disjSum_toRight : s.toLeft.disjSum s.toRight = s`).
:::

:::proofde
Die rechte Seite als Anzahl der Paare (`Finset.card_product : #(A ×ˢ B) = #A * #B`, dein `card_choose_fin` rückwärts). Zwei Mengen haben gleich viele Punkte, wenn Abbildungen hin und zurück gehen und sich gegenseitig aufheben: `apply Finset.card_nbij' g g'`, mit deinen letzten zwei Abbildungen. Dann vier Ziele: hin, zurück, und in beide Richtungen aufgehoben (`intro`, dann `Finset.toLeft_disjSum_toRight : s.toLeft.disjSum s.toRight = s`).
:::
:::solution
```
rw [← card_choose_fin t k, ← card_choose_fin f m, ← Finset.card_product]
apply Finset.card_nbij' (fun s => (s.toLeft, s.toRight)) (fun p => p.1.disjSum p.2)
exact split_maps t f k m
exact join_maps t f k m
intro s hs
exact Finset.toLeft_disjSum_toRight
intro p hp
rw [Finset.toLeft_disjSum, Finset.toRight_disjSum]
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) / ((t + f).choose (k + m) : ℝ≥0∞)") (lemma := "hyper_formula") (group := "chance.count.hyper") (uses := "hyper_def, uniform_map, card_fav, card_choices, Nat.cast_mul, card_toRight, card_choose_fin, card_orders, card_lists_zero_zero, rw")
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls in a choice of $`k + m`: the
chance is $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln in einer Auswahl von
$`k + m`: Die Chance ist $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::proofen
Laplace for a map (*Uniform*), then count the favourable and all choices.
:::

:::proofde
Laplace für eine Abbildung (*Gleichverteilung*), dann die günstigen und alle Auswahlen zählen.
:::
:::solution
```
rw [hyper_def, uniform_map, card_fav, card_choices, Nat.cast_mul]
```
:::
::::
