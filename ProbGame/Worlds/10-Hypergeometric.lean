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
without putting them back: each time a uniform ball among those not yet drawn. `noRepSequence α n` is the list
of the drawn balls, the last one first: as `iidSequence` in *Binomial*, but with no repetition. The urn of the *hypergeometric distribution* has $`t` `true`
and $`f` `false` balls, `Urn t f`, short for `Fin t ⊕ Fin f` (`⊕`: one or the other); the colour of a
ball `a` is `a.isLeft`. `hyper t f n` is the number of `true` balls among the drawn ones:
:::

:::de
Eine Urne: Die Punkte eines endlichen Typs `α` sind ihre Kugeln. $`n` Kugeln werden gezogen, eine nach
der anderen, ohne sie zurückzulegen: jedes Mal eine gleichverteilte Kugel unter denen, die noch nicht
gezogen sind. `noRepSequence α n` ist die Liste der gezogenen Kugeln, die letzte zuerst: wie `iidSequence` in *Binomial*, aber ohne Wiederholung. Die Urne der
*hypergeometrischen Verteilung* hat $`t` `true`- und $`f` `false`-Kugeln, `Urn t f`, kurz für
`Fin t ⊕ Fin f` (`⊕`: das eine oder das andere); die Farbe einer Kugel `a` ist `a.isLeft`.
`hyper t f n` ist die Anzahl der `true`-Kugeln unter den gezogenen:
:::

```
def noRepSequence (α : Type) [Fintype α] : ℕ → Measure (List α)
  | 0 => dirac []
  | n + 1 => do_rand let l ← noRepSequence α n; let a ← uniformOn ↑(univ \ l.toFinset); dirac (a :: l)

def hyper (t f n : ℕ) : Measure ℕ :=
  (noRepSequence (Urn t f) n).map (fun l => (l.map Sum.isLeft).count true)

theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)
```
::::

:::en
First the mass of each list of draws: all lists without a ball twice alike. Then count, by induction,
the numbered lists with given colours; then as in *Binomial*: a sum over the colour lists. In Lean
only.
:::

:::de
Zuerst die Masse jeder Liste von Zügen: alle Listen ohne eine Kugel zweimal gleich. Dann, per
Induktion, die nummerierten Listen mit gegebenen Farben zählen; dann wie in *Binomial*: eine Summe über
die Farblisten. Nur in Lean.
:::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (a : α) (l : List α) (h : l.Nodup) (ha : a ∉ l) : uniformOn ↑(univ \\ l.toFinset) {a} = 1 / ↑(#α - l.length)") (lemma := "next_mass") (new := "Fintype.card, Finset.card_sdiff_of_subset, Finset.subset_univ, Finset.card_univ, List.toFinset_card_of_nodup, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_univ") (group := "chance.count.hyper") (uses := "uniformOn_apply_singleton, Finset.card_sdiff_of_subset, Finset.subset_univ, Finset.card_univ, List.toFinset_card_of_nodup, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_univ, uniformOn_apply_finset, uniformOn_def, Measure.count_apply_finset, count_restrict_finset, constructor, exact, rw")
:::en
*The next ball.* After the draws `l` (no ball twice, `l.Nodup`), a ball `a` not yet drawn comes next
with the chance one over the number of balls left. `#α` is the number of balls of the urn.
:::

:::de
*Die nächste Kugel.* Nach den Zügen `l` (keine Kugel zweimal, `l.Nodup`) kommt eine noch nicht
gezogene Kugel `a` als nächste mit der Chance eins durch die Anzahl der übrigen Kugeln. `#α` ist die
Anzahl der Kugeln der Urne.
:::

:::proofen
`uniformOn_apply_singleton : b ∈ S → uniformOn S {b} = 1 / #S` from *Uniform*; it leaves the goal that `a` is one of the balls left. `Finset.card_sdiff_of_subset : s ⊆ t → #(t \ s) = #t - #s`; `List.toFinset_card_of_nodup : l.Nodup → #l.toFinset = l.length`. For that: `Finset.mem_sdiff`, `List.mem_toFinset`.
:::

:::proofde
`uniformOn_apply_singleton : b ∈ S → uniformOn S {b} = 1 / #S` aus *Uniform*; es lässt das Ziel, dass `a` eine der übrigen Kugeln ist. `Finset.card_sdiff_of_subset : s ⊆ t → #(t \ s) = #t - #s`; `List.toFinset_card_of_nodup : l.Nodup → #l.toFinset = l.length`. Dafür: `Finset.mem_sdiff`, `List.mem_toFinset`.
:::
:::solution
```
rw [uniformOn_apply_singleton, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, List.toFinset_card_of_nodup h]
rw [Finset.mem_sdiff, List.mem_toFinset]
constructor
exact Finset.mem_univ a
exact ha
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (l : List α) (h : l.Nodup) : noRepSequence α l.length {l} = 1 / #α ⋯ (#α - l.length + 1)") (lemma := "noRepSequence_mass") (new := "noRepSequence_zero, noRepSequence_succ_apply, List.nodup_cons, List.length_nil, List.length_cons, Nat.descFactorial_zero, Nat.descFactorial_succ, div_one, one_div_mul_one_div_nat") (group := "chance.count.hyper") (uses := "List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one, List.nodup_cons, List.length_cons, noRepSequence_succ_apply, next_mass, one_div_mul_one_div_nat, Nat.descFactorial_succ, mul_comm, List.count_nil, List.toFinset_card_of_nodup, List.mem_toFinset, Measure.count_apply_finset, count_restrict_finset, induction', rw")
:::en
*The mass of a list.* Each list of draws without a ball twice has the same mass: one over
`#α ⋯ (#α - l.length + 1)`, the number of ordered draws. `n ⋯ (n - k + 1)` is the product
$`n (n - 1) \cdots (n - k + 1)` of $`k` factors (in Mathlib `n.descFactorial k`).
:::

:::de
*Die Masse einer Liste.* Jede Liste von Zügen ohne eine Kugel zweimal hat dieselbe Masse: eins durch
`#α ⋯ (#α - l.length + 1)`, die Anzahl der geordneten Züge. `n ⋯ (n - k + 1)` ist das Produkt
$`n (n - 1) \cdots (n - k + 1)` aus $`k` Faktoren (in Mathlib `n.descFactorial k`).
:::

:::proofen
Induction on `l`, as `seq_mass` in *Binomial*. `noRepSequence_succ_apply : noRepSequence α (n + 1) {a :: l} = noRepSequence α n {l} * uniformOn ↑(univ \ l.toFinset) {a}`; `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `Nat.descFactorial_succ : n.descFactorial (k + 1) = (n - k) * n.descFactorial k`.
:::

:::proofde
Induktion über `l`, wie `seq_mass` in *Binomial*. `noRepSequence_succ_apply : noRepSequence α (n + 1) {a :: l} = noRepSequence α n {l} * uniformOn ↑(univ \ l.toFinset) {a}`; `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `Nat.descFactorial_succ : n.descFactorial (k + 1) = (n - k) * n.descFactorial k`.
:::
:::solution
```
induction' l with a l ih
rw [List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one]
rw [List.nodup_cons] at h
rw [List.length_cons, noRepSequence_succ_apply, ih h.2, next_mass a l h.2 h.1, one_div_mul_one_div_nat, Nat.descFactorial_succ, mul_comm]
```
:::
::::

::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Urn t f)} (hl : l ∈ withColours t f c) (b : Bool) : #(ofColour t f b \\ l.toFinset) = #(ofColour t f b) - c.count b") (lemma := "card_free") (new := "Finset.card_sdiff, card_inter_ofColour") (group := "chance.count.hyper") (uses := "Finset.card_sdiff, card_inter_ofColour, noRepSequence_mass, next_mass, card_lists_zero_zero, card_lists_zero_succ, rw")
:::en
*The balls left of a colour.* `ofColour t f b` are the balls of colour `b`; `withColours t f c` the
numbered lists without a ball twice whose colours are `c`. After such a list, the balls of colour `b`
left: all of them, but as many as `b` in `c`.
:::

:::de
*Die übrigen Kugeln einer Farbe.* `ofColour t f b` sind die Kugeln der Farbe `b`; `withColours t f c`
die nummerierten Listen ohne eine Kugel zweimal, deren Farben `c` sind. Nach so einer Liste die
übrigen Kugeln der Farbe `b`: alle, bis auf so viele wie `b` in `c`.
:::

:::proofen
`Finset.card_sdiff : #(t \ s) = #t - #(s ∩ t)`, and `card_inter_ofColour : l ∈ withColours t f c → #(l.toFinset ∩ ofColour t f b) = c.count b`.
:::

:::proofde
`Finset.card_sdiff : #(t \ s) = #t - #(s ∩ t)`, und `card_inter_ofColour : l ∈ withColours t f c → #(l.toFinset ∩ ofColour t f b) = c.count b`.
:::
:::solution
```
rw [Finset.card_sdiff, card_inter_ofColour hl b]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) (b : Bool) (c : List Bool) : #(withColours t f (b :: c)) = (#(ofColour t f b) - c.count b) * #(withColours t f c)") (lemma := "card_withColours_succ") (new := "card_withColours_cons, Finset.sum_congr, Finset.sum_const") (group := "chance.count.hyper") (uses := "card_withColours_cons, Finset.sum_congr, card_free, Finset.sum_const, smul_eq_mul, mul_comm, card_inter_ofColour, card_lists_zero_zero, card_lists_zero_succ, noRepSequence_mass, rfl, rw")
:::en
*One ball more.* A list with the colours `b :: c`: a list with the colours `c`, and in front a ball of
colour `b` not yet in it. For each list, the same number of balls.
:::

:::de
*Eine Kugel mehr.* Eine Liste mit den Farben `b :: c`: eine Liste mit den Farben `c`, und vorne eine
Kugel der Farbe `b`, die noch nicht darin ist. Für jede Liste dieselbe Anzahl Kugeln.
:::

:::proofen
`card_withColours_cons : #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #(ofColour t f b \ l.toFinset)`. Under the sum, the level before: `Finset.sum_congr rfl (fun l hl => card_free hl b)`; then `Finset.sum_const`.
:::

:::proofde
`card_withColours_cons : #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #(ofColour t f b \ l.toFinset)`. Unter der Summe das Level davor: `Finset.sum_congr rfl (fun l hl => card_free hl b)`; dann `Finset.sum_const`.
:::
:::solution
```
rw [card_withColours_cons, Finset.sum_congr rfl (fun l hl => card_free hl b), Finset.sum_const, smul_eq_mul, mul_comm]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) (c : List Bool) : #(withColours t f c) = t ⋯ (t - c.count true + 1) * f ⋯ (f - c.count false + 1)") (lemma := "card_withColours") (new := "withColours_nil, card_ofColour_true, card_ofColour_false, mul_assoc, mul_left_comm") (group := "chance.count.hyper") (uses := "withColours_nil, Finset.card_singleton, List.count_nil, Nat.descFactorial_zero, card_withColours_succ, card_ofColour_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm, Nat.descFactorial_succ, mul_left_comm, card_ofColour_true, Bool.not_true, mul_assoc, List.length_nil, add_zero, add_assoc, mul_comm, card_withColours_cons, card_inter_ofColour, card_free, card_lists_zero_zero, cases, induction', rw")
:::en
*Mid-boss: count the numbered lists.* With the colours `c`, $`k` times `true` and $`m` times `false`:
$`t (t - 1) \cdots` for the `true` balls, $`k` factors, times $`f (f - 1) \cdots`, $`m` factors.
:::

:::de
*Zwischenboss: die nummerierten Listen zählen.* Mit den Farben `c`, $`k`-mal `true` und $`m`-mal
`false`: $`t (t - 1) \cdots` für die `true`-Kugeln, $`k` Faktoren, mal $`f (f - 1) \cdots`, $`m`
Faktoren.
:::

:::proofen
Induction on `c` (`induction' c with b c ih`), and in the step two cases, `cases b`. `card_ofColour_true : #(ofColour t f true) = t`; `count_true_cons` and `count_false_cons` as in *Binomial*; `Nat.descFactorial_succ`.
:::

:::proofde
Induktion über `c` (`induction' c with b c ih`), und im Schritt zwei Fälle, `cases b`. `card_ofColour_true : #(ofColour t f true) = t`; `count_true_cons` und `count_false_cons` wie in *Binomial*; `Nat.descFactorial_succ`.
:::
:::solution
```
induction' c with b c ih
rw [withColours_nil, Finset.card_singleton, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero]
cases b
rw [card_withColours_succ, ih, card_ofColour_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
rw [card_withColours_succ, ih, card_ofColour_true, count_true_cons, count_false_cons, Bool.not_true, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) (c : List Bool) : ∑ l ∈ withColours t f c, noRepSequence (Urn t f) c.length {l} = #(withColours t f c) / (t + f) ⋯ (t + f - c.length + 1)") (lemma := "sum_mass") (new := "intro, sum_withColours, mul_one_div, mem_withColours, List.length_map, Fintype.card_sum, Fintype.card_fin") (group := "chance.count.hyper") (uses := "sum_withColours, mul_one_div, mem_withColours, List.length_map, noRepSequence_mass, Fintype.card_sum, Fintype.card_fin, mul_assoc, mul_left_comm, card_withColours_cons, List.length_nil, intro, rw")
:::en
*The colours `c`.* All lists with the colours `c` together: each has the mass of *the mass of a list*.
:::

:::de
*Die Farben `c`.* Alle Listen mit den Farben `c` zusammen: Jede hat die Masse aus *die Masse einer
Liste*.
:::

:::proofen
`sum_withColours` with `(x := …)`, the mass of each list, as `sum_lists` in *Binomial*; it leaves the goal that each term is `x`. `mem_withColours : l ∈ withColours t f c ↔ l.Nodup ∧ l.map Sum.isLeft = c`.
:::

:::proofde
`sum_withColours` mit `(x := …)`, der Masse jeder Liste, wie `sum_lists` in *Binomial*; es lässt das Ziel, dass jeder Summand `x` ist. `mem_withColours : l ∈ withColours t f c ↔ l.Nodup ∧ l.map Sum.isLeft = c`.
:::
:::solution
```
rw [sum_withColours (x := 1 / ((t + f).descFactorial c.length : ℕ)), mul_one_div]
intro l hl
rw [mem_withColours] at hl
rw [← hl.2, List.length_map, noRepSequence_mass l hl.1, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = (k + m).choose k * (↑(t ⋯ (t - k + 1) * f ⋯ (f - m + 1)) / (t + f) ⋯ (t + f - (k + m) + 1))") (lemma := "hyper_desc") (new := "hyper_apply") (group := "chance.count.hyper") (uses := "hyper_apply, sum_lists, card_lists, sum_mass, card_withColours, count_false_eq, Nat.add_sub_cancel_left, sum_withColours, List.length_map, card_withColours_cons, List.length_nil, intro, rw")
:::en
*As in Binomial.* `hyper_apply` sorts the drawn lists by their colours: a sum over the colour lists
`lists n k` of *Binomial*. Each colour list gives the same.
:::

:::de
*Wie in Binomial.* `hyper_apply` sortiert die gezogenen Listen nach ihren Farben: eine Summe über die
Farblisten `lists n k` aus *Binomial*. Jede Farbliste gibt dasselbe.
:::

:::proofen
`hyper_apply : hyper t f n {k} = ∑ c ∈ lists n k, ∑ l ∈ withColours t f c, noRepSequence (Urn t f) n {l}`; then `sum_lists` with `(c := …)` and `card_lists`, as in `binom_formula`.
:::

:::proofde
`hyper_apply : hyper t f n {k} = ∑ c ∈ lists n k, ∑ l ∈ withColours t f c, noRepSequence (Urn t f) n {l}`; dann `sum_lists` mit `(c := …)` und `card_lists`, wie in `binom_formula`.
:::
:::solution
```
rw [hyper_apply, sum_lists (c := ((t.descFactorial k * f.descFactorial m : ℕ) / ((t + f).descFactorial (k + m) : ℕ))), card_lists]
intro c h1 h2
rw [← h1, sum_mass, card_withColours, count_false_eq, h1, h2, Nat.add_sub_cancel_left]
```
:::
::::

::::leanonly (proof := "(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)") (lemma := "factorials") (new := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, ring") (group := "chance.count.hyper") (uses := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.add_sub_cancel_left, hyper_desc, sum_mass, Nat.descFactorial_zero, Nat.descFactorial_succ, ring, rw")
:::en
*Factorials.* $`\binom{k + m}{k} k! \, m! = (k + m)!`.
:::

:::de
*Fakultäten.* $`\binom{k + m}{k} k! \, m! = (k + m)!`.
:::

:::proofen
`Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k ! * (n - k)! = n !`, backwards, with `Nat.le_add_right k m : k ≤ k + m`; then `ring` sorts the factors.
:::

:::proofde
`Nat.choose_mul_factorial_mul_factorial : k ≤ n → n.choose k * k ! * (n - k)! = n !`, rückwärts, mit `Nat.le_add_right k m : k ≤ k + m`; dann sortiert `ring` die Faktoren.
:::
:::solution
```
rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m), Nat.add_sub_cancel_left]
ring
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)") (lemma := "hyper_formula") (new := "Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, Nat.cast_ne_zero, ENNReal.natCast_ne_top, push_cast, ENNReal.mul_div_mul_left, Nat.factorial_ne_zero") (group := "chance.count.hyper") (uses := "hyper_desc, Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, factorials, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_zero, Nat.descFactorial_succ, exact, push_cast, rw")
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls among $`k + m` drawn: the chance
is $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln unter $`k + m`
gezogenen: Die Chance ist $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::proofen
`Nat.descFactorial_eq_factorial_mul_choose : n ⋯ (n - k + 1) = k ! * n.choose k`, three times; the factorials (level before) after `← mul_div_assoc` and `← Nat.cast_mul`; `push_cast`; and `ENNReal.mul_div_mul_left : c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b`.
:::

:::proofde
`Nat.descFactorial_eq_factorial_mul_choose : n ⋯ (n - k + 1) = k ! * n.choose k`, dreimal; die Fakultäten (Level davor) nach `← mul_div_assoc` und `← Nat.cast_mul`; `push_cast`; und `ENNReal.mul_div_mul_left : c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b`.
:::
:::solution
```
rw [hyper_desc, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, ← mul_div_assoc, ← Nat.cast_mul, factorials]
push_cast
rw [ENNReal.mul_div_mul_left]
rw [Nat.cast_ne_zero]
exact Nat.factorial_ne_zero _
exact ENNReal.natCast_ne_top _
```
:::
::::
