import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Uniform" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
Each point of a finite set with the same chance: the *uniform distribution*. Mathlib has it for any set
`S : Set α`, as `uniformOn S`:
:::

:::de
Jeder Punkt einer endlichen Menge mit derselben Chance: die *Gleichverteilung*. Mathlib hat sie für jede
Menge `S : Set α`, als `uniformOn S`:
:::

```
def uniformOn (S : Set α) : Measure α := (count S)⁻¹ • count.restrict S
def count : Measure α := sum dirac      -- one for each point
```

:::en
So `uniformOn S` should be $`\frac{1}{\#S} \sum_{a \in S} \delta_a`: the counting measure (a `dirac` at
each point), restricted to `S` and divided by the number of points of `S`. That is the first level.
The goal of this world is to show that the probability of a set is a fraction of the number of
favourable cases to the number of all cases:
:::

:::de
Also sollte `uniformOn S` gleich $`\frac{1}{\#S} \sum_{a \in S} \delta_a` sein: das Zählmaß (ein `dirac`
in jedem Punkt), eingeschränkt auf `S` und geteilt durch die Anzahl der Punkte von `S`. Das ist das erste
Level. Das Ziel dieser Welt ist zu zeigen, dass die Wahrscheinlichkeit einer Menge der Bruch aus der
Anzahl der günstigen Fälle und der Anzahl aller Fälle ist:
:::

```
theorem uniformOn_apply_finset (S T : Finset α) :
    uniformOn S (T : Set α) = #(S ∩ T) / #S
```

:::en
`#S` is the number of points of `S`. Note that Lean distinguishes between sets (`Set`) and finite sets
(`Finset`). Every `Finset` can be changed to a `Set` (as every `x : ℝ≥0` can be changed to `x : ℝ`).
However, `#` (i.e. the cardinality) only works for `Finset`s, but not for `Set`s.
:::

:::de
`#S` ist die Anzahl der Punkte von `S`. Beachte, dass Lean zwischen Mengen (`Set`) und endlichen Mengen
(`Finset`) unterscheidet. Jedes `Finset` kann man in ein `Set` umwandeln (so wie man jedes `x : ℝ≥0` in
`x : ℝ` umwandeln kann). `#` (die Mächtigkeit) gibt es allerdings nur für `Finset`s, nicht für `Set`s.
:::
::::

:::en
The uniform distribution on a finite set: first as a sum of diracs, from it the share of `S` in `T`,
then the rule of Laplace, *favourable by possible*, for a map. In Lean only.
:::

:::de
Die Gleichverteilung auf einer endlichen Menge: zuerst als Summe von Diracs, daraus der Anteil von `S`
in `T`, dann die Regel von Laplace, *günstige durch mögliche*, für eine Abbildung. Nur in Lean.
:::

:::::leanonly (proof := "{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S : Finset α) : uniformOn S = (#S : ℝ≥0∞)⁻¹ • ∑ a ∈ S, dirac a") (lemma := "uniformOn_eq_sum") (new := "uniformOn_def, Measure.count_apply_finset, count_restrict_finset") (group := "chance.count.hyper") (uses := "uniformOn_def, Measure.count_apply_finset, count_restrict_finset, rw")
::::hint (anchor := "statement")
:::en
The uniform distribution on `S : Finset α`: a `dirac` at each point of `S`, each with the
weight $`1 / \#S`.
:::

:::de
Die Gleichverteilung auf `S : Finset α`: ein `dirac` in jedem Punkt von `S`, jeder mit
dem Gewicht $`1 / \#S`.
:::
::::

:::en
*A sum of diracs.*
:::

:::de
*Eine Summe von Diracs.*
:::

:::solution
```
rw [uniformOn_def, Measure.count_apply_finset, count_restrict_finset]
```
:::
:::::

:::::leanonly (proof := "{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (a : α) (T : Finset α) : dirac a T = if a ∈ T then 1 else 0") (lemma := "dirac_apply_finset") (new := "Measure.dirac_apply, Set.indicator_apply, Pi.one_apply, Finset.mem_coe") (group := "chance.count.hyper") (uses := "Measure.dirac_apply, Set.indicator_apply, Finset.mem_coe, Pi.one_apply, uniformOn_eq_sum, uniformOn_def, Measure.count_apply_finset, count_restrict_finset, rw, simp_rw")
::::hint (anchor := "statement")
:::en
For `a : α`, `dirac a` gives a set `T : Finset α` the mass one if `a` lies in `T`, else zero.
:::

:::de
Für `a : α` gibt `dirac a` einer Menge `T : Finset α` die Masse eins, wenn `a` in `T` liegt, sonst null.
:::
::::

:::en
*A dirac at a set.*
:::

:::de
*Ein Dirac bei einer Menge.*
:::

:::solution
```
rw [Measure.dirac_apply, Set.indicator_apply]
simp_rw [Finset.mem_coe, Pi.one_apply]
```
:::
:::::

:::::leanonly (proof := "{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S T : Finset α) : (∑ a ∈ S, dirac a) T = #(S ∩ T)") (lemma := "sum_dirac_apply") (new := "sum_apply, Finset.sum_boole, Finset.filter_mem_eq_inter") (group := "chance.count.hyper") (uses := "sum_apply, dirac_apply_finset, Finset.sum_boole, Finset.filter_mem_eq_inter, uniformOn_eq_sum, dirac_zero_succ, dirac_bind, dirac_self, rw, simp_rw")
::::hint (anchor := "statement")
:::en
The sum of the diracs of `S : Finset α`, at `T : Finset α`: one for each point of `S` in `T`.
:::

:::de
Die Summe der Diracs von `S : Finset α`, bei `T : Finset α`: eins für jeden Punkt von `S` in `T`.
:::
::::

:::en
*Diracs count.*
:::

:::de
*Diracs zählen.*
:::

:::solution
```
rw [sum_apply]
simp_rw [dirac_apply_finset]
rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
```
:::
:::::

:::::leanonly (proof := "{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S T : Finset α) : uniformOn S (T : Set α) = #(S ∩ T) / #S") (lemma := "uniformOn_apply_finset") (new := "ENNReal.div_eq_inv_mul") (group := "chance.count.hyper") (uses := "uniformOn_eq_sum, smul_apply, sum_dirac_apply, smul_eq_mul, ENNReal.div_eq_inv_mul, sum_apply, dirac_apply_finset, uniformOn_def, Finset.sum_boole, rw")
::::hint (anchor := "statement")
:::en
Mathlib's rule for the uniform distribution on a finite set `S : Finset α`,
now proved by you: the number of points of `S` in `T : Finset α`, divided by the number of points of `S`.
:::

:::de
Die Regel von Mathlib für die Gleichverteilung auf einer endlichen Menge
`S : Finset α`, jetzt von dir bewiesen: die Anzahl der Punkte von `S` in `T : Finset α`, geteilt durch die Anzahl der Punkte von
`S`.
:::
::::

:::en
*The share of `S` in `T`.*
:::

:::de
*Der Anteil von `S` in `T`.*
:::

:::solution
```
rw [uniformOn_eq_sum, smul_apply, sum_dirac_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]
```
:::
:::::

::::leanonly (proof := "{α : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] (S : Finset α) (b : α) (hb : b ∈ S) : uniformOn S {b} = 1 / #S") (lemma := "uniformOn_apply_singleton") (new := "Finset.coe_singleton, Finset.inter_singleton_of_mem, Finset.card_singleton, Nat.cast_one") (group := "chance.count.hyper") (uses := "Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem, Finset.card_singleton, Nat.cast_one, uniformOn_def, uniformOn_eq_sum, sum_dirac_apply, Nat.choose_zero_right, rw")
:::en
*One point.*
:::

:::de
*Ein Punkt.*
:::

:::solution
```
rw [← Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem hb, Finset.card_singleton, Nat.cast_one]
```
:::
::::

:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] (S : Finset α) (p : α → Prop) [decp : DecidablePred p] : S ∩ {a ∈ S | p a} = {a ∈ S | p a}") (lemma := "inter_filter_self") (new := "Finset.inter_filter, Finset.inter_self") (group := "chance.count.hyper") (uses := "Finset.inter_filter, Finset.inter_self, uniformOn_apply_singleton, uniformOn_apply_finset, Finset.coe_singleton, Finset.inter_singleton_of_mem, rw")
::::hint (anchor := "statement")
:::en
`{a ∈ S | p a}` are the points of `S` with the property `p : α → Prop`. Those of
them that lie in `S`: all of them.
:::

:::de
`{a ∈ S | p a}` sind die Punkte von `S` mit der Eigenschaft `p : α → Prop`.
Die davon, die in `S` liegen: alle.
:::
::::

:::en
*With a property.*
:::

:::de
*Mit einer Eigenschaft.*
:::

:::solution
```
rw [Finset.inter_filter, Finset.inter_self]
```
:::
:::::

:::::leanonly (proof := "{α β : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [mβ : MeasurableSpace β] [sβ : MeasurableSingletonClass β] [decβ : DecidableEq β] (S : Finset α) (g : α → β) (b : β) : (uniformOn (S : Set α)).map g {b} = uniformOn (S : Set α) ↑{a ∈ S | g a = b}") (lemma := "map_uniformOn_apply_singleton") (new := "map_apply_preimage, Set.preimage_singleton, uniformOn_inter_finset, Set.inter_ofPred_eq_sep, Finset.coe_filter") (group := "chance.count.hyper") (uses := "map_apply_preimage, Set.preimage_singleton, uniformOn_inter_finset, Set.inter_ofPred_eq_sep, Finset.coe_filter, Finset.mem_coe, uniformOn_apply_singleton, uniformOn_def, uniformOn_eq_sum, map_one_add_apply_succ, rw, simp_rw, -inter_filter_self, +uniformOn_apply_finset")
::::hint (anchor := "statement")
:::en
The map `g` sends to `b` the mass of the points it sends to `b`, the preimage `g ⁻¹' {b}`. The uniform
distribution on `S` sees only the part of it in `S`, and that is `{a ∈ S | g a = b}`.
:::

:::de
Die Abbildung `g` schickt nach `b` die Masse der Punkte, die sie nach `b` schickt, das Urbild
`g ⁻¹' {b}`. Die Gleichverteilung auf `S` sieht davon nur den Teil in `S`, und das ist `{a ∈ S | g a = b}`.
:::
::::

:::en
*Where the points go.*
:::

:::de
*Wohin die Punkte gehen.*
:::

:::solution
```
rw [map_apply_preimage, Set.preimage_singleton, ← uniformOn_inter_finset, Set.inter_ofPred_eq_sep, Finset.coe_filter]
simp_rw [Finset.mem_coe]
```
:::
:::solution
```
rw [map_apply_preimage, Set.preimage_singleton]
rw [← uniformOn_inter_finset, Set.inter_ofPred_eq_sep]
rw [Finset.coe_filter]
simp_rw [Finset.mem_coe]
```
:::
:::::

:::::leanonly (proof := "{α β : Type} [mα : MeasurableSpace α] [dα : DiscreteMeasurableSpace α] [decα : DecidableEq α] [mβ : MeasurableSpace β] [sβ : MeasurableSingletonClass β] [decβ : DecidableEq β] (S : Finset α) (g : α → β) (b : β) : (do_draw let a ← uniformOn S; dirac (g a)) {b} = #{a ∈ S | g a = b} / #S") (lemma := "uniformOn_bind_dirac_apply") (new := "") (group := "chance.count.hyper") (uses := "bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self, map_apply_preimage, uniformOn_inter_finset, uniformOn_apply_singleton, uniformOn_def, rw")
::::hint (anchor := "statement")
:::en
Draw a point `a` of `S : Finset α` uniformly and look at `g a`, for `g : α → β`. To `b` come the
points of `S` that `g` sends to `b`, `{a ∈ S | g a = b}` (`map_uniformOn_apply_singleton`). So the
chance of `b` is their number, divided by the number of points of `S`.
:::

:::de
Zieh einen Punkt `a` von `S : Finset α` gleichverteilt und schau auf
`g a`, für `g : α → β`. Zu `b` kommen die Punkte von `S`,
die `g` nach `b` schickt, `{a ∈ S | g a = b}` (`map_uniformOn_apply_singleton`). Also ist die Chance
von `b` ihre Anzahl, geteilt durch die Anzahl der Punkte von `S`.
:::
::::

:::en
*Boss: Laplace for a map.*
:::

:::de
*Endgegner: Laplace für eine Abbildung.*
:::

:::solution
```
rw [bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self]
```
:::
:::::
