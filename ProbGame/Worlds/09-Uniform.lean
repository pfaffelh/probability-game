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
`S`, as `uniformOn S`; for a finite set `S` (a `Finset`), the chance of `T` is the share of `S` that lies
in `T`:
:::

:::de
Jeder Punkt einer endlichen Menge mit derselben Chance: die *Gleichverteilung*. Mathlib hat sie für jede
Menge `S`, als `uniformOn S`; für eine endliche Menge `S` (ein `Finset`) ist die Chance von `T` der Anteil
von `S`, der in `T` liegt:
:::

```
theorem uniformOn_apply_finset (S T : Finset α) :
    uniformOn ↑S ↑T = #(S ∩ T) / #S
```

:::en
`#S` is the number of points of `S`, `↑S` the same points as a set (`Set α`), as a measure wants it.
:::

:::de
`#S` ist die Anzahl der Punkte von `S`, `↑S` dieselben Punkte als Menge (`Set α`), wie ein Maß sie will.
:::
::::

:::en
The uniform distribution on a finite set: first a die, then the rule of Laplace, *favourable by
possible*, without dividing, and for a map. In Lean only.
:::

:::de
Die Gleichverteilung auf einer endlichen Menge: zuerst ein Würfel, dann die Regel von Laplace,
*günstige durch mögliche*, ohne Teilen, und für eine Abbildung. Nur in Lean.
:::

::::leanonly (proof := ": uniformOn ((univ : Finset (Fin 6)) : Set (Fin 6)) (({2} : Finset (Fin 6)) : Set (Fin 6)) = 1 / 6") (new := "uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Nat.cast_one") (group := "chance.count.hyper") (uses := "uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Nat.cast_one, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ', rfl, rw")
:::en
*A fair die.* Its faces are `Fin 6`, the numbers `0, 1, …, 5`; `univ` are all of them. Each face has
the chance $`1/6`.
:::

:::de
*Ein fairer Würfel.* Seine Seiten sind `Fin 6`, die Zahlen `0, 1, …, 5`; `univ` sind sie alle. Jede
Seite hat die Chance $`1/6`.
:::

:::proofen
`uniformOn_apply_finset`, then count: `univ ∩ T` is `T`, `{2}` has one point, `univ` has `Fintype.card (Fin 6)`, which is `6`.
:::

:::proofde
`uniformOn_apply_finset`, dann zählen: `univ ∩ T` ist `T`, `{2}` hat einen Punkt, `univ` hat `Fintype.card (Fin 6)`, also `6`.
:::
:::solution
```
rw [uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_fin, Nat.cast_one]
rfl
```
:::
:::solution
```
rw [uniformOn_apply_finset]
rfl
```
:::
::::

::::leanonly (proof := ": uniformOn ((univ : Finset (Fin 6)) : Set (Fin 6)) (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) = 3 / 6") (group := "chance.count.hyper") (uses := "uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin, Finset.card_singleton, Nat.cast_one, Nat.choose_zero_right, Nat.choose_zero_succ, rfl, rw")
:::en
*An even number.* Three faces of six.
:::

:::de
*Eine gerade Zahl.* Drei Seiten von sechs.
:::

:::proofen
As before; the points of `{0, 2, 4}` `rfl` counts itself.
:::

:::proofde
Wie eben; die Punkte von `{0, 2, 4}` zählt `rfl` selbst.
:::
:::solution
```
rw [uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
rfl
```
:::
::::

::::leanonly (proof := "{α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S : Finset α) (h : S.Nonempty) : uniformOn (S : Set α) (S : Set α) = 1") (lemma := "uniform_self") (new := "Finset.inter_self, ENNReal.div_self, Nat.cast_ne_zero, Finset.card_ne_zero, ENNReal.natCast_ne_top") (group := "chance.count.hyper") (uses := "uniformOn_apply_finset, Finset.inter_self, ENNReal.div_self, Nat.cast_ne_zero, Finset.card_ne_zero, ENNReal.natCast_ne_top, Nat.cast_one, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ', exact, rw")
:::en
*All of it.* For a set `S` with a point (`S.Nonempty`), `uniformOn S` is a distribution: all of `S` has
the chance one.
:::

:::de
*Alles.* Für eine Menge `S` mit einem Punkt (`S.Nonempty`) ist `uniformOn S` eine Verteilung: Ganz `S`
hat die Chance eins.
:::

:::proofen
`#S / #S = 1` only when `#S` is neither `0` nor `∞`: `rw [ENNReal.div_self]` leaves these two as goals.
:::

:::proofde
`#S / #S = 1` nur, wenn `#S` weder `0` noch `∞` ist: `rw [ENNReal.div_self]` lässt diese beiden als Ziele.
:::
:::solution
```
rw [uniformOn_apply_finset, Finset.inter_self, ENNReal.div_self]
rw [Nat.cast_ne_zero, Finset.card_ne_zero]
exact h
exact ENNReal.natCast_ne_top _
```
:::
::::

::::leanonly (proof := "{α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S T : Finset α) (h : S.Nonempty) : uniformOn (S : Set α) (T : Set α) * #S = #(S ∩ T)") (lemma := "uniform_mul_card") (new := "ENNReal.div_mul_cancel") (group := "chance.count.hyper") (uses := "uniformOn_apply_finset, ENNReal.div_mul_cancel, Nat.cast_ne_zero, Finset.card_ne_zero, ENNReal.natCast_ne_top, Nat.cast_one, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ', exact, rw")
:::en
*Laplace.* The chance of `T`, times the number of all points, is the number of points in `T`:
favourable by possible, multiplied out.
:::

:::de
*Laplace.* Die Chance von `T`, mal die Anzahl aller Punkte, ist die Anzahl der Punkte in `T`: günstige
durch mögliche, ausmultipliziert.
:::

:::proofen
`ENNReal.div_mul_cancel : a ≠ 0 → a ≠ ∞ → b / a * a = b`, as in the level before.
:::

:::proofde
`ENNReal.div_mul_cancel : a ≠ 0 → a ≠ ∞ → b / a * a = b`, wie im Level davor.
:::
:::solution
```
rw [uniformOn_apply_finset, ENNReal.div_mul_cancel]
rw [Nat.cast_ne_zero, Finset.card_ne_zero]
exact h
exact ENNReal.natCast_ne_top _
```
:::
::::

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] : S ∩ univ.filter p = S.filter p") (lemma := "inter_filter_univ") (new := "Finset.inter_filter, Finset.inter_univ") (group := "chance.count.hyper") (uses := "Finset.inter_filter, Finset.inter_univ, uniform_mul_card, uniform_self, ENNReal.div_mul_cancel, Nat.cast_ne_zero, rw")
:::en
*With a property.* `S.filter p` are the points of `S` with the property `p`, also written
`{a ∈ S | p a}`. The points of `S` that lie in `univ.filter p`: the same.
:::

:::de
*Mit einer Eigenschaft.* `S.filter p` sind die Punkte von `S` mit der Eigenschaft `p`, auch
`{a ∈ S | p a}` geschrieben. Die Punkte von `S`, die in `univ.filter p` liegen: dieselben.
:::

:::proofen
`Finset.inter_filter` takes the `filter` out of `∩`.
:::

:::proofde
`Finset.inter_filter` holt das `filter` aus dem `∩`.
:::
:::solution
```
rw [Finset.inter_filter, Finset.inter_univ]
```
:::
::::

::::leanonly (proof := ": (uniformOn ((univ : Finset (Fin 6)) : Set (Fin 6))).map (fun x : Fin 6 => (x : ℕ) % 2) {0} = 3 / 6") (new := "map_apply_filter") (group := "chance.count.hyper") (uses := "map_apply_filter, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin, inter_filter_univ, uniform_mul_card, map_add, map_smul, rfl, rw")
:::en
*Even, through a map.* `x % 2` is the rest of `x` divided by two: `0` for an even face. Where a map
`g` sends the mass, on a finite space: to `b` come the points that `g` sends to `b`, `univ.filter
(fun a => g a = b)` (`map_apply_filter`).
:::

:::de
*Gerade, über eine Abbildung.* `x % 2` ist der Rest von `x` geteilt durch zwei: `0` für eine gerade
Seite. Wohin eine Abbildung `g` die Masse bringt, auf einem endlichen Raum: zu `b` kommen die Punkte,
die `g` nach `b` schickt, `univ.filter (fun a => g a = b)` (`map_apply_filter`).
:::

:::proofen
`map_apply_filter`, then as with the die.
:::

:::proofde
`map_apply_filter`, dann wie beim Würfel.
:::
:::solution
```
rw [map_apply_filter, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
rfl
```
:::
::::

::::leanonly (proof := "{α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (S : Finset α) (h : S.Nonempty) (g : α → β) (b : β) : (uniformOn (S : Set α)).map g {b} * #S = #(S.filter (fun a => g a = b))") (lemma := "uniform_map_mul") (group := "chance.count.hyper") (uses := "map_apply_filter, uniform_mul_card, inter_filter_univ, map_add, map_smul, uniform_self, map_bind, rw")
:::en
*Boss: Laplace for a map.* Draw a point of `S` uniformly and look at `g` of it: the chance of `b`,
times the number of points of `S`, is the number of points of `S` that `g` sends to `b`.
:::

:::de
*Endgegner: Laplace für eine Abbildung.* Zieh einen Punkt von `S` gleichverteilt und schau auf `g`
davon: Die Chance von `b`, mal die Anzahl der Punkte von `S`, ist die Anzahl der Punkte von `S`, die
`g` nach `b` schickt.
:::

:::proofen
Three of your rules, one after the other.
:::

:::proofde
Drei deiner Regeln, eine nach der anderen.
:::
:::solution
```
rw [map_apply_filter, uniform_mul_card S _ h, inter_filter_univ]
```
:::
::::
