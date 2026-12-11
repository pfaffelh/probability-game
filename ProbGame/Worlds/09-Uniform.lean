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
`S`, as `uniformOn S`:
:::

:::de
Jeder Punkt einer endlichen Menge mit derselben Chance: die *Gleichverteilung*. Mathlib hat sie für jede
Menge `S`, als `uniformOn S`:
:::

```
def uniformOn (S : Set α) : Measure α := count[|S]       -- count conditioned on S
def cond (S : Set α) : Measure α := (μ S)⁻¹ • μ.restrict S  -- μ[|S]
def count : Measure α := sum dirac                       -- one for each point
```

:::en
So `uniformOn S` is $`\frac{1}{\#S} \sum_{a \in S} \delta_a`: the counting measure (a `dirac` at each
point), restricted to `S` and divided by the number of points of `S`. For a finite set `S` (a `Finset`),
the chance of `T` is the share of `S` that lies in `T`:
:::

:::de
Also ist `uniformOn S` gleich $`\frac{1}{\#S} \sum_{a \in S} \delta_a`: das Zählmaß (ein `dirac` in
jedem Punkt), eingeschränkt auf `S` und geteilt durch die Anzahl der Punkte von `S`. Für eine endliche
Menge `S` (ein `Finset`) ist die Chance von `T` der Anteil von `S`, der in `T` liegt:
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
The uniform distribution on a finite set: first a point, a die, then the rule of Laplace, *favourable by
possible*, for a map. In Lean only.
:::

:::de
Die Gleichverteilung auf einer endlichen Menge: zuerst ein Punkt, ein Würfel, dann die Regel von Laplace,
*günstige durch mögliche*, für eine Abbildung. Nur in Lean.
:::

::::leanonly (proof := "{α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S : Finset α) (b : α) (hb : b ∈ S) : uniformOn (S : Set α) {b} = 1 / #S") (lemma := "uniform_singleton") (new := "uniformOn_apply_finset, Finset.coe_singleton, Finset.inter_singleton_of_mem, Finset.card_singleton, Nat.cast_one") (group := "chance.count.hyper") (uses := "Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem, Finset.card_singleton, Nat.cast_one, Nat.choose_zero_right, Nat.choose_zero_succ, Nat.choose_succ_succ', rw")
:::en
*A point.* Each point `b` of `S` has the chance $`1 / \#S`.
:::

:::de
*Ein Punkt.* Jeder Punkt `b` von `S` hat die Chance $`1 / \#S`.
:::

:::proofen
`{b}` is a `Set` here; `uniformOn_apply_finset` wants `↑{b}`, a `Finset` made a set: `Finset.coe_singleton : ↑{a} = {a}`, backwards. Then `Finset.inter_singleton_of_mem : a ∈ s → s ∩ {a} = {a}`.
:::

:::proofde
`{b}` ist hier eine `Set`; `uniformOn_apply_finset` will `↑{b}`, ein `Finset` als Menge: `Finset.coe_singleton : ↑{a} = {a}`, rückwärts. Dann `Finset.inter_singleton_of_mem : a ∈ s → s ∩ {a} = {a}`.
:::
:::solution
```
rw [← Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem hb, Finset.card_singleton, Nat.cast_one]
```
:::
::::
::::leanonly (proof := ": uniformOn ((univ : Finset (Fin 6)) : Set (Fin 6)) (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) = 3 / 6") (new := "Finset.univ_inter, Finset.card_univ, Fintype.card_fin") (group := "chance.count.hyper") (uses := "uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin, uniform_singleton, Finset.coe_singleton, Finset.inter_singleton_of_mem, Finset.card_singleton, rfl, rw")
:::en
*A die, an even number.* The faces of a fair die are `Fin 6`, the numbers `0, 1, …, 5`; `univ` are
all of them. Three faces of six are even.
:::

:::de
*Ein Würfel, eine gerade Zahl.* Die Seiten eines fairen Würfels sind `Fin 6`, die Zahlen `0, 1, …, 5`;
`univ` sind sie alle. Drei Seiten von sechs sind gerade.
:::

:::proofen
`uniformOn_apply_finset`; `univ ∩ T` is `T` (`Finset.univ_inter`), `univ` has `Fintype.card (Fin 6)` points, which is `6`. The points of `{0, 2, 4}` `rfl` counts itself.
:::

:::proofde
`uniformOn_apply_finset`; `univ ∩ T` ist `T` (`Finset.univ_inter`), `univ` hat `Fintype.card (Fin 6)` Punkte, also `6`. Die Punkte von `{0, 2, 4}` zählt `rfl` selbst.
:::
:::solution
```
rw [uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
rfl
```
:::
::::

::::leanonly (proof := "{α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S : Finset α) (h : S.Nonempty) : uniformOn (S : Set α) (S : Set α) = 1") (lemma := "uniform_self") (new := "Finset.inter_self, ENNReal.div_self, Nat.cast_ne_zero, Finset.card_ne_zero, ENNReal.natCast_ne_top") (group := "chance.count.hyper") (uses := "uniformOn_apply_finset, Finset.inter_self, ENNReal.div_self, Nat.cast_ne_zero, Finset.card_ne_zero, ENNReal.natCast_ne_top, uniform_singleton, Nat.cast_one, Nat.choose_zero_right, Nat.choose_zero_succ, exact, rw")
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

::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] : S ∩ ({a | p a} : Finset α) = {a ∈ S | p a}") (lemma := "inter_filter_univ") (new := "Finset.inter_filter, Finset.inter_univ") (group := "chance.count.hyper") (uses := "Finset.inter_filter, Finset.inter_univ, uniform_self, uniform_singleton, Finset.inter_self, ENNReal.div_self, rw")
:::en
*With a property.* `{a | p a}` are all points with the property `p`, `{a ∈ S | p a}` those in `S`,
both as a `Finset`. The points of `S` that lie in `{a | p a}`: the same. (Lean calls this
`Finset.filter`: `S` filtered by `p`, hence the names.)
:::

:::de
*Mit einer Eigenschaft.* `{a | p a}` sind alle Punkte mit der Eigenschaft `p`, `{a ∈ S | p a}` die in
`S`, beide als `Finset`. Die Punkte von `S`, die in `{a | p a}` liegen: dieselben. (Lean nennt das
`Finset.filter`: `S` gefiltert nach `p`, daher die Namen.)
:::

:::proofen
`Finset.inter_filter` takes the property out of `∩`.
:::

:::proofde
`Finset.inter_filter` holt die Eigenschaft aus dem `∩`.
:::
:::solution
```
rw [Finset.inter_filter, Finset.inter_univ]
```
:::
::::

::::leanonly (proof := ": (do_rand let x ← uniformOn ((univ : Finset (Fin 6)) : Set (Fin 6)); return (x : ℕ) % 2) {0} = 3 / 6") (new := "map_apply_filter") (group := "chance.count.hyper") (uses := "bind_dirac_eq_map, map_apply_filter, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin, inter_filter_univ, uniform_self, map_add, map_smul, rfl, rw")
:::en
*Even, through a map.* `x % 2` is the rest of `x` divided by two: `0` for an even face. Where a map
`g` sends the mass, on a finite space: to `b` come the points that `g` sends to `b`, `{a | g a = b}`,
that is $`g^{-1}(\{b\})` as a `Finset` (`map_apply_filter`).
:::

:::de
*Gerade, über eine Abbildung.* `x % 2` ist der Rest von `x` geteilt durch zwei: `0` für eine gerade
Seite. Wohin eine Abbildung `g` die Masse bringt, auf einem endlichen Raum: zu `b` kommen die Punkte,
die `g` nach `b` schickt, `{a | g a = b}`, also $`g^{-1}(\{b\})` als `Finset` (`map_apply_filter`).
:::

:::proofen
First as a map (`bind_dirac_eq_map`), then `map_apply_filter`, then as with the die.
:::

:::proofde
Erst als Abbildung (`bind_dirac_eq_map`), dann `map_apply_filter`, dann wie beim Würfel.
:::
:::solution
```
rw [bind_dirac_eq_map, map_apply_filter, uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
rfl
```
:::
::::

::::leanonly (proof := "{α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (S : Finset α) (g : α → β) (b : β) : (do_rand let a ← uniformOn (S : Set α); return g a) {b} = #{a ∈ S | g a = b} / #S") (lemma := "uniform_map") (group := "chance.count.hyper") (uses := "bind_dirac_eq_map, map_apply_filter, uniformOn_apply_finset, inter_filter_univ, map_add, map_smul, uniform_self, bind_bind, rw")
:::en
*Boss: Laplace for a map.* Draw a point `a` of `S` uniformly and look at `g a`: the chance of `b` is
the number of points of `S` that `g` sends to `b`, $`\#(S \cap g^{-1}(\{b\}))`, divided by the number
of points of `S`.
:::

:::de
*Endgegner: Laplace für eine Abbildung.* Zieh einen Punkt `a` von `S` gleichverteilt und schau auf
`g a`: Die Chance von `b` ist die Anzahl der Punkte von `S`, die `g` nach `b` schickt,
$`\#(S \cap g^{-1}(\{b\}))`, geteilt durch die Anzahl der Punkte von `S`.
:::

:::proofen
Four of your rules, one after the other.
:::

:::proofde
Vier deiner Regeln, eine nach der anderen.
:::
:::solution
```
rw [bind_dirac_eq_map, map_apply_filter, uniformOn_apply_finset, inter_filter_univ]
```
:::
::::
