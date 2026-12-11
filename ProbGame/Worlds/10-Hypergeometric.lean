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
An urn with $`t` `true` and $`f` `false` balls; $`n` of them are taken out at once, each choice of $`n`
balls with the same chance. The balls are numbered: the `true` ones are `Fin t`, the `false` ones `Fin f`,
all together `Fin t ⊕ Fin f` (`⊕`: one or the other). A choice is a set `s` of balls with `#s = n`, all of
them are `powersetCard n univ`. `s.toLeft` are the `true` balls in `s`, `s.toRight` the `false` ones.
`hyper t f n`, the *hypergeometric distribution*, is the number of `true` balls in a uniform choice:
:::

:::de
Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln; $`n` davon werden auf einmal herausgenommen, jede
Auswahl von $`n` Kugeln mit derselben Chance. Die Kugeln sind nummeriert: Die `true`-Kugeln sind `Fin t`,
die `false`-Kugeln `Fin f`, alle zusammen `Fin t ⊕ Fin f` (`⊕`: das eine oder das andere). Eine Auswahl ist
eine Menge `s` von Kugeln mit `#s = n`, alle zusammen sind `powersetCard n univ`. `s.toLeft` sind die
`true`-Kugeln in `s`, `s.toRight` die `false`-Kugeln. `hyper t f n`, die *hypergeometrische Verteilung*,
ist die Anzahl der `true`-Kugeln in einer gleichverteilten Auswahl:
:::

```
def hyper (t f n : ℕ) : Measure ℕ :=
  (uniformOn ↑(powersetCard n (univ : Finset (Fin t ⊕ Fin f)))).map (fun s => #s.toLeft)

theorem hyper_formula (t f k m : ℕ) (h : k + m ≤ t + f) :
    hyper t f (k + m) {k} * (t + f).choose (k + m) = t.choose k * f.choose m
```
::::

:::en
The hypergeometric distribution, built on *Uniform*: all choices are counted, then the favourable
ones, by splitting a choice into its `true` and its `false` balls. Then Laplace. In Lean only.
:::

:::de
Die hypergeometrische Verteilung, gebaut auf *Gleichverteilung*: Alle Auswahlen werden gezählt, dann
die günstigen, indem eine Auswahl in ihre `true`- und ihre `false`-Kugeln geteilt wird. Dann Laplace. Nur
in Lean.
:::

::::leanonly (proof := "(t f n : ℕ) : hyper t f n = (uniformOn ((powersetCard n (univ : Finset (Fin t ⊕ Fin f)) : Finset _) : Set (Finset (Fin t ⊕ Fin f)))).map (fun s => #s.toLeft)") (lemma := "hyper_def") (group := "chance.count.hyper") (uses := "rfl")
:::en
*Choosing at once.* The definition: a uniform choice of $`n` balls, and the number of `true` balls in it.
:::

:::de
*Auf einmal wählen.* Die Definition: eine gleichverteilte Auswahl von $`n` Kugeln, und die Anzahl der
`true`-Kugeln darin.
:::

:::proofen
The definition itself.
:::

:::proofde
Die Definition selbst.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(t k : ℕ) : #(powersetCard k (univ : Finset (Fin t))) = t.choose k") (lemma := "card_choose_fin") (new := "Finset.card_powersetCard") (group := "chance.count.hyper") (uses := "Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, hyper_def, rw")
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

::::leanonly (proof := "(t f n : ℕ) : #(powersetCard n (univ : Finset (Fin t ⊕ Fin f))) = (t + f).choose n") (lemma := "card_choices") (new := "Fintype.card_sum") (group := "chance.count.hyper") (uses := "Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, card_choose_fin, hyper_def, rw")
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

::::leanonly (proof := "(t f n : ℕ) (h : n ≤ t + f) : (powersetCard n (univ : Finset (Fin t ⊕ Fin f))).Nonempty") (lemma := "choices_nonempty") (new := "Finset.powersetCard_nonempty") (group := "chance.count.hyper") (uses := "Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, card_choices, card_choose_fin, Finset.card_powersetCard, hyper_def, exact, rw")
:::en
*There is a choice.* When there are enough balls.
:::

:::de
*Es gibt eine Auswahl.* Wenn es genug Kugeln gibt.
:::

:::proofen
`Finset.powersetCard_nonempty : (powersetCard n s).Nonempty ↔ n ≤ #s`.
:::

:::proofde
`Finset.powersetCard_nonempty : (powersetCard n s).Nonempty ↔ n ≤ #s`.
:::
:::solution
```
rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
exact h
```
:::
::::

::::leanonly (proof := "(t f k m : ℕ) (s : Finset (Fin t ⊕ Fin f)) (h : #s = k + m) (hk : #s.toLeft = k) : #s.toRight = m") (lemma := "card_toRight") (new := "Finset.card_toLeft_add_card_toRight, Nat.add_left_cancel") (group := "chance.count.hyper") (uses := "Finset.card_toLeft_add_card_toRight, Nat.add_left_cancel, choices_nonempty, card_choices, Nat.cast_ne_zero, Nat.cast_one, exact, rw")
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

::::leanonly (proof := "(t f k m : ℕ) : Set.MapsTo (fun s : Finset (Fin t ⊕ Fin f) => (s.toLeft, s.toRight)) ↑{s ∈ powersetCard (k + m) (univ : Finset (Fin t ⊕ Fin f)) | #s.toLeft = k} ↑(powersetCard k (univ : Finset (Fin t)) ×ˢ powersetCard m (univ : Finset (Fin f)))") (lemma := "split_maps") (new := "intro, Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product, Finset.subset_univ") (group := "chance.count.hyper") (uses := "Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_product, Finset.subset_univ, card_toRight, card_choices, choices_nonempty, card_choose_fin, card_lists_zero_zero, constructor, exact, intro, rw")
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

::::leanonly (proof := "(t f k m : ℕ) : Set.MapsTo (fun p : Finset (Fin t) × Finset (Fin f) => p.1.disjSum p.2) ↑(powersetCard k (univ : Finset (Fin t)) ×ˢ powersetCard m (univ : Finset (Fin f))) ↑{s ∈ powersetCard (k + m) (univ : Finset (Fin t ⊕ Fin f)) | #s.toLeft = k}") (lemma := "join_maps") (new := "Finset.card_disjSum, Finset.toLeft_disjSum") (group := "chance.count.hyper") (uses := "Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_filter, Finset.card_disjSum, Finset.toLeft_disjSum, Finset.subset_univ, split_maps, card_toRight, Nat.add_sub_cancel_left, one_sub_symm, constructor, exact, intro, rw")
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

::::leanonly (proof := "(t f k m : ℕ) : #{s ∈ powersetCard (k + m) (univ : Finset (Fin t ⊕ Fin f)) | #s.toLeft = k} = t.choose k * f.choose m") (lemma := "card_fav") (new := "Finset.card_product, Finset.card_nbij', Finset.toLeft_disjSum_toRight, Finset.toRight_disjSum") (group := "chance.count.hyper") (uses := "card_choose_fin, Finset.card_product, Finset.card_nbij', split_maps, join_maps, Finset.toLeft_disjSum_toRight, Finset.toLeft_disjSum, Finset.toRight_disjSum, card_toRight, card_choices, card_lists_zero_zero, card_lists_zero_succ, apply, exact, intro, rw")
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

::::leanonly (proof := "(t f k m : ℕ) (h : k + m ≤ t + f) : hyper t f (k + m) {k} * ((t + f).choose (k + m) : ℝ≥0∞) = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞)") (lemma := "hyper_formula") (new := "Nat.cast_mul") (group := "chance.count.hyper") (uses := "card_choices, hyper_def, uniform_map_mul, choices_nonempty, card_fav, Nat.cast_mul, card_toRight, card_choose_fin, card_lists_zero_zero, card_lists_zero_succ, rw")
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls in a choice of $`k + m`: the
chance, times $`\binom{t + f}{k + m}`, is $`\binom{t}{k} \binom{f}{m}`.
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln in einer Auswahl von
$`k + m`: Die Chance, mal $`\binom{t + f}{k + m}`, ist $`\binom{t}{k} \binom{f}{m}`.
:::

:::proofen
All choices as a number of points (`card_choices` backwards), then Laplace for a map (*Uniform*), and the favourable ones.
:::

:::proofde
Alle Auswahlen als Anzahl von Punkten (`card_choices` rückwärts), dann Laplace für eine Abbildung (*Gleichverteilung*), und die günstigen.
:::
:::solution
```
rw [← card_choices, hyper_def, uniform_map_mul _ (choices_nonempty t f (k + m) h), card_fav, Nat.cast_mul]
```
:::
::::
