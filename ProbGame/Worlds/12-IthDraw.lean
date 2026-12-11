import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "The i-th Draw" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
The urn `Urn t f` again; now $`n` balls are drawn one after the other, without putting them back. A
draw is a map `e : Fin n ↪ Urn t f`: `e i` is the ball of the `i`-th draw, and `↪` says that no ball
comes twice (an *embedding*, an injective map). Each draw with the same chance:
:::

:::de
Wieder die Urne `Urn t f`; jetzt werden $`n` Kugeln eine nach der anderen gezogen, ohne sie
zurückzulegen. Ein Zug ist eine Abbildung `e : Fin n ↪ Urn t f`: `e i` ist die Kugel des `i`-ten Zuges,
und `↪` sagt, dass keine Kugel zweimal kommt (eine *Einbettung*, eine injektive Abbildung). Jeder Zug
mit derselben Chance:
:::

```
def draw (t f n : ℕ) : Measure (Fin n ↪ Urn t f) := uniformOn ↑(univ : Finset (Fin n ↪ Urn t f))

theorem draw_uniform (t f n : ℕ) (h : n ≤ t + f) (i : Fin n) :
    (do_rand let e ← draw t f n; dirac (e i)) = uniformOn ↑(univ : Finset (Urn t f))
```
::::

:::en
The `i`-th draw, on its own: whichever `i`, it is a uniform ball of the urn. The way: swap two balls `b`
and `c` in every draw; so `b` comes at the `i`-th draw as often as `c`. In Lean only.
:::

:::de
Der `i`-te Zug, für sich: Welches `i` auch immer, er ist eine gleichverteilte Kugel der Urne. Der Weg:
Vertausche zwei Kugeln `b` und `c` in jedem Zug; also kommt `b` beim `i`-ten Zug so oft wie `c`. Nur in
Lean.
:::

::::leanonly (proof := "(t f n : ℕ) : draw t f n = uniformOn ((univ : Finset (Fin n ↪ Urn t f)) : Set (Fin n ↪ Urn t f))") (lemma := "draw_def") (group := "chance.count.hyper") (uses := "rfl")
:::en
*Drawing in order.* The definition: a uniform draw of $`n` balls, one after the other.
:::

:::de
*Der Reihe nach ziehen.* Die Definition: ein gleichverteilter Zug von $`n` Kugeln, eine nach der
anderen.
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

::::leanonly (proof := "(t f n : ℕ) : #(univ : Finset (Fin n ↪ Urn t f)) = (t + f).descFactorial n") (lemma := "card_draws") (new := "Fintype.card_embedding_eq") (group := "chance.count.hyper") (uses := "Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin, draw_def, rw")
:::en
*All draws.* $`n` of $`t + f` balls in order: $`(t + f)(t + f - 1) \cdots`, $`n` factors, that is
`(t + f).descFactorial n`.
:::

:::de
*Alle Züge.* $`n` von $`t + f` Kugeln der Reihe nach: $`(t + f)(t + f - 1) \cdots`, $`n` Faktoren, also
`(t + f).descFactorial n`.
:::

:::proofen
`Fintype.card_embedding_eq : ‖α ↪ β‖ = ‖β‖.descFactorial ‖α‖`, where `‖α‖` is `Fintype.card α`. Then count `Urn t f` and `Fin n`.
:::

:::proofde
`Fintype.card_embedding_eq : ‖α ↪ β‖ = ‖β‖.descFactorial ‖α‖`, wobei `‖α‖` für `Fintype.card α` steht. Dann `Urn t f` und `Fin n` zählen.
:::
:::solution
```
rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (b c : Urn t f) (e : Fin n ↪ Urn t f) : (e.trans (Equiv.swap b c).toEmbedding).trans (Equiv.swap b c).toEmbedding = e") (lemma := "swap_twice") (new := "Equiv.swap, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_self") (group := "chance.count.hyper") (uses := "Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_self, card_draws, draw_def, Fintype.card_embedding_eq, Fintype.card_sum, ext, rw")
:::en
*Swapped twice.* `Equiv.swap b c` swaps the balls `b` and `c` and leaves the others; `e.trans s` is the
draw `e`, then `s` applied to each ball. Swapped twice: the draw `e` again.
:::

:::de
*Zweimal vertauscht.* `Equiv.swap b c` vertauscht die Kugeln `b` und `c` und lässt die anderen;
`e.trans s` ist der Zug `e`, danach `s` auf jede Kugel angewandt. Zweimal vertauscht: wieder der Zug `e`.
:::

:::proofen
Two draws are equal when they agree at each `j` (`ext j`). Then `Function.Embedding.trans_apply : (e.trans g) j = g (e j)`, `Equiv.toEmbedding_apply`, and `Equiv.swap_apply_self : swap b c (swap b c x) = x`.
:::

:::proofde
Zwei Züge sind gleich, wenn sie bei jedem `j` übereinstimmen (`ext j`). Dann `Function.Embedding.trans_apply : (e.trans g) j = g (e j)`, `Equiv.toEmbedding_apply`, und `Equiv.swap_apply_self : swap b c (swap b c x) = x`.
:::
:::solution
```
ext j
rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_self]
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (i : Fin n) (b c : Urn t f) : Set.MapsTo (fun e : Fin n ↪ Urn t f => e.trans (Equiv.swap b c).toEmbedding) ↑({e | e i = b} : Finset (Fin n ↪ Urn t f)) ↑({e | e i = c} : Finset (Fin n ↪ Urn t f))") (lemma := "swap_maps") (new := "Equiv.swap_apply_left, Finset.mem_univ") (group := "chance.count.hyper") (uses := "Finset.mem_coe, Finset.mem_filter, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.swap_apply_left, Finset.mem_univ, swap_twice, card_draws, Equiv.swap_apply_self, Fintype.card_embedding_eq, constructor, exact, intro, rw")
:::en
*`b` becomes `c`.* A draw with `b` at the `i`-th draw, swapped: `c` at the `i`-th draw.
:::

:::de
*Aus `b` wird `c`.* Ein Zug mit `b` beim `i`-ten Zug, vertauscht: `c` beim `i`-ten Zug.
:::

:::proofen
As in *Hypergeometric*: `intro e he`, the sets as properties, then `Equiv.swap_apply_left : swap b c b = c`.
:::

:::proofde
Wie in *Hypergeometrisch*: `intro e he`, die Mengen als Eigenschaften, dann `Equiv.swap_apply_left : swap b c b = c`.
:::
:::solution
```
intro e he
rw [Finset.mem_coe, Finset.mem_filter] at he
rw [Finset.mem_coe, Finset.mem_filter, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, he.2, Equiv.swap_apply_left]
constructor
exact Finset.mem_univ _
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (i : Fin n) (b c : Urn t f) : #({e | e i = b} : Finset (Fin n ↪ Urn t f)) = #({e | e i = c} : Finset (Fin n ↪ Urn t f))") (lemma := "card_at") (new := "Equiv.swap_comm") (group := "chance.count.hyper") (uses := "Finset.card_nbij', Equiv.swap, swap_maps, Equiv.swap_comm, swap_twice, Equiv.swap_apply_left, Finset.mem_univ, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, apply, exact, intro, rw")
:::en
*As often `b` as `c`.* The draws with `b` at the `i`-th draw are as many as those with `c` there.
:::

:::de
*So oft `b` wie `c`.* Die Züge mit `b` beim `i`-ten Zug sind so viele wie die mit `c` dort.
:::

:::proofen
`Finset.card_nbij'` as in *Hypergeometric*, with the swap both ways: back is the same swap, `Equiv.swap_comm : swap b c = swap c b`.
:::

:::proofde
`Finset.card_nbij'` wie in *Hypergeometrisch*, mit dem Vertauschen in beide Richtungen: zurück ist dasselbe Vertauschen, `Equiv.swap_comm : swap b c = swap c b`.
:::
:::solution
```
apply Finset.card_nbij' (fun e => e.trans (Equiv.swap b c).toEmbedding) (fun e => e.trans (Equiv.swap b c).toEmbedding)
exact swap_maps t f n i b c
rw [Equiv.swap_comm]
exact swap_maps t f n i c b
intro e he
exact swap_twice t f n b c e
intro e he
exact swap_twice t f n b c e
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (i : Fin n) (b : Urn t f) : #({e | e i = b} : Finset (Fin n ↪ Urn t f)) * (t + f) = (t + f).descFactorial n") (lemma := "card_at_mul") (new := "card_fiberwise, Finset.sum_const") (group := "chance.count.hyper") (uses := "card_draws, card_fiberwise, card_at, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, smul_eq_mul, mul_comm, mul_assoc, swap_maps, mul_left_comm, mul_mul_mul_comm, card_fav, rw, simp_rw")
:::en
*`t + f` times as many.* All draws, sorted by their `i`-th ball: $`t + f` parts of the same size.
:::

:::de
*`t + f`-mal so viele.* Alle Züge, sortiert nach ihrer `i`-ten Kugel: $`t + f` gleich große Teile.
:::

:::proofen
`card_fiberwise : #univ = ∑ b, #{a | g a = b}` sorts the draws by `g e = e i`. Under the sum, `card_at` backwards makes all parts that of `b` (`simp_rw`); `Finset.sum_const : ∑ x ∈ s, c = #s • c`.
:::

:::proofde
`card_fiberwise : #univ = ∑ b, #{a | g a = b}` sortiert die Züge nach `g e = e i`. Unter der Summe macht `card_at` rückwärts alle Teile zu dem von `b` (`simp_rw`); `Finset.sum_const : ∑ x ∈ s, c = #s • c`.
:::
:::solution
```
rw [← card_draws, card_fiberwise (fun e : Fin n ↪ Urn t f => e i)]
simp_rw [← card_at t f n i b]
rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_comm]
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (h : n ≤ t + f) (i : Fin n) (b : Urn t f) : #({e | e i = b} : Finset (Fin n ↪ Urn t f)) ≠ 0") (lemma := "card_at_ne_zero") (new := "left_ne_zero_of_mul, Ne, Nat.descFactorial_eq_zero_iff_lt, not_lt") (group := "chance.count.hyper") (uses := "left_ne_zero_of_mul, card_at_mul, Ne, Nat.descFactorial_eq_zero_iff_lt, not_lt, card_fiberwise, card_at, card_draws, card_fav, apply, exact, rw")
:::en
*There is such a draw.* When there are enough balls, `b` comes at the `i`-th draw in some draw.
:::

:::de
*Es gibt so einen Zug.* Wenn es genug Kugeln gibt, kommt `b` in einem Zug beim `i`-ten Zug.
:::

:::proofen
`apply left_ne_zero_of_mul : a * b ≠ 0 → a ≠ 0`, then the level before. `Ne` writes `≠` as `¬ … = …`; `Nat.descFactorial_eq_zero_iff_lt : n.descFactorial k = 0 ↔ n < k`, `not_lt : ¬ a < b ↔ b ≤ a`.
:::

:::proofde
`apply left_ne_zero_of_mul : a * b ≠ 0 → a ≠ 0`, dann das Level davor. `Ne` schreibt `≠` als `¬ … = …`; `Nat.descFactorial_eq_zero_iff_lt : n.descFactorial k = 0 ↔ n < k`, `not_lt : ¬ a < b ↔ b ≤ a`.
:::
:::solution
```
apply left_ne_zero_of_mul
rw [card_at_mul, Ne, Nat.descFactorial_eq_zero_iff_lt, not_lt]
exact h
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (h : n ≤ t + f) (i : Fin n) (b : Urn t f) : (do_rand let e ← draw t f n; dirac (e i)) {b} = 1 / (t + f)") (lemma := "draw_at") (new := "self_div_mul, Nat.cast_add") (group := "chance.count.hyper") (uses := "draw_def, uniform_map, card_draws, card_at_mul, Nat.cast_mul, Nat.cast_add, self_div_mul, Nat.cast_ne_zero, card_at_ne_zero, ENNReal.natCast_ne_top, Nat.cast_one, Nat.descFactorial_eq_zero_iff_lt, card_fiberwise, card_at, card_fav, exact, rw")
:::en
*Mid-boss: the ball of the `i`-th draw.* Each ball `b` comes at the `i`-th draw with the chance
$`1 / (t + f)`, whichever `i`.
:::

:::de
*Zwischenboss: die Kugel des `i`-ten Zuges.* Jede Kugel `b` kommt beim `i`-ten Zug mit der Chance
$`1 / (t + f)`, welches `i` auch immer.
:::

:::proofen
Laplace for a map (`uniform_map`, *Uniform*); all draws are `t + f` times those with `b` at `i` (`card_at_mul` backwards), and `self_div_mul : a ≠ 0 → a ≠ ∞ → a / (a * b) = 1 / b`.
:::

:::proofde
Laplace für eine Abbildung (`uniform_map`, *Gleichverteilung*); alle Züge sind `t + f`-mal die mit `b` bei `i` (`card_at_mul` rückwärts), und `self_div_mul : a ≠ 0 → a ≠ ∞ → a / (a * b) = 1 / b`.
:::
:::solution
```
rw [draw_def, uniform_map, card_draws, ← card_at_mul t f n i b, Nat.cast_mul, Nat.cast_add, self_div_mul]
rw [Nat.cast_ne_zero]
exact card_at_ne_zero t f n h i b
exact ENNReal.natCast_ne_top _
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) (h : n ≤ t + f) (i : Fin n) : (do_rand let e ← draw t f n; dirac (e i)) = uniformOn ((univ : Finset (Urn t f)) : Set (Urn t f))") (lemma := "draw_uniform") (new := "Measure.ext_iff_singleton, Finset.coe_singleton, Finset.univ_inter, Finset.card_singleton, Nat.cast_one") (group := "chance.count.hyper") (uses := "Measure.ext_iff_singleton, draw_at, Finset.coe_singleton, uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Nat.cast_one, Nat.cast_add, Nat.descFactorial_eq_zero_iff_lt, draw_def, Nat.cast_ne_zero, Nat.cast_mul, intro, rw")
:::en
*Boss: the `i`-th draw is uniform.* Drawn one after the other, without putting back: the ball of the
`i`-th draw, on its own, is a uniform ball of the urn, the same for every `i`.
:::

:::de
*Endgegner: Der `i`-te Zug ist gleichverteilt.* Eine nach der anderen gezogen, ohne Zurücklegen: Die
Kugel des `i`-ten Zuges, für sich, ist eine gleichverteilte Kugel der Urne, dieselbe für jedes `i`.
:::

:::proofen
Two distributions on a finite space are equal when they agree at each point: `Measure.ext_iff_singleton`, then `intro b`. Left the mid-boss; right `uniformOn_apply_finset`, after `{b}` is made a `Finset` (`Finset.coe_singleton` backwards).
:::

:::proofde
Zwei Verteilungen auf einem endlichen Raum sind gleich, wenn sie in jedem Punkt übereinstimmen: `Measure.ext_iff_singleton`, dann `intro b`. Links der Zwischenboss; rechts `uniformOn_apply_finset`, nachdem `{b}` zum `Finset` gemacht ist (`Finset.coe_singleton` rückwärts).
:::
:::solution
```
rw [Measure.ext_iff_singleton]
intro b
rw [draw_at t f n h i b, ← Finset.coe_singleton, uniformOn_apply_finset, Finset.univ_inter, Finset.card_singleton, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_one, Nat.cast_add]
```
:::
::::
