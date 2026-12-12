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
An urn `S`: a finite set of balls. $`n` balls are drawn, one after the other, without putting them
back: the first ball uniform in `S`, then $`n - 1` more from the urn without it, `S.erase a`.
`noRepSequence S n` is the list of the drawn balls, the first one first: as `iidSequence` in
*Binomial*, but with no repetition. The urn of the *hypergeometric distribution* has $`t` `true`
and $`f` `false` balls, `Urn t f`, short for `Fin t ⊕ Fin f` (`⊕`: one or the other); the colour of a
ball `a` is `a.isLeft`. `hyper t f n` is the number of `true` balls among $`n` drawn from all of them:
:::

:::de
Eine Urne `S`: eine endliche Menge von Kugeln. $`n` Kugeln werden gezogen, eine nach der anderen,
ohne sie zurückzulegen: die erste Kugel gleichverteilt in `S`, dann $`n - 1` weitere aus der Urne ohne
sie, `S.erase a`. `noRepSequence S n` ist die Liste der gezogenen Kugeln, die erste zuerst: wie
`iidSequence` in *Binomial*, aber ohne Wiederholung. Die Urne der
*hypergeometrischen Verteilung* hat $`t` `true`- und $`f` `false`-Kugeln, `Urn t f`, kurz für
`Fin t ⊕ Fin f` (`⊕`: das eine oder das andere); die Farbe einer Kugel `a` ist `a.isLeft`.
`hyper t f n` ist die Anzahl der `true`-Kugeln unter $`n` aus allen gezogenen:
:::

```
def noRepSequence (S : Finset α) : ℕ → Measure (List α)
  | 0 => dirac []
  | n + 1 => draw let a ← uniformOn ↑S; let l ← noRepSequence (S.erase a) n; dirac (a :: l)

abbrev Urn (t f : ℕ) : Type := Fin t ⊕ Fin f

def hyper (t f n : ℕ) : Measure ℕ :=
  (noRepSequence (univ : Finset (Urn t f)) n).map (fun l => (l.map Sum.isLeft).count true)

theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)
```
::::

:::en
First the mass of each list of draws: all lists without a ball twice alike; so all lists with given
colours together have their number times it. Then count these lists, by induction; then as in
*Binomial*: a sum over the colour lists. In Lean only.
:::

:::de
Zuerst die Masse jeder Liste von Zügen: alle Listen ohne eine Kugel zweimal gleich; also haben alle
Listen mit gegebenen Farben zusammen ihre Anzahl mal diese Masse. Dann diese Listen zählen, per
Induktion; dann wie in *Binomial*: eine Summe über die Farblisten. Nur in Lean.
:::

::::leanonly (proof := "{α : Type} {x a : α} {l : List α} (hx : x ∈ l) (ha : a ∉ l) : x ≠ a") (lemma := "List.ne_of_mem_of_not_mem") (new := "intro") (group := "chance.count.hyper") (uses := "apply, exact, intro, rw")
:::en
*Not the same ball.* `x ≠ a` means `x = a → False`, and `a ∉ l` means `a ∈ l → False`. So `intro h`
takes `x = a` as an assumption and leaves `False` to show; and `ha` turns a proof of `a ∈ l` into
`False`.
:::

:::de
*Nicht dieselbe Kugel.* `x ≠ a` heißt `x = a → False`, und `a ∉ l` heißt `a ∈ l → False`. Also nimmt
`intro h` die Annahme `x = a` und lässt `False` zu zeigen; und `ha` macht aus einem Beweis von `a ∈ l`
ein `False`.
:::

:::proofen
`intro h`, then `rw [h] at hx`: now `hx : a ∈ l`. Then `exact ha hx`, or `apply ha`.
:::

:::proofde
`intro h`, dann `rw [h] at hx`: jetzt `hx : a ∈ l`. Dann `exact ha hx`, oder `apply ha`.
:::
:::solution
```
intro h
rw [h] at hx
exact ha hx
```
:::
:::solution
```
intro h
rw [h] at hx
apply ha
exact hx
```
:::
:::solution
```
intro h
rw [← h] at ha
exact ha hx
```
:::
::::
::::leanonly (proof := "{α : Type} [Fintype α] [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Finset α) (l : List α) (h : l.Nodup) (hS : ∀ x ∈ l, x ∈ S) : noRepSequence S l.length {l} = 1 / [#S]_l.length") (lemma := "noRepSequence_mass") (new := "noRepSequence_zero, noRepSequence_succ_apply, List.nodup_cons, List.length_nil, List.length_cons, Nat.descFactorial_zero, first_factor, div_one, one_div_mul_one_div_nat, Finset.card_erase_of_mem, Finset.mem_erase, List.mem_cons_self, List.mem_cons_of_mem") (group := "chance.count.hyper") (uses := "List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one, List.nodup_cons, List.length_cons, noRepSequence_succ_apply, uniformOn_apply_singleton, List.mem_cons_self, Finset.card_erase_of_mem, one_div_mul_one_div_nat, first_factor, Finset.mem_erase, List.mem_cons_of_mem, List.ne_of_mem_of_not_mem, List.count_nil, uniformOn_apply_finset, dirac_apply_finset, uniformOn_def, Measure.count_apply_finset, apply, constructor, exact, induction', intro, rw")
:::en
*The mass of a list.* Each list of draws from the urn `S`, without a ball twice, has the same mass:
one over `[#S]_l.length`, the number of ordered draws. `[n]_k` is the falling factorial, the product
$`n (n - 1) \cdots (n - k + 1)` of $`k` factors (in Mathlib `n.descFactorial k`).
:::

:::de
*Die Masse einer Liste.* Jede Liste von Zügen aus der Urne `S`, ohne eine Kugel zweimal, hat dieselbe
Masse: eins durch `[#S]_l.length`, die Anzahl der geordneten Züge. `[n]_k` ist die
fallende Fakultät, das Produkt $`n (n - 1) \cdots (n - k + 1)` aus $`k` Faktoren (in Mathlib `n.descFactorial k`).
:::

:::proofen
Induction on `l`, for every urn (`generalizing S`), as `seq_mass` in *Binomial*. `noRepSequence_succ_apply : noRepSequence S (n + 1) {a :: l} = uniformOn ↑S {a} * noRepSequence (S.erase a) n {l}`; then `uniformOn_apply_singleton` from *Uniform*; `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1`; `first_factor : [n]_(k + 1) = n * [n - 1]_k`. The rest of `l` is in `S.erase a`: `Finset.mem_erase : a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s`.
:::

:::proofde
Induktion über `l`, für jede Urne (`generalizing S`), wie `seq_mass` in *Binomial*. `noRepSequence_succ_apply : noRepSequence S (n + 1) {a :: l} = uniformOn ↑S {a} * noRepSequence (S.erase a) n {l}`; dann `uniformOn_apply_singleton` aus *Uniform*; `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1`; `first_factor : [n]_(k + 1) = n * [n - 1]_k`. Der Rest von `l` ist in `S.erase a`: `Finset.mem_erase : a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s`.
:::
:::solution
```
induction' l with a l ih generalizing S
rw [List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one]
rw [List.nodup_cons] at h
rw [List.length_cons, noRepSequence_succ_apply, uniformOn_apply_singleton S a (hS a List.mem_cons_self), ih (S.erase a) h.2, Finset.card_erase_of_mem (hS a List.mem_cons_self), one_div_mul_one_div_nat, first_factor]
intro x hx
rw [Finset.mem_erase]
constructor
intro hxa
rw [hxa] at hx
exact h.1 hx
exact hS x (List.mem_cons_of_mem a hx)
```
:::
:::solution
```
induction' l with a l ih generalizing S
rw [List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one]
rw [List.nodup_cons] at h
rw [List.length_cons, noRepSequence_succ_apply, uniformOn_apply_singleton, ih, Finset.card_erase_of_mem, one_div_mul_one_div_nat, first_factor]
apply hS
exact List.mem_cons_self
exact h.2
intro x hx
rw [Finset.mem_erase]
constructor
intro hxa
rw [hxa] at hx
apply h.1
exact hx
apply hS
apply List.mem_cons_of_mem
exact hx
apply hS
exact List.mem_cons_self
```
:::
:::solution
```
induction' l with a l ih generalizing S
rw [List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one]
rw [List.nodup_cons] at h
rw [List.length_cons, noRepSequence_succ_apply, uniformOn_apply_singleton, ih, Finset.card_erase_of_mem, one_div_mul_one_div_nat, first_factor]
apply hS
exact List.mem_cons_self
exact h.2
intro x hx
rw [Finset.mem_erase]
constructor
exact List.ne_of_mem_of_not_mem hx h.1
apply hS
apply List.mem_cons_of_mem
exact hx
apply hS
exact List.mem_cons_self
```
:::
:::solution
```
induction' l with a l ih generalizing S
rw [List.length_nil, noRepSequence_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, div_one]
rw [List.length_cons, noRepSequence_succ_apply, uniformOn_apply_singleton, ih, Finset.card_erase_of_mem, one_div_mul_one_div_nat, first_factor]
apply hS
exact List.mem_cons_self
rw [List.nodup_cons] at h
exact h.2
intro x hx
rw [Finset.mem_erase]
constructor
apply List.ne_of_mem_of_not_mem
exact hx
rw [List.nodup_cons] at h
exact h.1
apply hS
apply List.mem_cons_of_mem
exact hx
apply hS
exact List.mem_cons_self
```
:::
::::

:::::leanonly (proof := "(t f : ℕ) (c : List Bool) : ∑ l ∈ withColours t f c, noRepSequence univ c.length {l} = #(withColours t f c) / [t + f]_c.length") (lemma := "sum_mass") (new := "sum_withColours, mul_one_div, mem_withColours, List.length_map, Finset.card_univ, Finset.mem_univ, Fintype.card_sum, Fintype.card_fin") (group := "chance.count.hyper") (uses := "mul_one_div, sum_withColours, mem_withColours, List.length_map, noRepSequence_mass, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Finset.mem_univ, List.length_nil, List.length_cons, noRepSequence_zero, noRepSequence_succ_apply, apply, exact, intro, rw")
::::hint (anchor := "statement")
:::en
`withColours t f c`: the lists of balls with the colours `c`, without a ball twice,
`mem_withColours : l ∈ withColours t f c ↔ l.Nodup ∧ l.map Sum.isLeft = c`. The colour of a ball is
`a.isLeft`, as in `hyper`.

For example `t = 2`, `f = 1`: the balls are `inl 0`, `inl 1` (colour `true`, the left of `⊕`) and
`inr 0` (colour `false`, the right). Then `withColours 2 1 [true, false] = {[inl 0, inr 0], [inl 1, inr 0]}`
and `withColours 2 1 [true, true] = {[inl 1, inl 0], [inl 0, inl 1]}`.
:::

:::de
`withColours t f c`: die Listen von Kugeln mit den Farben `c`, ohne eine Kugel zweimal,
`mem_withColours : l ∈ withColours t f c ↔ l.Nodup ∧ l.map Sum.isLeft = c`. Die Farbe einer Kugel ist
`a.isLeft`, wie in `hyper`.

Zum Beispiel `t = 2`, `f = 1`: Die Kugeln sind `inl 0`, `inl 1` (Farbe `true`, links von `⊕`) und
`inr 0` (Farbe `false`, rechts). Dann ist `withColours 2 1 [true, false] = {[inl 0, inr 0], [inl 1, inr 0]}`
und `withColours 2 1 [true, true] = {[inl 1, inl 0], [inl 0, inl 1]}`.
:::
::::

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
rw [← mul_one_div]
apply sum_withColours
intro l hl
rw [mem_withColours] at hl
rw [← hl.2, List.length_map, noRepSequence_mass, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
exact hl.1
intro x hx
exact Finset.mem_univ x
```
:::
:::solution
```
rw [sum_withColours (x := 1 / [t + f]_c.length), mul_one_div]
intro l hl
rw [mem_withColours] at hl
rw [← hl.2, List.length_map, noRepSequence_mass univ l hl.1, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
intro x hx
exact Finset.mem_univ x
```
:::
:::::

:::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Urn t f)} (hl : l ∈ withColours t f c) (b : Bool) : #{a : Urn t f | a.isLeft = b ∧ a ∉ l} = #{a : Urn t f | a.isLeft = b} - c.count b") (lemma := "card_free") (new := "card_isLeft_notMem, card_isLeft_mem") (group := "chance.count.hyper") (uses := "card_isLeft_notMem, card_isLeft_mem, sum_mass, noRepSequence_mass, card_lists_zero_zero, card_lists_zero_succ, rw")
::::hint (anchor := "statement")
:::en
For counting, `withColours t f c` is built from the back. With no colours, only the empty list,
`withColours t f [] = {[]}`; for the colours `b :: c`, in front of each list `l` of `withColours t f c`
one ball of `{a | a.isLeft = b ∧ a ∉ l}`: of colour `b`, not yet in `l`. The balls of colour `b` are
`{a : Urn t f | a.isLeft = b}`; for example `{a : Urn 2 1 | a.isLeft = true} = {inl 0, inl 1}`.
:::

:::de
Zum Zählen wird `withColours t f c` von hinten gebaut. Ohne Farben nur die leere Liste,
`withColours t f [] = {[]}`; für die Farben `b :: c` vor jede Liste `l` aus `withColours t f c` eine
Kugel aus `{a | a.isLeft = b ∧ a ∉ l}`: der Farbe `b`, noch nicht in `l`. Die Kugeln der Farbe `b` sind
`{a : Urn t f | a.isLeft = b}`; zum Beispiel `{a : Urn 2 1 | a.isLeft = true} = {inl 0, inl 1}`.
:::
::::

:::en
*The balls left of a colour.* After a list `l` of `withColours t f c`, the balls of colour `b` not in
`l`: all of that colour, but as many as `b` in `c`.
:::

:::de
*Die übrigen Kugeln einer Farbe.* Nach einer Liste `l` aus `withColours t f c` die Kugeln der Farbe
`b`, die nicht in `l` sind: alle dieser Farbe, bis auf so viele wie `b` in `c`.
:::

:::proofen
`card_isLeft_notMem : #{a | a.isLeft = b ∧ a ∉ l} = #{a | a.isLeft = b} - #{a | a.isLeft = b ∧ a ∈ l}`, and `card_isLeft_mem : l ∈ withColours t f c → #{a | a.isLeft = b ∧ a ∈ l} = c.count b`.
:::

:::proofde
`card_isLeft_notMem : #{a | a.isLeft = b ∧ a ∉ l} = #{a | a.isLeft = b} - #{a | a.isLeft = b ∧ a ∈ l}`, und `card_isLeft_mem : l ∈ withColours t f c → #{a | a.isLeft = b ∧ a ∈ l} = c.count b`.
:::
:::solution
```
rw [card_isLeft_notMem, card_isLeft_mem hl b]
```
:::
:::solution
```
rw [card_isLeft_notMem, card_isLeft_mem hl]
```
:::
:::::

::::leanonly (proof := "(t f : ℕ) (b : Bool) (c : List Bool) : #(withColours t f (b :: c)) = (#{a : Urn t f | a.isLeft = b} - c.count b) * #(withColours t f c)") (lemma := "card_withColours_succ") (new := "card_withColours_cons, Finset.sum_const_nat, Finset.sum_congr, Finset.sum_const") (group := "chance.count.hyper") (uses := "card_withColours_cons, mul_comm, Finset.sum_const_nat, card_free, Finset.sum_congr, Finset.sum_const, smul_eq_mul, card_isLeft_notMem, card_isLeft_mem, card_lists_zero_zero, card_lists_zero_succ, apply, exact, intro, rfl, rw")
:::en
*One ball more.* A list with the colours `b :: c`: a list with the colours `c`, and in front a ball of
colour `b` not yet in it. For each list, the same number of balls.
:::

:::de
*Eine Kugel mehr.* Eine Liste mit den Farben `b :: c`: eine Liste mit den Farben `c`, und vorne eine
Kugel der Farbe `b`, die noch nicht darin ist. Für jede Liste dieselbe Anzahl Kugeln.
:::

:::proofen
`card_withColours_cons : #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #{a | a.isLeft = b ∧ a ∉ l}`. A sum of equal terms: `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`; with `apply`, what is left is that each term is the same, the level before.
:::

:::proofde
`card_withColours_cons : #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #{a | a.isLeft = b ∧ a ∉ l}`. Eine Summe gleicher Summanden: `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`; mit `apply` bleibt, dass jeder Summand derselbe ist, das Level davor.
:::
:::solution
```
rw [card_withColours_cons, mul_comm]
apply Finset.sum_const_nat
intro x hx
exact card_free hx b
```
:::
:::solution
```
rw [card_withColours_cons, mul_comm]
apply Finset.sum_const_nat
intro x hx
rw [card_free hx]
```
:::
:::solution
```
rw [card_withColours_cons, Finset.sum_congr rfl (fun l hl => card_free hl b), Finset.sum_const, smul_eq_mul, mul_comm]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) (c : List Bool) : #(withColours t f c) = [t]_(c.count true) * [f]_(c.count false)") (lemma := "card_withColours") (new := "withColours_nil, card_isLeft_true, card_isLeft_false, Nat.descFactorial_succ, mul_assoc, mul_left_comm") (group := "chance.count.hyper") (uses := "withColours_nil, Finset.card_singleton, List.count_nil, Nat.descFactorial_zero, card_withColours_succ, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc, List.length_nil, add_zero, add_assoc, mul_comm, card_withColours_cons, card_isLeft_notMem, card_isLeft_mem, card_free, cases, induction', rw")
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
Induction on `c` (`induction' c with b c ih`), and in the step two cases, `cases b`. `card_isLeft_true : #{a | a.isLeft = true} = t`; `count_true_cons` and `count_false_cons` as in *Binomial*; `Nat.descFactorial_succ`.
:::

:::proofde
Induktion über `c` (`induction' c with b c ih`), und im Schritt zwei Fälle, `cases b`. `card_isLeft_true : #{a | a.isLeft = true} = t`; `count_true_cons` und `count_false_cons` wie in *Binomial*; `Nat.descFactorial_succ`.
:::
:::solution
```
induction' c with b c ih
rw [withColours_nil, Finset.card_singleton, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero]
cases b
rw [card_withColours_succ, ih, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
rw [card_withColours_succ, ih, card_isLeft_true, count_true_cons, count_false_cons, Bool.not_true, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]
```
:::
::::


::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = (k + m).choose k * (↑([t]_k * [f]_m) / [t + f]_(k + m))") (lemma := "hyper_desc") (new := "hyper_apply") (group := "chance.count.hyper") (uses := "hyper_apply, sum_lists, card_lists, sum_mass, card_withColours, count_false_eq, Nat.add_sub_cancel_left, card_isLeft_true, card_isLeft_false, card_withColours_cons, card_withColours_succ, intro, rw")
:::en
*As in Binomial.* `hyper_apply` sorts the drawn lists by their colours: a sum over the colour lists
`lists n k` of *Binomial*. Each colour list gives the same.
:::

:::de
*Wie in Binomial.* `hyper_apply` sortiert die gezogenen Listen nach ihren Farben: eine Summe über die
Farblisten `lists n k` aus *Binomial*. Jede Farbliste gibt dasselbe.
:::

:::proofen
`hyper_apply : hyper t f n {k} = ∑ c ∈ lists n k, ∑ l ∈ withColours t f c, noRepSequence univ n {l}`; then `sum_lists` with `(c := …)` and `card_lists`, as in `binom_formula`.
:::

:::proofde
`hyper_apply : hyper t f n {k} = ∑ c ∈ lists n k, ∑ l ∈ withColours t f c, noRepSequence univ n {l}`; dann `sum_lists` mit `(c := …)` und `card_lists`, wie in `binom_formula`.
:::
:::solution
```
rw [hyper_apply, sum_lists (c := ((t.descFactorial k * f.descFactorial m : ℕ) / ((t + f).descFactorial (k + m) : ℕ))), card_lists]
intro c h1 h2
rw [← h1, sum_mass, card_withColours, count_false_eq, h1, h2, Nat.add_sub_cancel_left]
```
:::
::::

::::leanonly (proof := "(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)") (lemma := "factorials") (new := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, ring") (group := "chance.count.hyper") (uses := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.add_sub_cancel_left, hyper_desc, card_withColours, Nat.descFactorial_succ, Nat.descFactorial_zero, ring, rw")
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

::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)") (lemma := "hyper_formula") (new := "Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, Nat.cast_ne_zero, ENNReal.natCast_ne_top, push_cast, ENNReal.mul_div_mul_left, Nat.factorial_ne_zero") (group := "chance.count.hyper") (uses := "hyper_desc, Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, factorials, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_succ, Nat.descFactorial_zero, exact, push_cast, rw")
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls among $`k + m` drawn: the chance
is $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln unter $`k + m`
gezogenen: Die Chance ist $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::proofen
`Nat.descFactorial_eq_factorial_mul_choose : [n]_k = k ! * n.choose k`, three times; the factorials (level before) after `← mul_div_assoc` and `← Nat.cast_mul`; `push_cast`; and `ENNReal.mul_div_mul_left : c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b`.
:::

:::proofde
`Nat.descFactorial_eq_factorial_mul_choose : [n]_k = k ! * n.choose k`, dreimal; die Fakultäten (Level davor) nach `← mul_div_assoc` und `← Nat.cast_mul`; `push_cast`; und `ENNReal.mul_div_mul_left : c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b`.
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
:::solution
```
rw [hyper_desc, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, ← mul_div_assoc, ← Nat.cast_mul, factorials]
push_cast
rw [ENNReal.mul_div_mul_left]
exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
exact ENNReal.natCast_ne_top _
```
:::
::::
