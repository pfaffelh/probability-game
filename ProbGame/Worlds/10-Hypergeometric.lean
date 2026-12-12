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
An urn with $`t` `true` and $`f` `false` balls: a ball is an `a : Fin t ⊕ Fin f` (`⊕`: one or the
other), its colour `a.isLeft`; the urn `Urn t f` is all of them. $`n` balls are drawn,
one after the other, without putting them back. The lists that can come, from an urn `S`:
`noRepLists S n`, a ball `a` of `S` in front, then a list of $`n - 1` balls from the urn without it,
`S.erase a`. All these lists are alike: uniform. `hyper t f n` is the number of `true` balls among the
$`n` drawn:
:::

:::de
Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln: Eine Kugel ist ein `a : Fin t ⊕ Fin f` (`⊕`: das
eine oder das andere), ihre Farbe `a.isLeft`; die Urne `Urn t f` sind alle Kugeln. $`n`
Kugeln werden gezogen, eine nach der anderen, ohne sie zurückzulegen. Die Listen, die kommen können,
aus einer Urne `S`: `noRepLists S n`, vorne eine Kugel `a` aus `S`, dann eine Liste von $`n - 1` Kugeln
aus der Urne ohne sie, `S.erase a`. Alle diese Listen sind gleich wahrscheinlich: gleichverteilt.
`hyper t f n` ist die Anzahl der `true`-Kugeln unter den $`n` gezogenen:
:::

```
def Urn (t f : ℕ) : Finset (Fin t ⊕ Fin f) := univ

def noRepLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ⋃ a ∈ S, (a :: ·) '' noRepLists (S.erase a) n

def hyper (t f n : ℕ) : Measure ℕ :=
  (uniformOn (noRepLists (Urn t f) n)).map (fun l => (l.map Sum.isLeft).count true)

theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)
```
::::

:::en
First the number of all lists. Since they are alike, `hyper` is then a matter of counting: the lists
with $`k` times `true`. These by their colours `c`, counted by induction; then as in *Binomial*: a sum
over the colour lists. In Lean only.
:::

:::de
Zuerst die Anzahl aller Listen. Da sie gleich wahrscheinlich sind, ist `hyper` dann eine Sache des
Zählens: die Listen mit $`k`-mal `true`. Diese nach ihren Farben `c`, per Induktion gezählt; dann wie
in *Binomial*: eine Summe über die Farblisten. Nur in Lean.
:::

::::leanonly (proof := "{α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) : #(noRepLists S n) = [#S]_n") (lemma := "card_noRepLists") (new := "intro, noRepLists_zero, card_noRepLists_succ, Finset.card_singleton, Nat.descFactorial_zero, first_factor, Finset.sum_const_nat, Finset.card_erase_of_mem") (group := "chance.count.hyper") (uses := "noRepLists_zero, Finset.card_singleton, Nat.descFactorial_zero, card_noRepLists_succ, first_factor, Finset.sum_const_nat, Finset.card_erase_of_mem, Nat.cast_one, card_lists_zero_zero, card_lists_zero_succ, card_lists_succ_zero, apply, induction', intro, rfl, rw, simp_rw")
:::en
*The number of lists.* The lists of $`n` draws from the urn `S`, without putting back: `[#S]_n` of
them. `[n]_k` is the falling factorial, the product $`n (n - 1) \cdots (n - k + 1)` of $`k` factors (in
Mathlib `n.descFactorial k`).
:::

:::de
*Die Anzahl der Listen.* Die Listen von $`n` Zügen aus der Urne `S`, ohne Zurücklegen: `[#S]_n` Stück.
`[n]_k` ist die fallende Fakultät, das Produkt $`n (n - 1) \cdots (n - k + 1)` aus $`k` Faktoren (in
Mathlib `n.descFactorial k`).
:::

:::proofen
Induction on `n`, for every urn (`generalizing S`). `card_noRepLists_succ : #(noRepLists S (n + 1)) = ∑ a ∈ S, #(noRepLists (S.erase a) n)`; `first_factor : [n]_(k + 1) = n * [n - 1]_k`; a sum of equal terms, `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`, with `apply`; `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1`.
:::

:::proofde
Induktion über `n`, für jede Urne (`generalizing S`). `card_noRepLists_succ : #(noRepLists S (n + 1)) = ∑ a ∈ S, #(noRepLists (S.erase a) n)`; `first_factor : [n]_(k + 1) = n * [n - 1]_k`; eine Summe gleicher Summanden, `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`, mit `apply`; `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1`.
:::
:::solution
```
induction' n with n ih generalizing S
rw [noRepLists_zero, Finset.card_singleton, Nat.descFactorial_zero]
rw [card_noRepLists_succ, first_factor]
apply Finset.sum_const_nat
intro a ha
rw [ih, Finset.card_erase_of_mem ha]
```
:::
:::solution
```
induction' n with n ih generalizing S
rw [noRepLists_zero, Finset.card_singleton, Nat.descFactorial_zero]
rw [card_noRepLists_succ, first_factor]
apply Finset.sum_const_nat
intro a ha
rw [ih]
rw [Finset.card_erase_of_mem ha]
```
:::
:::solution
```
induction' n with n ih generalizing S
rw [noRepLists_zero, Nat.descFactorial_zero]
rfl
rw [card_noRepLists_succ, first_factor]
simp_rw [ih]
apply Finset.sum_const_nat
intro a ha
rw [Finset.card_erase_of_mem ha]
```
:::
:::solution
```
induction' n with n ih generalizing S
rw [noRepLists_zero, Nat.descFactorial_zero]
rfl
rw [card_noRepLists_succ, first_factor]
apply Finset.sum_const_nat
intro a ha
rw [ih, Finset.card_erase_of_mem ha]
```
:::
::::
::::leanonly (proof := "(t f n k : ℕ) : hyper t f n {k} = #{l ∈ noRepLists (Urn t f) n | (l.map Sum.isLeft).count true = k} / [t + f]_n") (lemma := "hyper_count") (new := "hyper_def, map_uniformOn_apply, card_Urn") (group := "chance.count.hyper") (uses := "hyper_def, map_uniformOn_apply, card_noRepLists, card_Urn, card_noRepLists_succ, card_lists_zero_zero, card_lists_zero_succ, card_lists_succ_zero, rw")
:::en
*Counting.* All lists alike: the mass of $`k` is the number of lists with $`k` times `true`, divided
by the number of all lists.
:::

:::de
*Zählen.* Alle Listen gleich wahrscheinlich: Die Masse von $`k` ist die Anzahl der Listen mit $`k`-mal
`true`, geteilt durch die Anzahl aller Listen.
:::

:::proofen
`hyper_def`, then `map_uniformOn_apply : (uniformOn S).map g {b} = #{a ∈ S | g a = b} / #S`, as `uniform_map` in *Uniform*; the number of all lists from the level before; `card_Urn : #(Urn t f) = t + f`.
:::

:::proofde
`hyper_def`, dann `map_uniformOn_apply : (uniformOn S).map g {b} = #{a ∈ S | g a = b} / #S`, wie `uniform_map` in *Uniform*; die Anzahl aller Listen aus dem Level davor; `card_Urn : #(Urn t f) = t + f`.
:::
:::solution
```
rw [hyper_def, map_uniformOn_apply, card_noRepLists, card_Urn]
```
:::
::::
:::::leanonly (proof := "{t f : ℕ} (c : List Bool) (l : List (Fin t ⊕ Fin f)) : l ∈ withColours t f c ↔ l.Nodup ∧ l.map Sum.isLeft = c") (lemma := "mem_withColours") (new := "withColours_def, Finset.mem_filter, mem_noRepLists, mem_Urn, List.length_map") (group := "chance.count.hyper") (uses := "withColours_def, Finset.mem_filter, mem_noRepLists, mem_Urn, List.length_map, hyper_count, card_noRepLists, Measure.count_apply_finset, count_restrict_finset, constructor, exact, intro, rw")
::::hint (anchor := "statement")
:::en
`withColours t f c`: the lists that can come whose colours are `c`,
`withColours_def : withColours t f c = {l ∈ noRepLists (Urn t f) c.length | l.map Sum.isLeft = c}`.

For example `t = 2`, `f = 1`: the balls are `inl 0`, `inl 1` (colour `true`, the left of `⊕`) and
`inr 0` (colour `false`, the right). Then `withColours 2 1 [true, false] = {[inl 0, inr 0], [inl 1, inr 0]}`
and `withColours 2 1 [true, true] = {[inl 1, inl 0], [inl 0, inl 1]}`.
:::

:::de
`withColours t f c`: die Listen, die kommen können, mit den Farben `c`,
`withColours_def : withColours t f c = {l ∈ noRepLists (Urn t f) c.length | l.map Sum.isLeft = c}`.

Zum Beispiel `t = 2`, `f = 1`: Die Kugeln sind `inl 0`, `inl 1` (Farbe `true`, links von `⊕`) und
`inr 0` (Farbe `false`, rechts). Dann ist `withColours 2 1 [true, false] = {[inl 0, inr 0], [inl 1, inr 0]}`
und `withColours 2 1 [true, true] = {[inl 1, inl 0], [inl 0, inl 1]}`.
:::
::::

:::en
*The colours `c`.* A list is in `withColours t f c` when it has no ball twice and its colours are `c`.
:::

:::de
*Die Farben `c`.* Eine Liste ist in `withColours t f c`, wenn sie keine Kugel zweimal hat und ihre
Farben `c` sind.
:::

:::proofen
`withColours_def`, `Finset.mem_filter : a ∈ {x ∈ s | p x} ↔ a ∈ s ∧ p a`, `mem_noRepLists : l ∈ noRepLists S n ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n`. Then both directions, `constructor`, and the parts of an assumption `h : A ∧ B`: `h.1`, `h.2`, and further `h.1.1`. `mem_Urn : a ∈ Urn t f`; `List.length_map : (l.map g).length = l.length`.
:::

:::proofde
`withColours_def`, `Finset.mem_filter : a ∈ {x ∈ s | p x} ↔ a ∈ s ∧ p a`, `mem_noRepLists : l ∈ noRepLists S n ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n`. Dann beide Richtungen, `constructor`, und die Teile einer Annahme `h : A ∧ B`: `h.1`, `h.2`, und weiter `h.1.1`. `mem_Urn : a ∈ Urn t f`; `List.length_map : (l.map g).length = l.length`.
:::
:::solution
```
rw [withColours_def, Finset.mem_filter, mem_noRepLists]
constructor
intro h
constructor
exact h.1.1
exact h.2
intro h
constructor
constructor
exact h.1
constructor
intro x hx
exact mem_Urn x
rw [← h.2, List.length_map]
exact h.2
```
:::
:::::
:::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ withColours t f c) (b : Bool) : #{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ Urn t f | a.isLeft = b} - c.count b") (lemma := "card_free") (new := "card_isLeft_notMem, card_isLeft_mem") (group := "chance.count.hyper") (uses := "card_isLeft_notMem, card_isLeft_mem, card_noRepLists, mem_withColours, hyper_count, card_Urn, rw")
::::hint (anchor := "statement")
:::en
A list with the colours `b :: c`: a list `l` with the colours `c`, and in front a ball of
`{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l}`, of colour `b` and not yet in `l`. The balls of colour `b` are
`{a ∈ Urn t f | a.isLeft = b}`; for example `{a ∈ Urn 2 1 | a.isLeft = true} = {inl 0, inl 1}`.
:::

:::de
Eine Liste mit den Farben `b :: c`: eine Liste `l` mit den Farben `c`, und vorne eine Kugel aus
`{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l}`, der Farbe `b` und noch nicht in `l`. Die Kugeln der Farbe `b` sind
`{a ∈ Urn t f | a.isLeft = b}`; zum Beispiel `{a ∈ Urn 2 1 | a.isLeft = true} = {inl 0, inl 1}`.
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
`card_isLeft_notMem : #{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ Urn t f | a.isLeft = b} - #{a ∈ Urn t f | a.isLeft = b ∧ a ∈ l}`, and `card_isLeft_mem : l ∈ withColours t f c → #{a ∈ Urn t f | a.isLeft = b ∧ a ∈ l} = c.count b`.
:::

:::proofde
`card_isLeft_notMem : #{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ Urn t f | a.isLeft = b} - #{a ∈ Urn t f | a.isLeft = b ∧ a ∈ l}`, und `card_isLeft_mem : l ∈ withColours t f c → #{a ∈ Urn t f | a.isLeft = b ∧ a ∈ l} = c.count b`.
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
::::leanonly (proof := "(t f : ℕ) (b : Bool) (c : List Bool) : #(withColours t f (b :: c)) = (#{a ∈ Urn t f | a.isLeft = b} - c.count b) * #(withColours t f c)") (lemma := "card_withColours_succ") (new := "card_withColours_cons, Finset.sum_congr, Finset.sum_const") (group := "chance.count.hyper") (uses := "card_withColours_cons, mul_comm, Finset.sum_const_nat, card_free, Finset.sum_congr, Finset.sum_const, smul_eq_mul, card_isLeft_notMem, card_isLeft_mem, card_Urn, hyper_count, apply, exact, intro, rfl, rw")
:::en
*One ball more.* A list with the colours `b :: c`: a list with the colours `c`, and in front a ball of
colour `b` not yet in it. For each list, the same number of balls.
:::

:::de
*Eine Kugel mehr.* Eine Liste mit den Farben `b :: c`: eine Liste mit den Farben `c`, und vorne eine
Kugel der Farbe `b`, die noch nicht darin ist. Für jede Liste dieselbe Anzahl Kugeln.
:::

:::proofen
`card_withColours_cons : #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l}`. A sum of equal terms: `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`; with `apply`, what is left is that each term is the same, the level before.
:::

:::proofde
`card_withColours_cons : #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #{a ∈ Urn t f | a.isLeft = b ∧ a ∉ l}`. Eine Summe gleicher Summanden: `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`; mit `apply` bleibt, dass jeder Summand derselbe ist, das Level davor.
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
Induction on `c` (`induction' c with b c ih`), and in the step two cases, `cases b`. `card_isLeft_true : #{a ∈ Urn t f | a.isLeft = true} = t`; `count_true_cons` and `count_false_cons` as in *Binomial*; `Nat.descFactorial_succ`.
:::

:::proofde
Induktion über `c` (`induction' c with b c ih`), und im Schritt zwei Fälle, `cases b`. `card_isLeft_true : #{a ∈ Urn t f | a.isLeft = true} = t`; `count_true_cons` und `count_false_cons` wie in *Binomial*; `Nat.descFactorial_succ`.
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
::::leanonly (proof := "(t f k m : ℕ) : #{l ∈ noRepLists (Urn t f) (k + m) | (l.map Sum.isLeft).count true = k} = (k + m).choose k * ([t]_k * [f]_m)") (lemma := "card_count") (new := "card_count_colours, sum_lists_nat") (group := "chance.count.hyper") (uses := "card_count_colours, card_lists, sum_lists_nat, card_withColours, count_false_eq, Nat.add_sub_cancel_left, card_isLeft_true, card_isLeft_false, card_withColours_cons, card_withColours_succ, apply, intro, rw")
:::en
*$`k` times `true`.* The lists with $`k` times `true`, by their colours `c`: for each `c` with $`k`
times `true` of $`k + m`, `[t]_k * [f]_m` lists; and `(k + m).choose k` such `c`, as in *Binomial*.
:::

:::de
*$`k`-mal `true`.* Die Listen mit $`k`-mal `true`, nach ihren Farben `c`: für jedes `c` mit $`k`-mal
`true` von $`k + m` sind es `[t]_k * [f]_m` Listen; und es gibt `(k + m).choose k` solche `c`, wie in
*Binomial*.
:::

:::proofen
`card_count_colours : #{l ∈ noRepLists (Urn t f) n | … = k} = ∑ c ∈ lists n k, #(withColours t f c)`; `card_lists : #(lists n k) = n.choose k` backwards; `sum_lists_nat`, as `sum_lists` in *Binomial*, with `apply`; then `card_withColours` and `count_false_eq`.
:::

:::proofde
`card_count_colours : #{l ∈ noRepLists (Urn t f) n | … = k} = ∑ c ∈ lists n k, #(withColours t f c)`; `card_lists : #(lists n k) = n.choose k` rückwärts; `sum_lists_nat`, wie `sum_lists` in *Binomial*, mit `apply`; dann `card_withColours` und `count_false_eq`.
:::
:::solution
```
rw [card_count_colours, ← card_lists]
apply sum_lists_nat
intro c h1 h2
rw [card_withColours, count_false_eq, h1, h2, Nat.add_sub_cancel_left]
```
:::
::::
::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = (k + m).choose k * (↑([t]_k * [f]_m) / [t + f]_(k + m))") (lemma := "hyper_desc") (new := "Nat.cast_mul, mul_div_assoc") (group := "chance.count.hyper") (uses := "hyper_count, card_count, Nat.cast_mul, mul_div_assoc, card_count_colours, card_withColours_cons, count_false_eq, card_withColours, rw")
:::en
*As in Binomial.* Counting, and the lists with $`k` times `true`.
:::

:::de
*Wie in Binomial.* Zählen, und die Listen mit $`k`-mal `true`.
:::

:::proofen
`hyper_count`, `card_count`; then `Nat.cast_mul` and `mul_div_assoc`.
:::

:::proofde
`hyper_count`, `card_count`; dann `Nat.cast_mul` und `mul_div_assoc`.
:::
:::solution
```
rw [hyper_count, card_count, Nat.cast_mul, mul_div_assoc]
```
:::
::::
::::leanonly (proof := "(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)") (lemma := "factorials") (new := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, ring") (group := "chance.count.hyper") (uses := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.add_sub_cancel_left, Nat.cast_mul, hyper_desc, card_count, Nat.descFactorial_succ, ring, rw")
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
::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)") (lemma := "hyper_formula") (new := "Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_ne_zero, ENNReal.natCast_ne_top, push_cast, ENNReal.mul_div_mul_left, Nat.factorial_ne_zero") (group := "chance.count.hyper") (uses := "hyper_desc, Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, factorials, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_succ, mul_assoc, exact, push_cast, rw")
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
