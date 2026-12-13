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
An urn with $`t` `true` and $`f` `false` balls. Here, `Fin t ⊕ Fin f` is the direct sum of `Fin t` and
`Fin f`, where `Fin n` contains $`0, \dots, n-1`. (Specialized note: `urn t f` is not `Fin t ⊕ Fin f`,
but defined as a finite set in `Fin t ⊕ Fin f` which contains all elements (called `univ`). In other
words, `urn t f` is a set rather than a type.)
:::

:::de
Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln. Dabei ist `Fin t ⊕ Fin f` die direkte Summe von
`Fin t` und `Fin f`, wobei `Fin n` die Zahlen $`0, \dots, n-1` enthält. (Für Spezialisten: `urn t f` ist
nicht `Fin t ⊕ Fin f`, sondern als endliche Menge in `Fin t ⊕ Fin f` definiert, die alle Elemente enthält
(genannt `univ`). Mit anderen Worten: `urn t f` ist eine Menge, kein Typ.)
:::

```
def urn (t f : ℕ) : Finset (Fin t ⊕ Fin f) := univ

/-- The colour of a ball `a ∈ urn t f`. -/
def Sum.isLeft : α ⊕ β → Bool
  | inl _ => true
  | inr _ => false

/-- `nodupLists S n` is the (finite, recursively defined) set of lists on `S` with no duplicates. -/
def nodupLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ⋃ a ∈ S, (a :: ·) '' nodupLists (S.erase a) n

/-- Choose a list in `nodupLists (urn t f) n` uniformly at random; this gives the distribution of
the number of `true` balls. -/
def hypergeometric (t f n : ℕ) : Measure ℕ := draw
  let l ← uniformOn (nodupLists (urn t f) n)
  return (l.map isLeft).count true

theorem hypergeometric_formula (t f k m : ℕ) :
    hypergeometric t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)
```
::::

:::en
First the urn, and the number of all lists. Since they are alike, `hypergeometric` is then a matter of
counting: the lists with $`k` times `true`. These by their colours `c`, counted by induction; then as
in *Binomial*: a sum over the colour lists. In Lean only.
:::

:::de
Zuerst die Urne und die Anzahl aller Listen. Da sie gleich wahrscheinlich sind, ist `hypergeometric`
dann eine Sache des Zählens: die Listen mit $`k`-mal `true`. Diese nach ihren Farben `c`, per Induktion
gezählt; dann wie in *Binomial*: eine Summe über die Farblisten. Nur in Lean.
:::

::::leanonly (proof := "(t f : ℕ) : #(urn t f) = t + f") (lemma := "card_urn") (new := "urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin") (group := "chance.count.hyper") (uses := "urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, rw")
:::proofen
`urn_def : urn t f = univ`; `Finset.card_univ : #univ = #α`; `Fintype.card_sum : #(α ⊕ β) = #α + #β`; `Fintype.card_fin : #(Fin n) = n`.
:::

:::proofde
`urn_def : urn t f = univ`; `Finset.card_univ : #univ = #α`; `Fintype.card_sum : #(α ⊕ β) = #α + #β`; `Fintype.card_fin : #(Fin n) = n`.
:::
:::solution
```
rw [urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
```
:::
:::solution
```
rw [urn_def, Finset.card_univ, Fintype.card_sum]
rw [Fintype.card_fin, Fintype.card_fin]
```
:::
::::
::::leanonly (proof := "{t f : ℕ} (a : Fin t ⊕ Fin f) : a ∈ urn t f") (lemma := "mem_urn") (new := "Finset.mem_univ") (group := "chance.count.hyper") (uses := "urn_def, Finset.mem_univ, card_urn, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, apply, exact, rw")
:::en
*Every ball is in the urn.*
:::

:::de
*Jede Kugel ist in der Urne.*
:::

:::proofen
`urn_def`, and `Finset.mem_univ : a ∈ univ`.
:::

:::proofde
`urn_def`, und `Finset.mem_univ : a ∈ univ`.
:::
:::solution
```
rw [urn_def]
exact Finset.mem_univ a
```
:::
:::solution
```
rw [urn_def]
apply Finset.mem_univ
```
:::
:::solution
```
exact Finset.mem_univ a
```
:::
::::
:::::leanonly (proof := "(n k : ℕ) : [n]_(k + 1) = n * [n - 1]_k") (lemma := "descFactorial_succ_eq_mul") (new := "Nat.zero_descFactorial_succ, zero_mul, Nat.succ_descFactorial_succ, Nat.add_sub_cancel") (group := "chance.count.hyper") (uses := "Nat.zero_descFactorial_succ, zero_mul, Nat.succ_descFactorial_succ, Nat.add_sub_cancel, mul_zero, mem_urn, card_urn, Nat.cast_one, Nat.choose_zero_right, cases, induction', rw")
::::hint (anchor := "statement")
:::en
We introduce the descending factorial, $`[n]_k := n \cdots (n - k + 1)` (with $`[n]_0 := 1`). In Lean,
its results appear under `descFactorial`.
:::

:::de
Wir führen die fallende Fakultät ein, $`[n]_k := n \cdots (n - k + 1)` (mit $`[n]_0 := 1`). In Lean
stehen ihre Ergebnisse unter `descFactorial`.
:::
::::
:::en
*The first factor.* `[n]_(k + 1)`: the first factor $`n`, then `[n - 1]_k`.
:::

:::de
*Der erste Faktor.* `[n]_(k + 1)`: der erste Faktor $`n`, dann `[n - 1]_k`.
:::

:::proofen
Two cases, `cases n`. `Nat.zero_descFactorial_succ : [0]_(k + 1) = 0`; `Nat.succ_descFactorial_succ : [n + 1]_(k + 1) = (n + 1) * [n]_k` and `Nat.add_sub_cancel : n + m - m = n`.
:::

:::proofde
Zwei Fälle, `cases n`. `Nat.zero_descFactorial_succ : [0]_(k + 1) = 0`; `Nat.succ_descFactorial_succ : [n + 1]_(k + 1) = (n + 1) * [n]_k` und `Nat.add_sub_cancel : n + m - m = n`.
:::
:::solution
```
cases n
rw [Nat.zero_descFactorial_succ, zero_mul]
rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
```
:::
:::solution
```
induction' n with n ih
rw [Nat.zero_descFactorial_succ, zero_mul]
rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]
```
:::
:::::
:::::leanonly (proof := "{α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n)") (lemma := "card_nodupLists_succ") (new := "nodupLists_succ, Finset.card_biUnion, Finset.sum_congr, intro, Finset.card_image_of_injective, List.cons_injective, Function.onFun, Finset.disjoint_left, Finset.mem_image, obtain, List.cons.injEq") (group := "chance.count.hyper") (uses := "nodupLists_succ, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons_injective, Function.onFun, Finset.disjoint_left, Finset.mem_image, List.cons.injEq, descFactorial_succ_eq_mul, mem_urn, Measure.count_apply_finset, count_restrict_finset, apply, exact, intro, obtain, rfl, rw")
::::hint (anchor := "hyp:∃")
:::en
An assumption `hl : ∃ x ∈ s, P x`: `obtain ⟨x, hx, h⟩ := hl` takes it apart, a point `x`, `hx : x ∈ s`
and `h : P x`. With `rfl` in place of `h`, an equation `e = l` puts `e` for `l` everywhere.
:::

:::de
Eine Annahme `hl : ∃ x ∈ s, P x`: `obtain ⟨x, hx, h⟩ := hl` nimmt sie auseinander, ein Punkt `x`,
`hx : x ∈ s` und `h : P x`. Mit `rfl` statt `h` setzt eine Gleichung `e = l` überall `e` für `l` ein.
:::
::::

::::hint (anchor := "hyp:∧")
:::en
An assumption `h : A ∧ B`: `obtain ⟨h1, h2⟩ := h` takes it apart, `h1 : A` and `h2 : B`.
:::

:::de
Eine Annahme `h : A ∧ B`: `obtain ⟨h1, h2⟩ := h` nimmt sie auseinander, `h1 : A` und `h2 : B`.
:::
::::

:::en
*One draw more, counted.* For each ball `a` in front, the lists from the urn without it. No list
comes from two balls in front: the union is disjoint.
:::

:::de
*Ein Zug mehr, gezählt.* Für jede Kugel `a` vorne die Listen aus der Urne ohne sie. Keine Liste kommt
von zwei Kugeln vorne: Die Vereinigung ist disjunkt.
:::

:::proofen
`nodupLists_succ`, then `Finset.card_biUnion : (↑s).PairwiseDisjoint t → #(⋃ x ∈ s, t x) = ∑ x ∈ s, #(t x)`. The terms: `Finset.sum_congr rfl` with `apply`; `Finset.card_image_of_injective : Function.Injective f → #(f '' s) = #s` and `List.cons_injective`. Disjoint: `intro a ha b hb hab`, `Function.onFun`, `Finset.disjoint_left : Disjoint s t ↔ ∀ a ∈ s, a ∉ t`, `Finset.mem_image : b ∈ f '' s ↔ ∃ a ∈ s, f a = b`, `obtain`, and `List.cons.injEq : (a :: l = b :: l') = (a = b ∧ l = l')`.
:::

:::proofde
`nodupLists_succ`, dann `Finset.card_biUnion : (↑s).PairwiseDisjoint t → #(⋃ x ∈ s, t x) = ∑ x ∈ s, #(t x)`. Die Summanden: `Finset.sum_congr rfl` mit `apply`; `Finset.card_image_of_injective : Function.Injective f → #(f '' s) = #s` und `List.cons_injective`. Disjunkt: `intro a ha b hb hab`, `Function.onFun`, `Finset.disjoint_left : Disjoint s t ↔ ∀ a ∈ s, a ∉ t`, `Finset.mem_image : b ∈ f '' s ↔ ∃ a ∈ s, f a = b`, `obtain`, und `List.cons.injEq : (a :: l = b :: l') = (a = b ∧ l = l')`.
:::
:::solution
```
rw [nodupLists_succ, Finset.card_biUnion]
apply Finset.sum_congr rfl
intro a ha
apply Finset.card_image_of_injective
exact List.cons_injective
intro a ha b hb hab
rw [Function.onFun, Finset.disjoint_left]
intro l hl hl'
rw [Finset.mem_image] at hl hl'
obtain ⟨x, hx, rfl⟩ := hl
obtain ⟨y, hy, h⟩ := hl'
rw [List.cons.injEq] at h
obtain ⟨h1, h2⟩ := h
apply hab
rw [h1]
```
:::
:::solution
```
rw [nodupLists_succ, Finset.card_biUnion]
apply Finset.sum_congr rfl
intro a ha
apply Finset.card_image_of_injective
exact List.cons_injective
intro a ha b hb hab
rw [Function.onFun, Finset.disjoint_left]
intro l hl hl'
rw [Finset.mem_image] at hl hl'
obtain ⟨x, hx, rfl⟩ := hl
obtain ⟨y, hy, h⟩ := hl'
rw [List.cons.injEq] at h
exact hab h.1.symm
```
:::
:::::
::::leanonly (proof := "{α : Type} [DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S n) = [#S]_n") (lemma := "card_nodupLists") (new := "nodupLists_zero, Nat.descFactorial_zero, Finset.sum_const_nat, Finset.card_erase_of_mem") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.card_singleton, Nat.descFactorial_zero, card_nodupLists_succ, descFactorial_succ_eq_mul, Finset.sum_const_nat, Finset.card_erase_of_mem, nodupLists_succ, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, card_urn, apply, induction', intro, rfl, rw, simp_rw")
:::en
*The number of lists.* The lists of $`n` draws from the urn `S`, without putting back: `[#S]_n` of
them.
:::

:::de
*Die Anzahl der Listen.* Die Listen von $`n` Zügen aus der Urne `S`, ohne Zurücklegen: `[#S]_n` Stück.
:::

:::proofen
Induction on `n`, for every urn (`generalizing S`). `card_nodupLists_succ` and `descFactorial_succ_eq_mul` from the levels before; a sum of equal terms, `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`, with `apply`; `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1`.
:::

:::proofde
Induktion über `n`, für jede Urne (`generalizing S`). `card_nodupLists_succ` und `descFactorial_succ_eq_mul` aus den Leveln davor; eine Summe gleicher Summanden, `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`, mit `apply`; `Finset.card_erase_of_mem : a ∈ s → #(s.erase a) = #s - 1`.
:::
:::solution
```
induction' n with n ih generalizing S
rw [nodupLists_zero, Finset.card_singleton, Nat.descFactorial_zero]
rw [card_nodupLists_succ, descFactorial_succ_eq_mul]
apply Finset.sum_const_nat
intro a ha
rw [ih, Finset.card_erase_of_mem ha]
```
:::
:::solution
```
induction' n with n ih generalizing S
rw [nodupLists_zero, Finset.card_singleton, Nat.descFactorial_zero]
rw [card_nodupLists_succ, descFactorial_succ_eq_mul]
apply Finset.sum_const_nat
intro a ha
rw [ih]
rw [Finset.card_erase_of_mem ha]
```
:::
:::solution
```
induction' n with n ih generalizing S
rw [nodupLists_zero, Nat.descFactorial_zero]
rfl
rw [card_nodupLists_succ, descFactorial_succ_eq_mul]
simp_rw [ih]
apply Finset.sum_const_nat
intro a ha
rw [Finset.card_erase_of_mem ha]
```
:::
:::solution
```
induction' n with n ih generalizing S
rw [nodupLists_zero, Nat.descFactorial_zero]
rfl
rw [card_nodupLists_succ, descFactorial_succ_eq_mul]
apply Finset.sum_const_nat
intro a ha
rw [ih, Finset.card_erase_of_mem ha]
```
:::
::::
::::leanonly (proof := "(t f n k : ℕ) : hypergeometric t f n {k} = #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} / [t + f]_n") (lemma := "hypergeometric_apply") (new := "hypergeometric_def") (group := "chance.count.hyper") (uses := "hypergeometric_def, uniform_map, card_nodupLists, card_urn, bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self, card_nodupLists_succ, uniformOn_apply_singleton, uniformOn_def, uniformOn_eq_sum, rw")
:::en
*Counting.* All lists alike: the mass of $`k` is the number of lists with $`k` times `true`, divided
by the number of all lists.
:::

:::de
*Zählen.* Alle Listen gleich wahrscheinlich: Die Masse von $`k` ist die Anzahl der Listen mit $`k`-mal
`true`, geteilt durch die Anzahl aller Listen.
:::

:::proofen
`hypergeometric_def`, then your boss of *Uniform*, `uniform_map`; the number of all lists from the level before; `card_urn`.
:::

:::proofde
`hypergeometric_def`, dann dein Endgegner aus *Uniform*, `uniform_map`; die Anzahl aller Listen aus dem Level davor; `card_urn`.
:::
:::solution
```
rw [hypergeometric_def, uniform_map, card_nodupLists, card_urn]
```
:::
:::solution
```
rw [hypergeometric_def, bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self, card_nodupLists, card_urn]
```
:::
::::
:::::leanonly (proof := "(t f : ℕ) : withColors t f [] = {[]}") (lemma := "withColors_nil") (new := "withColors_def, Finset.filter_singleton, List.map_nil, ite_eq_left") (group := "chance.count.hyper") (uses := "withColors_def, List.length_nil, nodupLists_zero, Finset.filter_singleton, List.map_nil, ite_eq_left, List.count_nil, hypergeometric_apply, card_nodupLists, nodupLists_succ, List.cons_injective, rfl, rw")
::::hint (anchor := "statement")
:::en
For a list of colours `c : List Bool`, `withColors t f c`: the lists that can come whose colours are `c`,
`withColors_def : withColors t f c = {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`.
:::

:::de
Für eine Liste von Farben `c : List Bool` ist `withColors t f c`: die Listen, die kommen können, mit den
Farben `c`,
`withColors_def : withColors t f c = {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`.
:::
::::

:::proofen
`withColors_def`, `List.length_nil`, `nodupLists_zero`; `Finset.filter_singleton : {x ∈ {a} | p x} = if p a then {a} else ∅`; `List.map_nil : [].map f = []`; what is left holds by `rfl`.
:::

:::proofde
`withColors_def`, `List.length_nil`, `nodupLists_zero`; `Finset.filter_singleton : {x ∈ {a} | p x} = if p a then {a} else ∅`; `List.map_nil : [].map f = []`; was bleibt, gilt mit `rfl`.
:::
:::solution
```
rw [withColors_def, List.length_nil, nodupLists_zero, Finset.filter_singleton, List.map_nil]
rfl
```
:::
:::solution
```
rw [withColors_def, List.length_nil, nodupLists_zero, Finset.filter_singleton, List.map_nil, ite_eq_left rfl]
```
:::
:::::
::::leanonly (proof := "{t f : ℕ} (c : List Bool) (l : List (Fin t ⊕ Fin f)) : l ∈ withColors t f c ↔ l.Nodup ∧ l.map isLeft = c") (lemma := "mem_withColors") (new := "Finset.mem_filter, mem_nodupLists, List.length_map") (group := "chance.count.hyper") (uses := "withColors_def, Finset.mem_filter, mem_nodupLists, mem_urn, List.length_map, List.map_nil, List.cons_injective, List.length_nil, List.count_nil, constructor, exact, intro, rw")
:::en
*The colours `c`.* A list is in `withColors t f c` when it has no ball twice and its colours are `c`.
:::

:::de
*Die Farben `c`.* Eine Liste ist in `withColors t f c`, wenn sie keine Kugel zweimal hat und ihre
Farben `c` sind.
:::

:::proofen
`withColors_def`, `Finset.mem_filter : a ∈ {x ∈ s | p x} ↔ a ∈ s ∧ p a`, `mem_nodupLists : l ∈ nodupLists S n ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n`. Then both directions, `constructor`, and the parts of an assumption `h : A ∧ B`: `h.1`, `h.2`, and further `h.1.1`. `mem_urn`; `List.length_map : (l.map g).length = l.length`.
:::

:::proofde
`withColors_def`, `Finset.mem_filter : a ∈ {x ∈ s | p x} ↔ a ∈ s ∧ p a`, `mem_nodupLists : l ∈ nodupLists S n ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n`. Dann beide Richtungen, `constructor`, und die Teile einer Annahme `h : A ∧ B`: `h.1`, `h.2`, und weiter `h.1.1`. `mem_urn`; `List.length_map : (l.map g).length = l.length`.
:::
:::solution
```
rw [withColors_def, Finset.mem_filter, mem_nodupLists]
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
exact mem_urn x
rw [← h.2, List.length_map]
exact h.2
```
:::
::::
::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ withColors t f c) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} = c.count b") (lemma := "card_isLeft_mem") (new := "card_filter_and_mem_eq_countP, List.map_eq_nil_iff, List.countP_nil, List.map_eq_cons_iff, List.nodup_cons, List.countP_cons, List.count_cons, beq_iff_eq, decide_eq_true_eq, List.map_cons, List.not_mem_nil, and_false, Finset.filter_false, Finset.card_empty, card_isLeft_mem_cons") (group := "chance.count.hyper") (uses := "mem_withColors, card_filter_and_mem_eq_countP, List.map_eq_nil_iff, List.countP_nil, List.count_nil, List.map_eq_cons_iff, List.nodup_cons, List.countP_cons, List.count_cons, beq_iff_eq, decide_eq_true_eq, List.map_nil, List.map_cons, List.not_mem_nil, and_false, Finset.filter_false, Finset.card_empty, card_isLeft_mem_cons, List.length_nil, mem_nodupLists, List.length_map, List.cons_injective, mem_urn, induction', obtain, rfl, rw, simp_rw")
:::proofen
`mem_withColors` at `hl`, `obtain`; `card_filter_and_mem_eq_countP : l.Nodup → #{a ∈ urn t f | p a ∧ a ∈ l} = l.countP p` counts in the list. Then induction on `c`, `generalizing l`. Empty: `List.map_eq_nil_iff : l.map f = [] ↔ l = []`, `List.countP_nil`, `List.count_nil`. One colour more: `List.map_eq_cons_iff : l.map f = b :: c ↔ ∃ a l', l = a :: l' ∧ f a = b ∧ l'.map f = c`, `obtain` with `rfl`; `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `List.countP_cons`, `List.count_cons`, `ih`; the conditions with `simp_rw [beq_iff_eq, decide_eq_true_eq]`.
:::

:::proofde
`mem_withColors` bei `hl`, `obtain`; `card_filter_and_mem_eq_countP : l.Nodup → #{a ∈ urn t f | p a ∧ a ∈ l} = l.countP p` zählt in der Liste. Dann Induktion über `c`, `generalizing l`. Leer: `List.map_eq_nil_iff : l.map f = [] ↔ l = []`, `List.countP_nil`, `List.count_nil`. Eine Farbe mehr: `List.map_eq_cons_iff : l.map f = b :: c ↔ ∃ a l', l = a :: l' ∧ f a = b ∧ l'.map f = c`, `obtain` mit `rfl`; `List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`; `List.countP_cons`, `List.count_cons`, `ih`; die Bedingungen mit `simp_rw [beq_iff_eq, decide_eq_true_eq]`.
:::
:::solution
```
rw [mem_withColors] at hl
obtain ⟨hn, hc⟩ := hl
rw [card_filter_and_mem_eq_countP hn]
induction' c with d c ih generalizing l
rw [List.map_eq_nil_iff] at hc
rw [hc, List.countP_nil, List.count_nil]
rw [List.map_eq_cons_iff] at hc
obtain ⟨x, l', rfl, rfl, hc⟩ := hc
rw [List.nodup_cons] at hn
obtain ⟨hx, hn⟩ := hn
rw [List.countP_cons, List.count_cons, ih hn hc]
simp_rw [beq_iff_eq, decide_eq_true_eq]
```
:::
:::solution
```
rw [mem_withColors] at hl
obtain ⟨hn, rfl⟩ := hl
rw [card_filter_and_mem_eq_countP hn]
induction' l with x l ih
rw [List.countP_nil, List.map_nil, List.count_nil]
rw [List.nodup_cons] at hn
obtain ⟨hx, hn⟩ := hn
rw [List.countP_cons, ih hn, List.map_cons, List.count_cons]
simp_rw [beq_iff_eq, decide_eq_true_eq]
```
:::
:::solution
```
rw [mem_withColors] at hl
obtain ⟨hn, rfl⟩ := hl
induction' l with x l ih
simp_rw [List.not_mem_nil, and_false]
rw [Finset.filter_false, Finset.card_empty, List.map_nil, List.count_nil]
rw [List.nodup_cons] at hn
obtain ⟨hx, hn⟩ := hn
rw [card_isLeft_mem_cons hx, ih hn, List.map_cons, List.count_cons]
simp_rw [beq_iff_eq]
```
:::
:::solution
```
rw [mem_withColors] at hl
obtain ⟨hn, hc⟩ := hl
induction' c with d c ih generalizing l
rw [List.map_eq_nil_iff] at hc
rw [hc]
simp_rw [List.not_mem_nil, and_false]
rw [Finset.filter_false, Finset.card_empty, List.count_nil]
rw [List.map_eq_cons_iff] at hc
obtain ⟨x, l', rfl, rfl, hc⟩ := hc
rw [List.nodup_cons] at hn
obtain ⟨hx, hn⟩ := hn
rw [card_isLeft_mem_cons hx, ih hn hc, List.count_cons]
simp_rw [beq_iff_eq]
```
:::
::::
::::leanonly (proof := "{t f : ℕ} (l : List (Fin t ⊕ Fin f)) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l}") (lemma := "card_isLeft_notMem") (new := "Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset, Finset.filter_subset") (group := "chance.count.hyper") (uses := "Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset, Finset.filter_subset, card_isLeft_mem, mem_withColors, Nat.add_sub_cancel, Nat.add_sub_cancel_left, apply, rw")
:::en
*The balls of a colour not in a list.* Those of colour `b`, but those in `l`.
:::

:::de
*Die Kugeln einer Farbe, die nicht in einer Liste sind.* Die der Farbe `b`, bis auf die in `l`.
:::

:::proofen
Two properties one after the other, `Finset.filter_filter : {x ∈ {x ∈ s | p x} | q x} = {x ∈ s | p x ∧ q x}`, backwards, twice; `Finset.filter_not : {x ∈ s | ¬p x} = s \ {x ∈ s | p x}`; `Finset.card_sdiff_of_subset : s ⊆ t → #(t \ s) = #t - #s`, and for its condition `Finset.filter_subset : {x ∈ s | p x} ⊆ s`.
:::

:::proofde
Zwei Eigenschaften nacheinander, `Finset.filter_filter : {x ∈ {x ∈ s | p x} | q x} = {x ∈ s | p x ∧ q x}`, rückwärts, zweimal; `Finset.filter_not : {x ∈ s | ¬p x} = s \ {x ∈ s | p x}`; `Finset.card_sdiff_of_subset : s ⊆ t → #(t \ s) = #t - #s`, und für seine Bedingung `Finset.filter_subset : {x ∈ s | p x} ⊆ s`.
:::
:::solution
```
rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset]
apply Finset.filter_subset
```
:::
:::solution
```
rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
```
:::
::::
::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ withColors t f c) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - c.count b") (lemma := "card_isLeft_notMem_eq_sub_count") (new := "") (group := "chance.count.hyper") (uses := "card_isLeft_notMem, card_isLeft_mem, card_nodupLists, card_nodupLists_succ, card_urn, card_lists_zero_zero, rw")
:::en
*The balls left of a colour.* After a list `l` of `withColors t f c`, the balls of colour `b` not in
`l`: all of that colour, but as many as `b` in `c`.
:::

:::de
*Die übrigen Kugeln einer Farbe.* Nach einer Liste `l` aus `withColors t f c` die Kugeln der Farbe
`b`, die nicht in `l` sind: alle dieser Farbe, bis auf so viele wie `b` in `c`.
:::

:::proofen
The two levels before.
:::

:::proofde
Die beiden Level davor.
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
::::
::::leanonly (proof := "{t f : ℕ} (b : Bool) (c : List Bool) : #(withColors t f (b :: c)) = ∑ l ∈ withColors t f c, #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}") (lemma := "card_withColors_cons_eq_sum") (new := "withColors_cons") (group := "chance.count.hyper") (uses := "withColors_cons, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons.injEq, Function.onFun, Finset.disjoint_left, Finset.mem_image, card_isLeft_notMem_eq_sub_count, card_isLeft_notMem, card_filter_and_mem_eq_countP, List.map_eq_nil_iff, apply, exact, intro, obtain, rfl, rw")
:::en
*One colour more in front, counted.* A list with the colours `b :: c`: a list `l` with the colours
`c`, and in front a ball of `{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, of colour `b` and not yet in `l`.
As in *One draw more, counted*.
:::

:::de
*Eine Farbe mehr vorne, gezählt.* Eine Liste mit den Farben `b :: c`: eine Liste `l` mit den Farben
`c`, und vorne eine Kugel aus `{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, der Farbe `b` und noch nicht in
`l`. Wie in *Ein Zug mehr, gezählt*.
:::

:::proofen
`withColors_cons : withColors t f (b :: c) = ⋃ l ∈ withColors t f c, (· :: l) '' {a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, then `Finset.card_biUnion`. The terms: injective, `intro x y h` and `List.cons.injEq`. Disjoint: as in *One draw more, counted*, now the rests of the lists are equal.
:::

:::proofde
`withColors_cons : withColors t f (b :: c) = ⋃ l ∈ withColors t f c, (· :: l) '' {a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, dann `Finset.card_biUnion`. Die Summanden: injektiv, `intro x y h` und `List.cons.injEq`. Disjunkt: wie in *Ein Zug mehr, gezählt*, jetzt sind die Reste der Listen gleich.
:::
:::solution
```
rw [withColors_cons, Finset.card_biUnion]
apply Finset.sum_congr rfl
intro l hl
apply Finset.card_image_of_injective
intro x y h
rw [List.cons.injEq] at h
exact h.1
intro l hl l' hl' hll
rw [Function.onFun, Finset.disjoint_left]
intro x hx hx'
rw [Finset.mem_image] at hx hx'
obtain ⟨a, ha, rfl⟩ := hx
obtain ⟨a', ha', h⟩ := hx'
rw [List.cons.injEq] at h
obtain ⟨h1, h2⟩ := h
apply hll
rw [h2]
```
:::
:::solution
```
rw [withColors_cons, Finset.card_biUnion]
apply Finset.sum_congr rfl
intro l hl
apply Finset.card_image_of_injective
intro x y h
rw [List.cons.injEq] at h
exact h.1
intro l hl l' hl' hll
rw [Function.onFun, Finset.disjoint_left]
intro x hx hx'
rw [Finset.mem_image] at hx hx'
obtain ⟨a, ha, rfl⟩ := hx
obtain ⟨a', ha', h⟩ := hx'
rw [List.cons.injEq] at h
exact hll h.2.symm
```
:::
::::
::::leanonly (proof := "{t f : ℕ} (b : Bool) (c : List Bool) : #(withColors t f (b :: c)) = (#{a ∈ urn t f | a.isLeft = b} - c.count b) * #(withColors t f c)") (lemma := "card_withColors_cons") (new := "Finset.sum_const") (group := "chance.count.hyper") (uses := "card_withColors_cons_eq_sum, mul_comm, Finset.sum_const_nat, card_isLeft_notMem_eq_sub_count, Finset.sum_congr, Finset.sum_const, smul_eq_mul, card_isLeft_notMem, Finset.card_sdiff_of_subset, Finset.filter_subset, card_isLeft_mem, apply, exact, intro, rfl, rw")
:::en
*One ball more.* For each list with the colours `c`, the same number of balls of colour `b` left.
:::

:::de
*Eine Kugel mehr.* Für jede Liste mit den Farben `c` dieselbe Anzahl übriger Kugeln der Farbe `b`.
:::

:::proofen
`card_withColors_cons_eq_sum` from the level before. A sum of equal terms: `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`; with `apply`, what is left is that each term is the same, `card_isLeft_notMem_eq_sub_count`.
:::

:::proofde
`card_withColors_cons_eq_sum` aus dem Level davor. Eine Summe gleicher Summanden: `Finset.sum_const_nat : (∀ x ∈ s, f x = m) → ∑ x ∈ s, f x = #s * m`; mit `apply` bleibt, dass jeder Summand derselbe ist, `card_isLeft_notMem_eq_sub_count`.
:::
:::solution
```
rw [card_withColors_cons_eq_sum, mul_comm]
apply Finset.sum_const_nat
intro x hx
exact card_isLeft_notMem_eq_sub_count hx b
```
:::
:::solution
```
rw [card_withColors_cons_eq_sum, mul_comm]
apply Finset.sum_const_nat
intro x hx
rw [card_isLeft_notMem_eq_sub_count hx]
```
:::
:::solution
```
rw [card_withColors_cons_eq_sum, Finset.sum_congr rfl (fun l hl => card_isLeft_notMem_eq_sub_count hl b), Finset.sum_const, smul_eq_mul, mul_comm]
```
:::
::::
::::leanonly (proof := "(t f : ℕ) (c : List Bool) : #(withColors t f c) = [t]_(c.count true) * [f]_(c.count false)") (lemma := "card_withColors") (new := "card_isLeft_false, Bool.not_false, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc") (group := "chance.count.hyper") (uses := "withColors_nil, Finset.card_singleton, List.count_nil, Nat.descFactorial_zero, card_withColors_cons, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc, List.length_nil, add_zero, add_assoc, mul_comm, card_withColors_cons_eq_sum, card_isLeft_notMem, card_isLeft_mem, withColors_cons, cases, induction', rw")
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
Induction on `c` (`induction' c with b c ih`), and in the step two cases, `cases b`. `withColors_nil`; `card_isLeft_true : #{a ∈ urn t f | a.isLeft = true} = t`; `count_true_cons` and `count_false_cons` as in *Binomial*; `Nat.descFactorial_succ`.
:::

:::proofde
Induktion über `c` (`induction' c with b c ih`), und im Schritt zwei Fälle, `cases b`. `withColors_nil`; `card_isLeft_true : #{a ∈ urn t f | a.isLeft = true} = t`; `count_true_cons` und `count_false_cons` wie in *Binomial*; `Nat.descFactorial_succ`.
:::
:::solution
```
induction' c with b c ih
rw [withColors_nil, Finset.card_singleton, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero]
cases b
rw [card_withColors_cons, ih, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
rw [card_withColors_cons, ih, card_isLeft_true, count_true_cons, count_false_cons, Bool.not_true, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]
```
:::
::::
::::leanonly (proof := "(t f n k : ℕ) : #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ∑ c ∈ lists n k, #(withColors t f c)") (lemma := "card_count_eq_sum_withColors") (new := "filter_count_eq_biUnion") (group := "chance.count.hyper") (uses := "filter_count_eq_biUnion, Finset.card_biUnion, Function.onFun, Finset.disjoint_left, mem_withColors, card_withColors_cons, withColors_cons, List.length_nil, count_false_cons, apply, exact, intro, obtain, rfl, rw")
:::en
*By colours.* The lists with $`k` times `true`, by their colours `c`: a list has only one list of
colours, so no list is counted twice.
:::

:::de
*Nach Farben.* Die Listen mit $`k`-mal `true`, nach ihren Farben `c`: Eine Liste hat nur eine Liste von
Farben, also wird keine Liste doppelt gezählt.
:::

:::proofen
`filter_count_eq_biUnion : {l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ⋃ c ∈ lists n k, withColors t f c`, then `Finset.card_biUnion`. Disjoint as before, now with `mem_withColors`.
:::

:::proofde
`filter_count_eq_biUnion : {l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ⋃ c ∈ lists n k, withColors t f c`, dann `Finset.card_biUnion`. Disjunkt wie zuvor, jetzt mit `mem_withColors`.
:::
:::solution
```
rw [filter_count_eq_biUnion, Finset.card_biUnion]
intro c hc c' hc' hcc
rw [Function.onFun, Finset.disjoint_left]
intro l h h'
rw [mem_withColors] at h h'
obtain ⟨h1, h2⟩ := h
obtain ⟨h1', h2'⟩ := h'
apply hcc
rw [← h2, ← h2']
```
:::
:::solution
```
rw [filter_count_eq_biUnion, Finset.card_biUnion]
intro c hc c' hc' hcc
rw [Function.onFun, Finset.disjoint_left]
intro l h h'
rw [mem_withColors] at h h'
obtain ⟨h1, rfl⟩ := h
obtain ⟨h1', h2'⟩ := h'
apply hcc
exact h2'
```
:::
::::
::::leanonly (proof := "{n k : ℕ} {g : List Bool → ℕ} {x : ℕ} (h : ∀ l : List Bool, l.length = n → l.count true = k → g l = x) : ∑ l ∈ lists n k, g l = #(lists n k) * x") (lemma := "sum_lists_nat") (new := "mem_lists_iff") (group := "chance.count.hyper") (uses := "smul_eq_mul, Finset.sum_const, Finset.sum_congr, mem_lists_iff, mem_withColors, card_count_eq_sum_withColors, card_withColors, mem_nodupLists, apply, exact, intro, obtain, rfl, rw")
:::en
*A sum of equal terms.* As `sum_lists` in *Binomial*, for numbers: over the lists with $`k` times
`true` of $`n`, all terms are `x`.
:::

:::de
*Eine Summe gleicher Summanden.* Wie `sum_lists` in *Binomial*, für Zahlen: Über die Listen mit
$`k`-mal `true` von $`n` sind alle Summanden `x`.
:::

:::proofen
`smul_eq_mul : a • b = a * b` and `Finset.sum_const : ∑ x ∈ s, c = #s • c`, both backwards; then `Finset.sum_congr rfl` with `apply`; `mem_lists_iff : l ∈ lists n k ↔ l.length = n ∧ l.count true = k`, and `obtain`.
:::

:::proofde
`smul_eq_mul : a • b = a * b` und `Finset.sum_const : ∑ x ∈ s, c = #s • c`, beide rückwärts; dann `Finset.sum_congr rfl` mit `apply`; `mem_lists_iff : l ∈ lists n k ↔ l.length = n ∧ l.count true = k`, und `obtain`.
:::
:::solution
```
rw [← smul_eq_mul, ← Finset.sum_const]
apply Finset.sum_congr rfl
intro l hl
rw [mem_lists_iff] at hl
obtain ⟨h1, h2⟩ := hl
apply h
exact h1
exact h2
```
:::
:::solution
```
rw [← smul_eq_mul, ← Finset.sum_const]
apply Finset.sum_congr rfl
intro l hl
rw [mem_lists_iff] at hl
obtain ⟨h1, h2⟩ := hl
exact h l h1 h2
```
:::
::::
::::leanonly (proof := "(t f k m : ℕ) : #{l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k} = (k + m).choose k * ([t]_k * [f]_m)") (lemma := "card_count_eq_choose_mul") (new := "") (group := "chance.count.hyper") (uses := "card_count_eq_sum_withColors, card_lists, sum_lists_nat, card_withColors, count_false_eq, Nat.add_sub_cancel_left, filter_count_eq_biUnion, card_isLeft_false, card_isLeft_true, card_withColors_cons, apply, intro, rw")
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
`card_count_eq_sum_withColors`; `card_lists : #(lists n k) = n.choose k` backwards; `sum_lists_nat` with `apply`; then `card_withColors` and `count_false_eq`.
:::

:::proofde
`card_count_eq_sum_withColors`; `card_lists : #(lists n k) = n.choose k` rückwärts; `sum_lists_nat` mit `apply`; dann `card_withColors` und `count_false_eq`.
:::
:::solution
```
rw [card_count_eq_sum_withColors, ← card_lists]
apply sum_lists_nat
intro c h1 h2
rw [card_withColors, count_false_eq, h1, h2, Nat.add_sub_cancel_left]
```
:::
::::
::::leanonly (proof := "(t f k m : ℕ) : hypergeometric t f (k + m) {k} = (k + m).choose k * (↑([t]_k * [f]_m) / [t + f]_(k + m))") (lemma := "hypergeometric_apply_eq_descFactorial") (new := "Nat.cast_mul, mul_div_assoc") (group := "chance.count.hyper") (uses := "hypergeometric_apply, card_count_eq_choose_mul, Nat.cast_mul, mul_div_assoc, filter_count_eq_biUnion, card_count_eq_sum_withColors, card_withColors_cons, count_false_eq, rw")
:::en
*As in Binomial.* Counting, and the lists with $`k` times `true`.
:::

:::de
*Wie in Binomial.* Zählen, und die Listen mit $`k`-mal `true`.
:::

:::proofen
`hypergeometric_apply`, `card_count_eq_choose_mul`; then `Nat.cast_mul` and `mul_div_assoc`.
:::

:::proofde
`hypergeometric_apply`, `card_count_eq_choose_mul`; dann `Nat.cast_mul` und `mul_div_assoc`.
:::
:::solution
```
rw [hypergeometric_apply, card_count_eq_choose_mul, Nat.cast_mul, mul_div_assoc]
```
:::
::::
::::leanonly (proof := "(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)") (lemma := "add_choose_mul_factorials") (new := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right") (group := "chance.count.hyper") (uses := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.add_sub_cancel_left, Nat.cast_mul, hypergeometric_apply_eq_descFactorial, card_count_eq_choose_mul, Nat.descFactorial_succ, ring, rw")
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
::::leanonly (proof := "(t f k m : ℕ) : hypergeometric t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)") (lemma := "hypergeometric_formula") (new := "Nat.descFactorial_eq_factorial_mul_choose, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top") (group := "chance.count.hyper") (uses := "hypergeometric_apply_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, add_choose_mul_factorials, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_succ, mul_left_comm, exact, push_cast, rw")
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls among $`k + m` drawn: the chance
is $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln unter $`k + m`
gezogenen: Die Chance ist $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::proofen
`Nat.descFactorial_eq_factorial_mul_choose : [n]_k = k ! * n.choose k`, three times; `add_choose_mul_factorials` (level before) after `← mul_div_assoc` and `← Nat.cast_mul`; `push_cast`; and `ENNReal.mul_div_mul_left : c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b`.
:::

:::proofde
`Nat.descFactorial_eq_factorial_mul_choose : [n]_k = k ! * n.choose k`, dreimal; `add_choose_mul_factorials` (Level davor) nach `← mul_div_assoc` und `← Nat.cast_mul`; `push_cast`; und `ENNReal.mul_div_mul_left : c ≠ 0 → c ≠ ∞ → c * a / (c * b) = a / b`.
:::
:::solution
```
rw [hypergeometric_apply_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, ← mul_div_assoc, ← Nat.cast_mul, add_choose_mul_factorials]
push_cast
rw [ENNReal.mul_div_mul_left]
rw [Nat.cast_ne_zero]
exact Nat.factorial_ne_zero _
exact ENNReal.natCast_ne_top _
```
:::
:::solution
```
rw [hypergeometric_apply_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, ← mul_div_assoc, ← Nat.cast_mul, add_choose_mul_factorials]
push_cast
rw [ENNReal.mul_div_mul_left]
exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
exact ENNReal.natCast_ne_top _
```
:::
::::
