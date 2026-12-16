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

/-- `nodupLists S n` is the (finite, recursively defined) set of lists
on `S` with no duplicates. -/
def nodupLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ⋃ a ∈ S, (a :: ·) '' nodupLists (S.erase a) n
-- (f '' s is the image of the set s under the map f)

/-- Choose a list in `nodupLists (urn t f) n` uniformly at random;
this gives the distribution of the number of `true` balls. -/
def hypergeometric (t f n : ℕ) : Measure ℕ := do_draw
  let l ← uniformOn (nodupLists (urn t f) n)
  return (l.map isLeft).count true

theorem hypergeometric_formula (t f k m : ℕ) :
    hypergeometric t f (k + m) {k}
      = t.choose k * f.choose m / (t + f).choose (k + m)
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
::::hint (anchor := "statement")
:::en
`[n]_(k + 1)`: the first factor $`n`, then `[n - 1]_k`.
:::

:::de
`[n]_(k + 1)`: der erste Faktor $`n`, dann `[n - 1]_k`.
:::
::::

:::en
*The first factor.*
:::

:::de
*Der erste Faktor.*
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
:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n)") (lemma := "card_nodupLists_succ") (new := "nodupLists_succ, Finset.card_biUnion, Finset.sum_congr, intro, Finset.card_image_of_injective, List.cons_injective, Function.onFun, Finset.disjoint_left, Finset.mem_image, obtain, List.cons.injEq") (group := "chance.count.hyper") (uses := "nodupLists_succ, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons_injective, Function.onFun, Finset.disjoint_left, Finset.mem_image, List.cons.injEq, descFactorial_succ_eq_mul, mem_urn, Measure.count_apply_finset, count_restrict_finset, apply, exact, intro, obtain, rfl, rw")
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

::::hint (anchor := "goal:False & hyp:a≠b&a=b")
:::en
The goal is `False`, and you have `h1 : a ≠ b` and `h2 : a = b`: `a ≠ b` is the same as `a = b → False`.
So `apply h1` leaves the goal `a = b`, and `exact h2` closes it (with `h2 : b = a`: `rw [h2]`).
:::

:::de
Das Ziel ist `False`, und du hast `h1 : a ≠ b` und `h2 : a = b`: `a ≠ b` ist dasselbe wie
`a = b → False`. Also lässt `apply h1` das Ziel `a = b` übrig, und `exact h2` schließt es (mit
`h2 : b = a`: `rw [h2]`).
:::
::::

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
::::leanonly (proof := "{α : Type} [decα : DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S n) = [#S]_n") (lemma := "card_nodupLists") (new := "nodupLists_zero, Nat.descFactorial_zero, Finset.sum_const_nat, Finset.card_erase_of_mem") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.card_singleton, Nat.descFactorial_zero, card_nodupLists_succ, descFactorial_succ_eq_mul, Finset.sum_const_nat, Finset.card_erase_of_mem, nodupLists_succ, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, card_urn, apply, induction', intro, rfl, rw, simp_rw")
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
:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.length = n") (lemma := "length_of_mem_nodupLists") (new := "Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_of_mem_erase, Finset.notMem_erase, List.mem_cons, List.not_mem_nil, List.nodup_nil, List.nodup_cons, Nat.add_right_cancel_iff") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.mem_singleton, List.length_nil, nodupLists_succ, Finset.mem_biUnion, Finset.mem_image, List.length_cons, Nat.add_right_cancel_iff, List.count_nil, Nat.descFactorial_zero, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, card_nodupLists, exact, induction', obtain, rfl, rw, simp, +simp")
::::hint (anchor := "statement")
:::en
`simp at h` simplifies the hypothesis `h` instead of the goal; `simp [x] at h` takes your rule `x` as
well.
:::

:::de
`simp at h` vereinfacht die Annahme `h` statt des Ziels; `simp [x] at h` nimmt deine Regel `x`
dazu.
:::
::::
::::hint (anchor := "item:Finset.mem_biUnion")
:::en
New in your inventory, for this level and the next two: rules about being in a finite set or a
list, and about lists without repetition (`Nodup`).
```
Finset.mem_singleton     : a ∈ {b} ↔ a = b
Finset.mem_biUnion       : b ∈ (⋃ a ∈ s, t a) ↔ ∃ a ∈ s, b ∈ t a
Finset.mem_of_mem_erase  : b ∈ s.erase a → b ∈ s
Finset.notMem_erase      : a ∉ s.erase a
List.mem_cons            : a ∈ b :: l ↔ a = b ∨ a ∈ l
List.not_mem_nil         : a ∉ []
List.nodup_nil           : [].Nodup
List.nodup_cons          : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup
Nat.add_right_cancel_iff : m + n = k + n ↔ m = k
```
:::

:::de
Neu in deinem Inventar, für dieses Level und die nächsten beiden: Regeln dazu, in einer endlichen
Menge oder einer Liste zu liegen, und über Listen ohne Wiederholung (`Nodup`).
```
Finset.mem_singleton     : a ∈ {b} ↔ a = b
Finset.mem_biUnion       : b ∈ (⋃ a ∈ s, t a) ↔ ∃ a ∈ s, b ∈ t a
Finset.mem_of_mem_erase  : b ∈ s.erase a → b ∈ s
Finset.notMem_erase      : a ∉ s.erase a
List.mem_cons            : a ∈ b :: l ↔ a = b ∨ a ∈ l
List.not_mem_nil         : a ∉ []
List.nodup_nil           : [].Nodup
List.nodup_cons          : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup
Nat.add_right_cancel_iff : m + n = k + n ↔ m = k
```
:::
::::
:::solution
```
induction' n with n ih generalizing S l
rw [nodupLists_zero, Finset.mem_singleton] at h
rw [h, List.length_nil]
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
rw [List.length_cons, ih hl']
```
:::
:::solution
```
induction' n with n ih generalizing S l
rw [nodupLists_zero, Finset.mem_singleton] at h
rw [h, List.length_nil]
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
rw [List.length_cons, Nat.add_right_cancel_iff]
exact ih hl'
```
:::
:::solution
```
induction' n with n ih generalizing S l
simp at h
simp [h]
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
simp [ih hl']
```
:::
:::::
::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) {x : α} (hx : x ∈ l) : x ∈ S") (lemma := "mem_of_mem_nodupLists") (new := "") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.mem_singleton, nodupLists_succ, Finset.mem_biUnion, Finset.mem_image, List.mem_cons, Finset.mem_of_mem_erase, List.not_mem_nil, List.length_nil, List.length_cons, List.count_nil, length_of_mem_nodupLists, cases, exact, induction', obtain, rfl, rw, simp, +simp")
:::solution
```
induction' n with n ih generalizing S l
rw [nodupLists_zero, Finset.mem_singleton] at h
rw [h] at hx
cases hx
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
rw [List.mem_cons] at hx
obtain rfl | hx := hx
exact ha
exact Finset.mem_of_mem_erase (ih hl' hx)
```
:::
:::solution
```
induction' n with n ih generalizing S l
simp at h
rw [h] at hx
cases hx
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
simp at hx
obtain rfl | hx := hx
exact ha
exact Finset.mem_of_mem_erase (ih hl' hx)
```
:::
:::solution
```
induction' n with n ih generalizing S l
rw [nodupLists_zero, Finset.mem_singleton] at h
rw [h] at hx
simp [List.not_mem_nil] at hx
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
simp at hx
obtain rfl | hx := hx
exact ha
exact Finset.mem_of_mem_erase (ih hl' hx)
```
:::
::::
::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.Nodup") (lemma := "nodup_of_mem_nodupLists") (new := "") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.mem_singleton, List.nodup_nil, nodupLists_succ, Finset.mem_biUnion, Finset.mem_image, List.nodup_cons, Finset.notMem_erase, mem_of_mem_nodupLists, List.mem_cons, List.not_mem_nil, List.length_nil, List.length_cons, constructor, exact, induction', intro, obtain, rfl, rw, +simp")
:::solution
```
induction' n with n ih generalizing S l
rw [nodupLists_zero, Finset.mem_singleton] at h
rw [h]
exact List.nodup_nil
rw [nodupLists_succ, Finset.mem_biUnion] at h
obtain ⟨a, ha, h⟩ := h
rw [Finset.mem_image] at h
obtain ⟨l', hl', rfl⟩ := h
rw [List.nodup_cons]
constructor
intro h
exact Finset.notMem_erase a S (mem_of_mem_nodupLists hl' h)
exact ih hl'
```
:::
::::
:::::leanonly (proof := "(t f n k : ℕ) : hypergeometric t f n {k} = #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} / [t + f]_n") (lemma := "hypergeometric_apply") (new := "hypergeometric_def") (group := "chance.count.hyper") (uses := "hypergeometric_def, uniformOn_bind_dirac_apply, card_nodupLists, card_urn, bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self, nodup_of_mem_nodupLists, mem_of_mem_nodupLists, card_nodupLists_succ, map_apply_preimage, rw, +simp")
::::hint (anchor := "statement")
:::en
All lists alike: the mass of $`k` is the number of lists with $`k` times `true`, divided
by the number of all lists.
:::

:::de
Alle Listen gleich wahrscheinlich: Die Masse von $`k` ist die Anzahl der Listen mit $`k`-mal
`true`, geteilt durch die Anzahl aller Listen.
:::
::::

:::en
*Mid-boss: counting.*
:::

:::de
*Zwischenboss: Zählen.*
:::

:::solution
```
rw [hypergeometric_def, uniformOn_bind_dirac_apply, card_nodupLists, card_urn]
```
:::
:::solution
```
rw [hypergeometric_def, bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self, card_nodupLists, card_urn]
```
:::
:::::
:::::leanonly (proof := "(t f : ℕ) : {l ∈ nodupLists (urn t f) 0 | l.map isLeft = []} = {[]}") (lemma := "map_isLeft_eq_nil") (new := "Finset.filter_singleton, List.map_nil, ite_eq_left") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.filter_singleton, List.map_nil, ite_eq_left, hypergeometric_apply, nodup_of_mem_nodupLists, List.mem_cons, List.not_mem_nil, rfl, rw, simp, +simp")
::::hint (anchor := "statement")
:::en
The plan: first we count, for given colours `c : List Bool`, the lists with these colours,
`{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Then we sum over all `c` with
`c.count true = k`: that is the number in `hypergeometric_apply`.
:::

:::de
Der Plan: Zuerst zählen wir für gegebene Farben `c : List Bool` die Listen mit diesen Farben,
`{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Dann summieren wir über alle `c` mit
`c.count true = k`: Das ist die Anzahl in `hypergeometric_apply`.
:::
::::

:::solution
```
rw [nodupLists_zero, Finset.filter_singleton, List.map_nil]
rfl
```
:::
:::solution
```
rw [nodupLists_zero, Finset.filter_singleton, List.map_nil, ite_eq_left rfl]
```
:::
:::solution
```
simp
```
:::
:::::
::::leanonly (proof := "{t f : ℕ} {l : List (Fin t ⊕ Fin f)} (hn : l.Nodup) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} = (l.map isLeft).count b") (lemma := "card_isLeft_mem") (new := "and_false, Finset.filter_false, Finset.card_empty, card_isLeft_mem_cons, List.map_cons, List.count_cons, beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff") (group := "chance.count.hyper") (uses := "List.not_mem_nil, and_false, Finset.filter_false, Finset.card_empty, List.map_nil, List.count_nil, List.nodup_cons, card_isLeft_mem_cons, List.map_cons, List.count_cons, beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, List.length_nil, List.mem_cons, map_isLeft_eq_nil, hypergeometric_apply, List.nodup_nil, exact, induction', intro, obtain, rw, simp, simp_rw, +simp")
:::solution
```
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
induction' l with x l ih
rw [List.map_nil, List.count_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
intro a ha h
obtain ⟨h1, h2⟩ := h
exact List.not_mem_nil h2
rw [List.nodup_cons] at hn
obtain ⟨hx, hn⟩ := hn
rw [card_isLeft_mem_cons hx, ih hn, List.map_cons, List.count_cons]
simp_rw [beq_iff_eq]
```
:::
:::solution
```
induction' l with x l ih
simp
simp at hn
rw [card_isLeft_mem_cons hn.1, ih hn.2]
simp [List.count_cons]
```
:::
::::
:::::leanonly (proof := "{t f : ℕ} (l : List (Fin t ⊕ Fin f)) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l}") (lemma := "card_isLeft_notMem") (new := "Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset, Finset.filter_subset") (group := "chance.count.hyper") (uses := "Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset, Finset.filter_subset, card_isLeft_mem, map_isLeft_eq_nil, Nat.add_sub_cancel, Nat.add_sub_cancel_left, apply, rw, +simp")
:::en
*The balls of a colour not in a list.*
:::

:::de
*Die Kugeln einer Farbe, die nicht in einer Liste sind.*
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
:::::
:::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - c.count b") (lemma := "card_isLeft_notMem_eq_sub_count") (new := "Finset.mem_filter") (group := "chance.count.hyper") (uses := "Finset.mem_filter, card_isLeft_notMem, card_isLeft_mem, nodup_of_mem_nodupLists, card_nodupLists, card_nodupLists_succ, card_urn, card_lists_zero_zero, obtain, rfl, rw, +nodup_of_mem_nodupLists, +mem_of_mem_nodupLists, +length_of_mem_nodupLists, +simp")
::::hint (anchor := "statement")
:::en
After a list `l` with the colours `c`, the balls of colour `b` not in
`l`: all of that colour, but as many as `b` in `c`.
:::

:::de
Nach einer Liste `l` mit den Farben `c` die Kugeln der Farbe
`b`, die nicht in `l` sind: alle dieser Farbe, bis auf so viele wie `b` in `c`.
:::
::::

:::en
*The balls left of a colour.*
:::

:::de
*Die übrigen Kugeln einer Farbe.*
:::

:::solution
```
rw [Finset.mem_filter] at hl
obtain ⟨hl1, rfl⟩ := hl
rw [card_isLeft_notMem, card_isLeft_mem (nodup_of_mem_nodupLists hl1) b]
```
:::
:::solution
```
rw [Finset.mem_filter] at hl
obtain ⟨hl1, hl2⟩ := hl
rw [card_isLeft_notMem, card_isLeft_mem (nodup_of_mem_nodupLists hl1), hl2]
```
:::
:::::
:::::leanonly (proof := "{t f : ℕ} (b : Bool) (c : List Bool) : #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ∑ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}") (lemma := "card_map_isLeft_eq_cons_eq_sum") (new := "map_isLeft_eq_cons") (group := "chance.count.hyper") (uses := "map_isLeft_eq_cons, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons.injEq, Function.onFun, Finset.disjoint_left, Finset.mem_image, card_isLeft_notMem_eq_sub_count, card_isLeft_notMem, card_isLeft_mem_cons, List.map_cons, apply, exact, intro, obtain, rfl, rw, +nodup_of_mem_nodupLists, +mem_of_mem_nodupLists, +length_of_mem_nodupLists, +simp")
::::hint (anchor := "statement")
:::en
A list with the colours `b :: c`: a list `l` with the colours
`c`, and in front a ball of `{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, of colour `b` and not yet in `l`.
As in *One draw more, counted*.
:::

:::de
Eine Liste mit den Farben `b :: c`: eine Liste `l` mit den Farben
`c`, und vorne eine Kugel aus `{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, der Farbe `b` und noch nicht in
`l`. Wie in *Ein Zug mehr, gezählt*.
:::
::::

:::en
*One colour more in front, counted.*
:::

:::de
*Eine Farbe mehr vorne, gezählt.*
:::

:::solution
```
rw [map_isLeft_eq_cons, Finset.card_biUnion]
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
rw [map_isLeft_eq_cons, Finset.card_biUnion]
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
:::::
:::::leanonly (proof := "{t f : ℕ} (b : Bool) (c : List Bool) : #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = (#{a ∈ urn t f | a.isLeft = b} - c.count b) * #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}") (lemma := "card_map_isLeft_eq_cons") (new := "Finset.sum_const") (group := "chance.count.hyper") (uses := "card_map_isLeft_eq_cons_eq_sum, mul_comm, Finset.sum_const_nat, card_isLeft_notMem_eq_sub_count, Finset.sum_congr, Finset.sum_const, smul_eq_mul, card_isLeft_notMem, Finset.card_sdiff_of_subset, Finset.filter_subset, card_isLeft_mem, apply, exact, intro, rfl, rw, +simp")
::::hint (anchor := "statement")
:::en
For each list with the colours `c`, the same number of balls of colour `b` left.
:::

:::de
Für jede Liste mit den Farben `c` dieselbe Anzahl übriger Kugeln der Farbe `b`.
:::
::::

:::en
*One ball more.*
:::

:::de
*Eine Kugel mehr.*
:::

:::solution
```
rw [card_map_isLeft_eq_cons_eq_sum, mul_comm]
apply Finset.sum_const_nat
intro x hx
exact card_isLeft_notMem_eq_sub_count hx b
```
:::
:::solution
```
rw [card_map_isLeft_eq_cons_eq_sum, mul_comm]
apply Finset.sum_const_nat
intro x hx
rw [card_isLeft_notMem_eq_sub_count hx]
```
:::
:::solution
```
rw [card_map_isLeft_eq_cons_eq_sum, Finset.sum_congr rfl (fun l hl => card_isLeft_notMem_eq_sub_count hl b), Finset.sum_const, smul_eq_mul, mul_comm]
```
:::
:::::
:::::leanonly (proof := "(t f : ℕ) (c : List Bool) : #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} = [t]_(c.count true) * [f]_(c.count false)") (lemma := "card_map_isLeft_eq") (new := "card_isLeft_false, Bool.not_false, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc") (group := "chance.count.hyper") (uses := "List.length_nil, map_isLeft_eq_nil, Finset.card_singleton, List.count_nil, Nat.descFactorial_zero, card_map_isLeft_eq_cons, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc, add_zero, add_assoc, mul_comm, card_map_isLeft_eq_cons_eq_sum, card_isLeft_notMem, card_isLeft_mem, map_isLeft_eq_cons, cases, induction', ring, rw, simp, +simp")
::::hint (anchor := "statement")
:::en
With the colours `c`, $`k` times `true` and $`m` times `false`:
$`t (t - 1) \cdots` for the `true` balls, $`k` factors, times $`f (f - 1) \cdots`, $`m` factors.
:::

:::de
Mit den Farben `c`, $`k`-mal `true` und $`m`-mal
`false`: $`t (t - 1) \cdots` für die `true`-Kugeln, $`k` Faktoren, mal $`f (f - 1) \cdots`, $`m`
Faktoren.
:::
::::

:::en
*Mid-boss: count the numbered lists.*
:::

:::de
*Zwischenboss: die nummerierten Listen zählen.*
:::

:::solution
```
induction' c with b c ih
rw [List.length_nil, map_isLeft_eq_nil, Finset.card_singleton, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero]
cases b
rw [card_map_isLeft_eq_cons, ih, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
rw [card_map_isLeft_eq_cons, ih, card_isLeft_true, count_true_cons, count_false_cons, Bool.not_true, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]
```
:::
:::solution
```
induction' c with b c ih
simp
cases b
rw [card_map_isLeft_eq_cons, ih]
simp [card_isLeft_false, Bool.not_false, add_comm 1, Nat.descFactorial_succ]
ring
rw [card_map_isLeft_eq_cons, ih]
simp [card_isLeft_true, Bool.not_true, add_comm 1, Nat.descFactorial_succ]
ring
```
:::
:::::
:::::leanonly (proof := "(t f n k : ℕ) : #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ∑ c ∈ lists n k, #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}") (lemma := "card_count_eq_sum_card_map_isLeft_eq") (new := "filter_count_eq_biUnion") (group := "chance.count.hyper") (uses := "filter_count_eq_biUnion, Finset.card_biUnion, Function.onFun, Finset.disjoint_left, Finset.mem_filter, card_map_isLeft_eq_cons, map_isLeft_eq_cons, List.length_nil, count_false_cons, apply, exact, intro, obtain, rfl, rw, +nodup_of_mem_nodupLists, +mem_of_mem_nodupLists, +length_of_mem_nodupLists, +simp")
::::hint (anchor := "statement")
:::en
The lists with $`k` times `true`, by their colours `c`: a list has only one list of
colours, so no list is counted twice.
:::

:::de
Die Listen mit $`k`-mal `true`, nach ihren Farben `c`: Eine Liste hat nur eine Liste von
Farben, also wird keine Liste doppelt gezählt.
:::
::::

:::en
*By colours.*
:::

:::de
*Nach Farben.*
:::

:::solution
```
rw [filter_count_eq_biUnion, Finset.card_biUnion]
intro c hc c' hc' hcc
rw [Function.onFun, Finset.disjoint_left]
intro l h h'
rw [Finset.mem_filter] at h h'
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
rw [Finset.mem_filter] at h h'
obtain ⟨h1, rfl⟩ := h
obtain ⟨h1', h2'⟩ := h'
apply hcc
exact h2'
```
:::
:::::
:::::leanonly (proof := "{n k : ℕ} {g : List Bool → ℕ} {x : ℕ} (h : ∀ l : List Bool, l.length = n → l.count true = k → g l = x) : ∑ l ∈ lists n k, g l = #(lists n k) * x") (lemma := "sum_lists_nat") (new := "mem_lists_iff") (group := "chance.count.hyper") (uses := "smul_eq_mul, Finset.sum_const, Finset.sum_congr, mem_lists_iff, mem_of_mem_nodupLists, card_count_eq_sum_card_map_isLeft_eq, card_map_isLeft_eq, mem_urn, apply, exact, intro, obtain, rfl, rw, +simp")
::::hint (anchor := "statement")
:::en
As `sum_lists` in *Binomial*, for numbers: over the lists with $`k` times
`true` of $`n`, all terms are `x`.
:::

:::de
Wie `sum_lists` in *Binomial*, für Zahlen: Über die Listen mit
$`k`-mal `true` von $`n` sind alle Summanden `x`.
:::
::::

:::en
*A sum of equal terms.*
:::

:::de
*Eine Summe gleicher Summanden.*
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
:::::
:::::leanonly (proof := "(t f k m : ℕ) : #{l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k} = (k + m).choose k * ([t]_k * [f]_m)") (lemma := "card_count_eq_choose_mul") (new := "") (group := "chance.count.hyper") (uses := "card_count_eq_sum_card_map_isLeft_eq, card_lists, sum_lists_nat, card_map_isLeft_eq, count_false_eq, Nat.add_sub_cancel_left, filter_count_eq_biUnion, card_isLeft_false, card_isLeft_true, card_map_isLeft_eq_cons, apply, intro, rw, +simp")
::::hint (anchor := "statement")
:::en
The lists with $`k` times `true`, by their colours `c`: for each `c` with $`k`
times `true` of $`k + m`, `[t]_k * [f]_m` lists; and `(k + m).choose k` such `c`, as in *Binomial*.
:::

:::de
Die Listen mit $`k`-mal `true`, nach ihren Farben `c`: für jedes `c` mit $`k`-mal
`true` von $`k + m` sind es `[t]_k * [f]_m` Listen; und es gibt `(k + m).choose k` solche `c`, wie in
*Binomial*.
:::
::::

:::en
*$`k` times `true`.*
:::

:::de
*$`k`-mal `true`.*
:::

:::solution
```
rw [card_count_eq_sum_card_map_isLeft_eq, ← card_lists]
apply sum_lists_nat
intro c h1 h2
rw [card_map_isLeft_eq, count_false_eq, h1, h2, Nat.add_sub_cancel_left]
```
:::
:::::
:::::leanonly (proof := "(t f k m : ℕ) : hypergeometric t f (k + m) {k} = (k + m).choose k * (↑([t]_k * [f]_m) / [t + f]_(k + m))") (lemma := "hypergeometric_apply_eq_descFactorial") (new := "Nat.cast_mul, mul_div_assoc") (group := "chance.count.hyper") (uses := "hypergeometric_apply, card_count_eq_choose_mul, Nat.cast_mul, mul_div_assoc, filter_count_eq_biUnion, card_count_eq_sum_card_map_isLeft_eq, card_map_isLeft_eq_cons, count_false_eq, rw, +simp")
::::hint (anchor := "statement")
:::en
Counting, and the lists with $`k` times `true`.
:::

:::de
Zählen, und die Listen mit $`k`-mal `true`.
:::
::::

:::en
*As in Binomial.*
:::

:::de
*Wie in Binomial.*
:::

:::solution
```
rw [hypergeometric_apply, card_count_eq_choose_mul, Nat.cast_mul, mul_div_assoc]
```
:::
:::::
:::::leanonly (proof := "(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)") (lemma := "add_choose_mul_factorials") (new := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right") (group := "chance.count.hyper") (uses := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.add_sub_cancel_left, Nat.cast_mul, hypergeometric_apply_eq_descFactorial, card_count_eq_choose_mul, Nat.descFactorial_succ, ring, rw, +simp")
::::hint (anchor := "statement")
:::en
$`\binom{k + m}{k} k! \, m! = (k + m)!`.
:::

:::de
$`\binom{k + m}{k} k! \, m! = (k + m)!`.
:::
::::

:::en
*Factorials.*
:::

:::de
*Fakultäten.*
:::

:::solution
```
rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m), Nat.add_sub_cancel_left]
ring
```
:::
:::::
:::::leanonly (proof := "(t f k m : ℕ) : hypergeometric t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)") (lemma := "hypergeometric_formula") (new := "Nat.descFactorial_eq_factorial_mul_choose, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top") (group := "chance.count.hyper") (uses := "hypergeometric_apply_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, mul_div_assoc, Nat.cast_mul, add_choose_mul_factorials, ENNReal.mul_div_mul_left, Nat.cast_ne_zero, Nat.factorial_ne_zero, ENNReal.natCast_ne_top, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_succ, mul_left_comm, exact, push_cast, rw, +simp")
::::hint (anchor := "statement")
:::en
$`k` `true` and $`m` `false` balls among $`k + m` drawn: the chance
is $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::de
$`k` `true`- und $`m` `false`-Kugeln unter $`k + m`
gezogenen: Die Chance ist $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::
::::

:::en
*Boss: the hypergeometric formula.*
:::

:::de
*Endgegner: die hypergeometrische Formel.*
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
:::::
