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

/-- The Bool of a ball `a ∈ urn t f`. -/
def Sum.isLeft : α ⊕ β → Bool
  | inl _ => true
  | inr _ => false

/-- `nodupLists S n` is the (recursively defined) set of lists
on `S` of length n with no duplicates. -/
def nodupLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ⋃ a ∈ S, (a :: ·) '' nodupLists (S.erase a) n
-- (f '' s is the image of the set s under the map f)

/-- Choose a list in `nodupLists (urn t f) n` uniformly at random;
this gives the distribution of the number of `true` balls. -/
def hypergeometric (t f n : ℕ) : Measure ℕ := do_draw
  let l ← uniformOn (nodupLists (urn t f) n)
  dirac ((l.map isLeft).count true)

theorem hypergeometric_formula (t f k m : ℕ) :
    hypergeometric t f (k + m) {k}
      = t.choose k * f.choose m / (t + f).choose (k + m)
```
::::

::::leanonly (proof := "(t f : ℕ) : #(urn t f) = t + f") (lemma := "card_urn") (new := "urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin") (group := "chance.count.hyper") (uses := "urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, rw")
:::en
*How many balls.*
:::

:::de
*Wie viele Kugeln.*
:::

:::solution
```
rw [urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
rw [Fintype.card_fin]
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
:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {s t : Finset (List α)} {a b : α} (hab : a ≠ b) : Disjoint (s.image (a :: ·)) (t.image (b :: ·))") (lemma := "disjoint_image_cons") (new := "intro, Finset.disjoint_left, Finset.mem_image, obtain, List.cons.injEq") (group := "chance.count.hyper") (uses := "Finset.disjoint_left, Finset.mem_image, List.cons.injEq, descFactorial_succ_eq_mul, mem_urn, Measure.count_apply_finset, count_restrict_finset, apply, exact, intro, obtain, rfl, rw")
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

:::en
*Different first entries.*
:::

:::de
*Verschiedene erste Einträge.*
:::

:::solution
```
rw [Finset.disjoint_left]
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
rw [Finset.disjoint_left]
intro l hl hl'
rw [Finset.mem_image] at hl hl'
obtain ⟨x, hx, rfl⟩ := hl
obtain ⟨y, hy, h⟩ := hl'
rw [List.cons.injEq] at h
exact hab h.1.symm
```
:::
:::::
:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n)") (lemma := "card_nodupLists_succ") (new := "nodupLists_succ, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons_injective") (group := "chance.count.hyper") (uses := "nodupLists_succ, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons_injective, disjoint_image_cons, List.cons.injEq, Measure.count_apply_finset, count_restrict_finset, descFactorial_succ_eq_mul, count_false_eq, apply, exact, intro, obtain, rfl, rw")

:::en
*The first ball.*
:::

:::de
*Die erste Kugel.*
:::

:::solution
```
rw [nodupLists_succ, Finset.card_biUnion]
apply Finset.sum_congr rfl
intro a ha
apply Finset.card_image_of_injective
exact List.cons_injective
intro a ha b hb hab
exact disjoint_image_cons hab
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
apply disjoint_image_cons
exact hab
```
:::
:::solution
```
rw [nodupLists_succ, Finset.card_biUnion]
apply Finset.sum_congr rfl
intro a ha
apply Finset.card_image_of_injective
intro x y h
rw [List.cons.injEq] at h
obtain ⟨h1, h2⟩ := h
exact h2
intro a ha b hb hab
exact disjoint_image_cons hab
```
:::
:::::
::::leanonly (proof := "{α : Type} [decα : DecidableEq α] (S : Finset α) (n : ℕ) : #(nodupLists S n) = [#S]_n") (lemma := "card_nodupLists") (new := "nodupLists_zero, Nat.descFactorial_zero, Finset.sum_const_nat, Finset.card_erase_of_mem") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.card_singleton, Nat.descFactorial_zero, card_nodupLists_succ, descFactorial_succ_eq_mul, Finset.sum_const_nat, Finset.card_erase_of_mem, nodupLists_succ, disjoint_image_cons, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, apply, induction', intro, rfl, rw, simp_rw")

:::en
*How many draws.*
:::

:::de
*Wie viele Ziehungen.*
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
:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.length = n") (lemma := "length_of_mem_nodupLists") (new := "Finset.mem_singleton, Finset.mem_biUnion, Nat.add_right_cancel_iff") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.mem_singleton, List.length_nil, nodupLists_succ, Finset.mem_biUnion, Finset.mem_image, List.length_cons, Nat.add_right_cancel_iff, List.count_nil, Nat.descFactorial_zero, disjoint_image_cons, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, apply, exact, induction', obtain, rfl, rw, simp, +simp")

:::en
*The right length.*
:::

:::de
*Die richtige Länge.*
:::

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
apply ih
exact hl'
```
:::
:::::
::::leanonly (proof := "{α : Type} {x : α} (S : Finset α) (hx : x ∈ ([] : List α)) : x ∈ S") (new := "exfalso, List.not_mem_nil") (group := "chance.count.hyper") (uses := "List.not_mem_nil, disjoint_image_cons, List.length_nil, List.length_cons, List.count_nil, exact, exfalso, simp")
:::en
*Nothing in the empty list.* From a contradiction everything follows. Note that `a ∉ []` means
`a ∈ [] → False`.
:::

:::de
*Nichts in der leeren Liste.* Aus einem Widerspruch folgt alles. Dabei bedeutet `a ∉ []` dasselbe
wie `a ∈ [] → False`.
:::
:::solution
```
exfalso
exact List.not_mem_nil hx
```
:::
:::solution
```
simp at hx
```
:::
::::
::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) {x : α} (hx : x ∈ l) : x ∈ S") (lemma := "mem_of_mem_nodupLists") (new := "Finset.mem_of_mem_erase, List.mem_cons") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.mem_singleton, List.not_mem_nil, nodupLists_succ, Finset.mem_biUnion, Finset.mem_image, List.mem_cons, Finset.mem_of_mem_erase, disjoint_image_cons, List.length_nil, List.length_cons, List.count_nil, apply, cases, exact, exfalso, induction', obtain, rfl, rw, simp, +simp")

:::en
*Only points of `S`.*
:::

:::de
*Nur Punkte von `S`.*
:::

:::solution
```
induction' n with n ih generalizing S l
rw [nodupLists_zero, Finset.mem_singleton] at h
rw [h] at hx
exfalso
exact List.not_mem_nil hx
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
apply Finset.mem_of_mem_erase
exact ih hl' hx
```
:::
::::
::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.Nodup") (lemma := "nodup_of_mem_nodupLists") (new := "Finset.notMem_erase, List.nodup_nil, List.nodup_cons") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.mem_singleton, List.nodup_nil, nodupLists_succ, Finset.mem_biUnion, Finset.mem_image, List.nodup_cons, Finset.notMem_erase, mem_of_mem_nodupLists, List.mem_cons, List.not_mem_nil, disjoint_image_cons, List.length_nil, apply, constructor, exact, induction', intro, obtain, rfl, rw, +simp")

:::en
*No ball twice.*
:::

:::de
*Keine Kugel doppelt.*
:::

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
apply Finset.notMem_erase a S
exact mem_of_mem_nodupLists hl' h
exact ih hl'
```
:::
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
:::en
*Mid-boss: counting.*
:::

:::de
*Zwischenboss: Zählen.*
:::

:::solution
```
rw [hypergeometric_def, uniformOn_bind_dirac_apply, card_nodupLists]
rw [card_urn]
```
:::
:::solution
```
rw [hypergeometric_def, bind_dirac_eq_map]
rw [map_uniformOn_apply_singleton, uniformOn_apply_finset]
rw [inter_filter_self, card_nodupLists, card_urn]
```
:::
:::::
:::::leanonly (proof := "(t f : ℕ) : {l ∈ nodupLists (urn t f) 0 | l.map isLeft = []} = {[]}") (lemma := "map_isLeft_eq_nil") (new := "Finset.filter_singleton, List.map_nil, ite_eq_left") (group := "chance.count.hyper") (uses := "nodupLists_zero, Finset.filter_singleton, List.map_nil, ite_eq_left, hypergeometric_apply, nodup_of_mem_nodupLists, List.nodup_nil, List.nodup_cons, rfl, rw, simp, +simp")

:::en
*No draw, no colours.*
:::

:::de
*Keine Ziehung, keine Farben.*
:::

::::hint (anchor := "statement")
:::en
The plan: first we count, for given Bools `c : List Bool`, the lists with these Bools,
`{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Then we sum over all `c` with
`c.count true = k`: that is the number in `hypergeometric_apply`.
:::

:::de
Der Plan: Zuerst zählen wir für gegebene Bools `c : List Bool` die Listen mit diesen Bools,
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
rw [nodupLists_zero, Finset.filter_singleton, List.map_nil]
rw [ite_eq_left rfl]
```
:::
:::solution
```
simp
```
:::
:::::
::::leanonly (proof := "{t f : ℕ} {l : List (Fin t ⊕ Fin f)} (hn : l.Nodup) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} = (l.map isLeft).count b") (lemma := "card_isLeft_mem") (new := "and_false, Finset.filter_false, Finset.card_empty, card_isLeft_mem_cons, List.map_cons, List.count_cons, beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff") (group := "chance.count.hyper") (uses := "List.not_mem_nil, and_false, Finset.filter_false, Finset.card_empty, List.map_nil, List.count_nil, List.nodup_cons, card_isLeft_mem_cons, List.map_cons, List.count_cons, beq_iff_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, List.length_nil, List.nodup_nil, map_isLeft_eq_nil, hypergeometric_apply, List.mem_cons, cases, exact, induction', intro, obtain, rw, simp, simp_rw, +simp")

:::en
*Counting colours.*
:::

:::de
*Farben zählen.*
:::

:::solution
```
induction' l with x l ih
simp_rw [List.not_mem_nil, and_false]
rw [Finset.filter_false, Finset.card_empty, List.map_nil]
rw [List.count_nil]
rw [List.nodup_cons] at hn
obtain ⟨hx, hn⟩ := hn
rw [card_isLeft_mem_cons hx, ih hn, List.map_cons, List.count_cons]
simp_rw [beq_iff_eq]
```
:::
:::solution
```
induction' l with x l ih
rw [List.map_nil, List.count_nil, Finset.card_eq_zero]
rw [Finset.filter_eq_empty_iff]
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
:::solution
```
induction' l with x l ih
rw [List.map_nil, List.count_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
intro a ha h
obtain ⟨h1, h2⟩ := h
cases h2
rw [List.nodup_cons] at hn
rw [card_isLeft_mem_cons hn.1, ih hn.2, List.map_cons, List.count_cons]
simp_rw [beq_iff_eq]
```
:::
::::
:::::leanonly (proof := "{t f : ℕ} (l : List (Fin t ⊕ Fin f)) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l}") (lemma := "card_isLeft_notMem") (new := "Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset, Finset.filter_subset, Finset.mem_filter") (group := "chance.count.hyper") (uses := "Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset, Finset.filter_subset, Finset.mem_filter, card_isLeft_mem, map_isLeft_eq_nil, Nat.add_sub_cancel, Nat.add_sub_cancel_left, apply, exact, intro, rw, +simp")
:::en
*The balls with Bool `b` not in a list.*
:::

:::de
*Die Kugeln mit Bool `b`, die nicht in einer Liste sind.*
:::

:::solution
```
rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_not]
rw [Finset.card_sdiff_of_subset]
apply Finset.filter_subset
```
:::
:::solution
```
rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_not]
rw [Finset.card_sdiff_of_subset]
intro a ha
rw [Finset.mem_filter] at ha
exact ha.1
```
:::
:::solution
```
rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_not]
rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
```
:::
:::::
:::::leanonly (proof := "{t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) (b : Bool) : #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - c.count b") (lemma := "card_isLeft_notMem_eq_sub_count") (new := "") (group := "chance.count.hyper") (uses := "Finset.mem_filter, card_isLeft_notMem, card_isLeft_mem, nodup_of_mem_nodupLists, card_nodupLists, card_nodupLists_succ, card_urn, card_lists_zero_zero, obtain, rfl, rw, +nodup_of_mem_nodupLists, +mem_of_mem_nodupLists, +length_of_mem_nodupLists, +simp")
:::en
*The balls left with Bool `b`.*
:::

:::de
*Die übrigen Kugeln mit Bool `b`.*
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
rw [card_isLeft_notMem, card_isLeft_mem (nodup_of_mem_nodupLists hl1)]
rw [hl2]
```
:::
:::::
:::::leanonly (proof := "{α : Type} [decα : DecidableEq α] {s t : Finset α} {l l' : List α} (hll : l ≠ l') : Disjoint (s.image (· :: l)) (t.image (· :: l'))") (lemma := "disjoint_image_cons'") (new := "") (group := "chance.count.hyper") (uses := "Finset.disjoint_left, Finset.mem_image, List.cons.injEq, card_isLeft_notMem_eq_sub_count, card_isLeft_notMem, card_isLeft_mem_cons, List.map_cons, apply, exact, intro, obtain, rfl, rw")
:::en
*Different rests.* As with different first entries.
:::

:::de
*Verschiedene Reste.* Wie bei verschiedenen ersten Einträgen.
:::

:::solution
```
rw [Finset.disjoint_left]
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
rw [Finset.disjoint_left]
intro x hx hx'
rw [Finset.mem_image] at hx hx'
obtain ⟨a, ha, rfl⟩ := hx
obtain ⟨a', ha', h⟩ := hx'
rw [List.cons.injEq] at h
exact hll h.2.symm
```
:::
:::::
:::::leanonly (proof := "{t f : ℕ} (b : Bool) (c : List Bool) : #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ∑ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}") (lemma := "card_map_isLeft_eq_cons_eq_sum") (new := "map_isLeft_eq_cons") (group := "chance.count.hyper") (uses := "map_isLeft_eq_cons, Finset.card_biUnion, Finset.sum_congr, Finset.card_image_of_injective, List.cons.injEq, disjoint_image_cons', card_isLeft_mem_cons, List.map_cons, card_isLeft_notMem_eq_sub_count, List.count_cons, apply, exact, intro, obtain, rfl, rw, +nodup_of_mem_nodupLists, +mem_of_mem_nodupLists, +length_of_mem_nodupLists, +simp")
:::en
*One Bool more in front, counted.*
:::

:::de
*Ein Bool mehr vorne, gezählt.*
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
exact disjoint_image_cons' hll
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
apply disjoint_image_cons'
exact hll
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
obtain ⟨h1, h2⟩ := h
exact h1
intro l hl l' hl' hll
exact disjoint_image_cons' hll
```
:::
:::::
:::::leanonly (proof := "{t f : ℕ} (b : Bool) (c : List Bool) : #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = (#{a ∈ urn t f | a.isLeft = b} - c.count b) * #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}") (lemma := "card_map_isLeft_eq_cons") (new := "Finset.sum_const") (group := "chance.count.hyper") (uses := "card_map_isLeft_eq_cons_eq_sum, mul_comm, Finset.sum_const_nat, card_isLeft_notMem_eq_sub_count, Finset.sum_congr, Finset.sum_const, smul_eq_mul, disjoint_image_cons', Finset.card_sdiff_of_subset, Finset.filter_subset, card_isLeft_notMem, apply, exact, intro, rfl, rw, +simp")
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
rw [card_map_isLeft_eq_cons_eq_sum]
rw [Finset.sum_congr rfl (fun l hl => card_isLeft_notMem_eq_sub_count hl b)]
rw [Finset.sum_const, smul_eq_mul, mul_comm]
```
:::
:::::
:::::leanonly (proof := "(t f : ℕ) (c : List Bool) : #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} = [t]_(c.count true) * [f]_(c.count false)") (lemma := "card_map_isLeft_eq") (new := "card_isLeft_false, Bool.not_false, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc") (group := "chance.count.hyper") (uses := "List.length_nil, map_isLeft_eq_nil, Finset.card_singleton, List.count_nil, Nat.descFactorial_zero, card_map_isLeft_eq_cons, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true, zero_add, add_comm, Nat.descFactorial_succ, mul_left_comm, card_isLeft_true, Bool.not_true, mul_assoc, card_map_isLeft_eq_cons_eq_sum, Finset.sum_const_nat, card_isLeft_notMem_eq_sub_count, add_zero, add_assoc, mul_comm, Finset.card_sdiff_of_subset, Finset.filter_subset, card_isLeft_notMem, map_isLeft_eq_cons, cases, induction', ring, rw, simp, +simp")
:::en
*Mid-boss: count the numbered lists.*
:::

:::de
*Zwischenboss: die nummerierten Listen zählen.*
:::

:::solution
```
induction' c with b c ih
rw [List.length_nil, map_isLeft_eq_nil, Finset.card_singleton]
rw [List.count_nil, List.count_nil, Nat.descFactorial_zero]
rw [Nat.descFactorial_zero]
cases b
rw [card_map_isLeft_eq_cons, ih, card_isLeft_false, count_true_cons]
rw [count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true]
rw [zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
rw [card_map_isLeft_eq_cons, ih, card_isLeft_true, count_true_cons]
rw [count_false_cons, Bool.not_true, Bool.toNat_false, Bool.toNat_true]
rw [zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]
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
:::solution
```
induction' c with b c ih
rw [List.length_nil, map_isLeft_eq_nil, Finset.card_singleton]
rw [List.count_nil, List.count_nil, Nat.descFactorial_zero]
rw [Nat.descFactorial_zero]
rw [card_map_isLeft_eq_cons_eq_sum, Finset.sum_const_nat (fun l hl => card_isLeft_notMem_eq_sub_count hl b), ih]
cases b
rw [card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false, Bool.toNat_false, Bool.toNat_true]
rw [zero_add, add_comm 1, Nat.descFactorial_succ]
ring
rw [card_isLeft_true, count_true_cons, count_false_cons, Bool.not_true, Bool.toNat_false, Bool.toNat_true]
rw [zero_add, add_comm 1, Nat.descFactorial_succ]
ring
```
:::
:::::
:::::leanonly (proof := "(t f n k : ℕ) : #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} = ∑ c ∈ lists n k, #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}") (lemma := "card_count_eq_sum_card_map_isLeft_eq") (new := "filter_count_eq_biUnion, disjoint_filter_eq") (group := "chance.count.hyper") (uses := "filter_count_eq_biUnion, Finset.card_biUnion, disjoint_filter_eq, card_map_isLeft_eq_cons, map_isLeft_eq_cons, List.length_nil, count_false_cons, apply, exact, intro, rw, +nodup_of_mem_nodupLists, +mem_of_mem_nodupLists, +length_of_mem_nodupLists, +simp")
:::en
*By Bools.*
:::

:::de
*Nach Bools.*
:::

:::solution
```
rw [filter_count_eq_biUnion, Finset.card_biUnion]
intro c hc c' hc' hcc
exact disjoint_filter_eq hcc
```
:::
:::solution
```
rw [filter_count_eq_biUnion, Finset.card_biUnion]
intro c hc c' hc' hcc
apply disjoint_filter_eq
exact hcc
```
:::
:::::
:::::leanonly (proof := "{n k : ℕ} {g : List Bool → ℕ} {x : ℕ} (h : ∀ l : List Bool, l.length = n → l.count true = k → g l = x) : ∑ l ∈ lists n k, g l = #(lists n k) * x") (lemma := "sum_lists_nat") (new := "mem_lists_iff") (group := "chance.count.hyper") (uses := "Finset.sum_const_nat, mem_lists_iff, smul_eq_mul, Finset.sum_const, Finset.sum_congr, mem_of_mem_nodupLists, card_count_eq_sum_card_map_isLeft_eq, card_map_isLeft_eq, mem_urn, apply, exact, intro, obtain, rfl, rw, +simp")
:::en
*A sum of equal terms.*
:::

:::de
*Eine Summe gleicher Summanden.*
:::

:::solution
```
apply Finset.sum_const_nat
intro l hl
rw [mem_lists_iff] at hl
apply h
exact hl.1
exact hl.2
```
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
:::solution
```
rw [← smul_eq_mul, ← Finset.sum_const]
apply Finset.sum_congr
intro l hl
rw [mem_lists_iff] at hl
apply h
exact hl.1
exact hl.2
```
:::
:::::
:::::leanonly (proof := "(t f k m : ℕ) : #{l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k} = (k + m).choose k * ([t]_k * [f]_m)") (lemma := "card_count_eq_choose_mul") (new := "") (group := "chance.count.hyper") (uses := "card_count_eq_sum_card_map_isLeft_eq, card_lists, sum_lists_nat, card_map_isLeft_eq, count_false_eq, Nat.add_sub_cancel_left, filter_count_eq_biUnion, card_isLeft_false, card_isLeft_true, card_map_isLeft_eq_cons, apply, intro, rw, +simp")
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
:::solution
```
rw [card_count_eq_sum_card_map_isLeft_eq, sum_lists_nat, card_lists]
intro c h1 h2
rw [card_map_isLeft_eq, count_false_eq, h1, h2, Nat.add_sub_cancel_left]
```
:::
:::::
:::::leanonly (proof := "(t f k m : ℕ) : hypergeometric t f (k + m) {k} = ↑((k + m).choose k * ([t]_k * [f]_m)) / ↑[t + f]_(k + m)") (lemma := "hypergeometric_apply_eq_descFactorial") (new := "") (group := "chance.count.hyper") (uses := "hypergeometric_apply, card_count_eq_choose_mul, filter_count_eq_biUnion, card_count_eq_sum_card_map_isLeft_eq, card_map_isLeft_eq_cons, count_false_eq, rw, +simp")
:::en
*As in Binomial.*
:::

:::de
*Wie in Binomial.*
:::

:::solution
```
rw [hypergeometric_apply, card_count_eq_choose_mul]
```
:::
:::::
:::::leanonly (proof := "(k m a b : ℕ) : (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b)") (lemma := "add_choose_mul_factorials") (new := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right") (group := "chance.count.hyper") (uses := "Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.add_sub_cancel_left, hypergeometric_apply_eq_descFactorial, card_count_eq_choose_mul, Nat.descFactorial_succ, card_isLeft_notMem_eq_sub_count, ring, rw, +simp")
:::en
*Factorials.*
:::

:::de
*Fakultäten.*
:::

:::solution
```
rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)]
rw [Nat.add_sub_cancel_left]
ring
```
:::
:::::
:::::leanonly (proof := "{a : ℕ} (ha : a ≠ 0) (b c : ℕ) : (↑(a * b) : ℝ≥0∞) / ↑(a * c) = ↑b / ↑c") (lemma := "cast_mul_div_cast_mul") (new := "ENNReal.mul_div_mul_left, Nat.cast_ne_zero, ENNReal.natCast_ne_top") (group := "chance.count.hyper") (uses := "ENNReal.mul_div_mul_left, Nat.cast_ne_zero, ENNReal.natCast_ne_top, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_succ, add_choose_mul_factorials, apply, exact, push_cast, rw")
:::en
*Cancel.*
:::

:::de
*Kürzen.*
:::

:::solution
```
push_cast
rw [ENNReal.mul_div_mul_left]
rw [Nat.cast_ne_zero]
exact ha
exact ENNReal.natCast_ne_top _
```
:::
:::solution
```
push_cast
rw [ENNReal.mul_div_mul_left]
exact Nat.cast_ne_zero.mpr ha
exact ENNReal.natCast_ne_top _
```
:::
:::solution
```
push_cast
apply ENNReal.mul_div_mul_left
rw [Nat.cast_ne_zero]
exact ha
exact ENNReal.natCast_ne_top _
```
:::
:::::
:::::leanonly (proof := "(t f k m : ℕ) : hypergeometric t f (k + m) {k} = t.choose k * f.choose m / (t + f).choose (k + m)") (new := "Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_ne_zero, Nat.cast_mul") (group := "chance.count.hyper") (uses := "hypergeometric_apply_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, add_choose_mul_factorials, cast_mul_div_cast_mul, Nat.factorial_ne_zero, Nat.cast_mul, hypergeometric_apply, card_count_eq_choose_mul, Nat.cast_ne_zero, Nat.choose_mul_factorial_mul_factorial, Nat.le_add_right, Nat.descFactorial_succ, rw, +simp")
::::hint (anchor := "solved")
:::en
*Congratulations!* You have reached the end of the game. You started with `Bool` and the numbers in
`ℝ≥0∞`, built distributions from coins and computed with them: Bernoulli trials, the binomial
distribution, the uniform distribution on a finite set, and now drawing from an urn without putting
back, up to the formula $`\binom{t}{k}\binom{f}{m} / \binom{t+f}{k+m}`. Every step was checked by Lean.

Thank you for playing!
:::

:::de
*Glückwunsch!* Du bist am Ende des Spiels angekommen. Du hast mit `Bool` und den Zahlen in `ℝ≥0∞`
begonnen, Verteilungen aus Münzen gebaut und mit ihnen gerechnet: Bernoulli-Versuche, die
Binomialverteilung, die Gleichverteilung auf einer endlichen Menge und jetzt das Ziehen aus einer Urne
ohne Zurücklegen, bis zur Formel $`\binom{t}{k}\binom{f}{m} / \binom{t+f}{k+m}`. Jeden Schritt hat
Lean geprüft.

Danke fürs Spielen!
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
rw [hypergeometric_apply_eq_descFactorial]
rw [Nat.descFactorial_eq_factorial_mul_choose]
rw [Nat.descFactorial_eq_factorial_mul_choose]
rw [Nat.descFactorial_eq_factorial_mul_choose]
rw [add_choose_mul_factorials]
rw [cast_mul_div_cast_mul (Nat.factorial_ne_zero _)]
rw [Nat.cast_mul]
```
:::
:::solution
```
rw [hypergeometric_apply, card_count_eq_choose_mul]
rw [Nat.descFactorial_eq_factorial_mul_choose]
rw [Nat.descFactorial_eq_factorial_mul_choose]
rw [Nat.descFactorial_eq_factorial_mul_choose]
rw [add_choose_mul_factorials]
rw [cast_mul_div_cast_mul (Nat.factorial_ne_zero _)]
rw [Nat.cast_mul]
```
:::
:::::
