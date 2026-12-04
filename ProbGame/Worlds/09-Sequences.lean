import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Sequences" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
$`n` trials as a list. Its mass depends only on how many `true` and `false` it has, and `binom p n`
counts the `true` in it. In Lean:
:::

:::de
$`n` Versuche als Liste. Ihre Masse hängt nur davon ab, wie viele `true` und `false` sie hat, und
`binom p n` zählt die `true` darin. In Lean:
:::

```
def iidSequence (n : ℕ) (P : Measure α) : Measure (List α) :=
  sequence (List.replicate n P)
```
::::


:::::leanonly (proof := "(p : I) : iidSequence 1 (Ber p) = (do_rand let y ← Ber p; dirac [y])") (new := "seq_zero, seq_succ") (group := "chance.count") (uses := "seq_succ, seq_zero, dirac_bind, bind_dirac, rw, simp, simp_rw")
::::hint (anchor := "item:simp_rw")
:::en
`dirac_bind` stands under the bound name `y`, where `rw` does not reach; `simp_rw` does.
:::

:::de
`dirac_bind` steht unter dem gebundenen Namen `y`, wo `rw` nicht hinkommt; `simp_rw` schon.
:::
::::

:::en
*One trial, as a list.*
:::

:::de
*Ein Versuch, als Liste.*
:::

:::solution
```
rw [seq_succ, seq_zero]
simp_rw [dirac_bind]
```
:::
:::solution
```
rw [seq_succ, seq_zero]
simp
```
:::
:::solution
```
rw [seq_succ]
simp_rw [seq_zero, dirac_bind]
```
:::
:::solution
```
simp [seq_succ, seq_zero]
```
:::
:::::

::::leanonly (proof := "(p : I) : iidSequence 2 (Ber p) {[true, false]} = ⟦↑p * ↑(σ p) ‖ ↑p * ↑p, ↑p + ↑(σ p), ↑p * ↑(σ p), ↑p⟧") (new := "seq_succ_apply, seq_zero_nil") (group := "chance.count") (uses := "seq_succ_apply, seq_zero_nil, mul_one, Ber_true, Ber_false, one_mul, Ber_total, rw, simp")
:::en
*The mass of a sequence.*
:::

:::de
*Die Masse einer Folge.*
:::

:::solution
```
rw [seq_succ_apply, seq_succ_apply, seq_zero_nil, mul_one, Ber_true, Ber_false]
```
:::
:::solution
```
rw [seq_succ_apply, seq_succ_apply, seq_zero_nil]
simp [mul_one]
```
:::
:::solution
```
rw [seq_succ_apply, seq_succ_apply, seq_zero_nil, mul_one]
simp
```
:::
:::solution
```
simp [seq_succ_apply, seq_zero_nil, mul_one]
```
:::
::::

::::leanonly (proof := "(l : List Bool) : (true :: l).count true = 1 + l.count true ∧ (true :: l).count false = l.count false") (new := "count_true_cons, count_false_cons") (group := "chance.count") (uses := "count_true_cons, Bool.toNat_true, count_false_cons, Bool.not_true, Bool.toNat_false, zero_add, Bool.not_false, add_zero, mul_zero, constructor, rw, simp")
:::en
*Counting true and false.* `l.count true` is the number of `true` in the list `l`. One in front counts as its number, `toNat`; a `true` in front is no `false` more.
:::

:::de
*true und false zählen.* `l.count true` ist die Anzahl der `true` in der Liste `l`. Eins vorne zählt mit seiner Zahl, `toNat`; ein `true` vorne ist kein `false` mehr.
:::

:::solution
```
constructor
rw [count_true_cons, Bool.toNat_true]
rw [count_false_cons, Bool.not_true, Bool.toNat_false, zero_add]
```
:::
:::solution
```
constructor
simp [count_true_cons, Bool.toNat_true]
simp [count_false_cons, Bool.toNat_false]
```
:::
::::

::::leanonly (proof := "(p : I) : iidSequence ([] : List Bool).length (Ber p) {[]} = ↑p ^ ([] : List Bool).count true * ↑(σ p) ^ ([] : List Bool).count false") (new := "List.length_nil, List.count_nil") (group := "chance.count") (uses := "List.length_nil, seq_zero_nil, List.count_nil, pow_zero, mul_one, pow_succ, one_mul, ring, rw, simp")
:::en
*The empty list.*
:::

:::de
*Die leere Liste.*
:::

:::solution
```
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil, pow_zero, pow_zero, mul_one]
```
:::
:::solution
```
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
ring
```
:::
:::solution
```
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
simp [pow_zero]
```
:::
:::solution
```
simp [List.length_nil, seq_zero_nil, List.count_nil, pow_zero]
```
:::
::::

::::leanonly (proof := "(p : I) (y : Bool) (l : List Bool) : Ber p {y} * (↑p ^ l.count true * ↑(σ p) ^ l.count false) = ↑p ^ (y :: l).count true * ↑(σ p) ^ (y :: l).count false") (lemma := "mass_cons") (group := "chance.count") (uses := "count_true_cons, count_false_cons, Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true, Ber_true, Bool.not_true, Ber_total, <;>, cases, ring, rw, simp")
:::en
*One more in front.* One more trial `y` in front of the list `l`: its mass `Ber p {y}` is one factor more, $`p` or $`1 - p`.
:::

:::de
*Einer mehr vorne.* Ein Versuch `y` mehr vor der Liste `l`: Seine Masse `Ber p {y}` ist ein Faktor mehr, $`p` oder $`1 - p`.
:::

:::proofen
First both counts by their rules. Then `y` is `true` or `false`; the powers are for `ring`. Your
result becomes the lemma `mass_cons`.
:::

:::proofde
Zuerst beide Anzahlen mit ihren Regeln. Dann ist `y` `true` oder `false`; die Potenzen sind für
`ring`. Dein Ergebnis wird das Lemma `mass_cons`.
:::
:::solution
```
rw [count_true_cons, count_false_cons]
cases y
rw [Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
ring
rw [Ber_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
ring
```
:::
:::solution
```
rw [count_true_cons, count_false_cons]
cases y
simp
ring
simp
ring
```
:::
:::solution
```
rw [count_true_cons, count_false_cons]
cases y <;> simp <;> ring
```
:::
:::solution
```
cases y
rw [count_true_cons, count_false_cons, Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
ring
rw [count_true_cons, count_false_cons, Ber_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
ring
```
:::
::::

::::leanonly (proof := "(p : I) (l : List Bool) : iidSequence l.length (Ber p) {l} = ↑p ^ l.count true * ↑(σ p) ^ l.count false") (lemma := "seq_mass") (new := "List.length_cons") (group := "chance.count") (uses := "List.length_nil, seq_zero_nil, List.count_nil, List.length_cons, seq_succ_apply, mass_cons, pow_zero, mul_one, count_true_cons, count_false_cons, pow_succ, one_mul, <;>, cases, induction', ring, rw, simp")
:::en
*The mass of a list.*
:::

:::de
*Die Masse einer Liste.*
:::

:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
ring
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil, pow_zero, pow_zero, mul_one]
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
simp
rw [List.length_cons, seq_succ_apply, ih, mass_cons]
```
:::
:::solution
```
induction' l with y l ih
rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
ring
rw [List.length_cons, seq_succ_apply, ih, count_true_cons, count_false_cons]
cases y <;> simp <;> ring
```
:::
::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p n = (iidSequence n (Ber p)).map (fun l => l.count true)") (lemma := "binom_eq_count") (group := "chance.count") (uses := "seq_zero, map_dirac, binom_zero, binom_succ, seq_succ, map_bind, bind_map, count_true_cons, List.count_nil, bind_dirac_eq_map, bind_bind, dirac_bind, bind_dirac, induction', rfl, rw, simp, simp_rw")
::::hint (anchor := "solved")
:::en
*The end, for now.* You built `binom p n` by recursion, one trial and then the rest, and computed
its masses: Pascal's triangle and the binomial formula. Now you have seen what it is: $`n`
independent Bernoulli trials, and the number of `true` among them. Every step was checked by Lean.
Thank you for playing!
:::

:::de
*Das Ende, fürs Erste.* Du hast `binom p n` rekursiv gebaut, ein Versuch und dann der Rest, und
seine Massen berechnet: das Pascalsche Dreieck und die Binomialformel. Jetzt hast du gesehen, was
es ist: $`n` unabhängige Bernoulli-Versuche, und die Anzahl der `true` darunter. Jeden Schritt hat
Lean geprüft. Danke fürs Spielen!
:::
::::
:::en
*Boss: binom counts.* `binom p n` was defined by recursion, one trial and then the rest. It is what one thinks: draw $`n` trials and count the `true`.
:::

:::de
*Endgegner: binom zählt.* `binom p n` war durch Rekursion definiert, ein Versuch und dann der Rest. Es ist, was man denkt: Zieh $`n` Versuche und zähl die `true`.
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero]
rfl
rw [binom_succ, seq_succ, ih]
simp_rw [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero]
rfl
rw [binom_succ, seq_succ, ih]
simp [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero, List.count_nil]
rw [binom_succ, seq_succ, ih]
simp_rw [map_bind, map_dirac, bind_map, count_true_cons]
```
:::
:::solution
```
induction' n with n ih
rw [seq_zero, map_dirac, binom_zero]
rfl
rw [binom_succ, seq_succ, ih]
simp_rw [← bind_dirac_eq_map, bind_bind, dirac_bind, count_true_cons]
```
:::
:::::
