import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Bernoulli" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
Every distribution on `Bool` is a Bernoulli distribution: `Ber p` has mass $`p` at `true` and
$`1 - p` at `false`. Then several of them, independent of each other, and the `true` among them counted.
:::

:::de
Jede Verteilung auf `Bool` ist eine Bernoulli-Verteilung: `Ber p` hat Masse $`p` bei `true` und
$`1 - p` bei `false`. Dann mehrere davon, unabhängig voneinander, und die `true` unter ihnen gezählt.
:::

```
-- Mathlib: mass p at x, mass 1 - p at y
def bernoulliMeasure (x y : X) (p : I) : Measure X :=
  toNNReal p • dirac x + toNNReal (σ p) • dirac y

abbrev Ber (p : I) : Measure Bool := bernoulliMeasure true false p
```
::::

:::::circuit (height := "400") (inputs := "x") (gates := "") (coins := "p") (target := "bool true:p false:1-p") (context := "Lean/Rules.lean") (proof := "(p : I) : Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false") (lemma := "Ber_def") (play := "x>out") (new := "Ber_apply_true, Ber_apply_false, add_apply, smul_apply, smul_eq_mul") (uses := "add_apply, smul_apply, smul_eq_mul, dirac_false, Bool.cond_true, Bool.cond_false, mul_zero, mul_one, zero_add, Ber_apply_false, dirac_true, add_zero, Ber_apply_true, zero_mul, one_mul, add_symm_eq_one, dirac_bind, dirac_self, dirac_apply, cases, exact, ext, rw, simp")
:::en
*Two point masses.*
:::

:::de
*Zwei Punktmassen.*
:::

::::hint (anchor := "input")
:::en
A Bernoulli trial `Ber p` gives `true` with probability $`p` and `false` with probability
$`1 - p`. As a distribution on `Bool` it has two masses: $`p` at `true` and $`1 - p` at `false`.
:::

:::de
Ein Bernoulli-Versuch `Ber p` ergibt `true` mit Wahrscheinlichkeit $`p` und `false` mit
Wahrscheinlichkeit $`1 - p`. Als Verteilung auf `Bool` hat er zwei Massen: $`p` bei `true` und
$`1 - p` bei `false`.
:::
::::

::::hint (anchor := "statement")
:::en
`σ p` is $`1 - p`.

Only the type differs: `σ p : I`, but `1 - ↑p : ℝ≥0∞`.
:::

:::de
`σ p` ist $`1 - p`.

Nur der Typ ist ein anderer: `σ p : I`, aber `1 - ↑p : ℝ≥0∞`.
:::
::::

:::proofen
`Ber p` as two point masses: mass `↑p` at `true`, mass `↑(σ p)` at `false`. Compare the masses at
both points: `ext b`, then `cases b`. On the right `add_apply`, `smul_apply`, `smul_eq_mul` and the
point masses; on the left Mathlib computes the mass, with the given rules
`Ber_apply_true p : Ber p {true} = ENNReal.ofReal p` and `Ber_apply_false`, and `ENNReal.ofReal p` is
the mass `↑p`. `I` is the unit interval $`[0, 1]`, where the probability `p` lies; `σ p` is $`1 - p`,
again in `I`.
:::

:::proofde
`Ber p` als zwei Punktmassen: Masse `↑p` bei `true`, Masse `↑(σ p)` bei `false`. Vergleiche die
Massen an beiden Punkten: `ext b`, dann `cases b`. Rechts `add_apply`, `smul_apply`, `smul_eq_mul` und
die Punktmassen; links rechnet Mathlib die Masse aus, mit den gegebenen Regeln
`Ber_apply_true p : Ber p {true} = ENNReal.ofReal p` und `Ber_apply_false`, und `ENNReal.ofReal p` ist
die Masse `↑p`. `I` ist das Einheitsintervall $`[0, 1]`, in dem die Wahrscheinlichkeit `p` liegt;
`σ p` ist $`1 - p`, wieder in `I`.
:::
:::solution
```
ext b
cases b
rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dirac_false, dirac_false]
rw [Bool.cond_true, Bool.cond_false, mul_zero, mul_one, zero_add]
exact Ber_apply_false p
rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dirac_true, dirac_true]
rw [Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero]
exact Ber_apply_true p
```
:::
:::solution
```
ext b
cases b
simp [add_apply, smul_apply, smul_eq_mul, dirac_false]
exact Ber_apply_false p
simp [add_apply, smul_apply, smul_eq_mul, dirac_true]
exact Ber_apply_true p
```
:::
:::::

:::::leanonly (proof := "(p : I) : Ber p {true} = p ∧ Ber p {false} = σ p") (lemma := "Ber_true, Ber_false") (uses := "Ber_def, add_apply, smul_apply, smul_eq_mul, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, dirac_false, zero_add, one_mul, zero_mul, add_symm_eq_one, dirac_bind, dirac_self, dirac_apply, <;>, constructor, rw, simp, -Ber_apply_true, -Ber_apply_false")
:::en
*The masses at true and at false.*
:::

:::de
*Die Massen bei true und bei false.*
:::

:::solution
```
constructor
rw [Ber_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dirac_true, dirac_true]
rw [Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero]
rw [Ber_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dirac_false, dirac_false]
rw [Bool.cond_true, Bool.cond_false, mul_zero, mul_one, zero_add]
```
:::
:::solution
```
rw [Ber_def]
constructor <;> simp [add_apply, smul_apply, smul_eq_mul, dirac_true, dirac_false]
```
:::
:::::

::::leanonly (proof := "(p : I) : IsProbabilityMeasure (Ber p)") (lemma := "Ber_total, prob_Ber") (uses := "prob_iff, Fintype.sum_bool, Ber_true, Ber_false, add_symm_eq_one, Ber_apply_true, Ber_apply_false, add_apply, Ber_def, add_zero, zero_add, exact, rw, simp")
:::hint (anchor := "none")
:::

:::en
*`Ber p` is a distribution.*
:::

:::de
*`Ber p` ist eine Verteilung.*
:::

:::solution
```
rw [prob_iff, Fintype.sum_bool, Ber_true, Ber_false, add_symm_eq_one]
```
:::
:::solution
```
rw [prob_iff, Fintype.sum_bool]
rw [Ber_true, Ber_false]
exact add_symm_eq_one p
```
:::
:::solution
```
rw [prob_iff, Fintype.sum_bool]
simp
```
:::
:::solution
```
rw [prob_iff, Fintype.sum_bool, Ber_apply_true, Ber_apply_false]
exact add_symm_eq_one p
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = p) : P = Ber ⟦p ‖ p, σ p⟧") (lemma := "eq_Ber") (uses := "bool_ext, Ber_true, Ber_false, Ber_apply_true, Ber_apply_false, Ber_def, Ber_total, apply, exact, rw, simp")
::::hint (anchor := "item:bool_ext")
:::en
`apply bool_ext` uses your lemma from its end: what is left to show is its condition, the mass at `true`.
:::

:::de
`apply bool_ext` benutzt dein Lemma von seinem Ende her: Zu zeigen bleibt seine Bedingung, die Masse bei `true`.
:::
::::

:::en
*Every distribution is a `Ber`.* A distribution on `Bool` with mass `p` at `true` is `Ber p`.
So the Bernoulli distributions are all there is on `Bool`.
:::

:::de
*Jede Verteilung ist ein `Ber`.* Eine Verteilung auf `Bool` mit Masse `p` bei `true` ist
`Ber p`. Mehr als Bernoulli-Verteilungen gibt es auf `Bool` also nicht.
:::

:::proofen
Your lemma `bool_ext` says: `P = Q`, if `P {true} = Q {true}`. The goal here is `P = Ber p`, an
equation of two distributions on `Bool`: `apply` (from *ℝ≥0∞*) uses the lemma from its end.
:::

:::proofde
Dein Lemma `bool_ext` sagt: `P = Q`, wenn `P {true} = Q {true}`. Das Ziel hier ist `P = Ber p`, eine
Gleichung zweier Verteilungen auf `Bool`: `apply` (aus *ℝ≥0∞*) benutzt das Lemma von seinem Ende
her.
:::
:::solution
```
apply bool_ext
rw [Ber_true, h]
```
:::
:::solution
```
apply bool_ext
rw [Ber_true]
exact h
```
:::
:::solution
```
apply bool_ext
rw [h, Ber_true]
```
:::
:::solution
```
apply bool_ext
simp [h]
```
:::
:::::

:::::leanonly (proof := "(p : I) (Q : Measure Bool) : (do_rand let _ ← Ber p; Q) = ⟦Q ‖ Q, Ber p, dirac true⟧") (lemma := "Ber_unused") (uses := "bind_apply, Fintype.sum_bool, add_mul, Ber_total, one_mul, mass_total, Ber_true, Ber_false, add_symm_eq_one, mul_comm, mul_add, mul_one, Ber_apply_true, Ber_apply_false, Ber_def, eq_Ber, ext, rw, simp")
::::hint (anchor := "none")
::::

::::hint (anchor := "gap")
:::en
The outcome of the trial is not used (`_`): what is left?
:::

:::de
Das Ergebnis des Versuchs wird nicht benutzt (`_`): Was bleibt?
:::
::::

:::en
*An unused `Ber p`.*
:::

:::de
*Ein unbenutztes `Ber p`.*
:::

:::solution
```
ext b
rw [bind_apply, Fintype.sum_bool, ← add_mul]
simp
```
:::
:::solution
```
ext b
rw [bind_apply, Fintype.sum_bool, ← add_mul, Ber_total, one_mul]
```
:::
:::solution
```
ext b
rw [bind_apply, Fintype.sum_bool]
simp [← add_mul]
```
:::
:::solution
```
ext b
rw [bind_apply, Fintype.sum_bool, ← add_mul, mass_total, one_mul]
```
:::
:::solution
```
ext b
rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false, ← add_mul, add_symm_eq_one, one_mul]
```
:::
:::solution
```
ext b
rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false, mul_comm, mul_comm (↑(σ p) : ℝ≥0∞), ← mul_add, add_symm_eq_one, mul_one]
```
:::
:::::

::::leanonly (proof := "(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (lemma := "Ber_stays") (uses := "bool_ext, bind_true, mul_add, add_symm_eq_one, mul_one, eq_Ber, add_mul, one_mul, bind_apply, mul_comm, Ber_unused, add_apply, apply, rw, simp")
:::en
*A `Ber` that stays.* First `Ber p`; after `true` a second trial `Ber q`, after `false` `Ber r`. When
is the result `Ber p` again? When what flows from `false` to `true`, $`(1 - p) r`, is what flows back,
$`p (1 - q)`: a balance.
:::

:::de
*Ein `Ber`, das bleibt.* Zuerst `Ber p`; nach `true` ein zweiter Versuch `Ber q`, nach `false` `Ber r`.
Wann ist das Ergebnis wieder `Ber p`? Wenn das, was von `false` nach `true` fließt, $`(1 - p) r`, gleich
dem ist, was zurückfließt, $`p (1 - q)`: ein Gleichgewicht.
:::

:::proofen
The same mass at `true` is enough (`bool_ext`). Then `h`, `p` taken out of the sum (`mul_add`
backwards), and `q` with its rest is `1`.
:::

:::proofde
Dieselbe Masse bei `true` genügt (`bool_ext`). Dann `h`, `p` aus der Summe herausgezogen (`mul_add`
rückwärts), und `q` mit seinem Rest ist `1`.
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
rw [h, ← mul_add, add_symm_eq_one, mul_one]
```
:::
:::solution
```
apply eq_Ber
rw [bind_true]
simp
rw [h, ← mul_add, add_symm_eq_one, mul_one]
```
:::
::::

::::circuit (height := "660") (size := "big") (inputs := "x y z") (gates := "and, or, not") (coins := "p p p") (target := "bool true:3p^2-2p^3 false:1-3p^2+2p^3") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac ((x && y) || (x && z) || (y && z))) {true} = (↑p ^ 2 + 2 * ↑p ^ 2 * ↑(σ p) : ℝ≥0∞)") (play := "a=and; b=and; c=and; d=or; e=or; x>a.0; y>a.1; x>b.0; z>b.1; y>c.0; z>c.1; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "bind_true, bind_apply, Ber_stays, Ber_unused, bind_bind, ring, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*The majority of three.* `true` when at least two of three trials give `true`. Each trial has
to go into two functions.
:::

:::de
*Die Mehrheit von dreien.* `true`, wenn mindestens zwei von drei Versuchen `true` ergeben. Jeder
Versuch muss in zwei Funktionen gehen.
:::
:::solution
```
simp [bind_true]
ring
```
:::
:::solution
```
simp_rw [bind_true]
simp
ring
```
:::
::::

::::circuit (height := "440") (route := "count") (new := "Bool.toNat_true, Bool.toNat_false, map_add, map_smul") (inputs := "x") (gates := "not, toNat") (coins := "p") (target := "nat 0:1-p 1:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (Ber p).map Bool.toNat = (↑p : ℝ≥0∞) • dirac 1 + (↑(σ p) : ℝ≥0∞) • dirac 0") (play := "a=toNat; x>a.0; a>out") (uses := "Ber_def, map_add, map_smul, map_dirac, Bool.toNat_true, Bool.toNat_false, bind_dirac_eq_map, bind_apply, Fintype.sum_bool, add_apply, smul_apply, smul_eq_mul, Ber_true, Ber_false, map_apply, sum_with, dirac_apply, Ber_stays, Ber_unused, bind_bind, bind_true, <;>, cases, ext, rw, simp, +Bool.cond_true, +Bool.cond_false")
:::hint (anchor := "none")
:::

:::en
*From sides to numbers.* Count the `true`: `Bool.toNat` turns them into numbers, $`1` for `true`
and $`0` for `false`, and added up they count.
:::

:::de
*Von Seiten zu Zahlen.* Zähl die `true`: `Bool.toNat` macht Zahlen aus ihnen, $`1` für `true`
und $`0` für `false`, und addiert zählen sie.
:::

:::solution
```
rw [Ber_def, map_add, map_smul, map_smul, map_dirac, map_dirac, Bool.toNat_true, Bool.toNat_false]
```
:::
:::solution
```
simp [Ber_def, map_add, map_smul, map_dirac, Bool.toNat_true, Bool.toNat_false]
```
:::
:::solution
```
rw [← bind_dirac_eq_map]
ext n
rw [bind_apply, Fintype.sum_bool, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
rw [Bool.toNat_true, Bool.toNat_false, Ber_true, Ber_false]
```
:::
:::solution
```
ext n
rw [map_apply, sum_with, Fintype.sum_bool, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
rw [dirac_apply, dirac_apply, Bool.toNat_true, Bool.toNat_false, Ber_true, Ber_false]
cases 1 == n <;> cases 0 == n <;> simp
```
:::
::::

::::leanonly (proof := "{β : Type} (p : I) (f : Bool → Measure β) (x : β) : (do_rand let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x}") (lemma := "Ber_bind_apply") (uses := "bind_apply, Fintype.sum_bool, Ber_true, Ber_false, Ber_stays, Ber_unused, Ber_def, bind_bind, rw, simp")
:::en
*`Ber p` first.* A draw that starts with `Ber p`: the mass at any point `x` comes through `true`
(mass $`p`) and through `false` (mass $`1 - p`). That is `bind_true` again, now at any point.
:::

:::de
*Erst `Ber p`.* Ein Ziehen, das mit `Ber p` beginnt: Die Masse an jedem Punkt `x` kommt
über `true` (Masse $`p`) und über `false` (Masse $`1 - p`). Das ist wieder `bind_true`, jetzt an jedem
Punkt.
:::

:::proofen
As for `bind_true`, now at any point `x` and for `Ber p`. What you prove is unlocked as
`Ber_bind_apply`, with the mark *simp*: from now on `simp` uses it by itself.
:::

:::proofde
Wie bei `bind_true`, jetzt an jedem Punkt `x` und für `Ber p`. Was du beweist, wird als
`Ber_bind_apply` freigeschaltet, mit der Marke *simp*: Ab jetzt benutzt `simp` es von selbst.
:::
:::solution
```
rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false]
```
:::
:::solution
```
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
simp [bind_apply, Fintype.sum_bool]
```
:::
::::

:::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p q") (target := "nat 0:(1-p)(1-q) 1:p(1-q)+(1-p)q 2:pq") (context := "Lean/Rules.lean") (proof := "(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x.toNat + y.toNat)) = (σ p * σ q : ℝ≥0∞) • dirac 0 + (p * σ q + σ p * q : ℝ≥0∞) • dirac 1 + (p * q : ℝ≥0∞) • dirac 2") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, add_apply, smul_apply, smul_eq_mul, dirac_apply, Ber_stays, Ber_unused, Ber_true, Ber_false, ext, ring, rw, simp")
::::hint (anchor := "item:ring")
:::en
`ring` takes the point masses `dirac k {n}` as unknowns: no cases for `n` are needed.
:::

:::de
`ring` nimmt die Punktmassen `dirac k {n}` als Unbekannte: Fälle für `n` braucht es nicht.
:::
::::
:::hint (anchor := "none")
:::

:::en
*Boss: two coins, counted.* `Ber p` and `Ber q`: how often does `true` come?
:::

:::de
*Endgegner: zwei Münzen, gezählt.* `Ber p` und `Ber q`: Wie oft kommt `true`?
:::

:::proofen
Compare the masses at every `n` (`ext n`). Then `ring` takes the point masses `dirac k {n}` as
unknowns: no cases for `n` are needed.
:::
:::proofde
Vergleiche die Massen an jedem `n` (`ext n`). Dann nimmt `ring` die Punktmassen `dirac k {n}` als
Unbekannte: Fälle für `n` braucht es nicht.
:::
:::solution
```
ext n
rw [Ber_bind_apply, Ber_bind_apply, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false]
rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
ring
```
:::
:::solution
```
ext n
simp [add_apply, smul_apply, smul_eq_mul]
ring
```
:::
:::solution
```
ext n
simp [Bool.toNat_true, Bool.toNat_false, dirac_apply, add_apply, smul_apply, smul_eq_mul]
ring
```
:::
:::::
