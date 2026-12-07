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

:::::circuit (height := "400") (inputs := "x") (gates := "") (coins := "p") (target := "bool true:p false:1-p") (context := "Lean/Rules.lean") (proof := "(p : I) : Ber p {true} = p") (lemma := "Ber_true") (play := "x>out") (new := "Ber_apply_true") (uses := "Ber_apply_true, exact")
:::en
*The mass at true.*
:::

:::de
*Die Masse bei true.*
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

:::proofen
`Ber p {true}` is `(Ber p) {true}`, the mass of `Ber p` at `true`. Mathlib computes it: the given rule
`Ber_apply_true p : Ber p {true} = ENNReal.ofReal p`, and `ENNReal.ofReal p` is the mass `↑p`.
`I` is the unit interval $`[0, 1]`, where the probability `p` lies; `σ p` is $`1 - p`, again in `I`.
The statement is the rule `Ber_true`; once proved, it is in your inventory.
:::

:::proofde
`Ber p {true}` ist `(Ber p) {true}`, die Masse von `Ber p` bei `true`. Mathlib rechnet sie aus: die gegebene Regel
`Ber_apply_true p : Ber p {true} = ENNReal.ofReal p`, und `ENNReal.ofReal p` ist die Masse `↑p`.
`I` ist das Einheitsintervall $`[0, 1]`, in dem die Wahrscheinlichkeit `p` liegt; `σ p` ist $`1 - p`,
wieder in `I`. Die Aussage ist die Regel `Ber_true`; bewiesen, ist sie in deinem Inventar.
:::
:::solution
```
exact Ber_apply_true p
```
:::
:::::

:::::leanonly (proof := "(p : I) : Ber p {false} = ⟦σ p ‖ p, σ p, 1, 0⟧") (lemma := "Ber_false") (new := "Ber_apply_false") (uses := "Ber_apply_false, exact")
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

:::en
*The mass at false.*
:::

:::de
*Die Masse bei false.*
:::

:::solution
```
exact Ber_apply_false p
```
:::
:::::

::::leanonly (proof := "(p : I) : IsProbabilityMeasure (Ber p)") (lemma := "Ber_total, prob_Ber") (uses := "prob_bool, Ber_true, Ber_false, add_symm_eq_one, exact, rw")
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
rw [prob_bool, Ber_true, Ber_false, add_symm_eq_one]
```
:::
:::solution
```
rw [prob_bool]
rw [Ber_true, Ber_false]
exact add_symm_eq_one p
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = p) : P = Ber ⟦p ‖ p, σ p⟧") (lemma := "eq_Ber") (uses := "bool_ext, Ber_true, Ber_false, Ber_total, apply, exact, rfl, rw")
:::hint (anchor := "none")
:::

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
::::

:::::leanonly (proof := ": Ber 1 = ⟦dirac true ‖ dirac true, dirac false⟧") (lemma := "Ber_one") (uses := "bool_ext, Ber_true, dirac_true, Bool.cond_true, apply, rw, push_cast")
::::hint (anchor := "item:push_cast")
:::en
`(↑1 : ℝ≥0∞)` in the goal is `(↑(1 : I) : ℝ≥0∞)`, the number one of `I` as a mass: `push_cast` makes it `1`.
:::

:::de
`(↑1 : ℝ≥0∞)` im Ziel ist `(↑(1 : I) : ℝ≥0∞)`, die Zahl eins aus `I` als Masse: `push_cast` macht daraus `1`.
:::
::::

:::en
*A sure `Ber`.*
:::

:::de
*Ein sicheres `Ber`.*
:::

:::solution
```
apply bool_ext
rw [Ber_true, dirac_true, Bool.cond_true]
push_cast
```
:::
:::solution
```
apply bool_ext
rw [Ber_true]
push_cast
rw [dirac_true, Bool.cond_true]
```
:::
:::::

:::::circuit (height := "440") (inputs := "x") (gates := "not") (coins := "p") (target := "bool true:1-p false:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (Ber p).map not = Ber ⟦σ p ‖ p, σ p⟧") (lemma := "Ber_not") (play := "a=not; x>a.0; a>out") (uses := "eq_Ber, map_not_true, Ber_false, bool_ext, Ber_true, map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, Ber_total, add_zero, mul_zero, apply, rw")
::::hint (anchor := "none")
::::

::::hint (anchor := "gap")
:::en
Flip `Ber p`: what is its mass at `true` now?
:::

:::de
Dreh `Ber p` um: Was ist jetzt seine Masse bei `true`?
:::
::::

:::en
*Flip `Ber p`.* The trial `x` is drawn at the top; below, the output with the target: `false`
with mass $`p`, `true` with $`1 - p`. Put a `not` between them: the mass at `true` came from `false`.
:::

:::de
*Dreh `Ber p` um.* Oben wird der Versuch `x` gezogen; unten der Ausgang mit dem Ziel:
`false` mit Masse $`p`, `true` mit $`1 - p`. Setz ein `nicht` dazwischen: Die Masse bei `true` kam
von `false`.
:::

:::solution
```
apply eq_Ber
rw [map_not_true, Ber_false]
```
:::
:::solution
```
apply bool_ext
rw [map_not_true, Ber_false, Ber_true]
```
:::
:::solution
```
apply bool_ext
rw [map_true]
rw [Bool.not_true, Bool.not_false]
rw [Bool.cond_false, Bool.cond_true, zero_add]
rw [Ber_false, Ber_true]
```
:::
:::::

::::circuit (height := "540") (inputs := "x") (gates := "not, alwaysT") (coins := "p") (target := "pure false") (context := "Lean/Rules.lean") (proof := "(p : I) : ((Ber p).map (fun _ => true)).map not = dirac false") (play := "a=alwaysT; b=not; x>a.0; a>b.0; b>out") (uses := "map_const, map_dirac, map_map, bool_ext, map_true, Bool.not_true, Bool.cond_false, zero_add, dirac_true, map_not_true, map_bool, Bool.true_beq, Bool.not_false, Bool.cond_true, add_zero, mul_zero, apply, rw")
:::hint (anchor := "none")
:::

:::en
*Surely `false`, but there is no “always `false`”.*
:::

:::de
*Sicher `false`, aber es gibt kein „immer `false`“.*
:::

:::proofen
Two moves are one (`map_map`, from *Discrete*); or compare the masses at `true` (`bool_ext`) right away. The last gate is `not`: your lemma `map_not_true` from
*Discrete*. Before it, *always `true`* sends no mass to `false`: `map_bool`.
:::

:::proofde
Zwei Züge sind einer (`map_map`, aus *Discrete*); oder vergleiche gleich die Massen bei `true` (`bool_ext`). Der letzte Baustein ist `not`: dein Lemma
`map_not_true` aus *Discrete*. Davor schickt *immer `true`* keine Masse nach `false`: `map_bool`.
:::
:::solution
```
rw [map_const, map_dirac, Bool.not_true]
```
:::
:::solution
```
rw [map_map]
apply bool_ext
rw [map_true, Bool.not_true, Bool.cond_false, Bool.cond_false, zero_add, dirac_true, Bool.cond_false]
```
:::
:::solution
```
apply bool_ext
rw [map_not_true, map_bool, Bool.true_beq, Bool.cond_false, Bool.cond_false, zero_add, dirac_true, Bool.cond_false]
```
:::
:::solution
```
apply bool_ext
rw [map_not_true, dirac_true, Bool.cond_false]
rw [map_bool, Bool.true_beq, Bool.cond_false, Bool.cond_false, zero_add]
```
:::
::::

:::::circuit (height := "440") (inputs := "x") (gates := "not") (coins := "p") (target := "bool true:p false:1-p") (context := "Lean/Rules.lean") (proof := "(p : I) : ((Ber p).map not).map not = Ber p") (shape := "!(!x)") (start := "a=not; x>a.0") (play := "b=not; a>b.0; b>out") (uses := "map_map, Bool.not_not, map_id, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*Flipped twice.* One `not` is given; the target is `Ber p` itself.
:::

:::de
*Zweimal umgedreht.* Ein `nicht` ist gegeben; das Ziel ist `Ber p` selbst.
:::

:::proofen
Two moves, one after the other. No mass is computed: your lemma `map_map` from *Discrete* makes
them one move, and that move you know from *Turned over twice, in one move*.
:::

:::proofde
Zwei Züge nacheinander. Keine Masse wird ausgerechnet: Dein Lemma `map_map` aus
*Discrete* macht aus ihnen einen Zug, und diesen Zug kennst du aus *Zweimal umgedreht, in einem Zug*.
:::
:::solution
```
rw [map_map]
simp_rw [Bool.not_not]
rw [map_id]
```
:::
:::solution
```
rw [map_map]
simp_rw [Bool.not_not, map_id]
```
:::
:::solution
```
rw [map_map]
simp
rw [map_id]
```
:::
:::::

:::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p-p^2 false:(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x || y)) {true} = (⟦↑p + ↑(σ p) * ↑p ‖ ↑p * ↑p, ↑p + ↑(σ p) * ↑p, ↑p + ↑p, ↑(σ p) * ↑(σ p)⟧ : ℝ≥0∞)") (play := "a=or; x>a.0; y>a.1; a>out") (uses := "bind_true, Bool.true_or, Bool.false_or, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, Ber_true, Ber_false, add_symm_eq_one, one_mul, zero_add, rw, simp, simp_rw")

::::hint (anchor := "none")
::::

:::en
*At least one true.* Split by the first trial: two ways to `true`.
:::

:::de
*Mindestens einmal true.* Nach dem ersten Versuch geteilt: zwei Wege zu `true`.
:::

:::solution
```
simp_rw [bind_true, Bool.true_or, Bool.false_or, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, Ber_true, Ber_false]
rw [add_symm_eq_one, mul_one]
```
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
simp
```
:::
:::solution
```
simp_rw [bind_true]
simp
```
:::
:::solution
```
simp [bind_true]
```
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
rw [Ber_true, Ber_false]
simp
```
:::
:::::

::::quiz (tactic := "simp") (statements := "(p : I) : Ber p {true} = ↑p ;; (p : I) : (Ber p).map not = Ber (σ p) ;; (b : Bool) : dirac b {true} + dirac b {false} = 1 ;; (p : I) : Ber p {true} + Ber p {false} = 1 ;; (x : Bool) : (x && !x) = false ;; (x y : Bool) : (x && y) = (y && x)") (answer := "1, 4, 5") (context := "Lean/Rules.lean") (group := "chance")

::::

::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p q") (target := "bool true:pq false:1-pq") (context := "Lean/Rules.lean") (proof := "(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber ⟦p * q ‖ p * q, σ p * σ q, p * σ q, σ (p * q)⟧") (lemma := "Ber_and") (play := "a=and; x>a.0; y>a.1; a>out") (uses := "bool_ext, bind_true, Bool.true_and, Bool.false_and, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, Ber_true, mass_mul, eq_Ber, one_mul, zero_add, apply, push_cast, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*Both `true`.* Two trials, and `true` only when both give `true`.
:::

:::de
*Beide `true`.* Zwei Versuche, und `true` nur, wenn beide `true` ergeben.
:::

:::proofen
Your circuit, read from top to bottom, is a `do_rand` block: `let x ← Ber p` draws from `Ber p`
and calls the result `x`, and `dirac` at the end is the result. Each `←` is a new draw, independent of
the others. Both `true` with probability
$`p \cdot q`. It becomes your lemma `Ber_and`, independence itself.

Compare the masses at `true`; every draw splits into its two ways (`bind_true`). The rule
`push_cast` from *\[0, 1\]* moves the arrows inward: `↑(p * q)` becomes `↑p * ↑q`.
:::

:::proofde
Dein Schaltplan, von oben nach unten gelesen, ist ein `do_rand`-Block: `let x ← Ber p` zieht aus
`Ber p` und nennt das Ergebnis `x`, und `dirac` am Ende ist das Ergebnis. Jedes `←` ist eine neue
Ziehung, unabhängig von den anderen. Beide `true` mit Wahrscheinlichkeit $`p \cdot q`. Es wird dein Lemma `Ber_and`, die
Unabhängigkeit selbst.

Vergleiche die Massen bei `true`; jeder Zug teilt sich in seine zwei Wege (`bind_true`). Die Regel
`push_cast` aus *\[0, 1\]* schiebt die Pfeile nach innen: aus `↑(p * q)` wird `↑p * ↑q`.
:::
:::solution
```
apply bool_ext
simp_rw [bind_true, Bool.true_and, Bool.false_and, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, Ber_true, mass_mul]
rw [mul_zero, add_zero]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp
push_cast
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp [mass_mul]
```
:::
:::solution
```
apply eq_Ber
rw [bind_true, bind_true, bind_true]
simp [mass_mul]
```
:::
:::solution
```
apply bool_ext
simp [bind_true, mass_mul]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp
rw [mass_mul]
```
:::
::::

:::::leanonly (proof := "(p : I) (Q : Measure Bool) : (do_rand let _ ← Ber p; Q) = ⟦Q ‖ Q, Ber p, dirac true⟧") (lemma := "Ber_unused") (uses := "bind_apply, Fintype.sum_bool, add_mul, Ber_total, one_mul, mass_total, mul_one, Ber_true, Ber_false, add_symm_eq_one, mul_comm, mul_add, ext, rw, simp")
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

:::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bernoulli p") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let _ ← Ber p; Ber p) = Ber p") (play := "y>out") (uses := "Ber_unused, bool_ext, bind_true, add_mul, Ber_true, Ber_false, Ber_total, mass_total, add_symm_eq_one, one_mul, mul_comm, mul_add, mul_one, apply, exact, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

:::en
*One `Ber p` too many.* Two trials, and one of them is not used.
:::

:::de
*Ein `Ber p` zu viel.* Zwei Versuche, und einer davon wird nicht benutzt.
:::

:::proofen
Your new law `Ber_unused`.
:::

:::proofde
Dein neues Gesetz `Ber_unused`.
:::
:::solution
```
rw [Ber_unused]
```
:::
:::solution
```
simp_rw [Ber_unused]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp [← add_mul]
```
:::
:::solution
```
exact Ber_unused p (Ber p)
```
:::
:::solution
```
apply bool_ext
rw [bind_true, Ber_true, Ber_false, ← add_mul, add_symm_eq_one, one_mul]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, Ber_true, Ber_false, mul_comm (↑(σ p) : ℝ≥0∞), ← mul_add, add_symm_eq_one, mul_one]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, ← add_mul, Ber_total, one_mul]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, ← add_mul, mass_total, one_mul]
```
:::
:::::

::::circuit (height := "660") (size := "big") (inputs := "x y z") (gates := "and, or, not") (coins := "p p p") (target := "bool true:3p^2-2p^3 false:1-3p^2+2p^3") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac ((x && y) || (x && z) || (y && z))) {true} = (↑p ^ 2 + 2 * ↑p ^ 2 * ↑(σ p) : ℝ≥0∞)") (play := "a=and; b=and; c=and; d=or; e=or; x>a.0; y>a.1; x>b.0; z>b.1; y>c.0; z>c.1; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "bind_true, dirac_true, Ber_true, Ber_false, add_symm_eq_one, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, ring, rw, simp, simp_rw")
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

::::circuit (height := "440") (route := "count") (inputs := "x") (gates := "not, toNat") (coins := "p") (target := "nat 0:1-p 1:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (Ber p).map Bool.toNat = (Ber p).map (fun b => if b then 1 else 0)") (play := "a=toNat; x>a.0; a>out") (uses := "<;>, cases, congr, decide, ext, revert, rfl")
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
congr
ext b
cases b <;> rfl
```
:::
:::solution
```
congr
ext b
revert b
decide
```
:::
::::

::::circuit (height := "540") (route := "count") (inputs := "x") (gates := "not, alwaysT, alwaysF, toNat") (coins := "p") (target := "pure 0") (context := "Lean/Rules.lean") (proof := "(p : I) : ((Ber p).map (fun _ => false)).map Bool.toNat = dirac 0") (play := "a=alwaysF; b=toNat; x>a.0; a>b.0; b>out") (uses := "map_map, bind_dirac_eq_map, Ber_unused, map_const, map_dirac, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*Surely zero.*
:::

:::de
*Sicher null.*
:::

:::solution
```
rw [map_map, ← bind_dirac_eq_map, Ber_unused]
rfl
```
:::
:::solution
```
rw [map_const, map_dirac]
rfl
```
:::
::::

::::leanonly (proof := "{β : Type} (p : I) (f : Bool → Measure β) (x : β) : (do_rand let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x}") (lemma := "Ber_bind_apply") (group := "chance.count") (uses := "bind_apply, Fintype.sum_bool, Ber_true, Ber_false, Ber_total, rfl, rw, simp")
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
As for `bind_true`, now at any point `b` and for `Ber p`. What you prove is unlocked as
`Ber_bind_apply`, with the mark *simp*: from now on `simp` uses it by itself.
:::

:::proofde
Wie bei `bind_true`, jetzt an jedem Punkt `b` und für `Ber p`. Was du beweist, wird als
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

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p q") (target := "nat 0:(1-p)(1-q) 1:p(1-q)+(1-p)q 2:pq") (context := "Lean/Rules.lean") (proof := "(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x.toNat + y.toNat)) {1} = ↑p * ↑(σ q) + ↑(σ p) * ↑q") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (new := "Bool.toNat_true, Bool.toNat_false") (uses := "Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, dirac_apply, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Two coins, counted.* `Ber p` and `Ber q`: how often does `true` come?
:::

:::de
*Zwei Münzen, gezählt.* `Ber p` und `Ber q`: Wie oft kommt `true`?
:::

:::proofen
`simp` also computes with numbers: `1 + 1 == 1` becomes `false`.
:::

:::proofde
`simp` rechnet auch mit Zahlen: Aus `1 + 1 == 1` wird `false`.
:::
:::solution
```
simp [Bool.toNat_true, Bool.toNat_false, dirac_apply]
```
:::
:::solution
```
rw [Ber_bind_apply, Ber_bind_apply, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false]
simp [dirac_apply]
```
:::
::::

::::circuit (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p(1-p) false:p^2+(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac ((x || y) && !(x && y))) {true} = (2 * ↑p * ↑(σ p) : ℝ≥0∞)") (play := "a=or; b=and; c=not; d=and; x>a.0; y>a.1; x>b.0; y>b.1; b>c.0; a>d.0; c>d.1; d>out") (uses := "bind_true, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, Ber_true, Ber_false, one_mul, ring, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*Boss: exactly one `true`*, without a function for it: at least one, but not both.
:::

:::de
*Endgegner: genau einmal `true`*, ohne eine Funktion dafür: mindestens einmal, aber nicht beide.
:::

:::proofen
*With which mass?* Not the whole distribution this time: its mass at `true`, computed.
:::

:::proofde
*Mit welcher Masse?* Diesmal nicht die ganze Verteilung: ihre Masse bei `true`, ausgerechnet.
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
simp_rw [Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false]
simp_rw [dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, Ber_true, Ber_false]
ring
```
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
simp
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
:::solution
```
simp [bind_true]
ring
```
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
rw [Ber_true, Ber_false]
simp
ring
```
:::
::::
