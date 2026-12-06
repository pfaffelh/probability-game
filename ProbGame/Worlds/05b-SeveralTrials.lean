import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Several Trials" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
Several trials, one after the other. Here, for `P : Measure α` and `f : α → Measure β`, we write
`do_rand let x ← P; f x` for the two-step experiment: draw `x` from `P`, then return `f x : Measure β`.
:::

:::de
Mehrere Versuche, einer nach dem anderen. Für `P : Measure α` und `f : α → Measure β` schreiben wir
hier `do_rand let x ← P; f x` für das zweistufige Experiment: Zieh `x` aus `P`, dann gib
`f x : Measure β` zurück.
:::

```
def bind (P : Measure α) (f : α → Measure β) : Measure β
-- do_rand let x ← P; f x   is   P.bind f
```
::::

::::circuit (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:p^2 false:1-p^2") (context := "Lean/Rules.lean") (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f") (play := "a=and; x>a.0; y>a.1; a>out") (uses := "rfl")
:::en
*Two trials.* Two random experiments, one after the other, that do not depend on each other: first
draw `x` from `P`, then `y` from `Q`; the result is `x && y`. In Lean this experiment is a `do_rand`
block, `do_rand let x ← P; let y ← Q; dirac (x && y)`: each `let … ←` is a draw, and `dirac (…)` at
the end gives the result for sure. Its distribution is a `bind`: `do_rand let x ← P; f x` is
`P.bind f`, where `f` says how to go on after the first draw. On the board, `P` and `Q` are `Ber p`:
build the `and`.
:::

:::de
*Zwei Versuche.* Zwei Zufallsexperimente nacheinander, die nicht voneinander abhängen: Zuerst
ziehst du `x` aus `P`, dann `y` aus `Q`; das Ergebnis ist `x && y`. In Lean ist dieses Experiment ein
`do_rand`-Block, `do_rand let x ← P; let y ← Q; dirac (x && y)`: Jedes `let … ←` ist ein Zug, und
`dirac (…)` am Ende gibt sicher das Ergebnis. Seine Verteilung ist ein `bind`:
`do_rand let x ← P; f x` ist `P.bind f`, wobei `f` sagt, wie es nach dem ersten Zug weitergeht. Auf
dem Spielfeld sind `P` und `Q` gleich `Ber p`: Bau das `and`.
:::

:::proofen
Both sides are the same, only written differently: `do_rand` is easier to read when several draws
follow each other.
:::

:::proofde
Beide Seiten sind dasselbe, nur anders geschrieben: `do_rand` ist leichter zu lesen, wenn mehrere
Züge aufeinander folgen.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true}") (new := "bind_apply") (lemma := "bind_true") (board := "bind") (uses := "bind_apply, Fintype.sum_bool, exact, rw, simp_rw")
:::en
*Two ways to true.* A two-stage experiment: first a Bernoulli trial `Ber p`. If it shows `true`,
a second trial is drawn, the one at `T`; if it shows `false`, the one at `F`. What is the
probability that the second trial shows `true`?
:::

:::de
*Zwei Wege zu true.* Ein zweistufiges Experiment: zuerst ein Bernoulli-Versuch `Ber p`. Zeigt er
`true`, wird ein zweiter Versuch gezogen, der bei `T`; zeigt er `false`, der bei `F`. Wie groß ist
die Wahrscheinlichkeit, dass der zweite Versuch `true` zeigt?
:::

:::proofen
The same in Lean: the mass of `do_rand let x ← P; f x` at `true` comes two ways, the first draw is
`true` or it is `false`. `bind_apply` writes it as a sum over both.
:::

:::proofde
Dasselbe in Lean: Die Masse von `do_rand let x ← P; f x` bei `true` kommt auf zwei Wegen, der erste
Zug ist `true` oder `false`. `bind_apply` schreibt sie als Summe über beide.
:::

:::solution
```
rw [bind_apply, Fintype.sum_bool]
```
:::
:::solution
```
simp_rw [bind_apply, Fintype.sum_bool]
```
:::
:::solution
```
rw [bind_apply]
exact Fintype.sum_bool _
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; dirac x) = ⟦P ‖ P, dirac true, P.map not⟧") (lemma := "bind_dirac") (uses := "bool_ext, bind_true, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, one_mul, zero_add, apply, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Draw and give back.*
:::

:::de
*Ziehen und zurückgeben.*
:::

:::solution
```
apply bool_ext
rw [bind_true, dirac_true, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
rw [dirac_true, dirac_true]
rw [Bool.cond_true, Bool.cond_false]
rw [mul_one, mul_zero, add_zero]
```
:::
:::solution
```
apply bool_ext
simp [bind_true]
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) : (do_rand let x ← P; ⟦dirac (f x) ‖ dirac (f x), dirac x, P.map f⟧) = P.map f") (lemma := "bind_dirac_eq_map") (uses := "bool_ext, map_true, bind_true, dirac_true, Bool.cond_false, mul_zero, add_zero, Bool.cond_true, mul_one, zero_add, map_bool, bind_apply, Fintype.sum_bool, dirac_apply, one_mul, <;>, apply, cases, ext, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

::::hint (anchor := "statement")
:::en
A move `P.map f` is a `do_rand` block: draw `x` from `P`, then `f x` for sure.
:::

:::de
Ein Zug `P.map f` ist ein `do_rand`-Block: `x` aus `P` ziehen, dann sicher `f x`.
:::
::::

:::en
*A move is a `do_rand` block.*
:::

:::de
*Ein Zug ist ein `do_rand`-Block.*
:::

:::solution
```
apply bool_ext
rw [map_true, bind_true, dirac_true, dirac_true]
cases f true <;> cases f false
rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, mul_zero, mul_zero, add_zero]
rw [Bool.cond_false, Bool.cond_true, Bool.cond_false, Bool.cond_true, mul_zero, mul_one, zero_add]
rw [Bool.cond_true, Bool.cond_false, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, mul_one, mul_one]
```
:::
:::solution
```
ext b
rw [map_bool, bind_apply]
simp_rw [Fintype.sum_bool, dirac_apply]
cases f true <;> cases f false <;> cases b <;> simp
```
:::
:::solution
```
apply bool_ext
rw [map_true, bind_true]
cases f true <;> cases f false <;> simp
```
:::
:::solution
```
ext b
rw [map_bool, bind_apply, Fintype.sum_bool]
cases b <;> simp <;> cases f true <;> cases f false <;> simp
```
:::
:::solution
```
apply bool_ext
simp [map_true, bind_true]
cases f true <;> cases f false <;> simp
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

::::leanonly (proof := "(a b : ℝ≥0∞) : a * b + b * a = 2 * a * b") (new := "ring") (uses := "ring")
:::en
*The same product twice.*
:::

:::de
*Zweimal dasselbe Produkt.*
:::

:::solution
```
ring
```
:::
::::

::::leanonly (proof := "(b : Bool) (f : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (f x)] : (do_rand let x ← dirac b; f x) = ⟦f b ‖ f b, f true, dirac b⟧") (lemma := "dirac_bind") (uses := "bool_ext, bind_true, dirac_true, dirac_false, Bool.cond_false, zero_mul, one_mul, zero_add, Bool.cond_true, add_zero, bind_apply, Fintype.sum_bool, mul_one, mul_zero, <;>, apply, cases, ext, rw, simp")
:::hint (anchor := "none")
:::

:::en
*A sure draw.* Drawing from the point mass `dirac b` gives `b`, for sure: the draw can be left out.
:::

:::de
*Eine sichere Ziehung.* Aus der Punktmasse `dirac b` ziehen gibt sicher `b`: Die Ziehung kann weg.
:::

:::proofen
One bar is enough (`bool_ext`): the mass at `true`, with `bind_true`, then the masses of `dirac b`
(`dirac_true`, `dirac_false`), and the two cases for `b`. `[∀ x, IsProbabilityMeasure (f x)]` says
that every `f x` is a distribution: `bool_ext` needs that. You prove it on `Bool`; it holds for every
type, even without that, and it is unlocked as `dirac_bind` in this general form.
:::

:::proofde
Eine Säule genügt (`bool_ext`): die Masse bei `true`, mit `bind_true`, dann die Massen von `dirac b`
(`dirac_true`, `dirac_false`), und die zwei Fälle für `b`. `[∀ x, IsProbabilityMeasure (f x)]` sagt,
dass jedes `f x` eine Verteilung ist: `bool_ext` braucht das. Du beweist es auf `Bool`; es gilt für
jeden Typ, sogar ohne das, und wird in dieser allgemeinen Form als `dirac_bind` freigeschaltet.
:::
:::solution
```
apply bool_ext
rw [bind_true, dirac_true, dirac_false]
cases b <;> simp
```
:::
:::solution
```
apply bool_ext
rw [bind_true, dirac_true, dirac_false]
cases b
rw [Bool.cond_false, Bool.cond_false, zero_mul, one_mul, zero_add]
rw [Bool.cond_true, Bool.cond_true, one_mul, zero_mul, add_zero]
```
:::
:::solution
```
ext c
rw [bind_apply, Fintype.sum_bool, dirac_true, dirac_false]
cases b <;> simp
```
:::
:::solution
```
ext c
rw [bind_apply, Fintype.sum_bool]
cases b
rw [dirac_true, dirac_false, Bool.cond_false, Bool.cond_false, zero_mul, one_mul, zero_add]
rw [dirac_true, dirac_false, Bool.cond_true, Bool.cond_true, one_mul, zero_mul, add_zero]
```
:::
:::solution
```
ext c
rw [bind_apply, Fintype.sum_bool]
cases b <;> simp
```
:::
:::solution
```
ext c
cases b <;> simp [bind_apply, Fintype.sum_bool]
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) (f g : Bool → Measure Bool) : (do_rand let y ← (do_rand let x ← P; f x); g y) = (do_rand let x ← P; let y ← f x; ⟦g y ‖ g y, g x, f y⟧)") (lemma := "bind_bind") (uses := "bind_apply, Fintype.sum_bool, ext, ring, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*A `do_rand` block in a `do_rand` block.* A two-stage experiment and then one stage more: that is one
three-stage experiment.
:::

:::de
*Ein `do_rand`-Block in einem `do_rand`-Block.* Ein zweistufiges Experiment und danach noch eine Stufe: Das ist
ein dreistufiges Experiment.
:::

:::proofen
The masses at every `c`, with `bind_apply` everywhere (under the `do_rand`: `simp_rw`). Then both sides are
sums of products, and `ring` sees that they agree. You prove it on `Bool`; it holds for every type,
and it is unlocked as `bind_bind` in this general form.
:::

:::proofde
Die Massen bei jedem `c`, mit `bind_apply` überall (unter dem `do_rand`: `simp_rw`). Dann sind beide Seiten
Summen von Produkten, und `ring` sieht, dass sie übereinstimmen. Du beweist es auf `Bool`; es gilt für
jeden Typ und wird in dieser allgemeinen Form als `bind_bind` freigeschaltet.
:::
:::solution
```
ext c
simp_rw [bind_apply, Fintype.sum_bool]
ring
```
:::
:::solution
```
ext c
simp [bind_apply, Fintype.sum_bool]
ring
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) (f : Bool → Bool) (g : Bool → Measure Bool) : (do_rand let x ← P.map f; g x) = (do_rand let x ← P; ⟦g (f x) ‖ g (f x), g x, (g x).map f⟧)") (lemma := "bind_map") (uses := "bind_dirac_eq_map, bind_bind, dirac_bind, bind_apply, Fintype.sum_bool, map_bool, <;>, cases, ext, ring, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

::::hint (anchor := "gap")
:::en
First move with `f`, then go on with `g`: in one draw, with what does `g` go on?
:::

:::de
Erst mit `f` bewegen, dann mit `g` weitermachen: In einem Zug, womit macht `g` weiter?
:::
::::

:::en
*A move before a draw.*
:::

:::de
*Ein Zug vor dem Ziehen.*
:::

:::solution
```
rw [← bind_dirac_eq_map, bind_bind]
simp_rw [dirac_bind]
```
:::
:::solution
```
ext b
rw [bind_apply, bind_apply]
simp_rw [Fintype.sum_bool, map_bool]
cases f true <;> cases f false <;> simp <;> ring
```
:::
:::solution
```
simp_rw [← bind_dirac_eq_map, bind_bind, dirac_bind]
```
:::
:::solution
```
rw [← bind_dirac_eq_map, bind_bind]
simp
```
:::
:::::

:::::leanonly (proof := "(P : Measure Bool) (g : Bool → Measure Bool) (f : Bool → Bool) : (do_rand let x ← P; g x).map f = (do_rand let x ← P; ⟦(g x).map f ‖ (g x).map f, g (f x), g x⟧)") (lemma := "map_bind") (uses := "bind_dirac_eq_map, bind_bind, map_bool, bind_apply, Fintype.sum_bool, <;>, cases, ext, ring, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

::::hint (anchor := "gap")
:::en
A move after the whole draw: where can it go inside?
:::

:::de
Ein Zug nach dem ganzen Ziehen: Wohin kann er hinein?
:::
::::

:::en
*A move after a draw.*
:::

:::de
*Ein Zug nach dem Ziehen.*
:::

:::solution
```
rw [← bind_dirac_eq_map, bind_bind]
simp_rw [bind_dirac_eq_map]
```
:::
:::solution
```
ext b
rw [map_bool, bind_apply]
simp_rw [Fintype.sum_bool, bind_apply, map_bool, Fintype.sum_bool]
cases f true <;> cases f false <;> cases b <;> simp <;> ring
```
:::
:::solution
```
simp_rw [← bind_dirac_eq_map, bind_bind]
```
:::
:::::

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

:::::leanonly (proof := "(p : I) : (do_rand let x ← Ber p; dirac (x && x)) = (do_rand let x ← Ber p; dirac ⟦x || x ‖ x || x, !x, x && !x⟧)") (new := "congr") (uses := "Bool.false_and, Bool.false_or, Bool.true_and, Bool.true_or, bool_ext, bind_true, bind_apply, Fintype.sum_bool, <;>, apply, cases, congr, ext, rfl, rw, simp")
::::hint (anchor := "gap")
:::en
Which result is the same as `x && x`, for every `x`?
:::

:::de
Welches Ergebnis ist dasselbe wie `x && x`, für jedes `x`?
:::
::::

:::en
*The same `Ber p`, two results.*
:::

:::de
*Dasselbe `Ber p`, zwei Ergebnisse.*
:::

:::solution
```
congr
ext x
cases x <;> rfl
```
:::
:::solution
```
congr
ext x
cases x <;> simp
```
:::
:::solution
```
congr
ext x
cases x
rw [Bool.false_and, Bool.false_or]
rw [Bool.true_and, Bool.true_or]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, Bool.true_and, Bool.true_or, Bool.false_and, Bool.false_or]
```
:::
:::solution
```
ext b
rw [bind_apply, bind_apply, Fintype.sum_bool, Fintype.sum_bool, Bool.true_and, Bool.true_or, Bool.false_and, Bool.false_or]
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
