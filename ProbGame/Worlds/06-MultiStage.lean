import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Multi-Stage Experiments" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
A second stage that depends on the first: `do_rand let x ← P; f x`. First the laws of `do_rand`, then
experiments in stages: the mass at the end is a sum over the ways, $`p q + (1 - p) r` (total
probability). In Lean the stages are `bind`:
:::

:::de
Eine zweite Stufe, die von der ersten abhängt: `do_rand let x ← P; f x`. Zuerst die Gesetze von `do_rand`, dann
Experimente in Stufen: Die Masse am Ende ist eine Summe über die Wege, $`p q + (1 - p) r` (totale
Wahrscheinlichkeit). In Lean sind die Stufen `bind`:
:::

```
def bind (P : Measure α) (f : α → Measure β) : Measure β
-- (do_rand let x ← P; f x) {b} = ∑' a, P {a} * f a b
```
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
Two moves, one after the other. No mass is computed: your lemma `map_map` from *DiscreteMeasure* makes
them one move, and that move you know from *Turned over twice, in one move*.
:::

:::proofde
Zwei Züge nacheinander. Keine Masse wird ausgerechnet: Dein Lemma `map_map` aus
*DiscreteMeasure* macht aus ihnen einen Zug, und diesen Zug kennst du aus *Zweimal umgedreht, in einem Zug*.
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

::::leanonly (proof := "(b : Bool) (f : Bool → Measure Bool) : (do_rand let x ← dirac b; f x) = ⟦f b ‖ f b, f true, dirac b⟧") (lemma := "dirac_bind") (uses := "bind_apply, Fintype.sum_bool, dirac_true, dirac_false, Bool.cond_false, zero_mul, one_mul, zero_add, Bool.cond_true, add_zero, mul_one, mul_zero, <;>, cases, ext, rw, simp")
:::en
*A sure draw.* Drawing from the point mass `dirac b` gives `b`, for sure: the draw can be left out.
:::

:::de
*Eine sichere Ziehung.* Aus der Punktmasse `dirac b` ziehen gibt sicher `b`: Die Ziehung kann weg.
:::

:::proofen
The masses at every `c`: `bind_apply`, then the masses of `dirac b` (`dirac_true`, `dirac_false`), and
the two cases for `b`. You prove it on `Bool`; it holds for every type, and it is unlocked as
`dirac_bind` in this general form.
:::

:::proofde
Die Massen bei jedem `c`: `bind_apply`, dann die Massen von `dirac b` (`dirac_true`, `dirac_false`), und
die zwei Fälle für `b`. Du beweist es auf `Bool`; es gilt für jeden Typ und wird in dieser
allgemeinen Form als `dirac_bind` freigeschaltet.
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

:::::leanonly (proof := "(P : Measure Bool) (f : Bool → Bool) (g : Bool → Measure Bool) : (do_rand let x ← P.map f; g x) = (do_rand let x ← P; ⟦g (f x) ‖ g (f x), g x, (g x).map f⟧)") (lemma := "bind_map") (uses := "bind_dirac_eq_map, bind_bind, dirac_bind, bind_apply, Fintype.sum_bool, map_bool, bind_dirac, <;>, cases, ext, ring, rw, simp, simp_rw")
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

::::circuit (height := "540") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:p(1-p) false:1-p(1-p)") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x && !y)) = Ber (p * σ p)") (play := "a=not; b=and; y>a.0; x>b.0; a>b.1; b>out") (uses := "Ber_and, Ber_not, bind_map, bind_dirac_eq_map, bind_bind, dirac_bind, bool_ext, bind_true, mass_mul, eq_Ber, map_bind, bind_dirac, apply, rw, simp, simp_rw")
:::en
*First `true`, then `false`.*
:::

:::de
*Erst `true`, dann `false`.*
:::

:::proofen
`rw` does not reach under bound names; `simp_rw` (from *DiscreteMeasure*) does.
:::

:::proofde
`rw` reicht nicht unter gebundene Namen; `simp_rw` (aus *DiscreteMeasure*) schon.
:::
:::solution
```
rw [← Ber_and]
rw [← Ber_not]
simp_rw [bind_map]
```
:::
:::solution
```
rw [← Ber_and, ← Ber_not]
simp_rw [← bind_dirac_eq_map, bind_bind, dirac_bind]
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
::::

:::::leanonly (proof := "(P : Measure Bool) (g : Bool → Measure Bool) (f : Bool → Bool) : (do_rand let x ← P; g x).map f = (do_rand let x ← P; ⟦(g x).map f ‖ (g x).map f, g (f x), g x⟧)") (lemma := "map_bind") (uses := "bind_dirac_eq_map, bind_bind, map_bool, bind_apply, Fintype.sum_bool, <;>, cases, ext, ring, rw, simp, simp_rw")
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

:::::circuit (height := "480") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:1-p^2 false:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x && y)).map not = (do_rand let x ← Ber p; let y ← Ber p; dirac (!(x && y)))") (play := "a=and; b=not; x>a.0; y>a.1; a>b.0; b>out") (uses := "map_bind, map_dirac, bind_dirac_eq_map, bind_bind, dirac_bind, bind_map, bind_dirac, rw, simp_rw")
:::en
*The gate at the end.* Two trials, `and`, then `not`.
:::

:::de
*Der Baustein am Ende.* Zwei Versuche, `and`, dann `not`.
:::

:::proofen
Your new law `map_bind`, under both draws, and `map_dirac` at the end.
:::

:::proofde
Dein neues Gesetz `map_bind`, unter beiden Ziehungen, und `map_dirac` am Ende.
:::
:::solution
```
simp_rw [map_bind, map_dirac]
```
:::
:::solution
```
rw [← bind_dirac_eq_map]
simp_rw [bind_bind, dirac_bind]
```
:::
:::solution
```
simp_rw [← bind_dirac_eq_map, bind_bind, dirac_bind]
```
:::
:::solution
```
rw [map_bind]
simp_rw [map_bind, map_dirac]
```
:::
:::::

:::::leanonly (proof := "(p : I) (Q : Measure Bool) : (do_rand let _ ← Ber p; Q) = ⟦Q ‖ Q, Ber p, dirac true⟧") (lemma := "Ber_unused") (uses := "bind_apply, Fintype.sum_bool, add_mul, Ber_total, one_mul, mass_total, Ber_true, Ber_false, mul_one, ext, rw, simp")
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
:::::

:::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bernoulli p") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let _ ← Ber p; Ber p) = Ber p") (play := "y>out") (uses := "Ber_unused, bool_ext, bind_true, add_mul, apply, exact, rw, simp, simp_rw")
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
:::::

::::circuit (height := "540") (inputs := "x") (gates := "and, or, not") (coins := "p") (target := "pure false") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; dirac (x && !x)) = dirac false") (play := "a=not; b=and; x>a.0; x>b.0; a>b.1; b>out") (uses := "Ber_unused, Bool.and_not_self, bool_ext, bind_true, Bool.or_not_self, apply, rw, simp, simp_rw")
:::en
*Surely `false`, with a single `Ber p`.* A trial that goes into two functions is the same trial in both:
the results depend on each other.
:::

:::de
*Sicher `false`, mit einem einzigen `Ber p`.* Ein Versuch, der in zwei Funktionen geht, ist in beiden
derselbe: Die Ergebnisse hängen voneinander ab.
:::

:::proofen
`x && !x` is never `true`: your lemma `Bool.and_not_self` from *Bool*, marked simp. Then the trial is
no longer used.
:::

:::proofde
`x && !x` ist nie `true`: dein Lemma `Bool.and_not_self` aus *Bool*, mit der Marke simp. Dann wird
der Versuch nicht mehr benutzt.
:::
:::solution
```
simp
rw [Ber_unused]
```
:::
:::solution
```
simp_rw [Bool.and_not_self, Ber_unused]
```
:::
:::solution
```
simp [Ber_unused]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
```
:::
::::

:::::leanonly (proof := "(p : I) : (do_rand let x ← Ber p; dirac (x && x)) = (do_rand let x ← Ber p; dirac ⟦x || x ‖ x || x, !x, x && !x⟧)") (new := "congr") (uses := "Bool.false_and, Bool.false_or, Bool.true_and, Bool.true_or, <;>, cases, congr, ext, rfl, rw, simp")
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
:::::

::::circuit (height := "540") (inputs := "x y") (gates := "or, not") (coins := "p p") (target := "bool true:1-p^2 false:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (!x || !y)) = (do_rand let x ← Ber p; let y ← Ber p; dirac (!(x && y)))") (play := "a=not; b=not; c=or; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "Bool.not_and, bool_ext, bind_true, <;>, apply, cases, congr, ext, rfl, rw, simp, simp_rw")
:::en
*Not both `true`*, without an `and`: only `or` and `not` are there.
:::

:::de
*Nicht beide `true`*, ohne ein `and`: Es gibt nur `or` und `not`.
:::

:::proofen
Both sides draw the same two trials and differ only in what they compute: as in the level before,
once for each trial.
:::

:::proofde
Beide Seiten ziehen dieselben zwei Versuche und unterscheiden sich nur darin, was sie rechnen: wie
im Level davor, einmal für jeden Versuch.
:::
:::solution
```
congr
ext x
congr
ext y
cases x <;> cases y <;> rfl
```
:::
:::solution
```
simp_rw [Bool.not_and]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true, bind_true, bind_true, bind_true]
simp
```
:::
::::

::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p-p^2 false:(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x || y)) = Ber (σ (σ p * σ p))") (play := "a=or; x>a.0; y>a.1; a>out") (uses := "bool_ext, bind_true, eq_symm_of_add, mass_mul, add_assoc, mul_add, Ber_not, Ber_and, bind_map, map_bind, map_dirac, Bool.not_and, Bool.not_not, add_comm, add_right_comm, apply, rw, simp, simp_rw")
:::en
*At least one `true`.* `false` only when both show `false`: $`(1 - p)^2`.
:::

:::de
*Mindestens einmal `true`.* `false` nur, wenn beide `false` zeigen: $`(1 - p)^2`.
:::

:::proofen
Two ways. With the laws: build the right side from moves and draws (`Ber_not`, `Ber_and`) and
rewrite until both sides agree. Or compute the masses at `true`; at the end `eq_symm_of_add` turns
`(↑(σ …) : ℝ≥0∞)` into a sum that must give `1`.
:::

:::proofde
Zwei Wege. Mit den Gesetzen: Bau die rechte Seite aus Zügen und Ziehungen (`Ber_not`, `Ber_and`)
und schreib um, bis beide Seiten übereinstimmen. Oder rechne die Massen bei `true` aus; am Ende macht
`eq_symm_of_add` aus `(↑(σ …) : ℝ≥0∞)` eine Summe, die `1` ergeben muss.
:::

:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp
apply eq_symm_of_add
rw [mass_mul, add_assoc, ← mul_add]
simp
```
:::
:::solution
```
rw [← Ber_not, ← Ber_and, ← Ber_not]
simp_rw [bind_map, map_bind, map_dirac, Bool.not_and, Bool.not_not]
```
:::
::::

::::circuit (height := "540") (inputs := "x y") (gates := "") (table := "0001") (goal := "x && y") (proof := "(x y : Bool) : (bif x then y else false) = (x && y)") (start := "a=bind@240,250; x>a.0; y>a.1; a>out") (play := "a.T=id; a.F=false") (uses := "Bool.cond_false, Bool.false_and, Bool.cond_true, Bool.true_and, <;>, cases, decide, revert, rfl, rw")
:::en
*A gate of your own.* New gate: `bind`. `x` decides which map is chosen, `y` determines the result.
:::

:::de
*Ein eigener Baustein.* Neuer Baustein: `bind`. `x` entscheidet, welche Abbildung gewählt wird, `y`
bestimmt das Ergebnis.
:::

:::solution
```
revert x y
decide
```
:::
:::solution
```
cases x <;> cases y <;> rfl
```
:::
:::solution
```
cases x <;> rfl
```
:::
:::solution
```
cases x
rw [Bool.cond_false, Bool.false_and]
rw [Bool.cond_true, Bool.true_and]
```
:::
::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:p^2 false:1-p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else dirac false)) {true} = (↑p * ↑p : ℝ≥0∞)") (play := "y.T=p; y.F=0") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, dirac_true, mul_zero, add_zero, Ber_total, zero_add, rw, simp")
:::en
*Only after true.* `bind` for Bernoulli trials: the result of the trial `x` decides which trial is taken
for the next experiment.
:::

:::de
*Nur nach true.* `bind` für Bernoulli-Versuche: Das Ergebnis des Versuchs `x` entscheidet, welcher Versuch für
das nächste Experiment genommen wird.
:::

:::proofen
`let y ← m; dirac y` is just `m` (Lean drops it already when it reads the statement). The mass at
`true` comes two ways, `bind_true`; what is left is computing: which trial each way takes, its mass
at `true`, products and sums.
:::

:::proofde
`let y ← m; dirac y` ist einfach `m` (Lean lässt es schon beim Lesen der Aussage weg). Die Masse bei
`true` kommt auf zwei Wegen, `bind_true`; was bleibt, ist Rechnen: welchen Versuch jeder Weg nimmt,
seine Masse bei `true`, Produkte und Summen.
:::
:::solution
```
rw [bind_true]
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
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [Ber_true, Ber_false, dirac_true, Bool.cond_false, mul_zero, add_zero]
```
:::
:::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bernoulli p") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then dirac true else dirac false)) {true} = (↑p : ℝ≥0∞)") (play := "y.T=1; y.F=0") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, dirac_true, mul_one, mul_zero, add_zero, Ber_true, one_mul, zero_add, Ber_false, Ber_total, rw, simp")
:::en
*Copying.* `y` is surely `true` after `true`, and surely `false` after `false`: it copies `x`.
:::

:::de
*Abschreiben.* `y` ist sicher `true` nach `true` und sicher `false` nach `false`: Es schreibt `x` ab.
:::

:::proofen
As before; now both ways end in a point mass, `dirac true` and `dirac false`.
:::

:::proofde
Wie eben; jetzt enden beide Wege in einer Punktmasse, `dirac true` und `dirac false`.
:::
:::solution
```
rw [bind_true]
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
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [dirac_true, dirac_true, Bool.cond_true, Bool.cond_false]
rw [mul_one, mul_zero, add_zero, Ber_true]
```
:::
:::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:2p-p^2 false:(1-p)^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then dirac true else Ber p)) {true} = (↑p + ↑(σ p) * ↑p : ℝ≥0∞)") (play := "y.T=1; y.F=p") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, dirac_true, mul_one, Ber_true, Ber_false, one_mul, Ber_total, rw, simp")
:::en
*One more try.* When `x` gave `true`, that is enough: `y` is surely `true`. When it gave `false`,
try again. Compare with *At least one `true`* before: the same as `x || y`, but the
second trial is only drawn when it is needed.
:::

:::de
*Noch ein Versuch.* Ergab `x` `true`, reicht das: `y` ist sicher `true`. Ergab es `false`, versuch es noch
einmal. Vergleiche mit *Mindestens einmal `true`* davor: dasselbe wie `x || y`, aber der
zweite Versuch wird nur gezogen, wenn er gebraucht wird.
:::

:::proofen
Two ways to `true` again, through `x = true` and through `x = false`: each has the mass of its first trial, times the mass of what follows at `true`.
:::

:::proofde
Wieder zwei Wege zu `true`, über `x = true` und über `x = false`: Jeder hat die Masse seines ersten Versuchs, mal die Masse dessen, was folgt, bei `true`.
:::
:::solution
```
rw [bind_true]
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
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [dirac_true, Bool.cond_true, mul_one]
rw [Ber_true, Ber_false]
```
:::
:::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:1-2p+2p^2 false:2p-2p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else Ber (σ p))) {true} = (↑p * ↑p + ↑(σ p) * ↑(σ p) : ℝ≥0∞)") (play := "y.T=p; y.F=1-p") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, Ber_total, rw, simp")
:::en
*A `Ber` that remembers.* After `true` again `Ber p`, after `false` the flipped `Ber (σ p)`:
the second trial tends to repeat the first.
:::

:::de
*Ein `Ber`, das sich erinnert.* Nach `true` wieder `Ber p`, nach `false` das umgedrehte
`Ber (σ p)`: Der zweite Versuch wiederholt eher den ersten.
:::

:::proofen
Two different trials in the two ways now, `Ber p` and `Ber (σ p)`; `simp` knows the masses of
both.
:::

:::proofde
Jetzt zwei verschiedene Versuche in den zwei Wegen, `Ber p` und `Ber (σ p)`; `simp` kennt die
Massen beider.
:::
:::solution
```
rw [bind_true]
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
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [Ber_true, Ber_false, Ber_true]
```
:::
:::::

:::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bernoulli p") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac false else dirac true); (bif y then dirac false else dirac true)) {true} = (↑p : ℝ≥0∞)") (play := "y.T=0; y.F=1; z.T=0; z.F=1") (uses := "bind_true, rw, simp")
:::en
*A chain: flip, and flip back.* A *Markov chain* goes step by step, and each step depends only on
where the chain is now: `y` comes after `x`, `z` after `y`. Make each step flip: from `true` to
`false`, from `false` to `true`. Where is the chain after two steps?
:::

:::de
*Eine Kette: umdrehen, und zurück.* Eine *Markov-Kette* geht Schritt für Schritt, und jeder Schritt
hängt nur davon ab, wo die Kette gerade ist: `y` kommt nach `x`, `z` nach `y`. Lass jeden Schritt
umdrehen: von `true` nach `false`, von `false` nach `true`. Wo ist die Kette nach zwei
Schritten?
:::

:::proofen
What follows the first trial is a `do_rand` block again, inside the computation, where `rw` would have to
pick the right place. A rule can be given to `simp` instead, `simp [h]`: it uses it wherever it
fits.
:::

:::proofde
Was auf den ersten Versuch folgt, ist wieder ein `do_rand`-Block, mitten in der Rechnung, wo `rw` die
richtige Stelle treffen müsste. Eine Regel kann man stattdessen `simp` geben, `simp [h]`: Es benutzt
sie, wo sie passt.
:::
:::solution
```
rw [bind_true]
simp [bind_true]
```
:::
:::solution
```
rw [bind_true]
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
simp
```
:::
:::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; let y ← dirac (!x); dirac (!y)) = P") (uses := "dirac_bind, Bool.not_not, bind_dirac, bind_dirac_eq_map, map_id, rw, simp_rw, -simp")
::::hint (anchor := "item:simp_rw")
:::en
`rw` does not rewrite under `let x ← P`, where `x` is a bound name; `simp_rw` does.
:::

:::de
`rw` schreibt nicht unter `let x ← P` um, wo `x` ein gebundener Name ist; `simp_rw` schon.
:::
::::

:::en
*Flip back, from any start.*
:::

:::de
*Zurückdrehen, von jedem Start.*
:::

:::solution
```
simp_rw [dirac_bind, Bool.not_not, bind_dirac]
```
:::
:::solution
```
simp_rw [dirac_bind, Bool.not_not]
rw [bind_dirac]
```
:::
:::solution
```
simp_rw [dirac_bind]
rw [bind_dirac_eq_map]
simp_rw [Bool.not_not]
rw [map_id]
```
:::
:::solution
```
simp_rw [dirac_bind, Bool.not_not]
rw [bind_dirac_eq_map, map_id]
```
:::
:::::

::::leanonly (proof := "(p q r : I) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) {true} = (↑p * ↑q + ↑(σ p) * ↑r : ℝ≥0∞) ∧ (do_rand let x ← Ber p; bif x then Ber q else Ber r) {false} = (↑p * ↑(σ q) + ↑(σ p) * ↑(σ r) : ℝ≥0∞)") (uses := "bind_true, bind_apply, Fintype.sum_bool, <;>, constructor, rw, simp")
:::en
*One step forward.* A chain starts with `Ber p`. From `true` the next step is `Ber q`, from `false` it is `Ber r`. The start distribution is carried one step forward: at `true` arrives $`p q + (1 - p) r`, at `false` $`p (1 - q) + (1 - p)(1 - r)`.
:::

:::de
*Ein Schritt nach vorn.* Eine Kette startet mit `Ber p`. Von `true` aus ist der nächste Schritt `Ber q`, von `false` aus `Ber r`. Die Startverteilung wird einen Schritt nach vorn getragen: Bei `true` kommt $`p q + (1 - p) r` an, bei `false` $`p (1 - q) + (1 - p)(1 - r)`.
:::

:::proofen
As on the boards before: split by the first trial, then compute. At `false` with `bind_apply` and the sum over `Bool`, as `bind_true` came about in *Bernoulli*.
:::

:::proofde
Wie auf den Spielfeldern davor: nach dem ersten Versuch teilen, dann rechnen. Bei `false` mit `bind_apply` und der Summe über `Bool`, so wie `bind_true` in *Bernoulli* entstand.
:::
:::solution
```
constructor
rw [bind_true]
simp
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
constructor <;> simp [bind_apply, Fintype.sum_bool]
```
:::
::::

::::leanonly (proof := "(p q r : I) (h : ↑p * ↑q + ↑(σ p) * ↑r = (↑p : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (uses := "bool_ext, bind_true, eq_Ber, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, Ber_total, apply, exact, rw, simp")
:::en
*A distribution that stays.* When does the step carry `Ber p` to itself? When the mass at `true` after the step is $`p` again: $`p = p q + (1 - p) r`. Then `Ber p` is *stationary*: the chain started there stays there, step after step.
:::

:::de
*Eine Verteilung, die bleibt.* Wann trägt der Schritt `Ber p` zu sich selbst? Wenn die Masse bei `true` nach dem Schritt wieder $`p` ist: $`p = p q + (1 - p) r`. Dann ist `Ber p` *stationär*: Die dort gestartete Kette bleibt dort, Schritt für Schritt.
:::

:::proofen
Two distributions on `Bool` with the same mass at `true` are the same. Then the computation of *One
step forward*, and the hypothesis `h`.
:::

:::proofde
Zwei Verteilungen auf `Bool` mit derselben Masse bei `true` sind gleich. Dann die Rechnung aus *Ein
Schritt nach vorn*, und die Annahme `h`.
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
exact h
```
:::
:::solution
```
apply eq_Ber
rw [bind_true]
simp
exact h
```
:::
:::solution
```
apply bool_ext
simp [bind_true, h]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [Ber_true, Ber_true, Ber_true, Ber_false]
exact h
```
:::
::::

::::leanonly (proof := "(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (lemma := "Ber_stays") (uses := "bool_ext, bind_true, mul_add, add_symm_eq_one, mul_one, eq_Ber, one_mul, apply, rw, simp")
:::en
*A balance that stays.* The same question, the hypothesis now a balance: what flows from `false` to
`true`, $`(1 - p) r`, is what flows back, $`p (1 - q)`. Then `Ber p` stays.
:::

:::de
*Ein Gleichgewicht, das bleibt.* Dieselbe Frage, die Annahme jetzt ein Gleichgewicht: Was von
`false` nach `true` fließt, $`(1 - p) r`, ist gleich dem, was zurückfließt, $`p (1 - q)`. Dann bleibt
`Ber p`.
:::

:::proofen
As in the level before, up to the mass at `true`. Then `h`, `p` taken out of the sum (`mul_add`
backwards), and `q` with its rest is `1`.
:::

:::proofde
Wie im Level davor, bis zur Masse bei `true`. Dann `h`, `p` aus der Summe herausgezogen (`mul_add`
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

::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bernoulli 1-p") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber (σ p) else Ber (σ p))) {true} = (↑(σ p) : ℝ≥0∞)") (play := "y.T=1-p; y.F=1-p") (uses := "Bool.cond_self, Ber_unused, Ber_true, bind_true, add_mul, add_symm_eq_one, Bool.cond_true, Bool.cond_false, Ber_total, one_mul, Ber_false, mass_total, mul_one, rw, simp, simp_rw")
:::en
*A chain that forgets.* The target is `Ber (1 - p)`, whatever `x` shows. Fill both fields of `y`
with the same trial: then it does not matter where the chain was, and the start is forgotten after
one step.
:::

:::de
*Eine Kette, die vergisst.* Das Ziel ist `Ber (1 - p)`, was auch immer `x` zeigt. Füll beide Felder
von `y` mit demselben Versuch: Dann spielt es keine Rolle, wo die Kette war, und der Start ist nach einem
Schritt vergessen.
:::

:::proofen
Both branches are the same: `Bool.cond_self` from *Bool*, here under the `do_rand`. Then the trial `x` is
not used.
:::

:::proofde
Beide Zweige sind gleich: `Bool.cond_self` aus *Bool*, hier unter dem `do_rand`. Dann wird der Versuch `x`
nicht benutzt.
:::
:::solution
```
simp_rw [Bool.cond_self]
rw [Ber_unused, Ber_true]
```
:::
:::solution
```
rw [bind_true]
simp
rw [← add_mul, add_symm_eq_one]
simp
```
:::
:::solution
```
simp [Ber_unused]
```
:::
:::solution
```
rw [bind_true, Bool.cond_true, Bool.cond_false, ← add_mul, Ber_total, one_mul, Ber_true]
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (q : I) : (do_rand let x ← P; bif x then Ber q else Ber q) = Ber q") (uses := "bool_ext, bind_true, add_mul, mass_total, eq_Ber, Bool.cond_self, Bool.cond_true, Bool.cond_false, one_mul, Ber_total, mul_one, apply, rw, simp, simp_rw")
:::en
*Forgetting, from any start.* If the next step does not depend on where the chain is (`q = r`), one step is enough to forget the start: whatever `P` was, after the step it is `Ber q`.
:::

:::de
*Vergessen, von jedem Start.* Hängt der nächste Schritt nicht davon ab, wo die Kette ist (`q = r`), genügt ein Schritt, um den Start zu vergessen: Was auch immer `P` war, nach dem Schritt ist es `Ber q`.
:::

:::proofen
Not only for `Ber p`: whatever `P` is, both ways lead to `Ber q`, and the masses of `P` add up to `1` (`mass_total`).
:::

:::proofde
Nicht nur für `Ber p`: Was auch immer `P` ist, beide Wege führen zu `Ber q`, und die Massen von `P` ergeben zusammen `1` (`mass_total`).
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
rw [← add_mul, mass_total]
simp
```
:::
:::solution
```
apply eq_Ber
simp_rw [Bool.cond_self]
rw [bind_true, ← add_mul, mass_total]
simp
```
:::
:::solution
```
apply bool_ext
rw [bind_true, Bool.cond_true, Bool.cond_false, ← add_mul, mass_total, one_mul]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp [← add_mul, mass_total]
```
:::
::::

::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bool true:3p-3p^2+p^3 false:(1-p)^3") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac true else Ber p); (bif y then dirac true else Ber p)) {true} = (↑p + ↑(σ p) * (↑p + ↑(σ p) * ↑p) : ℝ≥0∞)") (play := "y.T=1; y.F=p; z.T=1; z.F=p") (uses := "bind_true, rw, simp")
:::en
*Boss: three tries.* Try until `true` comes, at most three times. `y` comes after `x`, and `z` after `y`. `false` only when all three tries fail: $`(1 - p)^3`.
:::

:::de
*Boss: drei Versuche.* Versuch es, bis `true` kommt, höchstens dreimal. `y` kommt nach `x`, und `z` nach `y`. `false` nur, wenn alle drei Versuche scheitern: $`(1 - p)^3`.
:::
:::solution
```
rw [bind_true]
simp [bind_true]
```
:::
:::solution
```
simp [bind_true]
```
:::
:::solution
```
rw [bind_true]
simp
rw [bind_true]
simp
```
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
simp
```
:::
::::
