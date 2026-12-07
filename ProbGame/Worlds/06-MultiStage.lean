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
A second stage that depends on the first: which trial comes second depends on what the first
showed, as in a tree diagram. The mass at the end is a sum over the ways, $`p q + (1 - p) r` (total
probability), and chains of such stages keep a distribution or forget where they started. It comes
after *Binomial* and leads to *Hypergeometric*, where the balls are drawn stage by stage. In Lean the stages are `bind`:
:::

:::de
Eine zweite Stufe, die von der ersten abhängt: Welcher Versuch als zweiter kommt, hängt davon ab, was
der erste zeigte, wie im Baumdiagramm. Die Masse am Ende ist eine Summe über die Wege,
$`p q + (1 - p) r` (totale Wahrscheinlichkeit), und Ketten solcher Stufen halten eine Verteilung
oder vergessen, wo sie anfingen. Sie kommt nach *Binomial* und führt zu *Hypergeometrisch*, wo die Kugeln Stufe für Stufe gezogen werden. In Lean sind die
Stufen `bind`:
:::

```
def bind (P : Measure α) (f : α → Measure β) : Measure β
-- (do_rand let x ← P; f x) {b} = ∑' a, P {a} * f a {b}
```
::::

::::circuit (height := "540") (inputs := "x y") (gates := "") (table := "0110") (goal := "x ^^ y") (proof := "(x y : Bool) : (bif x then !y else y) = (x ^^ y)") (start := "a=bind@240,250; x>a.0; y>a.1; a>out") (play := "a.T=not; a.F=id") (uses := "<;>, cases, decide, revert, rfl")
:::en
*A gate of your own.* New gate: `bind`. `x` decides which map is chosen, `y` goes through it. Here
`true` when exactly one input is: xor. Four maps for each field: sixteen gates with two inputs, all
of them.
:::

:::de
*Ein eigener Baustein.* Neuer Baustein: `bind`. `x` entscheidet, welche Abbildung gewählt wird, `y`
geht hindurch. Hier `true`, wenn genau ein Eingang es ist: xor. Vier Abbildungen für jedes Feld:
sechzehn Bausteine mit zwei Eingängen, alle.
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
::::

::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:p^2 false:1-p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f") (play := "y.T=p; y.F=0") (uses := "rfl")
:::en
*Two steps: `bind`.* For probability measures `P`, `f true` and `f false`, this describes a two-step
experiment: first, draw a random variable from `P`. If it shows `true`, draw a second random
variable from `f true`; if it shows `false`, draw it from `f false`. The result is a random
variable, and its distribution is called `P.bind f`, or `do_rand let x ← P; f x`. On the board, `P`
is `Ber p`, and the second trial waits for the first: at `T` the trial for `true`, at `F` the one for
`false`.
:::

:::de
*Zwei Schritte: `bind`.* Für Wahrscheinlichkeitsmaße `P`, `f true` und `f false` beschreibt das ein
zweistufiges Experiment: Zuerst ziehst du eine Zufallsvariable aus `P`. Zeigt sie `true`, ziehst du
eine zweite Zufallsvariable aus `f true`; zeigt sie `false`, aus `f false`. Das Ergebnis ist eine
Zufallsvariable, und ihre Verteilung heißt `P.bind f`, oder `do_rand let x ← P; f x`. Auf dem
Spielfeld ist `P` gleich `Ber p`, und der zweite Versuch wartet auf den ersten: bei `T` der Versuch
für `true`, bei `F` der für `false`.
:::

:::proofen
`do_rand let x ← P; f x` and `P.bind f` are the same, only written differently: `do_rand` is easier
to read when several draws follow each other.
:::

:::proofde
`do_rand let x ← P; f x` und `P.bind f` sind dasselbe, nur anders geschrieben: `do_rand` ist leichter
zu lesen, wenn mehrere Züge aufeinander folgen.
:::
:::solution
```
rfl
```
:::
::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:p^2 false:1-p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else dirac false)) {true} = (↑p * ↑p : ℝ≥0∞)") (play := "y.T=p; y.F=0") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, dirac_true, mul_zero, add_zero, dirac_false, zero_mul, zero_add, Ber_bind_apply, Ber_unused, Ber_and, Ber_one, rw, simp")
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

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:2p-p^2 false:(1-p)^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then dirac true else Ber p)) {true} = (↑p + ↑(σ p) * ↑p : ℝ≥0∞)") (play := "y.T=1; y.F=p") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, dirac_true, mul_one, Ber_true, Ber_false, dirac_false, one_mul, Ber_bind_apply, Ber_unused, Ber_and, Ber_one, rw, simp")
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

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:1-2p+2p^2 false:2p-2p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else Ber (σ p))) {true} = (↑p * ↑p + ↑(σ p) * ↑(σ p) : ℝ≥0∞)") (play := "y.T=p; y.F=1-p") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, Ber_bind_apply, Ber_unused, Ber_and, Ber_one, rw, simp")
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

:::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bernoulli p") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac false else dirac true); (bif y then dirac false else dirac true)) {true} = (↑p : ℝ≥0∞)") (play := "y.T=0; y.F=1; z.T=0; z.F=1") (uses := "bind_true, bind_apply, bind_map, bind_bind, bind_dirac_eq_map, rw, simp")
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

::::leanonly (proof := "(p q r : I) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) {true} = (↑p * ↑q + ↑(σ p) * ↑r : ℝ≥0∞) ∧ (do_rand let x ← Ber p; bif x then Ber q else Ber r) {false} = (↑p * ↑(σ q) + ↑(σ p) * ↑(σ r) : ℝ≥0∞)") (uses := "bind_true, bind_apply, Fintype.sum_bool, bind_map, bind_bind, bind_dirac_eq_map, bind_dirac, <;>, constructor, rw, simp")
:::en
*One step forward.* A chain starts with `Ber p`. From `true` the next step is `Ber q`, from `false` it is `Ber r`. The start distribution is carried one step forward: at `true` arrives $`p q + (1 - p) r`, at `false` $`p (1 - q) + (1 - p)(1 - r)`.
:::

:::de
*Ein Schritt nach vorn.* Eine Kette startet mit `Ber p`. Von `true` aus ist der nächste Schritt `Ber q`, von `false` aus `Ber r`. Die Startverteilung wird einen Schritt nach vorn getragen: Bei `true` kommt $`p q + (1 - p) r` an, bei `false` $`p (1 - q) + (1 - p)(1 - r)`.
:::

:::proofen
As on the boards before: split by the first trial, then compute. At `false` with `bind_apply` and the sum over `Bool`, as `bind_true` came about in *Discrete*.
:::

:::proofde
Wie auf den Spielfeldern davor: nach dem ersten Versuch teilen, dann rechnen. Bei `false` mit `bind_apply` und der Summe über `Bool`, so wie `bind_true` in *Discrete* entstand.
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

::::leanonly (proof := "(p q r : I) (h : ↑p * ↑q + ↑(σ p) * ↑r = (↑p : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (uses := "bool_ext, bind_true, eq_Ber, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, bind_map, bind_bind, bind_dirac_eq_map, bind_dirac, apply, exact, rw, simp")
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

::::leanonly (proof := "(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (lemma := "Ber_stays") (uses := "bool_ext, bind_true, mul_add, add_symm_eq_one, mul_one, eq_Ber, add_mul, one_mul, bind_map, bind_bind, bind_dirac_eq_map, bind_dirac, apply, rw, simp")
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

::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bernoulli 1-p") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber (σ p) else Ber (σ p))) {true} = (↑(σ p) : ℝ≥0∞)") (play := "y.T=1-p; y.F=1-p") (uses := "Bool.cond_self, Ber_unused, Ber_true, bind_true, add_mul, add_symm_eq_one, Bool.cond_true, Bool.cond_false, Ber_total, one_mul, Ber_false, mul_add, mass_total, mul_one, bind_map, bind_bind, bind_dirac_eq_map, bind_dirac, rw, simp, simp_rw")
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

::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bool true:3p-3p^2+p^3 false:(1-p)^3") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac true else Ber p); (bif y then dirac true else Ber p)) {true} = (↑p + ↑(σ p) * (↑p + ↑(σ p) * ↑p) : ℝ≥0∞)") (play := "y.T=1; y.F=p; z.T=1; z.F=p") (uses := "bind_true, bind_map, bind_bind, bind_dirac_eq_map, bind_dirac, rw, simp")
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
