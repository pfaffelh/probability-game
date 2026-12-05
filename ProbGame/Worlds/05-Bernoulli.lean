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
$`1 - p` at `false`. Here you compute concretely: the masses of circuits with Bernoulli trials,
`do_rand` blocks, and the simplifier. In Lean (Mathlib):
:::

:::de
Jede Verteilung auf `Bool` ist eine Bernoulli-Verteilung: `Ber p` hat Masse $`p` bei `true` und
$`1 - p` bei `false`. Hier wird konkret gerechnet: die Massen von Schaltungen mit Bernoulli-Versuchen,
`do_rand`-Blöcke und der Simplifier. In Lean (Mathlib):
:::

```
-- Mathlib's Bernoulli distribution with the values true and false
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
`Ber p {true}` is the mass of `Ber p` at `true`. Mathlib computes it: the given rule
`Ber_apply_true p : Ber p {true} = ENNReal.ofReal p`, and `ENNReal.ofReal p` is the mass `↑p`.
`I` is the unit interval $`[0, 1]`, where the probability `p` lies; `σ p` is $`1 - p`, again in `I`.
The statement is the rule `Ber_true`; once proved, it is in your inventory.
:::

:::proofde
`Ber p {true}` ist die Masse von `Ber p` bei `true`. Mathlib rechnet sie aus: die gegebene Regel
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

:::proofen
`prob_bool`, the masses of `Ber p`, and `add_symm_eq_one p : (↑p : ℝ≥0∞) + ↑(σ p) = 1` from *\[0, 1\]*.
:::

:::proofde
`prob_bool`, die Massen von `Ber p`, und `add_symm_eq_one p : (↑p : ℝ≥0∞) + ↑(σ p) = 1` aus *\[0, 1\]*.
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

::::circuit (height := "540") (inputs := "x y") (gates := "") (context := "Lean/Rules.lean") (table := "0001") (goal := "x && y") (proof := "(x y : Bool) : (bif x then y else false) = (x && y)") (start := "a=bind@240,250; x>a.0; y>a.1; a>out") (play := "a.T=id; a.F=false") (uses := "Bool.cond_false, Bool.false_and, Bool.cond_true, Bool.true_and, <;>, cases, rfl, rw")
:::en
*A gate of your own.* New gate: `bind`. `x` decides which map is chosen, `y` determines the result.
Soon the same with trials: the first draw decides which trial comes next.
:::

:::de
*Ein eigener Baustein.* Neuer Baustein: `bind`. `x` entscheidet, welche Abbildung gewählt wird, `y`
bestimmt das Ergebnis. Bald dasselbe mit Versuchen: Der erste Zug entscheidet, welcher Versuch als nächstes kommt.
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

::::circuit (height := "540") (inputs := "x y") (gates := "") (context := "Lean/Rules.lean") (table := "0110") (goal := "x ^^ y") (proof := "(x y : Bool) : (bif x then !y else y) = (x ^^ y)") (start := "a=bind@240,250; x>a.0; y>a.1; a>out") (play := "a.T=not; a.F=id") (uses := "<;>, cases, rfl")
:::hint (anchor := "none")
:::

:::en
*xor, chosen yourself.* `true` when exactly one input is. With `bind`: for `x = true` one map of `y`,
for `x = false` another. Four maps for each field: sixteen gates with two inputs, all of them.
:::

:::de
*xor, selbst gewählt.* `true`, wenn genau ein Eingang es ist. Mit `bind`: für `x = true` eine
Abbildung von `y`, für `x = false` eine andere. Vier Abbildungen für jedes Feld: sechzehn Bausteine mit
zwei Eingängen, alle.
:::
:::solution
```
cases x <;> cases y <;> rfl
```
:::
::::

::::circuit (height := "540") (inputs := "x y") (gates := "") (context := "Lean/Rules.lean") (table := "1101") (goal := "!x || y") (proof := "(x y : Bool) : (bif x then y else true) = (!x || y)") (start := "a=bind@240,250; x>a.0; y>a.1; a>out") (play := "a.T=id; a.F=true") (uses := "Bool.cond_false, Bool.not_false, Bool.true_or, Bool.cond_true, Bool.not_true, Bool.false_or, <;>, cases, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*If x, then y.* The implication: `false` only when `x` is `true` and `y` is `false`. In Lean
`!x || y`.
:::

:::de
*Wenn x, dann y.* Die Implikation: `false` nur, wenn `x` `true` ist und `y` `false`. In Lean
`!x || y`.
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
rw [Bool.cond_false, Bool.not_false, Bool.true_or]
rw [Bool.cond_true, Bool.not_true, Bool.false_or]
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

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure (f true)] [IsProbabilityMeasure (f false)] : IsProbabilityMeasure (do_rand let x ← P; f x)") (lemma := "prob_bind") (new := "add_add_add_comm") (uses := "prob_bool, bind_true, bind_apply, Fintype.sum_bool, add_add_add_comm, mul_add, mass_total, mul_one, Ber_total, one_mul, exact, rw")
:::en
*Two draws, one distribution.*
:::

:::de
*Zwei Züge, eine Verteilung.*
:::

:::solution
```
rw [prob_bool, bind_true, bind_apply, Fintype.sum_bool]
rw [add_add_add_comm, ← mul_add, ← mul_add]
rw [mass_total (f true), mass_total (f false), mul_one, mul_one]
exact mass_total P
```
:::
:::solution
```
rw [prob_bool, bind_true, bind_apply, Fintype.sum_bool, add_add_add_comm]
rw [← mul_add, ← mul_add, mass_total, mass_total, mul_one, mul_one, mass_total]
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; dirac x) = ⟦P ‖ P, dirac true, P.map not⟧") (lemma := "bind_dirac") (uses := "bool_ext, bind_true, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, apply, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Draw and give back.* Draw `x` from `P`, then give `x` back for sure.
:::

:::de
*Ziehen und zurückgeben.* `x` aus `P` ziehen, dann sicher `x` zurückgeben.
:::

:::proofen
One bar is enough (`bool_ext`): compare the masses at `true`, with `bind_true`. You prove it on `Bool`; it holds for
every type, and it is unlocked as `bind_dirac` in this general form.
:::

:::proofde
Eine Säule genügt (`bool_ext`): Vergleiche die Massen bei `true`, mit `bind_true`. Du beweist es auf `Bool`; es gilt
für jeden Typ und wird in dieser allgemeinen Form als `bind_dirac` freigeschaltet.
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) : (do_rand let x ← P; ⟦dirac (f x) ‖ dirac (f x), dirac x, P.map f⟧) = P.map f") (lemma := "bind_dirac_eq_map") (uses := "map_bool, bind_apply, Fintype.sum_bool, dirac_apply, bool_ext, map_true, bind_true, <;>, apply, cases, ext, rw, simp, simp_rw")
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

:::::circuit (height := "440") (inputs := "x y") (gates := "") (coins := "p p") (target := "bool true:p false:1-p") (start := "a=and; a>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; dirac (x && x)) = Ber p") (play := "x>a.0; x>a.1") (uses := "Bool.and_self, bind_dirac, dirac_bind, exact, rw, simp_rw")
:::hint (anchor := "none")
:::

::::hint (anchor := "statement")
:::en
`x` is not a random variable: it is the name of one draw from `Ber p`, and the whole `do_rand` block is a
distribution.
:::

:::de
`x` ist keine Zufallsvariable: Es ist der Name eines Zugs aus `Ber p`, und der ganze `do_rand`-Block ist
eine Verteilung.
:::
::::

:::en
*One draw, used twice.* An `and` lies on the board already, and the target is `Ber p` itself:
`true` with $`p`.
:::

:::de
*Ein Zug, zweimal benutzt.* Ein `and` liegt schon auf dem Spielfeld, und das Ziel ist `Ber p`
selbst: `true` mit $`p`.
:::

:::solution
```
simp_rw [Bool.and_self, bind_dirac]
```
:::
:::solution
```
simp_rw [Bool.and_self]
rw [bind_dirac]
```
:::
:::solution
```
simp_rw [Bool.and_self]
exact bind_dirac (Ber p)
```
:::
:::::

:::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p-p^2 false:(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x || y)) {true} = (↑p + ↑(σ p) * ↑p : ℝ≥0∞)") (play := "a=or; x>a.0; y>a.1; a>out") (uses := "bind_true, Ber_true, Ber_false, Ber_total, rw, simp, simp_rw")

:::en
*At least one true.* Split by the first trial: two ways to `true`.
:::

:::de
*Mindestens einmal true.* Nach dem ersten Versuch geteilt: zwei Wege zu `true`.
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

::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:p^2 false:1-p^2") (context := "Lean/Rules.lean") (proof := "(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q)") (lemma := "Ber_and") (play := "a=and; x>a.0; y>a.1; a>out") (uses := "bool_ext, bind_true, mass_mul, eq_Ber, apply, rw, simp, push_cast")
:::en
*Both `true`.* Two trials, and `true` only when both give `true`.
:::

:::de
*Beide `true`.* Zwei Versuche, und `true` nur, wenn beide `true` ergeben.
:::

:::proofen
Your circuit, read from top to bottom, is a `do_rand` block: `let x ← Ber p` draws from `Ber p`
and calls the result `x`, and `dirac` at the end is the result. Each `←` is a new draw, independent of
the others. Prove it for `Ber p` and `Ber q` (on the board both were `p`): both `true` with probability
$`p \cdot q`. It becomes your lemma `Ber_and`, independence itself.

Compare the masses at `true`; every draw splits into its two ways (`bind_true`). The rule
`push_cast` from *\[0, 1\]* moves the arrows inward: `↑(p * q)` becomes `↑p * ↑q`.
:::

:::proofde
Dein Schaltplan, von oben nach unten gelesen, ist ein `do_rand`-Block: `let x ← Ber p` zieht aus
`Ber p` und nennt das Ergebnis `x`, und `dirac` am Ende ist das Ergebnis. Jedes `←` ist eine neue
Ziehung, unabhängig von den anderen. Beweise es für `Ber p` und `Ber q` (auf dem Spielfeld waren
beide `p`): beide `true` mit Wahrscheinlichkeit $`p \cdot q`. Es wird dein Lemma `Ber_and`, die
Unabhängigkeit selbst.

Vergleiche die Massen bei `true`; jeder Zug teilt sich in seine zwei Wege (`bind_true`). Die Regel
`push_cast` aus *\[0, 1\]* schiebt die Pfeile nach innen: aus `↑(p * q)` wird `↑p * ↑q`.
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

::::circuit (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p(1-p) false:p^2+(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac ((x || y) && !(x && y))) {true} = (2 * ↑p * ↑(σ p) : ℝ≥0∞)") (play := "a=or; b=and; c=not; d=and; x>a.0; y>a.1; x>b.0; y>b.1; b>c.0; a>d.0; c>d.1; d>out") (uses := "bind_true, Ber_true, Ber_false, Ber_total, ring, rw, simp, simp_rw")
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
