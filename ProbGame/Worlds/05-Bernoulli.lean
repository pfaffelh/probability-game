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
$`1 - p` at `false`. Here: its masses, and what moves do with it. In Lean (Mathlib):
:::

:::de
Jede Verteilung auf `Bool` ist eine Bernoulli-Verteilung: `Ber p` hat Masse $`p` bei `true` und
$`1 - p` bei `false`. Hier: ihre Massen, und was Züge mit ihr machen. In Lean (Mathlib):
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
