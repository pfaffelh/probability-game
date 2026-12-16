import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Discrete" =>

%%%
htmlSplit := .never
number := false
%%%

::::hint (anchor := "intro")
:::en
A distribution is a measure: `P : Measure α` gives every set `A` of points a mass `P A` in `ℝ≥0∞`,
such that the mass of the total space is `1`. **Masses are numbers in `ℝ≥0∞`**, and we practised
working with them in the last world. A discrete distribution is fixed by its masses at the points:
`Discrete w` has mass `w a` at each point `a`.

Note the important distinction (between set and type theory): the set consisting of all terms of
type `α` is called `Set.univ : Set α` (and not `α` itself). In Lean (Mathlib):
:::

:::de
Eine Verteilung ist ein Maß: `P : Measure α` gibt jeder Menge `A` von Punkten eine Masse `P A` in
`ℝ≥0∞`, so dass der ganze Raum die Masse `1` hat. **Massen sind Zahlen in `ℝ≥0∞`**, und mit ihnen
zu rechnen haben wir in der letzten Welt geübt. Eine diskrete Verteilung ist durch ihre Massen an
den Punkten festgelegt: `Discrete w` hat die Masse `w a` an jedem Punkt `a`.

Beachte den wichtigen Unterschied (zwischen Mengen- und Typentheorie): Die Menge aller Terme vom
Typ `α` heißt `Set.univ : Set α` (und nicht `α` selbst). In Lean (Mathlib):
:::

```
-- for P : Measure α
IsProbabilityMeasure P ↔ P (Set.univ : Set α) = 1

/-- The discrete measure with the masses `w`: mass `w a` at each
point `a` (Mathlib: `discreteMeasure w id`). -/
def Discrete (w : α → ℝ≥0∞) : Measure α :=
  ∑' a, w a • dirac a

IsProbabilityMeasure (Discrete w) ↔ ∑' a, w a = 1
```
::::


:::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] : P {true} + P {false} = 1") (lemma := "mass_total") (new := "prob_iff") (uses := "prob_iff, Fintype.sum_bool, exact, rw")
:::en
*What a distribution is.*
:::

:::de
*Was eine Verteilung ist.*
:::

::::hint (anchor := "word:Measure Bool")
:::en
`P : Measure Bool` is a distribution on `Bool`: a mass in $`[0, \infty]` at each point,
`P {true}` and `P {false}`.
:::

:::de
`P : Measure Bool` ist eine Verteilung auf `Bool`: eine Masse in $`[0, \infty]` an jedem
Punkt, `P {true}` und `P {false}`.
:::
::::

::::hint (anchor := "word:P {true}")
:::en
`P {true}` is `P` applied to `{true}`: applying needs no brackets. Here `{true}` is a set, the set
with the one point `true`.
:::

:::de
`P {true}` ist `P` angewandt auf `{true}`: Anwenden braucht keine Klammern. Hier ist `{true}` eine
Menge, die Menge mit dem einen Punkt `true`.
:::
::::

::::hint (anchor := "word:hP : IsProbabilityMeasure P")
:::en
Square brackets `[ ]` hold an assumption that Lean looks up by itself (round ones `( )` what you
give). In this game each of them has a name: here `hP`, and `hP` says that `P` is a distribution.
`rw [ … ] at hP` rewrites `hP` instead of the goal.
:::

:::de
Eckige Klammern `[ ]` enthalten eine Annahme, die Lean selbst nachschlägt (runde `( )` das, was du
angibst). In diesem Spiel hat jede einen Namen: Hier heißt sie `hP`, und `hP` sagt, dass `P` eine
Verteilung ist. `rw [ … ] at hP` schreibt `hP` um statt des Ziels.
:::
::::

::::hint (anchor := "item:prob_iff")
:::en
`A ↔ B`: `A` holds exactly when `B` holds. `rw` rewrites with `↔` as with `=`.
:::

:::de
`A ↔ B`: `A` gilt genau dann, wenn `B` gilt. `rw` schreibt mit `↔` um wie mit `=`.
:::
::::

:::solution
```
rw [prob_iff, Fintype.sum_bool] at hP
exact hP
```
:::
:::solution
```
rw [prob_iff] at hP
rw [Fintype.sum_bool] at hP
exact hP
```
:::
:::::


:::::quiz (tactic := "exact mass_total _") (statements := "(P : Measure Bool) [hP : IsProbabilityMeasure P] : P {true} + P {false} = 1 ;; (P : Measure Bool) [hP : IsProbabilityMeasure P] : P {false} + P {true} = 1 ;; (P : Measure Bool) [hP : IsProbabilityMeasure P] : 1 = P {true} + P {false} ;; (Q : Measure Bool) [hQ : IsProbabilityMeasure Q] : Q {true} + Q {false} = 1 ;; (P Q : Measure Bool) [hP : IsProbabilityMeasure P] [hQ : IsProbabilityMeasure Q] : P {true} + Q {false} = 1") (answer := "1, 4") (context := "Lean/Rules.lean")

::::hint (anchor := "solved")
:::en
`exact` does not turn round: `P {false} + P {true}` and `1 = …` are not the form of `mass_total`. The
blank `_` takes any distribution, `Q` too, but one and the same at `true` and at `false`:
`P {true} + Q {false}` is not of its form.
:::

:::de
`exact` dreht nichts um: `P {false} + P {true}` und `1 = …` haben nicht die Form von `mass_total`. Die
Leerstelle `_` nimmt jede Verteilung, auch `Q`, aber bei `true` und bei `false` dieselbe:
`P {true} + Q {false}` hat nicht ihre Form.
:::
::::
:::::

:::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1") (lemma := "mass_le_one") (uses := "mass_total, add_comm, le_self_add, add_assoc, add_zero, zero_add, prob_iff, Fintype.sum_bool, <;>, cases, exact, rw")
:::en
*At most one.*
:::

:::de
*Höchstens eins.*
:::
:::solution
```
rw [← mass_total P]
cases b
rw [add_comm]
exact le_self_add
exact le_self_add
```
:::
:::solution
```
cases b
rw [← mass_total P, add_comm]
exact le_self_add
rw [← mass_total P]
exact le_self_add
```
:::
:::solution
```
cases b <;> rw [← mass_total P]
rw [add_comm]
exact le_self_add
exact le_self_add
```
:::
:::::

:::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P {b} ≠ ⟦∞ ‖ 0, 1, ∞, b⟧") (lemma := "mass_ne_top") (uses := "ne_top_of_le_ne_top, ENNReal.one_ne_top, mass_le_one, ne_top_of_le_one, mass_total, top_add, add_top, prob_iff, apply, exact")
:::en
*Finite.*
:::

:::de
*Endlich.*
:::
:::solution
```
apply ne_top_of_le_ne_top ENNReal.one_ne_top
exact mass_le_one P b
```
:::
:::solution
```
exact ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one P b)
```
:::
:::solution
```
apply ne_top_of_le_ne_top ENNReal.one_ne_top
apply mass_le_one
```
:::
:::solution
```
apply ne_top_of_le_one
exact mass_le_one P b
```
:::
:::::

::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P {b} = ⟦1 - P {!b} ‖ 1 - P {!b}, P {!b} - 1, 1 - P {b}, !b⟧") (lemma := "mass_not") (uses := "Bool.not_false, mass_total, ENNReal.add_sub_cancel_left, mass_ne_top, Bool.not_true, add_comm, ENNReal.add_sub_cancel_right, ne_top_of_le_one, mass_le_one, add_assoc, top_add, add_top, ne_top_of_le_ne_top, ENNReal.one_ne_top, apply, cases, exact, rw")
:::en
*The rest of the mass.*
:::

:::de
*Der Rest der Masse.*
:::
:::solution
```
cases b
rw [Bool.not_false, ← mass_total P]
rw [ENNReal.add_sub_cancel_left mass_ne_top]
rw [Bool.not_true, ← mass_total P]
rw [add_comm]
rw [ENNReal.add_sub_cancel_left mass_ne_top]
```
:::
:::solution
```
rw [← mass_total P]
cases b
rw [Bool.not_false, ENNReal.add_sub_cancel_left mass_ne_top]
rw [Bool.not_true, add_comm, ENNReal.add_sub_cancel_left mass_ne_top]
```
:::
:::solution
```
cases b
rw [Bool.not_false]
rw [← mass_total P]
rw [ENNReal.add_sub_cancel_left]
exact mass_ne_top
rw [Bool.not_true]
rw [← mass_total P]
rw [add_comm]
rw [ENNReal.add_sub_cancel_left]
exact mass_ne_top
```
:::
:::solution
```
cases b
rw [Bool.not_false, ← mass_total P, ENNReal.add_sub_cancel_left mass_ne_top]
rw [Bool.not_true, ← mass_total P, ENNReal.add_sub_cancel_right mass_ne_top]
```
:::
:::solution
```
cases b
rw [Bool.not_false, ← mass_total P, ENNReal.add_sub_cancel_left]
apply ne_top_of_le_one
apply mass_le_one
rw [Bool.not_true, ← mass_total P, ENNReal.add_sub_cancel_right]
apply ne_top_of_le_one
apply mass_le_one
```
:::
::::

::::leanonly (proof := "(P Q : Measure Bool) [hP : IsProbabilityMeasure P] [hQ : IsProbabilityMeasure Q] (h : P {true} = Q {⟦true ‖ true, false, 1, h⟧}) : P = Q") (lemma := "bool_ext") (new := "ext") (uses := "mass_not, Bool.not_false, Bool.not_true, mass_total, mass_ne_top, Bool.not_and, Bool.and_not_self, cases, exact, ext, rw, +ENNReal.add_sub_cancel_left, +ENNReal.add_sub_cancel_right")
:::en
*One bar is enough.*
:::

:::de
*Eine Säule reicht.*
:::

:::solution
```
ext x
cases x
rw [mass_not P false, mass_not Q false, Bool.not_false, h]
exact h
```
:::
:::solution
```
ext x
cases x
rw [mass_not P false, mass_not Q false, Bool.not_false, h]
rw [h]
```
:::
::::

:::::leanonly (proof := "(b : Bool) : dirac b {true} = (bif b then ⟦1 ‖ 0, 1, ∞, true⟧ else ⟦0 ‖ 0, 1, ∞, true⟧) ∧ dirac b {false} = (bif b then ⟦0 ‖ 0, 1, ∞, true⟧ else ⟦1 ‖ 0, 1, ∞, true⟧)") (new := "dirac_apply") (lemma := "dirac_true, dirac_false") (uses := "dirac_apply, beq_true, beq_false, bool_ext, mass_not, beq_self_eq_true, Bool.true_beq, <;>, cases, constructor, rfl, rw")
::::hint (anchor := "statement")
:::en
`dirac b` describes an experiment with a sure outcome: it always shows `b`. Its distribution,
`dirac b : Measure Bool`, puts mass `1` on `b` and `0` on the other point.
:::

:::de
`dirac b` beschreibt ein Experiment mit sicherem Ausgang: Es zeigt immer `b`. Seine Verteilung,
`dirac b : Measure Bool`, legt Masse `1` auf `b` und `0` auf den anderen Punkt.
:::
::::

::::hint (anchor := "item:dirac_apply")
:::en
`rw [dirac_apply]` writes the mass of `dirac b` at `true` as `bif b == true then 1 else 0`.
:::

:::de
`rw [dirac_apply]` schreibt die Masse von `dirac b` bei `true` als `bif b == true then 1 else 0`.
:::
::::

:::en
*Surely `b`.*
:::

:::de
*Sicher `b`.*
:::

:::solution
```
constructor
rw [dirac_apply, beq_true]
rw [dirac_apply]
cases b <;> rfl
```
:::
:::solution
```
constructor
rw [dirac_apply, beq_true]
rw [dirac_apply, beq_false]
cases b <;> rfl
```
:::
:::solution
```
rw [dirac_apply, dirac_apply]
cases b <;> constructor <;> rfl
```
:::
:::::

:::::leanonly (proof := "(b : Bool) : dirac b {b} = 1") (lemma := "dirac_self") (uses := "dirac_apply, beq_self_eq_true, Bool.cond_true, dirac_false, dirac_true, Bool.cond_false, beq_true, Bool.true_beq, beq_false, bool_ext, cases, rfl, rw")
:::hint (anchor := "none")
:::

::::hint (anchor := "statement")
:::en
A point mass has mass one at its point.
:::

:::de
Eine Punktmasse hat an ihrem Punkt die Masse eins.
:::
::::

:::en
*At its point.*
:::

:::de
*An ihrem Punkt.*
:::

:::solution
```
rw [dirac_apply, beq_self_eq_true, Bool.cond_true]
```
:::
:::solution
```
rw [dirac_apply, beq_self_eq_true]
rfl
```
:::
:::solution
```
cases b
rw [dirac_false]
rfl
rw [dirac_true]
rfl
```
:::
:::::

:::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then ⟦P {true} ‖ P {true}, P {false}, P {b}, f true⟧ else 0) + (bif f false == b then ⟦P {false} ‖ P {true}, P {false}, P {b}, f false⟧ else 0)") (new := "map_apply, sum_with") (lemma := "map_bool") (board := "maps") (uses := "map_apply, sum_with, Fintype.sum_bool, dirac_self, dirac_true, dirac_false, dirac_apply, rw")
::::hint (anchor := "statement")
:::en
For a probability measure `P` and a map `f`, `P.map f` describes: draw a random variable `x` from
`P` and apply `f`. The result `f x` is a random variable, and its distribution is called `P.map f`
(the image measure). The dot is short: `P.map f` is `Measure.map f P`.
:::

:::de
Für ein Wahrscheinlichkeitsmaß `P` und eine Abbildung `f` beschreibt `P.map f`: Ziehe eine
Zufallsvariable `x` aus `P` und wende `f` an. Das Ergebnis `f x` ist eine Zufallsvariable, und ihre
Verteilung heißt `P.map f` (das Bildmaß). Der Punkt kürzt ab: `P.map f` ist `Measure.map f P`.
:::
::::

:::en
*Where the mass goes.*
:::

:::de
*Wohin die Masse geht.*
:::

:::solution
```
rw [map_apply, sum_with, Fintype.sum_bool]
```
:::
:::solution
```
rw [map_apply]
rw [sum_with]
rw [Fintype.sum_bool]
```
:::
:::::

:::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] : P.map (fun x => x) = ⟦P ‖ P, P.map not, P {true}, not⟧") (lemma := "map_id") (uses := "bool_ext, map_bool, beq_true, Bool.cond_true, Bool.cond_false, add_zero, Bool.true_beq, Bool.false_beq, Bool.not_false, zero_add, Bool.not_true, add_comm, map_apply, sum_with, Fintype.sum_bool, beq_false, add_assoc, dirac_self, Bool.not_and, beq_self_eq_true, Bool.cond_not, apply, cases, ext, rw")
:::en
*Doing nothing.*
:::

:::de
*Nichts tun.*
:::

::::hint (anchor := "word:fun x => x")
:::en
`fun x => x` is a function: it takes `x` and gives `x`, so it leaves every point where it is. The
`x` is a bound name: `fun y => y` is the same function.
:::

:::de
`fun x => x` ist eine Funktion: Sie nimmt `x` und gibt `x`, lässt also jeden Punkt, wo er ist. Das
`x` ist ein gebundener Name: `fun y => y` ist dieselbe Funktion.
:::
::::

:::solution
```
apply bool_ext
rw [map_bool, beq_true, beq_true, Bool.cond_true, Bool.cond_false, add_zero]
```
:::
:::solution
```
apply bool_ext
rw [map_bool, beq_true, beq_true]
rw [Bool.cond_true, Bool.cond_false]
rw [add_zero]
```
:::
:::solution
```
ext b
rw [map_bool, Bool.true_beq, Bool.false_beq]
cases b
rw [Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
rw [Bool.not_true, Bool.cond_true, Bool.cond_false, add_comm, zero_add]
```
:::
:::solution
```
apply bool_ext
rw [map_apply, sum_with, Fintype.sum_bool, beq_true, beq_true, Bool.cond_true, Bool.cond_false, add_zero]
```
:::
:::::

::::leanonly (proof := "(P : Measure Bool) : P.map (fun x => !(!x)) = ⟦P ‖ P, P.map not, P {true}, not⟧") (new := "simp_rw") (uses := "Bool.not_not, map_id, map_apply, map_bool, Bool.not_and, Bool.not_true, rw, simp_rw")
:::en
*Turned over twice, in one move.*
:::

:::de
*Zweimal umgedreht, in einem Zug.*
:::

:::solution
```
simp_rw [Bool.not_not, map_id]
```
:::
:::solution
```
simp_rw [Bool.not_not]
rw [map_id]
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) (b : Bool) : ((bif (b == b) then P {!(!true)} + P {false} * 0 else 1) + (bif !true then P {true} else P {false}) * 1) + dirac true {false} = P {true} + P {false}") (new := "simp") (uses := "beq_self_eq_true, Bool.cond_true, Bool.not_not, mul_zero, add_zero, Bool.not_true, Bool.cond_false, mul_one, dirac_false, zero_mul, zero_add, Bool.not_false, one_mul, dirac_true, Bool.not_and, map_id, map_bool, dirac_self, rw, simp")
::::hint (anchor := "item:simp")
:::en
`simp`: the simplifier, with all rules marked simp. `simp [h]` takes your rule `h` as well.
:::

:::de
`simp`: der Simplifier, mit allen Regeln, die simp tragen. `simp [h]` nimmt deine Regel `h` dazu.
:::
::::

:::en
*The simplifier.*
:::

:::de
*Der Simplifier.*
:::
:::solution
```
simp
```
:::
:::solution
```
rw [beq_self_eq_true, Bool.cond_true, Bool.not_not, mul_zero, add_zero]
rw [Bool.not_true, Bool.cond_false, mul_one]
rw [dirac_false, Bool.cond_true, add_zero]
```
:::
:::::

::::leanonly (proof := "(P : Measure Bool) : (P.map not) {true} = ⟦P {false} ‖ P {true}, P {false}, false, P⟧") (lemma := "map_not_true") (uses := "map_bool, beq_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, beq_false, add_zero, map_id, Bool.not_and, beq_self_eq_true, Bool.not_not, rw")
:::en
*Where does the mass go?*
:::

:::de
*Wohin geht die Masse?*
:::

:::solution
```
rw [map_bool, beq_true, beq_true]
rw [Bool.not_true, Bool.not_false]
rw [Bool.cond_false, Bool.cond_true, zero_add]
```
:::
:::solution
```
rw [map_bool, beq_true, beq_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
```
:::
:::solution
```
rw [map_bool, beq_true, beq_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
```
:::
::::

:::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : (dirac b).map f = ⟦dirac (f b) ‖ dirac b, dirac (f b), dirac (f (f b)), f b⟧") (lemma := "map_dirac") (uses := "bool_ext, map_bool, beq_true, dirac_true, dirac_false, Bool.cond_false, Bool.cond_self, zero_add, Bool.cond_true, add_comm, add_zero, beq_false, add_assoc, map_id, beq_self_eq_true, map_not_true, map_apply, <;>, apply, cases, rw, simp")
:::en
*A sure thing, moved.*
:::

:::de
*Eine sichere Sache, bewegt.*
:::

:::solution
```
apply bool_ext
rw [map_bool, beq_true, beq_true, dirac_true, dirac_true, dirac_false]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_self, add_comm, zero_add]
```
:::
:::solution
```
cases b
apply bool_ext
rw [map_bool, beq_true, beq_true, dirac_true, dirac_false, dirac_true, Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
apply bool_ext
rw [map_bool, beq_true, beq_true, dirac_true, dirac_false, dirac_true, Bool.cond_true, Bool.cond_true, Bool.cond_self, add_comm, zero_add]
```
:::
:::solution
```
apply bool_ext
rw [map_bool, beq_true, beq_true, dirac_true, dirac_true, dirac_false]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_self, add_zero]
```
:::
:::solution
```
apply bool_ext
cases b <;> simp [map_bool]
```
:::
:::::

::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = ⟦dirac b ‖ dirac b, P, dirac true, b⟧") (lemma := "map_const") (uses := "bool_ext, map_bool, beq_true, dirac_true, Bool.cond_false, zero_add, Bool.cond_true, mass_total, beq_false, dirac_false, add_zero, map_not_true, map_id, map_apply, add_comm, <;>, apply, cases, ext, rw, simp")
:::en
*Always the same.*
:::

:::de
*Immer dasselbe.*
:::
:::solution
```
apply bool_ext
rw [map_bool, beq_true, dirac_true]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, mass_total]
```
:::
:::solution
```
apply bool_ext
rw [map_bool, beq_true, dirac_true]
cases b <;> simp [mass_total]
```
:::
:::solution
```
ext c
cases b <;> cases c <;> simp [map_bool, mass_total]
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map ⟦fun x => g (f x) ‖ fun x => g (f x), fun x => f (g x), g, P⟧") (lemma := "map_map") (uses := "bool_ext, map_bool, add_comm, add_assoc, map_not_true, map_id, map_apply, add_zero, <;>, apply, cases, ext, rw, simp")
:::en
*Two moves are one.*
:::

:::de
*Zwei Züge sind einer.*
:::
:::solution
```
apply bool_ext
rw [map_bool, map_bool, map_bool, map_bool]
cases f true <;> cases f false <;> cases g true <;> cases g false <;> simp [add_comm]
```
:::
:::solution
```
ext b
rw [map_bool, map_bool, map_bool, map_bool]
cases f true <;> cases f false <;> cases g true <;> cases g false <;> cases b <;> simp [add_comm]
```
:::
:::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:p^2 false:1-p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(P : Measure Bool) (κ : Bool → Measure Bool) : (do_draw let x ← P; κ x) = P.bind κ") (play := "y.T=p; y.F=0") (uses := "map_map, map_const, map_not_true, map_id, rfl")
:::en
*Two steps: `bind`.*
:::

:::de
*Zwei Schritte: `bind`.*
:::

::::hint (anchor := "input")
:::en
*A two-step experiment.* For probability measures `P`, `κ true` and `κ false`, this describes a
two-step experiment: first, draw a random variable from `P`. If it shows `true`, draw a second
random variable from `κ true`; if it shows `false`, draw it from `κ false`. The result is a random
variable, and its distribution is called `P.bind κ`, or `do_draw let x ← P; κ x`. On the board, `P`
has mass $`p` at `true`, and the second trial waits for the first: at `T` the trial for `true`, at
`F` the one for `false`.
:::

:::de
*Ein zweistufiges Experiment.* Für Wahrscheinlichkeitsmaße `P`, `κ true` und `κ false` beschreibt
das ein zweistufiges Experiment: Zuerst ziehst du eine Zufallsvariable aus `P`. Zeigt sie `true`,
ziehst du eine zweite Zufallsvariable aus `κ true`; zeigt sie `false`, aus `κ false`. Das Ergebnis
ist eine Zufallsvariable, und ihre Verteilung heißt `P.bind κ`, oder `do_draw let x ← P; κ x`. Auf
dem Spielfeld hat `P` die Masse $`p` bei `true`, und der zweite Versuch wartet auf den ersten: bei
`T` der Versuch für `true`, bei `F` der für `false`.
:::
::::

::::hint (anchor := "word:do_draw")
:::en
In Lean: picking a random `X : Bool` from `P : Measure Bool` and then picking `Y` from
`κ X : Measure Bool` is written as `P.bind κ`, but note that this describes only the distribution
of `Y`, not `Y` itself. In Lean, `P.bind κ` equals `do_draw let x ← P; κ x`, so the latter is a
distribution, too. This is just another notation, but the `do_draw` notation is much easier to
read, which is why we will use it in later levels.
:::

:::de
In Lean: Eine zufällige `X : Bool` aus `P : Measure Bool` ziehen und dann `Y` aus
`κ X : Measure Bool` ziehen, das schreibt man `P.bind κ`; beachte aber, dass das nur die Verteilung
von `Y` beschreibt, nicht `Y` selbst. In Lean ist `P.bind κ` gleich `do_draw let x ← P; κ x`, also
ist auch Letzteres eine Verteilung. Das ist nur eine andere Schreibweise, aber die
`do_draw`-Schreibweise ist viel leichter zu lesen, darum benutzen wir sie in späteren Leveln.
:::
::::

:::solution
```
rfl
```
:::
:::::

:::::leanonly (proof := "(P : Measure Bool) (κ : Bool → Measure Bool) : (do_draw let x ← P; κ x) {true} = P {true} * κ true {true} + P {false} * κ false {true}") (new := "bind_apply") (lemma := "bind_true") (board := "bind") (uses := "bind_apply, Fintype.sum_bool, map_map, map_const, map_not_true, map_id, exact, rw, simp_rw")
::::hint (anchor := "statement")
:::en
A two-stage experiment: first a draw from `P`, with mass $`p` at `true`. If it
shows `true`,
a second trial is drawn, the one at `T`; if it shows `false`, the one at `F`. What is the
probability that the second trial shows `true`?
:::

:::de
Ein zweistufiges Experiment: zuerst ein Zug aus `P`, mit Masse $`p` bei `true`. Zeigt er
`true`, wird ein zweiter Versuch gezogen, der bei `T`; zeigt er `false`, der bei `F`. Wie groß ist
die Wahrscheinlichkeit, dass der zweite Versuch `true` zeigt?
:::
::::

:::en
*Two ways to true.*
:::

:::de
*Zwei Wege zu true.*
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
:::::

::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] : (do_draw let x ← P; dirac x) = ⟦P ‖ P, dirac true, P.map not⟧") (lemma := "bind_dirac") (uses := "bool_ext, bind_true, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, bind_apply, Fintype.sum_bool, dirac_false, one_mul, zero_mul, zero_add, map_map, dirac_self, dirac_apply, add_comm, <;>, apply, cases, ext, rw, simp, +Fintype.sum_bool")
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
:::solution
```
ext c
rw [bind_apply, Fintype.sum_bool]
cases c <;> simp
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (f : Bool → Bool) : (do_draw let x ← P; ⟦dirac (f x) ‖ dirac (f x), dirac x, P.map f⟧) = P.map f") (lemma := "bind_dirac_eq_map") (uses := "bool_ext, map_bool, beq_true, bind_true, dirac_true, Bool.cond_false, mul_zero, add_zero, Bool.cond_true, mul_one, zero_add, bind_apply, Fintype.sum_bool, dirac_apply, beq_false, dirac_false, zero_mul, one_mul, map_map, dirac_self, add_comm, bind_dirac, <;>, apply, cases, ext, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

::::hint (anchor := "statement")
:::en
A move `P.map f` is a `do_draw` block: draw `x` from `P`, then `f x` for sure.
:::

:::de
Ein Zug `P.map f` ist ein `do_draw`-Block: `x` aus `P` ziehen, dann sicher `f x`.
:::
::::

:::en
*A move is a `do_draw` block.*
:::

:::de
*Ein Zug ist ein `do_draw`-Block.*
:::

:::solution
```
apply bool_ext
rw [map_bool, beq_true, beq_true, bind_true, dirac_true, dirac_true]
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
rw [map_bool, beq_true, beq_true, bind_true]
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
simp [map_bool, bind_true]
cases f true <;> cases f false <;> simp
```
:::
:::::

::::leanonly (proof := "(a b : ℝ≥0∞) : a * b + b * a = 2 * a * b") (new := "ring") (uses := "bind_dirac_eq_map, bind_dirac, bind_apply, bind_true, ring")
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

:::::leanonly (proof := "(b : Bool) (κ : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] : (do_draw let x ← dirac b; κ x) = ⟦κ b ‖ κ b, κ true, dirac b⟧") (lemma := "dirac_bind") (uses := "bool_ext, bind_true, dirac_true, dirac_false, Bool.cond_false, zero_mul, one_mul, zero_add, Bool.cond_true, add_zero, bind_apply, Fintype.sum_bool, mul_zero, mul_one, bind_dirac_eq_map, bind_dirac, dirac_self, dirac_apply, <;>, apply, cases, ext, rw, simp")
::::hint (anchor := "word:IsProbabilityMeasure")
:::en
`hκ : ∀ x, IsProbabilityMeasure (κ x)` says that every `κ x` is a distribution: `bool_ext` needs that.
:::

:::de
`hκ : ∀ x, IsProbabilityMeasure (κ x)` sagt, dass jedes `κ x` eine Verteilung ist: `bool_ext` braucht das.
:::
::::

::::hint (anchor := "statement")
:::en
Drawing from the point mass `dirac b` gives `b`, for sure: the draw can be left out.
:::

:::de
Aus der Punktmasse `dirac b` ziehen gibt sicher `b`: Die Ziehung kann weg.
:::
::::

:::en
*A sure draw.*
:::

:::de
*Eine sichere Ziehung.*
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
:::::

:::::circuit (height := "560") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:p-p^2 false:1-p+p^2") (start := "a=not@240,140; x>a.0; a>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (f : Bool → Bool) (κ : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] : (do_draw let x ← P.map f; κ x) = (do_draw let x ← P; ⟦κ (f x) ‖ κ (f x), κ x, (κ x).map f⟧)") (play := "y.T=p; y.F=0") (lemma := "bind_map") (uses := "bool_ext, bind_true, map_bool, bind_apply, Fintype.sum_bool, bind_dirac_eq_map, bind_dirac, dirac_bind, map_map, <;>, apply, cases, ext, ring, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

:::en
*A move before a draw.*
:::

:::de
*Ein Zug vor dem Ziehen.*
:::

:::solution
```
apply bool_ext
rw [bind_true, bind_true, map_bool, map_bool]
cases f true <;> cases f false <;> simp <;> ring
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
:::::

:::::circuit (height := "560") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:1-p^2 false:p^2") (start := "a=not@240,310; x>y.0; y>a.0; a>out") (context := "Lean/Rules.lean") (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (κ : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] (f : Bool → Bool) : (do_draw let x ← P; κ x).map f = (do_draw let x ← P; ⟦(κ x).map f ‖ (κ x).map f, κ (f x), κ x⟧)") (play := "y.T=p; y.F=0") (lemma := "map_bind") (uses := "bool_ext, map_bool, bind_true, bind_apply, Fintype.sum_bool, bind_dirac_eq_map, bind_dirac, map_map, bind_map, <;>, apply, cases, ext, ring, rw, simp, simp_rw")
::::hint (anchor := "none")
::::

:::en
*A move after a draw.*
:::

:::de
*Ein Zug nach dem Ziehen.*
:::

:::solution
```
apply bool_ext
rw [map_bool, bind_true]
simp_rw [bind_apply, Fintype.sum_bool, map_bool]
cases f true <;> cases f false <;> simp <;> ring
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
:::::
::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bool true:p(1-p+p^2) false:(1-p)(1+p^2)") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(P : Measure Bool) [hP : IsProbabilityMeasure P] (κ η : Bool → Measure Bool) [hκ : ∀ x, IsProbabilityMeasure (κ x)] [hη : ∀ x, IsProbabilityMeasure (η x)] : (do_draw let y ← (do_draw let x ← P; κ x); η y) = (do_draw let x ← P; let y ← κ x; ⟦η y ‖ η y, η x, κ y⟧)") (play := "y.T=p; y.F=1; z.T=p; z.F=0") (lemma := "bind_bind") (uses := "bool_ext, bind_apply, Fintype.sum_bool, bind_true, bind_map, bind_dirac_eq_map, bind_dirac, map_bind, apply, ext, ring, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*Boss: a `do_draw` block in a `do_draw` block.* A two-stage experiment and then one stage more: that is one
three-stage experiment.
:::

:::de
*Endgegner: Ein `do_draw`-Block in einem `do_draw`-Block.* Ein zweistufiges Experiment und danach noch eine Stufe: Das ist
ein dreistufiges Experiment.
:::

:::solution
```
apply bool_ext
simp_rw [bind_apply, Fintype.sum_bool]
ring
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp_rw [bind_apply, Fintype.sum_bool]
ring
```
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

