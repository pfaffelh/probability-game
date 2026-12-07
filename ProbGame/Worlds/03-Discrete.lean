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
A distribution is a measure: `P : Measure α` gives every set `A` of points a mass `P A` in
`ℝ≥0∞`. On `Bool` it is fixed by its masses at the points, `P {true}` and `P {false}`: it is the
discrete measure `Discrete w` with these masses `w`. With `[IsProbabilityMeasure P]` the whole mass
is one. Moves `P.map f` carry the masses along. Several trials, one after the other: for
`f : α → Measure β`, `do_rand let x ← P; f x` draws `x` from `P`, then gives `f x`. In Lean (Mathlib):
:::

:::de
Eine Verteilung ist ein Maß: `P : Measure α` gibt jeder Menge `A` von Punkten eine Masse `P A` in
`ℝ≥0∞`. Auf `Bool` ist es durch seine Massen an den Punkten festgelegt, `P {true}` und `P {false}`:
Es ist das diskrete Maß `Discrete w` mit diesen Massen `w`. Mit `[IsProbabilityMeasure P]` ist die
ganze Masse eins. Züge `P.map f` nehmen die Massen mit. Mehrere Versuche nacheinander: Für
`f : α → Measure β` zieht `do_rand let x ← P; f x` erst `x` aus `P` und gibt dann `f x`. In Lean (Mathlib):
:::

```
-- the masses w a at the points a
Discrete w = ∑ a, w a • dirac a

class IsProbabilityMeasure (P : Measure α) : Prop where
  measure_univ : P Set.univ = 1

def bind (P : Measure α) (f : α → Measure β) : Measure β
-- do_rand let x ← P; f x   is   P.bind f
```
::::


:::::leanonly (proof := "(P : Measure Bool) : IsProbabilityMeasure P ↔ P {true} + P {false} = 1") (lemma := "prob_bool") (new := "prob_iff") (uses := "prob_iff, Fintype.sum_bool, rw")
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

::::hint (anchor := "statement")
:::en
`A ↔ B`: `A` holds exactly when `B` holds. `rw` rewrites with `↔` as with `=`.
:::

:::de
`A ↔ B`: `A` gilt genau dann, wenn `B` gilt. `rw` schreibt mit `↔` um wie mit `=`.
:::
::::

:::solution
```
rw [prob_iff, Fintype.sum_bool]
```
:::
:::solution
```
rw [prob_iff]
rw [Fintype.sum_bool]
```
:::
:::::

:::::leanonly (proof := "(P : Measure Bool) [h : IsProbabilityMeasure P] : P {true} + P {false} = 1") (lemma := "mass_total") (uses := "prob_bool, prob_iff, Fintype.sum_bool, exact, rw")
:::en
*The whole mass.*
:::

:::de
*Die ganze Masse.*
:::

::::hint (anchor := "word:h : IsProbabilityMeasure P")
:::en
Square brackets `[ ]` hold an assumption that Lean looks up by itself (round ones `( )` what you
give). Without a name, `[IsProbabilityMeasure P]`, the goal shows it as `inst✝`. Here it is
named `h`, and `h` says that `P` is a distribution. Unfold it with your lemma `prob_bool` from level 1:
`rw [prob_bool] at h` rewrites `h` instead of the goal, and then `h` is the statement about the two
masses.
:::

:::de
Eckige Klammern `[ ]` enthalten eine Annahme, die Lean selbst nachschlägt (runde `( )` das, was du
angibst). Ohne Namen, `[IsProbabilityMeasure P]`, zeigt das Ziel sie als `inst✝`. Hier heißt sie
`h`, und `h` sagt, dass `P` eine Verteilung ist. Falte es mit deinem Lemma `prob_bool` aus Level 1 auf:
`rw [prob_bool] at h` schreibt `h` um statt des Ziels, und dann ist `h` die Aussage über die beiden
Massen.
:::
::::
:::solution
```
rw [prob_bool] at h
exact h
```
:::
:::solution
```
rw [← prob_bool]
exact h
```
:::
:::::


:::::quiz (tactic := "exact mass_total _") (statements := "(P : Measure Bool) [IsProbabilityMeasure P] : P {true} + P {false} = 1 ;; (P : Measure Bool) [IsProbabilityMeasure P] : P {false} + P {true} = 1 ;; (P : Measure Bool) [IsProbabilityMeasure P] : 1 = P {true} + P {false} ;; (Q : Measure Bool) [IsProbabilityMeasure Q] : Q {true} + Q {false} = 1 ;; (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : P {true} + Q {false} = 1") (answer := "1, 4") (context := "Lean/Rules.lean")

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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1") (lemma := "mass_le_one") (uses := "mass_total, add_comm, le_self_add, add_assoc, prob_bool, add_zero, zero_add, prob_iff, <;>, cases, exact, rw")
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≠ ⟦∞ ‖ 0, 1, ∞, b⟧") (lemma := "mass_ne_top") (uses := "ne_top_of_le_ne_top, ENNReal.one_ne_top, mass_le_one, ne_top_of_le_one, mass_total, top_add, add_top, prob_iff, apply, exact")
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

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = ⟦1 - P {!b} ‖ 1 - P {!b}, P {!b} - 1, 1 - P {b}, !b⟧") (lemma := "mass_not") (uses := "Bool.not_false, mass_total, ENNReal.add_sub_cancel_left, mass_ne_top, Bool.not_true, add_comm, ENNReal.add_sub_cancel_right, ne_top_of_le_one, mass_le_one, add_assoc, top_add, add_top, ne_top_of_le_ne_top, ENNReal.one_ne_top, apply, cases, exact, rw")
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

::::leanonly (proof := "(P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {⟦true ‖ true, false, 1, h⟧}) : P = Q") (lemma := "bool_ext") (new := "ext") (uses := "mass_not, Bool.not_false, Bool.not_true, mass_total, mass_ne_top, Bool.not_and, Bool.and_not_self, cases, exact, ext, rw")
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

::::leanonly (proof := "(b : Bool) : dirac b {b} = 1") (lemma := "dirac_self") (uses := "dirac_apply, beq_self_eq_true, Bool.cond_true, dirac_false, dirac_true, Bool.cond_false, beq_true, Bool.true_beq, beq_false, bool_ext, cases, rfl, rw")
:::en
*At its point.* A point mass has mass one at its point.
:::

:::de
*An ihrem Punkt.* Eine Punktmasse hat an ihrem Punkt die Masse eins.
:::

:::proofen
On `Bool`. The proof with `dirac_apply` works on every type, so what you prove is unlocked as
`dirac_self` for every type (also for numbers).
:::

:::proofde
Auf `Bool`. Der Beweis mit `dirac_apply` geht auf jedem Typ, darum wird, was du beweist, als
`dirac_self` für jeden Typ freigeschaltet (auch für Zahlen).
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
::::

::::leanonly (proof := "(b : Bool) : IsProbabilityMeasure (dirac b)") (lemma := "prob_dirac") (uses := "prob_bool, dirac_true, dirac_false, Bool.cond_false, zero_add, Bool.cond_true, add_zero, dirac_self, dirac_apply, prob_iff, add_comm, add_assoc, cases, rw")
:::en
*Surely a distribution.*
:::

:::de
*Sicher eine Verteilung.*
:::
:::solution
```
rw [prob_bool, dirac_true, dirac_false]
cases b
rw [Bool.cond_false, Bool.cond_false, zero_add]
rw [Bool.cond_true, Bool.cond_true, add_zero]
```
:::
:::solution
```
rw [prob_bool]
cases b
rw [dirac_true, dirac_false, Bool.cond_false, Bool.cond_false, zero_add]
rw [dirac_true, dirac_false, Bool.cond_true, Bool.cond_true, add_zero]
```
:::
:::solution
```
rw [prob_bool]
cases b
rw [dirac_self, dirac_true, Bool.cond_false, zero_add]
rw [dirac_self, dirac_false, Bool.cond_true, add_zero]
```
:::
::::


:::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then ⟦P {true} ‖ P {true}, P {false}, P {b}, f true⟧ else 0) + (bif f false == b then ⟦P {false} ‖ P {true}, P {false}, P {b}, f false⟧ else 0)") (new := "map_apply, sum_with") (lemma := "map_bool") (board := "maps") (uses := "map_apply, sum_with, Fintype.sum_bool, prob_dirac, dirac_self, dirac_apply, dirac_true, rw")
:::en
*Where the mass goes.* For a probability measure `P` and a map `f`, `P.map f` describes: draw a random variable `x` from
`P` and apply `f`. The result `f x` is a random variable, and its distribution is called `P.map f`
(the image measure). The dot is short: `P.map f` is `Measure.map f P`.
:::

:::de
*Wohin die Masse geht.* Für ein Wahrscheinlichkeitsmaß `P` und eine Abbildung `f` beschreibt `P.map f`: Ziehe eine
Zufallsvariable `x` aus `P` und wende `f` an. Das Ergebnis `f x` ist eine Zufallsvariable, und ihre
Verteilung heißt `P.map f` (das Bildmaß). Der Punkt kürzt ab: `P.map f` ist `Measure.map f P`.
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

::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) : (P.map f) {true} = (bif f true then P {true} else 0) + (bif f false then P {false} else 0)") (lemma := "map_true") (uses := "map_bool, beq_true, map_apply, sum_with, Fintype.sum_bool, beq_false, prob_dirac, beq_self_eq_true, Bool.true_beq, Bool.false_beq, <;>, cases, rfl, rw")
:::en
*The mass at true after a move.*
:::

:::de
*Die Masse bei true nach einem Zug.*
:::
:::solution
```
rw [map_bool]
rw [beq_true, beq_true]
```
:::
:::solution
```
rw [map_apply, sum_with, Fintype.sum_bool, beq_true, beq_true]
```
:::
:::solution
```
rw [map_bool]
cases f true <;> cases f false <;> rfl
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : P.map (fun x => x) = ⟦P ‖ P, P.map not, P {true}, not⟧") (lemma := "map_id") (uses := "bool_ext, map_true, Bool.cond_true, Bool.cond_false, add_zero, map_bool, Bool.true_beq, Bool.false_beq, Bool.not_false, zero_add, Bool.not_true, add_comm, add_assoc, map_apply, beq_self_eq_true, beq_true, beq_false, apply, cases, ext, rw")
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

::::hint (anchor := "item:bool_ext")
:::en
One bar is enough (`bool_ext`): compare the masses at `true`, with `map_true`. You prove it on
`Bool`; it holds for every type, and it is unlocked as `map_id` in this general form.
:::

:::de
Eine Säule genügt (`bool_ext`): Vergleiche die Massen bei `true`, mit `map_true`. Du beweist es auf
`Bool`; es gilt für jeden Typ und wird in dieser allgemeinen Form als `map_id` freigeschaltet.
:::
::::
:::solution
```
apply bool_ext
rw [map_true, Bool.cond_true, Bool.cond_false, add_zero]
```
:::
:::solution
```
apply bool_ext
rw [map_true]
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
:::::

::::leanonly (proof := "(P : Measure Bool) : P.map (fun x => !(!x)) = ⟦P ‖ P, P.map not, P {true}, not⟧") (new := "simp_rw") (uses := "Bool.not_not, map_id, map_true, map_apply, map_bool, Bool.not_true, rw, simp_rw")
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

:::::leanonly (proof := "(P : Measure Bool) (b : Bool) : ((bif (b == b) then P {!(!true)} + P {false} * 0 else 1) + (bif !true then P {true} else P {false}) * 1) + dirac true {false} = P {true} + P {false}") (new := "simp") (uses := "beq_self_eq_true, Bool.cond_true, Bool.not_not, mul_zero, add_zero, Bool.not_true, Bool.cond_false, mul_one, dirac_false, zero_mul, zero_add, Bool.not_false, one_mul, dirac_true, map_id, map_true, dirac_self, dirac_apply, rw, simp")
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

:::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) [h : IsProbabilityMeasure P] : IsProbabilityMeasure (P.map f)") (lemma := "prob_map") (uses := "prob_bool, map_true, map_bool, Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, mass_total, Bool.true_beq, add_zero, add_comm, Bool.not_true, add_assoc, map_id, beq_self_eq_true, Bool.not_not, map_apply, <;>, cases, exact, rw, simp, simp_rw")
:::en
*A move keeps the whole mass.* A move `P.map f` only carries the masses of `P` along. Is it a
distribution again?
:::

:::de
*Ein Zug behält die ganze Masse.* Ein Zug `P.map f` trägt die Massen von `P` nur weiter. Ist er
wieder eine Verteilung?
:::

:::solution
```
rw [prob_bool, map_true, map_bool]
cases f true <;> cases f false
simp_rw [Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
exact mass_total P
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, add_zero]
rw [add_comm]
exact mass_total P
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, add_zero]
exact mass_total P
simp_rw [Bool.true_beq, Bool.cond_true, Bool.cond_false, add_zero]
exact mass_total P
```
:::
:::solution
```
rw [prob_bool, map_bool, map_bool]
cases f true <;> cases f false <;> simp [mass_total]
rw [add_comm]
exact mass_total P
```
:::
:::solution
```
rw [prob_bool, map_bool, map_bool]
cases f true <;> cases f false <;> simp [add_comm (P {false}), mass_total]
```
:::
:::solution
```
rw [prob_bool] at h
rw [prob_bool, map_bool, map_bool]
cases f true <;> cases f false <;> simp [add_comm (P {false}), h]
```
:::
:::::


::::leanonly (proof := "(P : Measure Bool) : (P.map not) {true} = ⟦P {false} ‖ P {true}, P {false}, false, P⟧") (lemma := "map_not_true") (uses := "map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, map_bool, beq_true, add_zero, beq_false, map_id, map_apply, add_comm, add_assoc, rw")
:::en
*Where does the mass go?* `not` swaps the two points. The mass at `true` after the move: where
did it come from?
:::

:::de
*Wohin geht die Masse?* `not` vertauscht die beiden Punkte. Die Masse bei `true` nach dem
Zug: Woher kam sie?
:::

:::proofen
Your rule `map_true`, for the move `not`. What you prove is unlocked as `map_not_true`.
:::

:::proofde
Deine Regel `map_true`, für den Zug `not`. Was du beweist, wird als `map_not_true` freigeschaltet.
:::
:::solution
```
rw [map_true]
rw [Bool.not_true, Bool.not_false]
rw [Bool.cond_false, Bool.cond_true, zero_add]
```
:::
:::solution
```
rw [map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
```
:::
:::solution
```
rw [map_bool, beq_true, beq_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
```
:::
::::

:::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : (dirac b).map f = ⟦dirac (f b) ‖ dirac b, dirac (f b), dirac (f (f b)), f b⟧") (lemma := "map_dirac") (uses := "bool_ext, map_true, dirac_true, dirac_false, Bool.cond_false, Bool.cond_self, zero_add, Bool.cond_true, add_comm, add_zero, map_not_true, add_assoc, map_id, map_apply, map_bool, prob_map, <;>, apply, cases, rw, simp")
:::en
*A sure thing, moved.*
:::

:::de
*Eine sichere Sache, bewegt.*
:::

:::solution
```
apply bool_ext
rw [map_true, dirac_true, dirac_true, dirac_false]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_self, add_comm, zero_add]
```
:::
:::solution
```
cases b
apply bool_ext
rw [map_true, dirac_true, dirac_false, dirac_true, Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
apply bool_ext
rw [map_true, dirac_true, dirac_false, dirac_true, Bool.cond_true, Bool.cond_true, Bool.cond_self, add_comm, zero_add]
```
:::
:::solution
```
apply bool_ext
rw [map_true, dirac_true, dirac_true, dirac_false]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_self, add_zero]
```
:::
:::solution
```
apply bool_ext
cases b <;> simp [map_true]
```
:::
:::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = ⟦dirac b ‖ dirac b, P, dirac true, b⟧") (lemma := "map_const") (uses := "bool_ext, map_true, dirac_true, Bool.cond_false, zero_add, Bool.cond_true, mass_total, map_bool, map_not_true, dirac_false, add_zero, map_id, map_apply, add_comm, add_assoc, <;>, apply, cases, ext, rw, simp")
:::en
*Always the same.*
:::

:::de
*Immer dasselbe.*
:::
:::solution
```
apply bool_ext
rw [map_true, dirac_true]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, mass_total]
```
:::
:::solution
```
apply bool_ext
rw [map_true, dirac_true]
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map ⟦fun x => g (f x) ‖ fun x => g (f x), fun x => f (g x), g, P⟧") (lemma := "map_map") (uses := "bool_ext, map_true, map_bool, add_comm, map_not_true, add_assoc, map_id, map_apply, add_zero, zero_add, <;>, apply, cases, ext, rw, simp")
:::en
*Two moves are one.*
:::

:::de
*Zwei Züge sind einer.*
:::
:::solution
```
apply bool_ext
rw [map_true, map_true, map_true, map_bool]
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

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f") (uses := "map_map, map_const, map_not_true, map_id, rfl")
:::en
*Two trials.* Two random experiments, one after the other, that do not depend on each other: first
draw `x` from `P`, then `y` from `Q`; the result is `x && y`. In Lean this experiment is a `do_rand`
block, `do_rand let x ← P; let y ← Q; dirac (x && y)`: each `let … ←` is a draw, and `dirac (…)` at
the end gives the result for sure. Its distribution is a `bind`: `do_rand let x ← P; f x` is
`P.bind f`, where `f` says how to go on after the first draw.
:::

:::de
*Zwei Versuche.* Zwei Zufallsexperimente nacheinander, die nicht voneinander abhängen: Zuerst
ziehst du `x` aus `P`, dann `y` aus `Q`; das Ergebnis ist `x && y`. In Lean ist dieses Experiment ein
`do_rand`-Block, `do_rand let x ← P; let y ← Q; dirac (x && y)`: Jedes `let … ←` ist ein Zug, und
`dirac (…)` am Ende gibt sicher das Ergebnis. Seine Verteilung ist ein `bind`:
`do_rand let x ← P; f x` ist `P.bind f`, wobei `f` sagt, wie es nach dem ersten Zug weitergeht.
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

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true}") (new := "bind_apply") (lemma := "bind_true") (board := "bind") (uses := "bind_apply, Fintype.sum_bool, map_map, map_const, map_not_true, map_id, exact, rw, simp_rw")
:::en
*Two ways to true.* A two-stage experiment: first a draw from `P`, with mass $`p` at `true`. If it
shows `true`,
a second trial is drawn, the one at `T`; if it shows `false`, the one at `F`. What is the
probability that the second trial shows `true`?
:::

:::de
*Zwei Wege zu true.* Ein zweistufiges Experiment: zuerst ein Zug aus `P`, mit Masse $`p` bei `true`. Zeigt er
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

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; dirac x) = ⟦P ‖ P, dirac true, P.map not⟧") (lemma := "bind_dirac") (uses := "bool_ext, bind_true, dirac_true, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, bind_apply, Fintype.sum_bool, dirac_false, one_mul, zero_mul, zero_add, map_map, dirac_self, dirac_apply, add_comm, <;>, apply, cases, ext, rw, simp, +Fintype.sum_bool")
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) : (do_rand let x ← P; ⟦dirac (f x) ‖ dirac (f x), dirac x, P.map f⟧) = P.map f") (lemma := "bind_dirac_eq_map") (uses := "bool_ext, map_true, bind_true, dirac_true, Bool.cond_false, mul_zero, add_zero, Bool.cond_true, mul_one, zero_add, map_bool, bind_apply, Fintype.sum_bool, dirac_apply, map_not_true, dirac_false, zero_mul, one_mul, map_map, dirac_self, add_comm, bind_dirac, <;>, apply, cases, ext, rw, simp, simp_rw")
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : (do_rand let x ← P; dirac (x && x)) = (do_rand let x ← P; dirac ⟦x || x ‖ x || x, !x, x && !x⟧)") (new := "congr") (uses := "Bool.false_and, Bool.false_or, Bool.true_and, Bool.true_or, bool_ext, bind_true, bind_apply, Fintype.sum_bool, bind_dirac, bind_dirac_eq_map, Bool.and_self, map_map, <;>, apply, cases, congr, ext, rfl, rw, simp")
::::hint (anchor := "gap")
:::en
Which result is the same as `x && x`, for every `x`?
:::

:::de
Welches Ergebnis ist dasselbe wie `x && x`, für jedes `x`?
:::
::::

:::en
*The same `P`, two results.*
:::

:::de
*Dasselbe `P`, zwei Ergebnisse.*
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

::::leanonly (proof := "(b : Bool) (f : Bool → Measure Bool) [∀ x, IsProbabilityMeasure (f x)] : (do_rand let x ← dirac b; f x) = ⟦f b ‖ f b, f true, dirac b⟧") (lemma := "dirac_bind") (uses := "bool_ext, bind_true, dirac_true, dirac_false, Bool.cond_false, zero_mul, one_mul, zero_add, Bool.cond_true, add_zero, bind_apply, Fintype.sum_bool, mul_zero, mul_one, bind_dirac_eq_map, bind_dirac, dirac_self, dirac_apply, <;>, apply, cases, ext, rw, simp")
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

::::leanonly (proof := "(P : Measure Bool) (f g : Bool → Measure Bool) : (do_rand let y ← (do_rand let x ← P; f x); g y) = (do_rand let x ← P; let y ← f x; ⟦g y ‖ g y, g x, f y⟧)") (lemma := "bind_bind") (uses := "bind_apply, Fintype.sum_bool, bind_dirac_eq_map, bind_dirac, bind_true, dirac_bind, ext, ring, simp, simp_rw")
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

:::::leanonly (proof := "(P : Measure Bool) (f : Bool → Bool) (g : Bool → Measure Bool) : (do_rand let x ← P.map f; g x) = (do_rand let x ← P; ⟦g (f x) ‖ g (f x), g x, (g x).map f⟧)") (lemma := "bind_map") (uses := "bind_dirac_eq_map, bind_bind, dirac_bind, bind_apply, Fintype.sum_bool, map_bool, bind_dirac, bind_true, map_map, map_const, map_dirac, <;>, cases, ext, ring, rw, simp, simp_rw")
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

:::::leanonly (proof := "(P : Measure Bool) (g : Bool → Measure Bool) (f : Bool → Bool) : (do_rand let x ← P; g x).map f = (do_rand let x ← P; ⟦(g x).map f ‖ (g x).map f, g (f x), g x⟧)") (lemma := "map_bind") (uses := "bind_dirac_eq_map, bind_bind, map_bool, bind_apply, Fintype.sum_bool, bind_dirac, bind_true, map_map, map_const, <;>, cases, ext, ring, rw, simp, simp_rw")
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
*Boss: a move after a draw.*
:::

:::de
*Endgegner: Ein Zug nach dem Ziehen.*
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
