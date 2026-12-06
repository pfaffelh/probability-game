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
is one. Moves `P.map f` carry the masses along. In Lean (Mathlib):
:::

:::de
Eine Verteilung ist ein Maß: `P : Measure α` gibt jeder Menge `A` von Punkten eine Masse `P A` in
`ℝ≥0∞`. Auf `Bool` ist es durch seine Massen an den Punkten festgelegt, `P {true}` und `P {false}`:
Es ist das diskrete Maß `Discrete w` mit diesen Massen `w`. Mit `[IsProbabilityMeasure P]` ist die
ganze Masse eins. Züge `P.map f` nehmen die Massen mit. In Lean (Mathlib):
:::

```
-- the masses w a at the points a
Discrete w = ∑ a, w a • dirac a

class IsProbabilityMeasure (P : Measure α) : Prop where
  measure_univ : P Set.univ = 1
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

:::::leanonly (proof := "(P : Measure Bool) [h : IsProbabilityMeasure P] : P {true} + P {false} = 1") (lemma := "mass_total") (uses := "prob_bool, exact, rw")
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

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (h : P {true} = 0) : P {false} = ⟦1 ‖ 0, 1, true, P⟧") (uses := "mass_total, zero_add, Ber_total, add_zero, mul_zero, rw")
:::hint (anchor := "none")
:::

:::en
*Nothing at true.* A distribution has the total mass one. If nothing lies at `true`, everything lies at `false`.
:::

:::de
*Nichts bei true.* Eine Verteilung hat die Gesamtmasse eins. Liegt bei `true` nichts, liegt alles bei `false`.
:::

:::proofen
`P : Measure Bool` is any distribution on `Bool`, and `[IsProbabilityMeasure P]` says that its total mass is
one: your theorem `mass_total P : P {true} + P {false} = 1`. `h : P {true} = 0` is a hypothesis: a rule of
this level only, used like every rule.
:::

:::proofde
`P : Measure Bool` ist irgendeine Verteilung auf `Bool`, und `[IsProbabilityMeasure P]` sagt, dass ihre
Gesamtmasse eins ist: dein Satz `mass_total P : P {true} + P {false} = 1`. `h : P {true} = 0` ist eine
Annahme: eine Regel nur dieses Levels, benutzt wie jede Regel.
:::
:::solution
```
rw [← mass_total P, h, zero_add]
```
:::
:::solution
```
rw [← zero_add (P {false}), ← h, mass_total]
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1") (lemma := "mass_le_one") (uses := "mass_total, add_comm, le_self_add, Ber_total, add_assoc, <;>, cases, exact, rw")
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≠ ⟦∞ ‖ 0, 1, ∞, b⟧") (lemma := "mass_ne_top") (uses := "ne_top_of_le_ne_top, ENNReal.one_ne_top, mass_le_one, apply, exact")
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
:::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = ⟦1 - P {!b} ‖ 1 - P {!b}, P {!b} - 1, 1 - P {b}, !b⟧") (lemma := "mass_not") (uses := "Bool.not_false, mass_total, ENNReal.add_sub_cancel_left, mass_ne_top, Bool.not_true, add_comm, Ber_total, add_assoc, cases, exact, rw")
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
::::

::::leanonly (proof := "(P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : P {true} = Q {⟦true ‖ true, false, 1, h⟧}) : P = Q") (lemma := "bool_ext") (new := "ext") (uses := "mass_not, Bool.not_false, Bool.not_true, cases, exact, ext, rw")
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

:::::leanonly (proof := "(b : Bool) : dirac b {true} = (bif b then ⟦1 ‖ 0, 1, ∞, true⟧ else ⟦0 ‖ 0, 1, ∞, true⟧) ∧ dirac b {false} = (bif b then ⟦0 ‖ 0, 1, ∞, true⟧ else ⟦1 ‖ 0, 1, ∞, true⟧)") (new := "dirac_apply") (lemma := "dirac_true, dirac_false") (uses := "dirac_apply, beq_true, beq_false, <;>, cases, constructor, rfl, rw")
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

::::leanonly (proof := "(b : Bool) : IsProbabilityMeasure (dirac b)") (lemma := "prob_dirac") (uses := "prob_bool, dirac_true, dirac_false, Bool.cond_false, zero_add, Bool.cond_true, add_zero, mul_zero, cases, rw")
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
::::


:::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then ⟦P {true} ‖ P {true}, P {false}, P {b}, f true⟧ else 0) + (bif f false == b then ⟦P {false} ‖ P {true}, P {false}, P {b}, f false⟧ else 0)") (new := "map_apply, sum_with") (lemma := "map_bool") (board := "maps") (uses := "map_apply, sum_with, Fintype.sum_bool, rw")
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

::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) : (P.map f) {true} = (bif f true then P {true} else 0) + (bif f false then P {false} else 0)") (lemma := "map_true") (uses := "map_bool, beq_true, map_apply, sum_with, Fintype.sum_bool, <;>, cases, rfl, rw")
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

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : P.map (fun x => x) = ⟦P ‖ P, P.map not, P {true}, not⟧") (lemma := "map_id") (uses := "bool_ext, map_true, Bool.cond_true, Bool.cond_false, add_zero, map_bool, Bool.true_beq, Bool.false_beq, Bool.not_false, zero_add, Bool.not_true, add_comm, mul_zero, add_assoc, apply, cases, ext, rw")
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

::::leanonly (proof := "(P : Measure Bool) : P.map (fun x => !(!x)) = ⟦P ‖ P, P.map not, P {true}, not⟧") (new := "simp_rw") (uses := "Bool.not_not, map_id, rw, simp_rw")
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

:::::leanonly (proof := "(P : Measure Bool) (b : Bool) : ((bif (b == b) then P {!(!true)} + P {false} * 0 else 1) + (bif !true then P {true} else P {false}) * 1) + dirac true {false} = P {true} + P {false}") (new := "simp") (uses := "beq_self_eq_true, Bool.cond_true, Bool.cond_false, Bool.not_not, Bool.not_true, mul_zero, add_zero, mul_one, dirac_false, rw, simp")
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

:::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) [h : IsProbabilityMeasure P] : IsProbabilityMeasure (P.map f)") (lemma := "prob_map") (uses := "prob_bool, map_true, map_bool, Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, add_zero, add_comm, mass_total, <;>, cases, exact, rw, simp, simp_rw")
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


::::leanonly (proof := "(P : Measure Bool) : (P.map not) {true} = ⟦P {false} ‖ P {true}, P {false}, false, P⟧") (lemma := "map_not_true") (uses := "map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, map_bool, beq_true, add_zero, mul_zero, rw")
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

:::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : (dirac b).map f = ⟦dirac (f b) ‖ dirac b, dirac (f b), dirac (f (f b)), f b⟧") (lemma := "map_dirac") (uses := "bool_ext, map_true, dirac_true, dirac_false, Bool.cond_false, Bool.cond_self, zero_add, Bool.cond_true, add_comm, add_zero, mul_zero, add_assoc, apply, cases, rw")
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
:::::

::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = ⟦dirac b ‖ dirac b, P, dirac true, b⟧") (lemma := "map_const") (uses := "bool_ext, map_true, dirac_true, Bool.cond_false, Bool.cond_true, zero_add, mass_total, <;>, apply, cases, rw, simp")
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
::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map ⟦fun x => g (f x) ‖ fun x => g (f x), fun x => f (g x), g, P⟧") (lemma := "map_map") (uses := "bool_ext, map_true, map_bool, add_comm, <;>, apply, cases, ext, rw, simp")
:::en
*Boss: two moves are one.*
:::

:::de
*Endgegner: Zwei Züge sind einer.*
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
