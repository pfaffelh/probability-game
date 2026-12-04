import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "DiscreteMeasure" =>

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
-- the discrete measure with the masses w: w a at each point a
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

::::leanonly (proof := "(P : Measure Bool) [h : IsProbabilityMeasure P] : P {true} + P {false} = 1") (lemma := "mass_total") (uses := "prob_bool, exact, rw")
:::en
*The whole mass.* `[h : IsProbabilityMeasure P]` is an assumption: `P` is a distribution. What does it say about
the two masses?
:::

:::de
*Die ganze Masse.* `[h : IsProbabilityMeasure P]` ist eine Annahme: `P` ist eine Verteilung. Was sagt sie über die
beiden Massen?
:::

:::proofen
`rw [prob_bool] at h` rewrites the hypothesis `h` instead of the goal. Or the other way round:
`rw [← prob_bool]` makes the goal `IsProbabilityMeasure P`, and that is `h`. What you prove is unlocked as
`mass_total P : P {true} + P {false} = 1`; there Lean finds the assumption `[IsProbabilityMeasure P]` by itself.
:::

:::proofde
`rw [prob_bool] at h` schreibt die Annahme `h` um statt des Ziels. Oder andersherum:
`rw [← prob_bool]` macht das Ziel zu `IsProbabilityMeasure P`, und das ist `h`. Was du beweist, wird als
`mass_total P : P {true} + P {false} = 1` freigeschaltet; dort findet Lean die Annahme `[IsProbabilityMeasure P]` von
selbst.
:::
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
::::


:::::quiz (tactic := "exact mass_total _") (statements := "(P : Measure Bool) [IsProbabilityMeasure P] : P {true} + P {false} = 1 ;; (P : Measure Bool) [IsProbabilityMeasure P] : P {false} + P {true} = 1 ;; (P : Measure Bool) [IsProbabilityMeasure P] : 1 = P {true} + P {false} ;; (b : Bool) : dirac b {true} + dirac b {false} = 1 ;; (P : Measure Bool) [IsProbabilityMeasure P] : (P.map not) {true} + (P.map not) {false} = 1") (answer := "1, 4, 5") (context := "Lean/Rules.lean")

::::hint (anchor := "solved")
:::en
`exact` does not turn round: `P {false} + P {true}` and `1 = …` are not the form of `mass_total`, and
Lean finds no distribution for the blank. The sure `dirac b` and a move `P.map not` are distributions
too, `[IsProbabilityMeasure …]` holds for them (you prove that later in this world).
:::

:::de
`exact` dreht nichts um: `P {false} + P {true}` und `1 = …` haben nicht die Form von `mass_total`, und
Lean findet keine Verteilung für die Leerstelle. Das sichere `dirac b` und ein Zug `P.map not` sind auch
Verteilungen, `[IsProbabilityMeasure …]` gilt für sie (das beweist du später in dieser Welt).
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
*At most one.* Each mass is a part of the whole mass, so at most one.
:::

:::de
*Höchstens eins.* Jede Masse ist ein Teil der ganzen Masse, also höchstens eins.
:::

:::proofen
The `1` is the whole mass, `mass_total P`, and each mass is one of its summands:
`le_self_add : a ≤ a + c`. Where the summands stand the wrong way round, `add_comm : a + b = b + a`
turns the sum round. `mass_total P` is your theorem for this `P`: a rule with a blank, and what goes
into the blank is written behind it.
:::

:::proofde
Die `1` ist die ganze Masse, `mass_total P`, und jede Masse ist einer ihrer Summanden:
`le_self_add : a ≤ a + c`. Wo die Summanden falsch herum stehen, dreht `add_comm : a + b = b + a`
die Summe um. `mass_total P` ist dein Satz für dieses `P`: eine Regel mit einer Leerstelle, und was
in die Leerstelle kommt, schreibt man dahinter.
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
*Finite.* Masses are numbers in $`[0, \infty]`; a mass of a distribution is finite, `≠ ∞`:
it is at most one, and one is finite.
:::

:::de
*Endlich.* Massen sind Zahlen in $`[0, \infty]`; eine Masse einer Verteilung ist endlich, `≠ ∞`:
Sie ist höchstens eins, und eins ist endlich.
:::

:::proofen
As in *ℝ≥0∞*: `apply ne_top_of_le_ne_top ENNReal.one_ne_top`, and what is left is `P {b} ≤ 1`.
:::

:::proofde
Wie in *ℝ≥0∞*: `apply ne_top_of_le_ne_top ENNReal.one_ne_top`, und übrig bleibt `P {b} ≤ 1`.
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
*The rest of the mass.* Now in Lean only: a statement about *every* distribution on `Bool`, which no
board can show. What is not at `b` lies at `!b`.
:::

:::de
*Der Rest der Masse.* Jetzt nur in Lean: eine Aussage über *jede* Verteilung auf `Bool`, die kein
Spielfeld zeigen kann. Was nicht bei `b` liegt, liegt bei `!b`.
:::

:::proofen
`mass_total P : P {true} + P {false} = 1`: the mass at one side is what the other side misses to one.
The point `b` is `false` or `true`.

Masses are numbers in $`[0, \infty]` (`ℝ≥0∞`); taking away is allowed when what is taken away is
finite: `ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`, and `mass_ne_top : P {b} ≠ ∞` says
that a mass is finite. The hypothesis is written behind the rule; without it, `rw` leaves it as a
second goal.
:::

:::proofde
`mass_total P : P {true} + P {false} = 1`: Die Masse auf der einen Seite ist das, was der anderen zu
eins fehlt. Der Punkt `b` ist `false` oder `true`.

Massen sind Zahlen in $`[0, \infty]` (`ℝ≥0∞`); wegnehmen darf man, wenn das Weggenommene endlich
ist: `ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`, und `mass_ne_top : P {b} ≠ ∞` sagt,
dass eine Masse endlich ist. Die Annahme schreibt man hinter die Regel; ohne sie lässt `rw` sie als
zweites Ziel übrig.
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

:::::leanonly (proof := "(b : Bool) : dirac b {true} = (bif b then ⟦1 ‖ 0, 1, ∞, true⟧ else ⟦0 ‖ 0, 1, ∞, true⟧) ∧ dirac b {false} = (bif b then ⟦0 ‖ 0, 1, ∞, true⟧ else ⟦1 ‖ 0, 1, ∞, true⟧)") (new := "dirac_apply") (lemma := "dirac_true, dirac_false") (uses := "dirac_apply, beq_true, <;>, cases, constructor, rfl, rw")
::::hint (anchor := "statement")
:::en
`dirac b : Measure Bool` is the distribution that puts mass `1` on `b`.
:::

:::de
`dirac b : Measure Bool` ist die Verteilung, die Masse `1` auf `b` legt.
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
rw [dirac_apply, dirac_apply]
cases b <;> constructor <;> rfl
```
:::
:::::

::::leanonly (proof := "(b : Bool) : IsProbabilityMeasure (dirac b)") (lemma := "prob_dirac") (uses := "prob_bool, dirac_true, dirac_false, Bool.cond_false, zero_add, Bool.cond_true, add_zero, mul_zero, cases, rw")
:::en
*Surely a distribution.* Is `dirac b` a distribution? Its masses: `1` at `b`, `0` at the other point.
:::

:::de
*Sicher eine Verteilung.* Ist `dirac b` eine Verteilung? Ihre Massen: `1` bei `b`, `0` am anderen
Punkt.
:::

:::proofen
`prob_bool` makes `IsProbabilityMeasure (dirac b)` a statement about the two masses, and `dirac_true` and `dirac_false`
give them. What you prove is unlocked as `prob_dirac`: where a `[IsProbabilityMeasure …]` is asked for (as in
`bool_ext`), Lean now knows it for `dirac b` by itself.
:::

:::proofde
`prob_bool` macht `IsProbabilityMeasure (dirac b)` zu einer Aussage über die beiden Massen, und `dirac_true` und
`dirac_false` geben sie an. Was du beweist, wird als `prob_dirac` freigeschaltet: Wo ein `[IsProbabilityMeasure …]`
verlangt ist (wie in `bool_ext`), weiß Lean es für `dirac b` jetzt von selbst.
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


::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) (b : Bool) : (P.map f) {b} = (bif f true == b then P {true} else 0) + (bif f false == b then P {false} else 0)") (new := "map_apply, sum_with") (lemma := "map_bool") (board := "maps") (uses := "map_apply, sum_with, Fintype.sum_bool, rw")
:::en
*Where the mass goes.* A gate after a distribution `P` is a move, `P.map f`: it takes each point `a`
with its mass `P {a}` to `f a`. On the board, `P` goes through each of the four maps
`Bool → Bool`. Fill in the mass at `true` after each; the one at `false` is the rest.
:::

:::de
*Wohin die Masse geht.* Ein Baustein nach einer Verteilung `P` ist ein Zug, `P.map f`: Er bringt
jeden Punkt `a` mit seiner Masse `P {a}` nach `f a`. Auf dem Spielfeld geht `P` durch jede der
vier Abbildungen `Bool → Bool`. Trag nach jeder die Masse bei `true` ein; die bei `false` ist der
Rest.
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
::::

::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) : (P.map f) {true} = (bif f true then P {true} else 0) + (bif f false then P {false} else 0)") (lemma := "map_true") (uses := "map_bool, beq_true, map_apply, sum_with, Fintype.sum_bool, <;>, cases, rfl, rw")
:::en
*The mass at true after a move.* `map_bool` at `b = true`.
:::

:::de
*Die Masse bei true nach einem Zug.* `map_bool` bei `b = true`.
:::

:::proofen
What is left after `map_bool` are tests against `true`.
:::

:::proofde
Nach `map_bool` bleiben Tests gegen `true`.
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

:::::quiz (tactic := "rw [Bool.not_not]") (context := "Lean/Rules.lean") (statements := "(b : Bool) : (!(!b)) = b ;; (P : Measure Bool) : P.map (fun b => !(!b)) = P.map (fun b => b) ;; (f : Bool → Bool) (b : Bool) : f (!(!b)) = f b ;; : (fun b : Bool => !(!b)) = (fun b => b) ;; (a : Bool) : (a && !(!a)) = (a && a)") (answer := "1, 3, 5")
::::hint (anchor := "solved")
:::en
Why two fail: in `fun b => !(!b)` the `b` is *bound*, a name that exists only inside the `fun`.
`rw` rewrites a part of the goal that stands there on its own, and `!(!b)` with a bound `b` is no such
part: Lean does not find the pattern. In the other three, `b` and `a` are variables of the statement.
The next level brings a tactic that rewrites under `fun`.
:::

:::de
Warum zwei scheitern: In `fun b => !(!b)` ist das `b` *gebunden*, ein Name, den es nur innerhalb des
`fun` gibt. `rw` schreibt einen Teil des Ziels um, der für sich dasteht, und `!(!b)` mit gebundenem
`b` ist kein solcher Teil: Lean findet das Muster nicht. In den anderen drei sind `b` und `a`
Variablen der Aussage. Das nächste Level bringt eine Taktik, die unter `fun` umschreibt.
:::
::::

:::::

::::leanonly (proof := "(P : Measure Bool) : P.map (fun x => !(!x)) = ⟦P.map (fun x => x) ‖ P.map (fun x => x), P.map not, P {true}, fun x => x⟧") (new := "simp_rw") (uses := "Bool.not_not, simp_rw")
:::en
*Turned over twice, in one move.*
:::

:::de
*Zweimal umgedreht, in einem Zug.*
:::

:::solution
```
simp_rw [Bool.not_not]
```
:::
::::

::::leanonly (proof := "(f : Bool → Bool) (P : Measure Bool) [IsProbabilityMeasure P] : IsProbabilityMeasure (P.map f)") (lemma := "prob_map") (uses := "prob_bool, map_true, map_bool, Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, mass_total, Bool.true_beq, add_zero, add_comm, Bool.not_true, mul_zero, Ber_total, add_assoc, <;>, cases, exact, rw, simp_rw")
:::en
*A move keeps the whole mass.* A move `P.map f` only carries the masses of `P` along. Is it a
distribution again?
:::

:::de
*Ein Zug behält die ganze Masse.* Ein Zug `P.map f` trägt die Massen von `P` nur weiter. Ist er
wieder eine Verteilung?
:::

:::proofen
`prob_bool`, then `map_true` for the mass at `true` and `map_bool` for the one at `false`. Then
it depends on `f true` and `f false`: `cases f true <;> cases f false` gives four goals, one for each
map `Bool → Bool`, and `simp_rw` with the rules for `==` and `bif` brings each to the two masses of
`P`. What you prove is unlocked as `prob_map`: Lean now knows by itself that a move of a
distribution is one.
:::

:::proofde
`prob_bool`, dann `map_true` für die Masse bei `true` und `map_bool` für die bei `false`. Dann
kommt es auf `f true` und `f false` an: `cases f true <;> cases f false` gibt vier Ziele, eines für
jede Abbildung `Bool → Bool`, und `simp_rw` mit den Regeln für `==` und `bif` bringt jedes auf die
beiden Massen von `P`. Was du beweist, wird als `prob_map` freigeschaltet: Dass ein Zug einer
Verteilung wieder eine ist, weiß Lean jetzt von selbst.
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
::::


::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] : P.map (fun x => x) = ⟦P ‖ P, P.map not, P {true}, not⟧") (lemma := "map_id") (uses := "bool_ext, map_true, Bool.cond_true, Bool.cond_false, add_zero, map_bool, Bool.true_beq, Bool.false_beq, Bool.not_false, zero_add, Bool.not_true, add_comm, mul_zero, add_assoc, apply, cases, ext, rw")
:::en
*Doing nothing.* The move `fun x => x` leaves every point where it is.
:::

:::de
*Nichts tun.* Der Zug `fun x => x` lässt jeden Punkt, wo er ist.
:::

:::proofen
One bar is enough (`bool_ext`): compare the masses at `true`, with `map_true`. You prove it on `Bool`; it holds for every type, and it is unlocked as `map_id` in
this general form.
:::

:::proofde
Eine Säule genügt (`bool_ext`): Vergleiche die Massen bei `true`, mit `map_true`. Du beweist es auf `Bool`; es gilt für jeden Typ und wird in dieser
allgemeinen Form als `map_id` freigeschaltet.
:::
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
::::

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
::::hint (anchor := "gap")
:::en
The sure `b`, moved by `f`: where does all the mass lie then?
:::

:::de
Das sichere `b`, von `f` bewegt: Wo liegt dann die ganze Masse?
:::
::::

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

::::leanonly (proof := "(f : Bool → Bool) (x y : ℝ≥0∞) : (bif f true then x else 0) + (bif f true then y else 0) = bif f true then ⟦x + y ‖ x + y, x, y, x * y⟧ else 0") (lemma := "cond_add_cond") (uses := "Bool.cond_false, zero_add, Bool.cond_true, add_zero, mul_zero, cases, rw, simp_rw")
:::en
*Two masses behind one test.* Twice the same test `f true`: once with the mass `x`, once with the
mass `y`.
:::

:::de
*Zwei Massen hinter einem Test.* Zweimal derselbe Test `f true`: einmal mit der Masse `x`, einmal
mit der Masse `y`.
:::

:::proofen
With `cases f true` (from *Bool*); with `simp_rw` every `bif false then … else …` goes at once. You prove it
for the test `f true`; it holds for every test `c : Bool`, and it is unlocked as
`cond_add_cond : (bif c then x else 0) + (bif c then y else 0) = bif c then x + y else 0`.
:::

:::proofde
Mit `cases f true` (aus *Bool*); mit `simp_rw` geht jedes `bif false then … else …` auf einmal. Du beweist es für
den Test `f true`; es gilt für jeden Test `c : Bool` und wird freigeschaltet als
`cond_add_cond : (bif c then x else 0) + (bif c then y else 0) = bif c then x + y else 0`.
:::
:::solution
```
cases f true
simp_rw [Bool.cond_false]
rw [zero_add]
simp_rw [Bool.cond_true]
```
:::
:::solution
```
cases f true
rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_true]
```
:::
:::solution
```
cases f true
simp_rw [Bool.cond_false, zero_add]
simp_rw [Bool.cond_true]
```
:::
::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f g : Bool → Bool) : (P.map f).map g = P.map ⟦fun x => g (f x) ‖ fun x => g (f x), fun x => f (g x), g, P⟧") (lemma := "map_map") (uses := "bool_ext, map_true, map_bool, Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, Bool.cond_self, cond_add_cond, Bool.true_beq, add_zero, add_comm, Bool.not_true, beq_self_eq_true, beq_true, mul_zero, add_assoc, apply, cases, ext, rw, simp_rw")
::::hint (anchor := "after:cases")
:::en
`cases f true` replaces `f true` only where it stands in the goal. Rewrite with `map_bool` first, so
that it stands there; or write `cases h : f true`, which keeps `h : f true = true` (or `false`) for a
later `rw [h]`.
:::

:::de
`cases f true` ersetzt `f true` nur dort, wo es im Ziel steht. Schreib zuerst mit `map_bool` um, damit
es dort steht; oder schreib `cases h : f true`, das `h : f true = true` (oder `false`) für ein späteres
`rw [h]` behält.
:::
::::
:::en
*Boss: two moves are one.* First the move `f`, then the move `g`: which one move is that?
:::

:::de
*Endgegner: Zwei Züge sind einer.* Erst der Zug `f`, dann der Zug `g`: Welcher eine Zug ist das?
:::

:::proofen
One bar is enough (`bool_ext`, with `map_true` and `map_bool`), or compare the masses at every
point (`ext b`, with `map_bool`). Then the cases `f true` and `f false`
(`cases f true`, from *Bool*); where two masses stand behind the same test, `cond_add_cond` (the
level before) makes them one. You prove it on `Bool`; it holds for every type, and it is unlocked as
`map_map` in this general form.
:::

:::proofde
Eine Säule genügt (`bool_ext`, mit `map_true` und `map_bool`), oder vergleiche die Massen an jedem
Punkt (`ext b`, mit `map_bool`). Dann die Fälle `f true` und `f false`
(`cases f true`, aus *Bool*); wo zwei Massen hinter demselben Test stehen, macht `cond_add_cond` (das
Level davor) eine daraus. Du beweist es auf `Bool`; es gilt für jeden Typ und wird in dieser allgemeinen
Form als `map_map` freigeschaltet.
:::
:::solution
```
apply bool_ext
rw [map_true, map_true, map_true, map_bool]
cases f true
cases f false
simp_rw [Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true]
rw [zero_add, Bool.cond_self, zero_add, cond_add_cond]
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.cond_false, Bool.cond_true]
rw [zero_add, add_zero, add_comm]
cases f false
simp_rw [Bool.true_beq, Bool.false_beq, Bool.not_false, Bool.cond_true, Bool.cond_false]
rw [add_zero, zero_add]
simp_rw [Bool.true_beq, Bool.cond_true, Bool.cond_false]
rw [zero_add, Bool.cond_self, add_zero, cond_add_cond]
```
:::
:::solution
```
ext b
simp_rw [map_bool]
cases f true
cases f false
rw [Bool.false_beq, Bool.not_true, beq_self_eq_true]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, Bool.cond_self, zero_add, cond_add_cond]
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, add_comm (P {true}), zero_add, add_comm]
cases f false
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [add_comm (P {true}), zero_add, zero_add]
simp_rw [Bool.true_beq]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, Bool.cond_self, add_comm, zero_add, cond_add_cond]
```
:::

:::solution
```
ext b
rw [map_bool, map_bool, map_bool, map_bool]
cases f true
cases f false
rw [beq_true, beq_self_eq_true]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, Bool.cond_self, zero_add, cond_add_cond]
rw [beq_true, beq_true, beq_self_eq_true, Bool.true_beq]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, add_comm (P {true}), zero_add, add_comm]
cases f false
rw [beq_true, beq_true, Bool.true_beq, beq_self_eq_true]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [add_comm (P {true}), zero_add, zero_add]
rw [beq_true, Bool.true_beq]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, Bool.cond_self, add_comm, zero_add, cond_add_cond]
```
:::
:::::
