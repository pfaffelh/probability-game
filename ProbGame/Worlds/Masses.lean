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
A distribution puts a mass on every point: a `DiscreteMeasure α` gives every `a : α` a mass `μ a`
in `ℝ≥0∞`. With `[Prob μ]` the masses add up to one. First on `Bool`: two masses, at `true` and at
`false`, and moves `μ.map f` that carry them along. In Lean:
:::

:::de
Eine Verteilung legt auf jeden Punkt eine Masse: Ein `DiscreteMeasure α` gibt jedem `a : α` eine
Masse `μ a` in `ℝ≥0∞`. Mit `[Prob μ]` ergeben die Massen zusammen eins. Zuerst auf `Bool`: zwei
Massen, bei `true` und bei `false`, und Züge `μ.map f`, die sie mitnehmen. In Lean:
:::

```
structure DiscreteMeasure (α : Type) where
  weight : α → ℝ≥0∞

class Prob (μ : DiscreteMeasure α) : Prop where
  hasSum : HasSum μ.weight 1
```
::::

:::en
A distribution on `Bool` is, in Lean, `μ : DiscreteMeasure Bool`: it gives each of the two points its
*mass*, `μ true` and `μ false`, the heights of its two bars. `[Prob μ]` says that the two masses add
up to one. A move `μ.map f` with a map `f : Bool → Bool` takes each mass to its image. This world proves what holds for every such `μ`, and has one example: the sure
distribution `pure b`. The coins come in the next world.
:::

:::de
Eine Verteilung auf `Bool` ist in Lean `μ : DiscreteMeasure Bool`: Sie gibt jedem der beiden Punkte
seine *Masse*, `μ true` und `μ false`, die Höhen ihrer beiden Säulen. `[Prob μ]` sagt, dass die beiden
Massen zusammen eins ergeben. Ein Zug `μ.map f` mit einer Abbildung `f : Bool → Bool` bringt jede Masse
zu ihrem Bild. Diese Welt beweist, was für jedes solche `μ` gilt, und hat ein Beispiel:
die sichere Verteilung `pure b`. Die Münzen kommen in der nächsten Welt.
:::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) : Prob μ ↔ μ true + μ false = 1") (lemma := "prob_bool") (new := "prob_iff") (uses := "prob_iff, Fintype.sum_bool, rw")
:::en
*What a distribution is.* `Prob μ` says: `μ` is a distribution, its masses add up to one. On `Bool`
there are two of them.
:::

:::de
*Was eine Verteilung ist.* `Prob μ` sagt: `μ` ist eine Verteilung, ihre Massen ergeben zusammen
eins. Auf `Bool` sind es zwei.
:::

::::hint (anchor := "word:DiscreteMeasure")
:::en
`μ : DiscreteMeasure Bool` is a distribution on `Bool`: a mass in $`[0, \infty]` at each point,
`μ true` and `μ false`.
:::

:::de
`μ : DiscreteMeasure Bool` ist eine Verteilung auf `Bool`: eine Masse in $`[0, \infty]` an jedem
Punkt, `μ true` und `μ false`.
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

:::proofen
A distribution is, in Lean, its masses (its *weight* function):

```
structure DiscreteMeasure (α : Type) where
  weight : α → ℝ≥0∞
```

`ℝ≥0∞` (in Lean `ENNReal`) are the numbers from 0 to ∞, ∞ included: a mass is never negative.
(`μ x` is `μ.weight x`.)

`prob_iff μ : Prob μ ↔ ∑ a, μ a = 1` is what `Prob μ` says on a finite space: the masses, summed
over all points, give one. `Fintype.sum_bool` (from *Bool*) writes a sum over `Bool` as its two
terms. What you prove is unlocked as `prob_bool`.
:::

:::proofde
Eine Verteilung ist in Lean ihre Massen (ihre *Gewichtsfunktion*):

```
structure DiscreteMeasure (α : Type) where
  weight : α → ℝ≥0∞
```

`ℝ≥0∞` (in Lean `ENNReal`) sind die Zahlen von 0 bis ∞, ∞ eingeschlossen: Eine Masse ist nie negativ.
(`μ x` ist `μ.weight x`.)

`prob_iff μ : Prob μ ↔ ∑ a, μ a = 1` ist, was `Prob μ` auf einem endlichen Raum sagt: Die Massen,
über alle Punkte summiert, ergeben eins. `Fintype.sum_bool` (aus *Bool*) schreibt eine Summe über
`Bool` als ihre zwei Summanden. Was du beweist, wird als `prob_bool` freigeschaltet.
:::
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

::::leanonly (proof := "(μ : DiscreteMeasure Bool) [h : Prob μ] : μ true + μ false = 1") (lemma := "mass_total") (uses := "prob_bool, exact, rw")
:::en
*The whole mass.* `[h : Prob μ]` is an assumption: `μ` is a distribution. What does it say about
the two masses?
:::

:::de
*Die ganze Masse.* `[h : Prob μ]` ist eine Annahme: `μ` ist eine Verteilung. Was sagt sie über die
beiden Massen?
:::

:::proofen
`rw [prob_bool] at h` rewrites the hypothesis `h` instead of the goal. Or the other way round:
`rw [← prob_bool]` makes the goal `Prob μ`, and that is `h`. What you prove is unlocked as
`mass_total μ : μ true + μ false = 1`; there Lean finds the assumption `[Prob μ]` by itself.
:::

:::proofde
`rw [prob_bool] at h` schreibt die Annahme `h` um statt des Ziels. Oder andersherum:
`rw [← prob_bool]` macht das Ziel zu `Prob μ`, und das ist `h`. Was du beweist, wird als
`mass_total μ : μ true + μ false = 1` freigeschaltet; dort findet Lean die Annahme `[Prob μ]` von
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


:::::quiz (tactic := "exact mass_total _") (statements := "(μ : DiscreteMeasure Bool) [Prob μ] : μ true + μ false = 1 ;; (μ : DiscreteMeasure Bool) [Prob μ] : μ false + μ true = 1 ;; (μ : DiscreteMeasure Bool) [Prob μ] : 1 = μ true + μ false ;; (b : Bool) : (pure b : DiscreteMeasure Bool) true + (pure b : DiscreteMeasure Bool) false = 1 ;; (μ : DiscreteMeasure Bool) [Prob μ] : (μ.map not) true + (μ.map not) false = 1") (answer := "1, 4, 5") (context := "Lean/Rules.lean")

::::hint (anchor := "solved")
:::en
`exact` does not turn round: `μ false + μ true` and `1 = …` are not the form of `mass_total`, and
Lean finds no distribution for the blank. The sure `pure b` and a move `μ.map not` are distributions
too, `[Prob …]` holds for them (you prove that later in this world).
:::

:::de
`exact` dreht nichts um: `μ false + μ true` und `1 = …` haben nicht die Form von `mass_total`, und
Lean findet keine Verteilung für die Leerstelle. Das sichere `pure b` und ein Zug `μ.map not` sind auch
Verteilungen, `[Prob …]` gilt für sie (das beweist du später in dieser Welt).
:::
::::
:::::

::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (h : μ true = 0) : μ false = ⟦1 ‖ 0, 1⟧") (uses := "mass_total, zero_add, coin_total, add_zero, mul_zero, rw")
:::hint (anchor := "none")
:::

:::en
*Nothing at true.* A distribution has the total mass one. If nothing lies at `true`, everything lies at `false`.
:::

:::de
*Nichts bei true.* Eine Verteilung hat die Gesamtmasse eins. Liegt bei `true` nichts, liegt alles bei `false`.
:::

:::proofen
`μ : DiscreteMeasure Bool` is any distribution on `Bool`, and `[Prob μ]` says that its total mass is
one: your theorem `mass_total μ : μ true + μ false = 1`. `h : μ true = 0` is a hypothesis: a rule of
this level only, used like every rule.
:::

:::proofde
`μ : DiscreteMeasure Bool` ist irgendeine Verteilung auf `Bool`, und `[Prob μ]` sagt, dass ihre
Gesamtmasse eins ist: dein Satz `mass_total μ : μ true + μ false = 1`. `h : μ true = 0` ist eine
Annahme: eine Regel nur dieses Levels, benutzt wie jede Regel.
:::
:::solution
```
rw [← mass_total μ, h, zero_add]
```
:::
:::solution
```
rw [← zero_add (μ false), ← h, mass_total]
```
:::
::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (b : Bool) : μ b ≤ 1") (lemma := "mass_le_one") (uses := "mass_total, add_comm, le_self_add, coin_total, add_assoc, <;>, cases, exact, rw")
:::en
*At most one.* Each mass is a part of the whole mass, so at most one.
:::

:::de
*Höchstens eins.* Jede Masse ist ein Teil der ganzen Masse, also höchstens eins.
:::

:::proofen
The `1` is the whole mass, `mass_total μ`, and each mass is one of its summands:
`le_self_add : a ≤ a + c`. Where the summands stand the wrong way round, `add_comm : a + b = b + a`
turns the sum round. `mass_total μ` is your theorem for this `μ`: a rule with a blank, and what goes
into the blank is written behind it.
:::

:::proofde
Die `1` ist die ganze Masse, `mass_total μ`, und jede Masse ist einer ihrer Summanden:
`le_self_add : a ≤ a + c`. Wo die Summanden falsch herum stehen, dreht `add_comm : a + b = b + a`
die Summe um. `mass_total μ` ist dein Satz für dieses `μ`: eine Regel mit einer Leerstelle, und was
in die Leerstelle kommt, schreibt man dahinter.
:::
:::solution
```
rw [← mass_total μ]
cases b
rw [add_comm]
exact le_self_add
exact le_self_add
```
:::
:::solution
```
cases b
rw [← mass_total μ, add_comm]
exact le_self_add
rw [← mass_total μ]
exact le_self_add
```
:::
:::solution
```
cases b <;> rw [← mass_total μ]
rw [add_comm]
exact le_self_add
exact le_self_add
```
:::
:::::

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (b : Bool) : μ b ≠ ⟦∞ ‖ 0, 1, ∞⟧") (lemma := "mass_ne_top") (uses := "ne_top_of_le_ne_top, ENNReal.one_ne_top, mass_le_one, apply, exact")
:::en
*Finite.* Masses are numbers in $`[0, \infty]`; a mass of a distribution is finite, `≠ ∞`:
it is at most one, and one is finite.
:::

:::de
*Endlich.* Massen sind Zahlen in $`[0, \infty]`; eine Masse einer Verteilung ist endlich, `≠ ∞`:
Sie ist höchstens eins, und eins ist endlich.
:::

:::proofen
As in *ℝ≥0∞*: `apply ne_top_of_le_ne_top ENNReal.one_ne_top`, and what is left is `μ b ≤ 1`.
:::

:::proofde
Wie in *ℝ≥0∞*: `apply ne_top_of_le_ne_top ENNReal.one_ne_top`, und übrig bleibt `μ b ≤ 1`.
:::
:::solution
```
apply ne_top_of_le_ne_top ENNReal.one_ne_top
exact mass_le_one μ b
```
:::
:::solution
```
exact ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one μ b)
```
:::
:::solution
```
apply ne_top_of_le_ne_top ENNReal.one_ne_top
apply mass_le_one
```
:::
:::::

::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (b : Bool) : μ b = ⟦1 - μ (!b) ‖ 1 - μ (!b), μ (!b) - 1, 1 - μ b⟧") (lemma := "mass_not") (uses := "Bool.not_false, mass_total, ENNReal.add_sub_cancel_left, mass_ne_top, Bool.not_true, add_comm, coin_total, add_assoc, cases, exact, rw")
:::en
*The rest of the mass.* Now in Lean only: a statement about *every* distribution on `Bool`, which no
board can show. What is not at `b` lies at `!b`.
:::

:::de
*Der Rest der Masse.* Jetzt nur in Lean: eine Aussage über *jede* Verteilung auf `Bool`, die kein
Spielfeld zeigen kann. Was nicht bei `b` liegt, liegt bei `!b`.
:::

:::proofen
`mass_total μ : μ true + μ false = 1`: the mass at one side is what the other side misses to one.
The point `b` is `false` or `true`.

Masses are numbers in $`[0, \infty]` (`ℝ≥0∞`); taking away is allowed when what is taken away is
finite: `ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`, and `mass_ne_top : μ b ≠ ∞` says
that a mass is finite. The hypothesis is written behind the rule; without it, `rw` leaves it as a
second goal.
:::

:::proofde
`mass_total μ : μ true + μ false = 1`: Die Masse auf der einen Seite ist das, was der anderen zu
eins fehlt. Der Punkt `b` ist `false` oder `true`.

Massen sind Zahlen in $`[0, \infty]` (`ℝ≥0∞`); wegnehmen darf man, wenn das Weggenommene endlich
ist: `ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`, und `mass_ne_top : μ b ≠ ∞` sagt,
dass eine Masse endlich ist. Die Annahme schreibt man hinter die Regel; ohne sie lässt `rw` sie als
zweites Ziel übrig.
:::
:::solution
```
cases b
rw [Bool.not_false, ← mass_total μ]
rw [ENNReal.add_sub_cancel_left mass_ne_top]
rw [Bool.not_true, ← mass_total μ]
rw [add_comm]
rw [ENNReal.add_sub_cancel_left mass_ne_top]
```
:::
:::solution
```
rw [← mass_total μ]
cases b
rw [Bool.not_false, ENNReal.add_sub_cancel_left mass_ne_top]
rw [Bool.not_true, add_comm, ENNReal.add_sub_cancel_left mass_ne_top]
```
:::
:::solution
```
cases b
rw [Bool.not_false]
rw [← mass_total μ]
rw [ENNReal.add_sub_cancel_left]
exact mass_ne_top
rw [Bool.not_true]
rw [← mass_total μ]
rw [add_comm]
rw [ENNReal.add_sub_cancel_left]
exact mass_ne_top
```
:::
::::

::::leanonly (proof := "(μ ν : DiscreteMeasure Bool) [Prob μ] [Prob ν] (h : μ true = ν ⟦true ‖ true, false⟧) : μ = ν") (lemma := "bool_ext") (new := "ext") (uses := "mass_not, Bool.not_false, Bool.not_true, cases, exact, ext, rw")
:::en
*One bar is enough.* Two distributions on `Bool` with the same mass at `true` are the same. That is
why the board only had to look at one bar.
:::

:::de
*Eine Säule reicht.* Zwei Verteilungen auf `Bool` mit derselben Masse bei `true` sind gleich. Darum
musste das Spielfeld nur auf eine Säule schauen.
:::

:::proofen
Now there is a hypothesis: `h : μ true = ν true`. A new tactic: `ext x`: two distributions are equal
when they have the same mass at every point `x`. At `false`, your lemma `mass_not` helps, once for
`μ` and once for `ν`: `mass_not μ false`.
:::

:::proofde
Jetzt gibt es eine Annahme: `h : μ true = ν true`. Eine neue Taktik: `ext x`: Zwei Verteilungen sind
gleich, wenn sie an jedem Punkt `x` dieselbe Masse haben. Bei `false` hilft dein Lemma `mass_not`,
einmal für `μ` und einmal für `ν`: `mass_not μ false`.
:::
:::solution
```
ext x
cases x
rw [mass_not μ false, mass_not ν false, Bool.not_false, h]
exact h
```
:::
:::solution
```
ext x
cases x
rw [mass_not μ false, mass_not ν false, Bool.not_false, h]
rw [h]
```
:::
::::

:::::leanonly (proof := "(b : Bool) : (pure b : DiscreteMeasure Bool) true = (bif b then ⟦1 ‖ 0, 1⟧ else ⟦0 ‖ 0, 1⟧) ∧ (pure b : DiscreteMeasure Bool) false = (bif b then ⟦0 ‖ 0, 1⟧ else ⟦1 ‖ 0, 1⟧)") (new := "pure_apply") (lemma := "pure_true, pure_false") (uses := "pure_apply, beq_true, <;>, cases, constructor, rfl, rw")
::::hint (anchor := "statement")
:::en
`pure b : DiscreteMeasure Bool` is the distribution that puts mass `1` on `b`.
:::

:::de
`pure b : DiscreteMeasure Bool` ist die Verteilung, die Masse `1` auf `b` legt.
:::
::::

::::hint (anchor := "item:pure_apply")
:::en
`rw [pure_apply]` writes the mass of `pure b` at `true` as `bif b == true then 1 else 0`.
:::

:::de
`rw [pure_apply]` schreibt die Masse von `pure b` bei `true` als `bif b == true then 1 else 0`.
:::
::::

:::en
*Surely `b`.* `pure b` is the distribution that is surely `b`: all its mass lies at `b`. Its mass at `true`, and its mass at `false`?
:::

:::de
*Sicher `b`.* `pure b` ist die Verteilung, die sicher `b` ist: Ihre ganze Masse liegt bei `b`. Ihre Masse bei `true`, und ihre Masse bei `false`?
:::

:::proofen
By the definition of `pure`,

```
def pure (a : α) : DiscreteMeasure α := ⟨({a} : Set α).indicator 1⟩
```

the mass is `1` on the set `{a}` and `0` outside it. The game writes this as the new rule
`pure_apply : (pure a) b = bif a == b then 1 else 0`.  What you prove is unlocked as `pure_true` and `pure_false`.
:::

:::proofde
Nach der Definition von `pure`,

```
def pure (a : α) : DiscreteMeasure α := ⟨({a} : Set α).indicator 1⟩
```

ist die Masse `1` auf der Menge `{a}` und `0` außerhalb. Das Spiel schreibt das als die neue Regel
`pure_apply : (pure a) b = bif a == b then 1 else 0`.  Was du beweist, wird als `pure_true` und `pure_false` freigeschaltet.
:::
:::solution
```
constructor
rw [pure_apply, beq_true]
rw [pure_apply]
cases b <;> rfl
```
:::
:::solution
```
rw [pure_apply, pure_apply]
cases b <;> constructor <;> rfl
```
:::
:::::

::::leanonly (proof := "(b : Bool) : Prob (pure b : DiscreteMeasure Bool)") (lemma := "prob_pure") (uses := "prob_bool, pure_true, pure_false, Bool.cond_false, zero_add, Bool.cond_true, add_zero, mul_zero, cases, rw")
:::en
*Surely a distribution.* Is `pure b` a distribution? Its masses: `1` at `b`, `0` at the other point.
:::

:::de
*Sicher eine Verteilung.* Ist `pure b` eine Verteilung? Ihre Massen: `1` bei `b`, `0` am anderen
Punkt.
:::

:::proofen
`prob_bool` makes `Prob (pure b)` a statement about the two masses, and `pure_true` and `pure_false`
give them. What you prove is unlocked as `prob_pure`: where a `[Prob …]` is asked for (as in
`bool_ext`), Lean now knows it for `pure b` by itself.
:::

:::proofde
`prob_bool` macht `Prob (pure b)` zu einer Aussage über die beiden Massen, und `pure_true` und
`pure_false` geben sie an. Was du beweist, wird als `prob_pure` freigeschaltet: Wo ein `[Prob …]`
verlangt ist (wie in `bool_ext`), weiß Lean es für `pure b` jetzt von selbst.
:::
:::solution
```
rw [prob_bool, pure_true, pure_false]
cases b
rw [Bool.cond_false, Bool.cond_false, zero_add]
rw [Bool.cond_true, Bool.cond_true, add_zero]
```
:::
:::solution
```
rw [prob_bool]
cases b
rw [pure_true, pure_false, Bool.cond_false, Bool.cond_false, zero_add]
rw [pure_true, pure_false, Bool.cond_true, Bool.cond_true, add_zero]
```
:::
::::


::::leanonly (proof := "(f : Bool → Bool) (μ : DiscreteMeasure Bool) (b : Bool) : (μ.map f) b = (bif f true == b then μ true else 0) + (bif f false == b then μ false else 0)") (new := "map_apply, sum_with") (lemma := "map_bool") (board := "maps") (uses := "map_apply, sum_with, Fintype.sum_bool, rw")
:::en
*Where the mass goes.* A gate after a distribution `μ` is a move, `μ.map f`: it takes each point `a`
with its mass `μ a` to `f a`. On the board, `μ` goes through each of the four maps
`Bool → Bool`. Fill in the mass at `true` after each; the one at `false` is the rest.
:::

:::de
*Wohin die Masse geht.* Ein Baustein nach einer Verteilung `μ` ist ein Zug, `μ.map f`: Er bringt
jeden Punkt `a` mit seiner Masse `μ a` nach `f a`. Auf dem Spielfeld geht `μ` durch jede der
vier Abbildungen `Bool → Bool`. Trag nach jeder die Masse bei `true` ein; die bei `false` ist der
Rest.
:::

:::proofen
The mass at `b` is the sum of the masses of the points with `f a = b`:
`map_apply : (μ.map f) b = ∑ a with f a = b, μ a`. `sum_with` writes this sum as a sum over all
points, with a test. Your result becomes the lemma `map_bool`.
:::

:::proofde
Die Masse bei `b` ist die Summe der Massen der Punkte mit `f a = b`:
`map_apply : (μ.map f) b = ∑ a with f a = b, μ a`. `sum_with` schreibt diese Summe als Summe über
alle Punkte, mit einem Test. Dein Ergebnis wird das Lemma `map_bool`.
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

::::leanonly (proof := "(f : Bool → Bool) (μ : DiscreteMeasure Bool) : (μ.map f) true = (bif f true then μ true else 0) + (bif f false then μ false else 0)") (lemma := "map_true") (uses := "map_bool, beq_true, map_apply, sum_with, Fintype.sum_bool, <;>, cases, rfl, rw")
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

:::::quiz (tactic := "rw [Bool.not_not]") (context := "Lean/Rules.lean") (statements := "(b : Bool) : (!(!b)) = b ;; (μ : DiscreteMeasure Bool) : μ.map (fun b => !(!b)) = μ.map (fun b => b) ;; (f : Bool → Bool) (b : Bool) : f (!(!b)) = f b ;; : (fun b : Bool => !(!b)) = (fun b => b) ;; (a : Bool) : (a && !(!a)) = (a && a)") (answer := "1, 3, 5")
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

::::leanonly (proof := "(μ : DiscreteMeasure Bool) : μ.map (fun x => !(!x)) = ⟦μ.map (fun x => x) ‖ μ.map (fun x => x), μ.map not⟧") (new := "simp_rw") (uses := "Bool.not_not, simp_rw")
:::en
*Turned over twice, in one move.* The move `fun x => !(!x)`: turn over, and turn over again.
:::

:::de
*Zweimal umgedreht, in einem Zug.* Der Zug `fun x => !(!x)`: umdrehen, und nochmal umdrehen.
:::

:::proofen
`rw [Bool.not_not]` does not find `!(!x)`, as in the quiz before: the `x` in `fun x => …` is a
*bound* name, like the index `x` of a sum `∑ x, …`, and `rw` rewrites only parts without bound
names. The new tactic `simp_rw [rules]` is `rw`, also under bound names.
:::

:::proofde
`rw [Bool.not_not]` findet `!(!x)` nicht, wie im Quiz davor: Das `x` in `fun x => …` ist ein
*gebundener* Name, wie der Index `x` einer Summe `∑ x, …`, und `rw` schreibt nur Teile ohne
gebundene Namen um. Die neue Taktik `simp_rw [Regeln]` ist `rw`, auch unter gebundenen Namen.
:::
:::solution
```
simp_rw [Bool.not_not]
```
:::
::::

::::leanonly (proof := "(f : Bool → Bool) (μ : DiscreteMeasure Bool) [Prob μ] : Prob (μ.map f)") (lemma := "prob_map") (uses := "prob_bool, map_true, map_bool, Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, mass_total, Bool.true_beq, add_zero, add_comm, Bool.not_true, mul_zero, coin_total, add_assoc, <;>, cases, exact, rw, simp_rw")
:::en
*A move keeps the whole mass.* A move `μ.map f` only carries the masses of `μ` along. Is it a
distribution again?
:::

:::de
*Ein Zug behält die ganze Masse.* Ein Zug `μ.map f` trägt die Massen von `μ` nur weiter. Ist er
wieder eine Verteilung?
:::

:::proofen
`prob_bool`, then `map_true` for the mass at `true` and `map_bool` for the one at `false`. Then
it depends on `f true` and `f false`: `cases f true <;> cases f false` gives four goals, one for each
map `Bool → Bool`, and `simp_rw` with the rules for `==` and `bif` brings each to the two masses of
`μ`. What you prove is unlocked as `prob_map`: Lean now knows by itself that a move of a
distribution is one.
:::

:::proofde
`prob_bool`, dann `map_true` für die Masse bei `true` und `map_bool` für die bei `false`. Dann
kommt es auf `f true` und `f false` an: `cases f true <;> cases f false` gibt vier Ziele, eines für
jede Abbildung `Bool → Bool`, und `simp_rw` mit den Regeln für `==` und `bif` bringt jedes auf die
beiden Massen von `μ`. Was du beweist, wird als `prob_map` freigeschaltet: Dass ein Zug einer
Verteilung wieder eine ist, weiß Lean jetzt von selbst.
:::
:::solution
```
rw [prob_bool, map_true, map_bool]
cases f true <;> cases f false
simp_rw [Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]
exact mass_total μ
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, add_zero]
rw [add_comm]
exact mass_total μ
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, add_zero]
exact mass_total μ
simp_rw [Bool.true_beq, Bool.cond_true, Bool.cond_false, add_zero]
exact mass_total μ
```
:::
::::


::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] : μ.map (fun x => x) = ⟦μ ‖ μ, μ.map not⟧") (lemma := "map_id") (uses := "bool_ext, map_true, Bool.cond_true, Bool.cond_false, add_zero, map_bool, Bool.true_beq, Bool.false_beq, Bool.not_false, zero_add, Bool.not_true, add_comm, mul_zero, add_assoc, apply, cases, ext, rw")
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

::::leanonly (proof := "(μ : DiscreteMeasure Bool) : (μ.map not) true = ⟦μ false ‖ μ true, μ false⟧") (lemma := "map_not_true") (uses := "map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, map_bool, beq_true, add_zero, mul_zero, rw")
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

:::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : (pure b : DiscreteMeasure Bool).map f = ⟦pure (f b) ‖ pure b, pure (f b), pure (f (f b))⟧") (lemma := "map_pure") (uses := "bool_ext, map_true, pure_true, pure_false, Bool.cond_false, Bool.cond_self, zero_add, Bool.cond_true, add_comm, add_zero, mul_zero, add_assoc, apply, cases, rw")
::::hint (anchor := "gap")
:::en
The sure `b`, moved by `f`: where does all the mass lie then?
:::

:::de
Das sichere `b`, von `f` bewegt: Wo liegt dann die ganze Masse?
:::
::::

:::en
*A sure thing, moved.* A move applied to a sure value.
:::

:::de
*Eine sichere Sache, bewegt.* Ein Zug, angewandt auf einen sicheren Wert.
:::

:::proofen
Compare the bars at `true`. What `f` does stays unknown, but where both branches of a `bif` are
equal, `Bool.cond_self` (from *Bool*) helps. You prove it on `Bool`; it holds for every type, and it
is unlocked as `map_pure` in this general form.
:::

:::proofde
Vergleiche die Säulen bei `true`. Was `f` tut, bleibt unbekannt, aber wo beide Zweige eines `bif`
gleich sind, hilft `Bool.cond_self` (aus *Bool*). Du beweist es auf `Bool`; es gilt für jeden Typ
und wird in dieser allgemeinen Form als `map_pure` freigeschaltet.
:::
:::solution
```
apply bool_ext
rw [map_true, pure_true, pure_true, pure_false]
cases b
rw [Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
rw [Bool.cond_true, Bool.cond_true, Bool.cond_self, add_comm, zero_add]
```
:::
:::solution
```
cases b
apply bool_ext
rw [map_true, pure_true, pure_false, pure_true, Bool.cond_false, Bool.cond_false, Bool.cond_self, zero_add]
apply bool_ext
rw [map_true, pure_true, pure_false, pure_true, Bool.cond_true, Bool.cond_true, Bool.cond_self, add_comm, zero_add]
```
:::
:::solution
```
apply bool_ext
rw [map_true, pure_true, pure_true, pure_false]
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

:::::leanonly (proof := "(μ : DiscreteMeasure Bool) [Prob μ] (f g : Bool → Bool) : (μ.map f).map g = μ.map ⟦fun x => g (f x) ‖ fun x => g (f x), fun x => f (g x), g⟧") (lemma := "map_map") (uses := "bool_ext, map_true, map_bool, Bool.false_beq, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, Bool.cond_self, cond_add_cond, Bool.true_beq, add_zero, add_comm, Bool.not_true, beq_self_eq_true, beq_true, mul_zero, add_assoc, apply, cases, ext, rw, simp_rw")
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
rw [zero_add, add_comm (μ true), zero_add, add_comm]
cases f false
simp_rw [Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [add_comm (μ true), zero_add, zero_add]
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
rw [zero_add, add_comm (μ true), zero_add, add_comm]
cases f false
rw [beq_true, beq_true, Bool.true_beq, beq_self_eq_true]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [add_comm (μ true), zero_add, zero_add]
rw [beq_true, Bool.true_beq]
simp_rw [Bool.cond_false, Bool.cond_true]
rw [zero_add, Bool.cond_self, add_comm, zero_add, cond_add_cond]
```
:::
:::::
