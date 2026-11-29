import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "ℝ≥0∞" =>

%%%
htmlSplit := .never
number := false
file := "ENNReal"
%%%

::::hint (anchor := "intro")
:::en
Measures in Lean take values in $`[0, \infty]` ≡ `ℝ≥0∞`. This has the advantage that summability in
`ℝ≥0∞` always holds, and (non-probability) measures must allow for $`\infty` anyway. The downside is that some calculations need dummy results. E.g., we have
$`a - b = 0` for $`b > a`, because the result must be of type `ℝ≥0∞`. In Lean:
:::

:::de
Maße nehmen in Lean Werte in $`[0, \infty]` ≡ `ℝ≥0∞` an. Das hat den Vorteil, dass Summierbarkeit in
`ℝ≥0∞` immer gilt, und (Nicht-Wahrscheinlichkeits-)Maße müssen $`\infty` ohnehin zulassen. Der Nachteil ist, dass manche Rechnungen Ersatzergebnisse brauchen. Zum Beispiel
ist $`a - b = 0` für $`b > a`, weil das Ergebnis vom Typ `ℝ≥0∞` sein muss. In Lean:
:::

```
-- written ℝ≥0: the real numbers r with 0 ≤ r
def NNReal := { r : ℝ // 0 ≤ r }
-- written ℝ≥0∞: [0, ∞), and ∞ on top
def ENNReal := WithTop ℝ≥0
```
::::

:::en
Masses are numbers in $`[0, \infty]`, in Lean `ℝ≥0∞` (`ENNReal`): never negative, and $`\infty` is
one of them. Most rules are those of the numbers you know. Two are different: taking away stops at
$`0` ($`a - b = 0` when $`b \ge a`), and $`\infty` swallows ($`\infty + a = \infty`). This world
practises the rules that the next worlds compute with.
:::

:::de
Massen sind Zahlen in $`[0, \infty]`, in Lean `ℝ≥0∞` (`ENNReal`): nie negativ, und $`\infty` gehört
dazu. Die meisten Regeln sind die der Zahlen, die du kennst. Zwei sind anders: Abziehen hört bei $`0`
auf ($`a - b = 0`, wenn $`b \ge a`), und $`\infty` verschluckt ($`\infty + a = \infty`). Diese Welt
übt die Regeln, mit denen die nächsten Welten rechnen.
:::

::::leanonly (proof := "(a b : ℝ≥0∞) : 0 + (a + b) = b + a") (new := "zero_add, add_comm") (uses := "zero_add, add_comm, add_zero, mul_zero, add_assoc, rw")
:::en
*Adding.* Two rules to start: `zero_add : 0 + a = a` and `add_comm : a + b = b + a`.
:::

:::de
*Addieren.* Zwei Regeln zum Anfang: `zero_add : 0 + a = a` und `add_comm : a + b = b + a`.
:::

:::proofen
`rw [zero_add]` puts `a + b` in the place of `0 + (a + b)`: the `a` of the rule stands for `a + b`
here.
:::

:::proofde
`rw [zero_add]` setzt `a + b` an die Stelle von `0 + (a + b)`: Das `a` der Regel steht hier für
`a + b`.
:::
:::solution
```
rw [zero_add, add_comm]
```
:::
:::solution
```
rw [zero_add]
rw [add_comm]
```
:::
:::solution
```
rw [add_comm b a, zero_add]
```
:::
::::

::::leanonly (proof := "(a : ℝ≥0∞) : a + 0 = ⟦a ‖ a, 0⟧") (lemma := "add_zero") (uses := "add_comm, zero_add, add_assoc, add_zero, mul_zero, rw")
:::hint (anchor := "none")
:::

:::en
*Zero on the right.* You have `zero_add : 0 + a = a`, with the zero on the left. Here it stands on
the right.
:::

:::de
*Null rechts.* Du hast `zero_add : 0 + a = a`, mit der Null links. Hier steht sie rechts.
:::

:::proofen
Your result becomes the lemma `add_zero`.
:::

:::proofde
Dein Ergebnis wird das Lemma `add_zero`.
:::
:::solution
```
rw [add_comm, zero_add]
```
:::
:::solution
```
rw [add_comm]
rw [zero_add]
```
:::
::::

:::::leanonly (proof := "(a b c : ℝ≥0∞) : a + (b + c) = c + (a + b)") (new := "add_assoc") (uses := "add_assoc, add_comm, add_right_comm, rw")
:::hint (anchor := "none")
:::

::::hint (anchor := "back")
:::en
New: `←`. `rw [← h]` rewrites from right to left: it puts the left side of `h` where its right side
stands. Tap `←`, or type `\l`.
:::

:::de
Neu: `←`. `rw [← h]` schreibt von rechts nach links um: Es setzt die linke Seite von `h` dorthin, wo
ihre rechte steht. Tippe `←` an, oder tippe `\l`.
:::
::::

:::solution
```
rw [← add_assoc, add_comm]
```
:::
:::solution
```
rw [← add_assoc]
rw [add_comm]
```
:::
:::solution
```
rw [add_comm c, add_assoc]
```
:::
:::::

:::::quiz (tactic := "rw [add_comm]") (statements := "(a b : ℝ≥0∞) : a + b = b + a ;; (a b c : ℝ≥0∞) : a + b + c = c + (a + b) ;; (a b c : ℝ≥0∞) : a + (b + c) = a + (c + b) ;; (a : ℝ≥0∞) : 0 + a = a + 0 ;; (a b : ℝ≥0∞) : a * b = b * a") (answer := "1, 2, 4") (context := "Lean/Rules.lean")
:::hint (anchor := "none")
:::

:::en
*Where does `rw` rewrite?* Which of these does `rw [add_comm]` prove, alone?
:::

:::de
*Wo schreibt `rw` um?* Welche davon beweist `rw [add_comm]` allein?
:::

::::hint (anchor := "solved")
:::en
`rw [add_comm]` turns round the *first* sum it finds, reading from the left, and then every copy of
exactly that sum. In `a + (b + c)` that is the whole left side, not `b + c`; for the inner sum, give
the rule its blanks: `rw [add_comm b c]`.
:::

:::de
`rw [add_comm]` dreht die *erste* Summe um, die es von links gelesen findet, und dann jede Kopie genau
dieser Summe. In `a + (b + c)` ist das die ganze linke Seite, nicht `b + c`; für die innere Summe gib
der Regel ihre Leerstellen: `rw [add_comm b c]`.
:::
::::
:::::

::::leanonly (proof := "(a : ℝ≥0∞) : 1 * a = ⟦a ‖ a, 1, 0⟧ ∧ 0 * a = ⟦0 ‖ a, 1, 0⟧") (lemma := "one_mul, zero_mul") (new := "mul_one, mul_comm, mul_zero") (uses := "mul_comm, mul_one, mul_zero, one_mul, zero_add, constructor, rw")
:::en
*One times, zero times.* Multiplying: you get `mul_one : a * 1 = a`, `mul_zero : a * 0 = 0` and `mul_comm : a * b = b * a`; the factor on the left is yours to prove.
:::

:::de
*Eins mal, null mal.* Multiplizieren: Du bekommst `mul_one : a * 1 = a`, `mul_zero : a * 0 = 0` und `mul_comm : a * b = b * a`; den Faktor links beweist du selbst.
:::

:::proofen
Your result becomes the lemmas `one_mul` and `zero_mul`.
:::

:::proofde
Dein Ergebnis wird zu den Lemmas `one_mul` und `zero_mul`.
:::
:::solution
```
constructor
rw [mul_comm, mul_one]
rw [mul_comm, mul_zero]
```
:::
:::solution
```
constructor
rw [mul_comm]
rw [mul_one]
rw [mul_comm]
rw [mul_zero]
```
:::
::::

::::leanonly (proof := "(a b c d : ℝ≥0∞) : (a + b) * (c + d) = a * c + a * d + (b * c + b * d)") (new := "add_mul, mul_add") (uses := "add_mul, mul_add, rw")
:::en
*Multiplying out.* `add_mul : (a + b) * c = a * c + b * c` and `mul_add : a * (b + c) = a * b + a * c`.
:::

:::de
*Ausmultiplizieren.* `add_mul : (a + b) * c = a * c + b * c` und `mul_add : a * (b + c) = a * b + a * c`.
:::
:::solution
```
rw [add_mul, mul_add, mul_add]
```
:::
:::solution
```
rw [add_mul]
rw [mul_add]
rw [mul_add]
```
:::
::::

:::::leanonly (proof := "(a b : ℝ≥0∞) : ⟦a - a + b ‖ a + b - a, b - a + a, a - a + b⟧ = b") (new := "tsub_self") (uses := "tsub_self, zero_add, add_zero, mul_zero, rw")
:::en
*Subtracting masses.* In Lean, masses are numbers in `ℝ≥0∞ = [0, ∞]` (`ENNReal`). Adding is as
usual, with `a + ∞ = ∞`. But `a - b : ℝ≥0∞` cannot be negative: `a - b = 0` when `b > a`. And with
`∞`: `∞ - b = ∞` for a finite `b`, `a - ∞ = 0`, in particular `∞ - ∞ = 0`.
:::

:::de
*Massen abziehen.* In Lean sind Massen Zahlen in `ℝ≥0∞ = [0, ∞]` (`ENNReal`). Addieren geht wie
gewohnt, mit `a + ∞ = ∞`. Aber `a - b : ℝ≥0∞` kann nicht negativ sein: `a - b = 0`, wenn `b > a`. Und
mit `∞`: `∞ - b = ∞` für ein endliches `b`, `a - ∞ = 0`, insbesondere `∞ - ∞ = 0`.
:::

::::hint (anchor := "wrong:a + b - a")
:::en
This does not hold for all `a b`: try `a = ∞`.
:::

:::de
Das gilt nicht für alle `a b`: Probier `a = ∞`.
:::
::::

::::hint (anchor := "wrong:b - a + a")
:::en
This does not hold for all `a b`: try `b < a`.
:::

:::de
Das gilt nicht für alle `a b`: Probier `b < a`.
:::
::::

:::proofen
`tsub_self : a - a = 0` holds for every `a`, also for `a = ∞`. (For a finite `a` also
`a + b - a = b`: the rule `ENNReal.add_sub_cancel_left`, in *The rest of the mass*.)
:::

:::proofde
`tsub_self : a - a = 0` gilt für jedes `a`, auch für `a = ∞`. (Für ein endliches `a` gilt auch
`a + b - a = b`: die Regel `ENNReal.add_sub_cancel_left`, in *Der Rest der Masse*.)
:::
:::solution
```
rw [tsub_self, zero_add]
```
:::
:::::

:::::leanonly (proof := "(a b : ℝ≥0∞) (h : a ≠ ∞) : a + b - a = b") (new := "ENNReal.add_sub_cancel_left, exact") (uses := "ENNReal.add_sub_cancel_left, exact, rw")
::::hint (anchor := "item:exact")
:::en
`exact h`: closes a goal that is exactly `h`.
:::

:::de
`exact h`: schließt ein Ziel, das genau `h` ist.
:::
::::

:::en
*Taking back.* What was added can be taken away again, if it is finite:
`ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`. For `∞` it fails: `∞` swallows,
`∞ + b = ∞`, so `∞ + b - ∞ = ∞ - ∞ = 0`.
:::

:::de
*Zurücknehmen.* Was addiert wurde, kann man wieder abziehen, wenn es endlich ist:
`ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`. Für `∞` geht es schief: `∞` verschluckt,
`∞ + b = ∞`, also `∞ + b - ∞ = ∞ - ∞ = 0`.
:::

:::proofen
`h : a ≠ ∞` is a hypothesis of this level, a rule of this level only. The rule needs it: write it
behind the rule, `ENNReal.add_sub_cancel_left h`; without it, `rw` leaves it as a second goal. Or at once `exact ENNReal.add_sub_cancel_left h`: the new tactic `exact h` closes a
goal that is exactly `h`.
:::

:::proofde
`h : a ≠ ∞` ist eine Annahme dieses Levels, eine Regel nur dieses Levels. Die Regel braucht sie:
Schreib sie hinter die Regel, `ENNReal.add_sub_cancel_left h`; ohne sie lässt `rw` sie als zweites
Ziel übrig. Oder gleich `exact ENNReal.add_sub_cancel_left h`: Die neue Taktik `exact h` schließt
ein Ziel, das genau `h` ist.
:::
:::solution
```
rw [ENNReal.add_sub_cancel_left h]
```
:::
:::solution
```
exact ENNReal.add_sub_cancel_left h
```
:::
:::::

:::::leanonly (proof := "(a b : ℝ≥0∞) : a ≤ b + a") (new := "le_self_add") (uses := "add_comm, le_self_add, add_assoc, exact, rw")
:::en
*At most.* `≤` on masses: a summand is at most the sum, `le_self_add : a ≤ a + c`.
:::

:::de
*Höchstens.* `≤` bei Massen: Ein Summand ist höchstens die Summe, `le_self_add : a ≤ a + c`.
:::

:::proofen
First turn the sum round, then `exact`.
:::

:::proofde
Dreh zuerst die Summe um, dann `exact`.
:::
:::solution
```
rw [add_comm]
exact le_self_add
```
:::
:::solution
```
rw [add_comm b a]
exact le_self_add
```
:::
:::::

::::leanonly (proof := "(a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ⟦∞ ‖ 0, 1, ∞⟧") (lemma := "ne_top_of_le_one") (new := "apply, ne_top_of_le_ne_top, ENNReal.one_ne_top") (uses := "ne_top_of_le_ne_top, ENNReal.one_ne_top, apply, exact")
:::en
*Finite.* What is at most one is finite: one is finite, and below it there is no `∞`.
:::

:::de
*Endlich.* Was höchstens eins ist, ist endlich: Eins ist endlich, und darunter gibt es kein `∞`.
:::

:::proofen
`ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞`. The new tactic `apply h` works backwards: the goal is
the conclusion of `h`, and what `h` still needs becomes the new goal. What `h` needs can also be
given along, `apply h h₁`: here `ENNReal.one_ne_top : 1 ≠ ∞`.
:::

:::proofde
`ne_top_of_le_ne_top : b ≠ ∞ → a ≤ b → a ≠ ∞`. Die neue Taktik `apply h` arbeitet rückwärts: Das
Ziel ist die Folgerung von `h`, und was `h` noch braucht, wird das neue Ziel. Was `h` braucht, kann
man auch gleich mitgeben, `apply h h₁`: hier `ENNReal.one_ne_top : 1 ≠ ∞`.
:::
:::solution
```
apply ne_top_of_le_ne_top ENNReal.one_ne_top
exact h
```
:::
:::solution
```
exact ne_top_of_le_ne_top ENNReal.one_ne_top h
```
:::
:::solution
```
apply ne_top_of_le_ne_top ENNReal.one_ne_top h
```
:::
::::

::::leanonly (proof := "(a b : ℝ≥0∞) (ha : a ≤ 1) (hb : b ≤ 1) : a + b - b - a = 0") (new := "lift, norm_cast, add_tsub_cancel_right") (uses := "ne_top_of_le_one, add_tsub_cancel_right, tsub_self, add_comm, ENNReal.add_sub_cancel_left, add_assoc, lift, norm_cast, rw")
:::en
*Without ∞.* `ℝ≥0` is `ℝ≥0∞` without `∞`. `lift a to ℝ≥0 using h` turns `a` into `↑a` with
`a : ℝ≥0`; the proof `h : a ≠ ∞` pays for it, here your lemma `ne_top_of_le_one a ha` (without `using h`,
`a ≠ ∞` is the next goal). In `ℝ≥0`,
taking away again holds without a condition: `add_tsub_cancel_right : a + b - b = a`. `norm_cast`
moves the arrows `↑` outward, and the goal becomes one in `ℝ≥0`.
:::

:::de
*Ohne ∞.* `ℝ≥0` ist `ℝ≥0∞` ohne `∞`. `lift a to ℝ≥0 using h` macht aus `a` ein `↑a` mit `a : ℝ≥0`;
der Beweis `h : a ≠ ∞` bezahlt dafür, hier dein Lemma `ne_top_of_le_one a ha` (ohne `using h` ist
`a ≠ ∞` das nächste Ziel). In `ℝ≥0` gilt das
Wieder-Abziehen ohne Bedingung: `add_tsub_cancel_right : a + b - b = a`. `norm_cast` schiebt die
Pfeile `↑` nach außen, und das Ziel wird eines in `ℝ≥0`.
:::

:::proofen
Lift `a` and `b`, then `norm_cast`.
:::

:::proofde
Hebe `a` und `b` an, dann `norm_cast`.
:::
:::solution
```
lift a to ℝ≥0 using ne_top_of_le_one a ha
lift b to ℝ≥0 using ne_top_of_le_one b hb
norm_cast
rw [add_tsub_cancel_right, tsub_self]
```
:::
:::solution
```
lift a to ℝ≥0 using ne_top_of_le_one a ha
lift b to ℝ≥0 using ne_top_of_le_one b hb
norm_cast
rw [add_tsub_cancel_right]
rw [tsub_self]
```
:::
:::solution
```
rw [add_comm, ENNReal.add_sub_cancel_left (ne_top_of_le_one b hb), tsub_self]
```
:::
:::solution
```
lift a to ℝ≥0
exact ne_top_of_le_one a ha
lift b to ℝ≥0
exact ne_top_of_le_one b hb
norm_cast
rw [add_tsub_cancel_right, tsub_self]
```
:::
::::

::::leanonly (proof := "(a b : ℝ≥0∞) (h : a ≠ ∞) : (a + b) * 1 - a = 0 + b") (uses := "mul_one, ENNReal.add_sub_cancel_left, zero_add, one_mul, add_zero, mul_zero, exact, rw")
:::hint (anchor := "none")
:::

:::en
*Boss: compute.* The rules of this world, one after the other.
:::

:::de
*Endgegner: Rechnen.* Die Regeln dieser Welt, eine nach der anderen.
:::
:::solution
```
rw [mul_one, ENNReal.add_sub_cancel_left h, zero_add]
```
:::
:::solution
```
rw [zero_add, mul_one]
exact ENNReal.add_sub_cancel_left h
```
:::
::::
