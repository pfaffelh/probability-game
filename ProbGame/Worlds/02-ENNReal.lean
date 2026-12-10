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
`ℝ≥0∞` always holds, and (non-probability) measures must allow for $`\infty` anyway. This has the disadvantage that concrete calculations do not happen in the field
$`\mathbb{R}`. In particular, $`a - b = 0` if $`b > a`, by definition. We will learn how to deal
with this in this world. In Lean:
:::

:::de
Maße nehmen in Lean Werte in $`[0, \infty]` ≡ `ℝ≥0∞` an. Das hat den Vorteil, dass Summierbarkeit in
`ℝ≥0∞` immer gilt, und (Nicht-Wahrscheinlichkeits-)Maße müssen $`\infty` ohnehin zulassen. Das hat den Nachteil, dass konkrete Rechnungen nicht im Körper $`\mathbb{R}`
stattfinden. Insbesondere ist $`a - b = 0` für $`b > a`, per Definition. Wie man damit umgeht,
lernen wir in dieser Welt. In Lean:
:::

```
-- written ℝ≥0: the real numbers r with 0 ≤ r
def NNReal := { r : ℝ // 0 ≤ r }
-- written ℝ≥0∞: [0, ∞), and ∞ on top
def ENNReal := WithTop ℝ≥0
```
::::


::::leanonly (proof := "(a b : ℝ≥0∞) : 0 + (a + b) = b + a") (new := "zero_add, add_comm, add_assoc, mul_one, mul_zero, mul_comm, add_mul, mul_add") (uses := "zero_add, add_comm, add_assoc, rw")
:::en
*Adding.* Two rules to start: `zero_add : 0 + a = a` and `add_comm : a + b = b + a`.
:::

:::de
*Addieren.* Zwei Regeln zum Anfang: `zero_add : 0 + a = a` und `add_comm : a + b = b + a`.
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

::::leanonly (proof := "(a : ℝ≥0∞) : a + 0 = ⟦a ‖ a, 0⟧") (lemma := "add_zero") (uses := "add_comm, zero_add, add_assoc, rw")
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

:::::leanonly (proof := "(a b c : ℝ≥0∞) : a + (b + c) = c + (a + b)") (uses := "add_assoc, add_comm, zero_add, add_zero, rw")
:::hint (anchor := "none")
:::

::::hint (anchor := "word:a + (b + c)")
:::en
For Lean, `a + b + c` is `(a + b) + c`.
:::

:::de
Für Lean ist `a + b + c` dasselbe wie `(a + b) + c`.
:::
::::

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
:::solution
```
rw [add_comm, add_comm b c, add_assoc, add_comm b a]
```
:::
:::::

:::::quiz (tactic := "rw [add_comm]") (statements := "(a b : ℝ≥0∞) : a + b = b + a ;; (a b c : ℝ≥0∞) : a + b + c = c + (a + b) ;; (a b c : ℝ≥0∞) : a + (b + c) = a + (c + b) ;; (a : ℝ≥0∞) : 0 + a = a + 0 ;; (a b : ℝ≥0∞) : a * b = b * a") (answer := "1, 2, 4") (context := "Lean/Rules.lean")
:::hint (anchor := "none")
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

::::leanonly (proof := "(a : ℝ≥0∞) : 1 * a = ⟦a ‖ a, 1, 0⟧ ∧ 0 * a = ⟦0 ‖ a, 1, 0⟧") (lemma := "one_mul, zero_mul") (uses := "mul_comm, mul_one, mul_zero, add_zero, add_mul, mul_add, zero_add, constructor, rw")
:::hint (anchor := "none")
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

::::leanonly (proof := "(a b c d : ℝ≥0∞) : (a + b) * (c + d) = a * c + a * d + (b * c + b * d)") (uses := "add_mul, mul_add, add_assoc, add_comm, add_zero, zero_add, mul_one, mul_zero, rw")
:::en
*Multiplying out.* Recall that `add_mul : (a + b) * c = a * c + b * c` and
`mul_add : a * (b + c) = a * b + a * c`.
:::

:::de
*Ausmultiplizieren.* Erinnere dich: `add_mul : (a + b) * c = a * c + b * c` und
`mul_add : a * (b + c) = a * b + a * c`.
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
:::solution
```
rw [mul_add, add_mul, add_mul]
rw [add_assoc, ← add_assoc (b * c), add_comm (b * c), add_assoc, ← add_assoc]
```
:::
::::

:::::leanonly (proof := "(a b : ℝ≥0∞) : ⟦a - a + b ‖ a + b - a, b - a + a, a - a + b⟧ = b") (new := "tsub_self, tsub_zero, ENNReal.add_sub_cancel_left, ENNReal.add_sub_cancel_right, add_tsub_cancel_of_le, ENNReal.sub_sub_cancel") (uses := "tsub_self, zero_add, tsub_zero, add_zero, add_comm, add_assoc, one_mul, zero_mul, rw")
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

:::solution
```
rw [tsub_self, zero_add]
```
:::
:::::

:::::leanonly (proof := "(a b : ℝ≥0∞) (h : a ≠ ∞) : a + b - a = b") (new := "exact") (uses := "ENNReal.add_sub_cancel_left, add_comm, ENNReal.add_sub_cancel_right, add_assoc, tsub_self, tsub_zero, add_zero, zero_add, exact, rw")
::::hint (anchor := "word:h : a ≠ ∞")
:::en
An assumption with the name `h`. Proofs are terms too: `h` is a proof of `a ≠ ∞`, and you use it
like a rule, `rw [… h]` or `exact h`.
:::

:::de
Eine Annahme mit dem Namen `h`. Auch Beweise sind Terme: `h` ist ein Beweis von `a ≠ ∞`, und du
benutzt ihn wie eine Regel, `rw [… h]` oder `exact h`.
:::
::::

::::hint (anchor := "item:exact")
:::en
`exact h`: closes a goal that is exactly `h`.
:::

:::de
`exact h`: schließt ein Ziel, das genau `h` ist.
:::
::::

:::en
*Taking back.*
:::

:::de
*Zurücknehmen.*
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
:::solution
```
rw [add_comm, ENNReal.add_sub_cancel_right h]
```
:::
:::::

:::::leanonly (proof := "(a b : ℝ≥0∞) : a ≤ b + a") (new := "le_self_add, top_add, add_top, ne_top_of_le_ne_top, ENNReal.one_ne_top") (uses := "add_comm, le_self_add, add_assoc, add_zero, zero_add, one_mul, zero_mul, exact, rw")
:::en
*At most.* `≤` on masses: a summand is at most the sum. New rules about `≤` and `∞` are in your inventory.
:::

:::de
*Höchstens.* `≤` bei Massen: Ein Summand ist höchstens die Summe. Neue Regeln zu `≤` und `∞` sind in deinem Inventar.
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

:::::leanonly (proof := "(a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ⟦∞ ‖ 0, 1, ∞⟧") (lemma := "ne_top_of_le_one") (new := "apply") (uses := "ne_top_of_le_ne_top, ENNReal.one_ne_top, one_mul, zero_mul, add_zero, top_add, apply, exact")
::::hint (anchor := "after:apply")
:::en
`apply` works backwards: a rule `A → B` (from `A` follows `B`) turns the goal `B` into the goal `A`;
`→` is the same arrow as in functions. `?b` is a place holder: Lean in principle knows what you mean,
but you have to provide a concrete value for `?b` in the next step. (Maybe it is `1`.)
:::

:::de
`apply` arbeitet rückwärts: Eine Regel `A → B` (aus `A` folgt `B`) macht aus dem Ziel `B` das Ziel
`A`; `→` ist derselbe Pfeil wie bei Funktionen. `?b` ist ein Platzhalter: Lean weiß im Prinzip, was du
meinst, aber du musst im nächsten Schritt einen konkreten Wert für `?b` angeben. (Vielleicht ist es `1`.)
:::
::::

:::en
*Finite.*
:::

:::de
*Endlich.*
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
:::::

:::::leanonly (proof := "(a b c : ℝ≥0∞) (h : a ≤ 1) : b ≤ (c + (b + a)) * 1 - a + 0 * c") (uses := "mul_one, zero_mul, add_zero, add_assoc, ENNReal.add_sub_cancel_right, ne_top_of_le_one, add_comm, le_self_add, ENNReal.add_sub_cancel_left, one_mul, mul_zero, zero_add, top_add, ne_top_of_le_ne_top, ENNReal.one_ne_top, add_top, apply, exact, rw")
::::hint (anchor := "item:ENNReal.add_sub_cancel_right")
:::en
A rule with a condition also goes into `rw` without its argument: Lean then asks for the condition afterwards, as a goal of its own.
:::

:::de
Eine Regel mit Bedingung geht auch ohne ihr Argument in `rw`: Dann fragt Lean die Bedingung danach ab, als eigenes Ziel.
:::
::::

:::en
*Boss.* Compute, take back, at most: the rules of this world together. What may be taken back here?
:::

:::de
*Endgegner.* Rechnen, zurücknehmen, höchstens: die Regeln dieser Welt zusammen. Was darf man hier
zurücknehmen?
:::

:::proofen
*Only tapping.* A rule with a condition goes into `rw` without its argument too: then Lean asks
for the condition afterwards, as a goal of its own.
:::

:::proofde
*Nur antippen.* Eine Regel mit Bedingung geht auch ohne ihr Argument in `rw`: Dann fragt Lean die
Bedingung danach ab, als eigenes Ziel.
:::
:::solution
```
rw [mul_one, zero_mul, add_zero, ← add_assoc, ENNReal.add_sub_cancel_right (ne_top_of_le_one a h), add_comm]
exact le_self_add
```
:::
:::solution
```
rw [zero_mul, add_zero, mul_one]
rw [← add_assoc, add_comm c b]
rw [ENNReal.add_sub_cancel_right (ne_top_of_le_one a h)]
exact le_self_add
```
:::
:::solution
```
rw [mul_one, zero_mul, add_zero, ← add_assoc, ENNReal.add_sub_cancel_right]
rw [add_comm]
exact le_self_add
apply ne_top_of_le_one
exact h
```
:::
:::solution
```
rw [mul_one, zero_mul, add_zero, add_comm c, add_comm b, add_assoc, ENNReal.add_sub_cancel_left (ne_top_of_le_one a h)]
exact le_self_add
```
:::
:::::
