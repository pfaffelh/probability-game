import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "ℝ" =>

%%%
htmlSplit := .never
number := false
file := "Real-Numbers"
%%%

::::hint (anchor := "intro")
:::en
Several finite computations are simplest in `ℝ` (and not in `ℝ≥0∞`), since `ℝ` is a field. For this
reason, we will learn how to transport a calculation from `ℝ≥0∞` to `ℝ` and do the calculation there.
The way between them:
:::

:::de
Viele endliche Rechnungen sind am einfachsten in `ℝ` (und nicht in `ℝ≥0∞`), weil `ℝ` ein Körper ist.
Deshalb lernen wir, wie man eine Rechnung von `ℝ≥0∞` nach `ℝ` bringt und sie dort ausführt. Der Weg
zwischen beiden:
:::

```
-- a real number as a mass; a negative one becomes 0
def ENNReal.ofReal (r : ℝ) : ℝ≥0∞
```
::::

:::en
The real numbers `ℝ`, where a minus undoes a plus, unlike in $`[0, \infty]`. This world is training:
computing with `ring`, `linear_combination`, `linarith` and `field_simp`. You need it in *\[0, 1\]*,
in *Multi-Stage Experiments* (a coin that stays) and in *Hypergeometric*. In Lean only.
:::

:::de
Die reellen Zahlen `ℝ`, in denen ein Minus ein Plus rückgängig macht, anders als in $`[0, \infty]`.
Diese Welt ist Training: Rechnen mit `ring`, `linear_combination`, `linarith` und `field_simp`. Du
brauchst sie in *\[0, 1\]*, in *Mehrstufige Experimente* (eine Münze, die bleibt) und in
*Hypergeometrisch*. Nur in Lean.
:::

::::leanonly (proof := "(a b : ℝ) : (a + b) * (a + b) = a * a + 2 * a * b + b * b") (new := "ring") (uses := "ring")
:::en
*Multiplying out.* In the real numbers you compute as you know it: the binomial formula.
:::

:::de
*Ausmultiplizieren.* In den reellen Zahlen rechnest du, wie du es kennst: die binomische Formel.
:::

:::proofen
A new tactic, `ring`. It proves an equation that holds by the laws of computing alone, whatever the
letters are: order of summands and factors, brackets, multiplying out. It uses no hypothesis and no
rule of the game.
:::

:::proofde
Eine neue Taktik, `ring`. Sie beweist eine Gleichung, die allein durch die Rechengesetze gilt, was
auch immer die Buchstaben sind: Reihenfolge von Summanden und Faktoren, Klammern, Ausmultiplizieren.
Sie benutzt keine Annahme und keine Spielregel.
:::
:::solution
```
ring
```
:::
::::

::::leanonly (proof := "(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (b + a)") (new := "ENNReal.ofReal_add") (uses := "ENNReal.ofReal_add, add_comm, add_assoc, rw")
:::en
*Sums, from `ℝ` to `ℝ≥0∞`.* `ENNReal.ofReal a` is the real number $`a` as a mass. A sum of masses is
the mass of the sum, when both numbers are $`\ge 0`.
:::

:::de
*Summen, von `ℝ` nach `ℝ≥0∞`.* `ENNReal.ofReal a` ist die reelle Zahl $`a` als Masse. Eine Summe von
Massen ist die Masse der Summe, wenn beide Zahlen $`\ge 0` sind.
:::

:::proofen
`ENNReal.ofReal_add (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal (a + b) = ENNReal.ofReal a +
ENNReal.ofReal b`, here from right to left; the hypotheses `ha` and `hb` go behind the rule.
:::

:::proofde
`ENNReal.ofReal_add (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal (a + b) = ENNReal.ofReal a +
ENNReal.ofReal b`, hier von rechts nach links; die Annahmen `ha` und `hb` kommen hinter die Regel.
:::
:::solution
```
rw [← ENNReal.ofReal_add ha hb, add_comm]
```
:::
::::

::::leanonly (proof := "(a b : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b)") (new := "ENNReal.ofReal_mul") (uses := "ENNReal.ofReal_mul, rw")
:::en
*Products, from `ℝ` to `ℝ≥0∞`.* A product of masses is the mass of the product; here one factor
$`\ge 0` is enough.
:::

:::de
*Produkte, von `ℝ` nach `ℝ≥0∞`.* Ein Produkt von Massen ist die Masse des Produkts; hier reicht ein
Faktor $`\ge 0`.
:::

:::proofen
`ENNReal.ofReal_mul (ha : 0 ≤ a) : ENNReal.ofReal (a * b) = ENNReal.ofReal a * ENNReal.ofReal b`.
:::

:::proofde
`ENNReal.ofReal_mul (ha : 0 ≤ a) : ENNReal.ofReal (a * b) = ENNReal.ofReal a * ENNReal.ofReal b`.
:::
:::solution
```
rw [ENNReal.ofReal_mul ha]
```
:::
::::

::::leanonly (proof := "(a : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal 1 - ENNReal.ofReal a = ENNReal.ofReal (1 - a)") (new := "ENNReal.ofReal_sub") (uses := "ENNReal.ofReal_sub, rw")
:::en
*Differences, from `ℝ` to `ℝ≥0∞`.* A difference of masses is the mass of the difference, when the
number taken away is $`\ge 0`. Even for $`a > 1` both sides agree: on the left the minus of `ℝ≥0∞`
stops at $`0`, on the right `ENNReal.ofReal` makes the negative number $`0`.
:::

:::de
*Differenzen, von `ℝ` nach `ℝ≥0∞`.* Eine Differenz von Massen ist die Masse der Differenz, wenn die
abgezogene Zahl $`\ge 0` ist. Sogar für $`a > 1` stimmen beide Seiten überein: Links hört das Minus
von `ℝ≥0∞` bei $`0` auf, rechts macht `ENNReal.ofReal` die negative Zahl zu $`0`.
:::

:::proofen
`ENNReal.ofReal_sub (p : ℝ) (hq : 0 ≤ q) : ENNReal.ofReal (p - q) = ENNReal.ofReal p - ENNReal.ofReal q`;
here `p` is `1`.
:::

:::proofde
`ENNReal.ofReal_sub (p : ℝ) (hq : 0 ≤ q) : ENNReal.ofReal (p - q) = ENNReal.ofReal p - ENNReal.ofReal q`;
hier ist `p` gleich `1`.
:::
:::solution
```
rw [ENNReal.ofReal_sub 1 ha]
```
:::
:::solution
```
rw [← ENNReal.ofReal_sub 1 ha]
```
:::
::::

::::leanonly (proof := "(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (2 * a * b)") (new := "mul_nonneg, congr") (uses := "ENNReal.ofReal_mul, ENNReal.ofReal_add, mul_nonneg, congr, ring, rw")
:::en
*A computation, carried to `ℝ`.* Bring the whole left side into one `ENNReal.ofReal`, then compare
what is inside, in `ℝ`, where `ring` computes.
:::

:::de
*Eine Rechnung, nach `ℝ` gebracht.* Bring die ganze linke Seite in ein `ENNReal.ofReal`, dann
vergleiche, was drinsteht, in `ℝ`, wo `ring` rechnet.
:::

:::proofen
The products with `ENNReal.ofReal_mul`, the sum with `ENNReal.ofReal_add`; it needs both summands
$`\ge 0`: `mul_nonneg ha hb : 0 ≤ a * b`. Then the new tactic `congr 1`: two sides `f x = f y` become
the goal `x = y`, here an equation in `ℝ`.
:::

:::proofde
Die Produkte mit `ENNReal.ofReal_mul`, die Summe mit `ENNReal.ofReal_add`; die braucht beide Summanden
$`\ge 0`: `mul_nonneg ha hb : 0 ≤ a * b`. Dann die neue Taktik `congr 1`: Aus zwei Seiten `f x = f y`
wird das Ziel `x = y`, hier eine Gleichung in `ℝ`.
:::
:::solution
```
rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_add (mul_nonneg ha hb) (mul_nonneg ha hb)]
congr 1
ring
```
:::
::::

::::leanonly (proof := "(x y : ℝ) (h : x - y = 2) : 2 * x = 2 * y + 4") (new := "linear_combination") (uses := "linear_combination")
:::en
*Twice a hypothesis.* From $`x - y = 2` follows $`2x = 2y + 4`: take the hypothesis twice. In the real numbers that is computing, and a tactic does it.
:::

:::de
*Zweimal eine Annahme.* Aus $`x - y = 2` folgt $`2x = 2y + 4`: Nimm die Annahme zweimal. In den reellen Zahlen ist das Rechnen, und eine Taktik erledigt es.
:::

:::proofen
The new tactic `linear_combination e`: the goal follows from the hypotheses in `e` by computing.
With `e = c * h`: the goal, left minus right, is `c` times `h`, left minus right; `ring` checks it.
Which `c`? With `1` it fails: try it.
:::

:::proofde
Die neue Taktik `linear_combination e`: Das Ziel folgt durch Rechnen aus den Annahmen in `e`. Mit
`e = c * h`: Das Ziel, links minus rechts, ist `c`-mal `h`, links minus rechts; `ring` prüft es.
Welches `c`? Mit `1` scheitert es: Probier es aus.
:::
:::solution
```
linear_combination 2 * h
```
:::
::::

::::leanonly (proof := "(p q r : ℝ) (h : (1 - p) * r = p * (1 - q)) : p * q + (1 - p) * r = p") (lemma := "balance") (uses := "linear_combination, ring, rw")
:::en
*Computing with a hypothesis.* The goal follows from `h` by computing: add `h` to it, and both sides agree.
:::

:::de
*Rechnen mit einer Annahme.* Das Ziel folgt aus `h` durch Rechnen: Zähl `h` dazu, und beide Seiten stimmen überein.
:::

:::proofen
Now `h` once is enough. What you prove is unlocked as `balance`.
:::

:::proofde
Jetzt reicht `h` einmal. Was du beweist, wird als `balance` freigeschaltet.
:::
:::solution
```
linear_combination h
```
:::
:::solution
```
rw [h]
ring
```
:::
::::

:::::leanonly (proof := "(a b : ℝ) (h : a + b = 1) (k : a = 2 * b) : a = ⟦2/3 ‖ 1/3, 1/2, 2/3⟧") (new := "linarith") (uses := "linarith, linear_combination, rw")
::::hint (anchor := "item:linarith")
:::en
`linarith` finds the factors by itself.
:::

:::de
`linarith` findet die Faktoren selbst.
:::
::::

::::hint (anchor := "gap")
:::en
At `true` twice as much as at `false`, and together one.
:::

:::de
Bei `true` doppelt so viel wie bei `false`, und zusammen eins.
:::
::::

:::en
*Two hypotheses.* A coin with mass $`a` at `true` and $`b` at `false`: together one (`h`), and at `true` twice as much as at `false` (`k`). How much lies at `true`?
:::

:::de
*Zwei Annahmen.* Eine Münze mit Masse $`a` bei `true` und $`b` bei `false`: zusammen eins (`h`), und bei `true` doppelt so viel wie bei `false` (`k`). Wie viel liegt bei `true`?
:::

:::proofen
Two hypotheses: `linear_combination` also takes a sum of them, such as `(c * h + d * k) / e`. Which
sum gets rid of $`b`?
:::

:::proofde
Zwei Annahmen: `linear_combination` nimmt auch eine Summe davon, etwa `(c * h + d * k) / e`. Welche
Summe wird $`b` los?
:::
:::solution
```
linear_combination (2 * h + k) / 3
```
:::
:::solution
```
linarith
```
:::
:::solution
```
rw [k] at h
rw [k]
linear_combination 2 * h / 3
```
:::
:::::

:::::leanonly (proof := "(a b : ℝ) (h : a + b ≠ 0) : a / (a + b) + b / (a + b) = ⟦1 ‖ 1, a + b, 1 / (a + b)⟧") (new := "field_simp") (uses := "field_simp")
::::hint (anchor := "item:field_simp")
:::en
`field_simp`: an equation between fractions, multiplied by its denominators.
:::

:::de
`field_simp`: eine Gleichung zwischen Brüchen, mit ihren Nennern multipliziert.
:::
::::

:::en
*Shares.* Two amounts $`a` and $`b`: the share of $`a` in the whole, and the share of $`b`. What are they together?
:::

:::de
*Anteile.* Zwei Mengen $`a` und $`b`: der Anteil von $`a` am Ganzen und der Anteil von $`b`. Was sind sie zusammen?
:::

:::proofen
An equation between fractions: the new tactic `field_simp` multiplies it by its denominators. It may do so, since they are not $`0`: that is `h`, and `field_simp` finds it by itself.
:::

:::proofde
Eine Gleichung zwischen Brüchen: Die neue Taktik `field_simp` multipliziert sie mit ihren Nennern. Das darf sie, weil sie nicht $`0` sind: Das ist `h`, und `field_simp` findet es selbst.
:::
:::solution
```
field_simp
```
:::
:::::

:::::leanonly (proof := "(p q r : ℝ) (h : r + 1 - q ≠ 0) (hp : p = ⟦r / (r + 1 - q) ‖ r / (r + 1 - q), r / (1 - q), (1 - q) / (r + 1 - q)⟧) : (1 - p) * r = p * (1 - q)") (new := "subst") (uses := "field_simp, linarith, ring, rw, subst")
::::hint (anchor := "item:subst")
:::en
`subst hp` puts the right side of `hp` for `p` everywhere.
:::

:::de
`subst hp` setzt überall die rechte Seite von `hp` für `p` ein.
:::
::::

::::hint (anchor := "gap")
:::en
Solve the balance $`(1 - p) r = p (1 - q)` for $`p`.
:::

:::de
Löse das Gleichgewicht $`(1 - p) r = p (1 - q)` nach $`p` auf.
:::
::::

:::en
*A balance, solved.* For which $`p` is $`(1 - p) r = p (1 - q)`? (In *Multi-Stage Experiments*: what flows to `true` is what flows back.)
:::

:::de
*Ein Gleichgewicht, aufgelöst.* Für welches $`p` ist $`(1 - p) r = p (1 - q)`? (In *Mehrstufige Experimente*: Was nach `true` fließt, ist gleich dem, was zurückfließt.)
:::

:::proofen
`hp` is a hypothesis, a rule of this level. What is left is an equation between fractions, and then
a computation.
:::

:::proofde
`hp` ist eine Annahme, eine Regel dieses Levels. Übrig bleibt eine Gleichung zwischen Brüchen, und
dann eine Rechnung.
:::
:::solution
```
rw [hp]
field_simp
ring
```
:::
:::solution
```
subst hp
field_simp
ring
```
:::
:::solution
```
rw [hp]
field_simp
linarith
```
:::
:::::

::::leanonly (proof := "(a b : ℝ≥0∞) (ha : a ≤ 1) (hb : b ≤ 1) : a + b - b - a = 0") (new := "lift, norm_cast, add_tsub_cancel_right") (uses := "ne_top_of_le_one, add_tsub_cancel_right, tsub_self, add_comm, ENNReal.add_sub_cancel_left, add_assoc, exact, lift, norm_cast, rw")
:::en
*Without ∞.* A second way out of `ℝ≥0∞`: `ℝ≥0` is `ℝ≥0∞` without `∞`. `lift a to ℝ≥0 using h` turns
`a` into `↑a` with `a : ℝ≥0`; the proof `h : a ≠ ∞` pays for it, here your lemma
`ne_top_of_le_one a ha` (without `using h`, `a ≠ ∞` is the next goal). In `ℝ≥0`, taking away again
holds without a condition: `add_tsub_cancel_right : a + b - b = a`. `norm_cast` moves the arrows `↑`
outward, and the goal becomes one in `ℝ≥0`. But `ℝ≥0` is not `ℝ`: taking away still stops at `0`. For
`1 - p` and `ring`, the way with `ENNReal.ofReal` stays.
:::

:::de
*Ohne ∞.* Ein zweiter Weg aus `ℝ≥0∞` heraus: `ℝ≥0` ist `ℝ≥0∞` ohne `∞`. `lift a to ℝ≥0 using h` macht
aus `a` ein `↑a` mit `a : ℝ≥0`; der Beweis `h : a ≠ ∞` bezahlt dafür, hier dein Lemma
`ne_top_of_le_one a ha` (ohne `using h` ist `a ≠ ∞` das nächste Ziel). In `ℝ≥0` gilt das
Wieder-Abziehen ohne Bedingung: `add_tsub_cancel_right : a + b - b = a`. `norm_cast` schiebt die Pfeile
`↑` nach außen, und das Ziel wird eines in `ℝ≥0`. Aber `ℝ≥0` ist nicht `ℝ`: Abziehen hört weiter bei
`0` auf. Für `1 - p` und `ring` bleibt der Weg mit `ENNReal.ofReal`.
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
