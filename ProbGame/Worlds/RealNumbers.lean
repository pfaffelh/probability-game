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

::::leanonly (proof := "(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal a + ENNReal.ofReal b = ENNReal.ofReal (b + a)") (new := "ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_sub, ENNReal.ofReal_one, ENNReal.ofReal_zero, ENNReal.ofReal_le_ofReal, mul_nonneg, add_nonneg") (uses := "ENNReal.ofReal_add, add_comm, add_assoc, rw")
:::en
*Sums, from `ℝ` to `ℝ≥0∞`.* `ENNReal.ofReal a` is the real number $`a` as a mass. Your inventory now
has the rules for the way between `ℝ` and `ℝ≥0∞`; most need conditions $`\ge 0`, and the hypotheses
`ha`, `hb` go behind the rule. A sum of masses is the mass of the sum, when both numbers are $`\ge 0`.
:::

:::de
*Summen, von `ℝ` nach `ℝ≥0∞`.* `ENNReal.ofReal a` ist die reelle Zahl $`a` als Masse. Dein Inventar hat
jetzt die Regeln für den Weg zwischen `ℝ` und `ℝ≥0∞`; die meisten brauchen Bedingungen $`\ge 0`, und
die Annahmen `ha`, `hb` kommen hinter die Regel. Eine Summe von Massen ist die Masse der Summe, wenn
beide Zahlen $`\ge 0` sind.
:::

:::solution
```
rw [← ENNReal.ofReal_add ha hb, add_comm]
```
:::
::::

::::leanonly (proof := "(a b : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (a * b)") (uses := "ENNReal.ofReal_mul, rw")
:::en
*Products, from `ℝ` to `ℝ≥0∞`.* A product of masses is the mass of the product; here one factor
$`\ge 0` is enough.
:::

:::de
*Produkte, von `ℝ` nach `ℝ≥0∞`.* Ein Produkt von Massen ist die Masse des Produkts; hier reicht ein
Faktor $`\ge 0`.
:::

:::solution
```
rw [ENNReal.ofReal_mul ha]
```
:::
::::

::::leanonly (proof := "(a : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal 1 - ENNReal.ofReal a = ENNReal.ofReal (1 - a)") (uses := "ENNReal.ofReal_sub, rw")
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

::::leanonly (proof := "(a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal a * ENNReal.ofReal b + ENNReal.ofReal a * ENNReal.ofReal b = ENNReal.ofReal (2 * a * b)") (new := "congr") (uses := "ENNReal.ofReal_mul, ENNReal.ofReal_add, mul_nonneg, congr, ring, rw")
:::en
*A computation, carried to `ℝ`.* Bring the whole left side into one `ENNReal.ofReal`, then compare
what is inside, in `ℝ`, where `ring` computes.
:::

:::de
*Eine Rechnung, nach `ℝ` gebracht.* Bring die ganze linke Seite in ein `ENNReal.ofReal`, dann
vergleiche, was drinsteht, in `ℝ`, wo `ring` rechnet.
:::

:::proofen
The products, then the sum, each into one `ENNReal.ofReal`; the sum needs both summands $`\ge 0`.
Then the new tactic `congr 1`: two sides `f x = f y` become
the goal `x = y`, here an equation in `ℝ`.
:::

:::proofde
Erst die Produkte, dann die Summe, jeweils in ein `ENNReal.ofReal`; die Summe braucht beide Summanden
$`\ge 0`. Dann die neue Taktik `congr 1`: Aus zwei Seiten `f x = f y`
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

:::::quiz (tactic := "ring") (statements := "(a b : ℝ) : (a - b) * (a + b) = a ^ 2 - b ^ 2 ;; (x y : ℝ) (h : x = y + 1) : x - y = 1 ;; (a : ℝ) (h : a ≠ 0) : a / a = 1 ;; (a : ℝ) : a / 2 + a / 2 = a ;; (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + b ^ 2") (answer := "1, 4") (context := "Lean/Rules.lean")
:::hint (anchor := "none")
:::

:::en
*What does `ring` prove?* Which of these does `ring` prove, alone?
:::

:::de
*Was beweist `ring`?* Welche davon beweist `ring` allein?
:::

::::hint (anchor := "solved")
:::en
`ring` computes with the rules of a commutative ring, and divides by numbers like `2`. It uses no
hypothesis (for that: the next levels), and it does not know that `a / a = 1`, since that needs
`a ≠ 0` (for that: `field_simp`, later). And `(a + b) ^ 2 = a ^ 2 + b ^ 2` is false.
:::

:::de
`ring` rechnet mit den Regeln eines kommutativen Rings und teilt durch Zahlen wie `2`. Es benutzt
keine Annahme (dafür: die nächsten Level), und es weiß nicht, dass `a / a = 1`, denn das braucht
`a ≠ 0` (dafür: `field_simp`, später). Und `(a + b) ^ 2 = a ^ 2 + b ^ 2` ist falsch.
:::
::::
:::::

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
