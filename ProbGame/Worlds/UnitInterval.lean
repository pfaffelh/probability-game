import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "\\[0, 1\\]" =>

%%%
htmlSplit := .never
number := false
file := "Unit-Interval"
%%%

:::en
Probabilities are numbers in `I` = $`[0, 1]`. A coin computes with them: `↑p` is $`p` as a mass in
`ℝ≥0∞`, `(p : ℝ)` the same number as a real number, and `σ p` is $`1 - p`, again in `I`. This world
practises the rules for them, as masses and as real numbers; the next worlds with coins use them.
In Lean only.
:::

:::de
Wahrscheinlichkeiten sind Zahlen in `I` = $`[0, 1]`. Eine Münze rechnet mit ihnen: `↑p` ist $`p` als
Masse in `ℝ≥0∞`, `(p : ℝ)` dieselbe Zahl als reelle Zahl, und `σ p` ist $`1 - p`, wieder in `I`.
Diese Welt übt die Regeln für sie, als Massen und als reelle Zahlen; die nächsten Welten mit Münzen
benutzen sie. Nur in Lean.
:::

::::leanonly (proof := "(p q : I) : ↑(p * q) + ↑(0 : I) = (↑q * ↑p : ℝ≥0∞) * ↑(1 : I)") (new := "push_cast, mass_mul, mass_zero, mass_one") (uses := "add_zero, mul_one, mul_comm, mass_mul, mass_zero, mass_one, zero_add, one_mul, push_cast, rw")
:::en
*Probabilities as masses.* A probability is a number `p` in `I`, the interval $`[0, 1]`; `↑p` is it
as a mass in `ℝ≥0∞`, and `σ p` is $`1 - p`, again in `I`. The product of two probabilities is again
one: `p * q` is in `I`. As masses: `mass_mul : ↑(p * q) = ↑p * ↑q`, `mass_zero : ↑(0 : I) = 0` and
`mass_one : ↑(1 : I) = 1`.
:::

:::de
*Wahrscheinlichkeiten als Massen.* Eine Wahrscheinlichkeit ist eine Zahl `p` in `I`, dem Intervall
$`[0, 1]`; `↑p` ist sie als Masse in `ℝ≥0∞`, und `σ p` ist $`1 - p`, wieder in `I`. Das Produkt zweier
Wahrscheinlichkeiten ist wieder eine: `p * q` liegt in `I`. Als Massen: `mass_mul : ↑(p * q) = ↑p *
↑q`, `mass_zero : ↑(0 : I) = 0` und `mass_one : ↑(1 : I) = 1`.
:::

:::proofen
The new tactic `push_cast` moves the arrows `↑` inward with these three rules, all at once.
:::

:::proofde
Die neue Taktik `push_cast` schiebt die Pfeile `↑` mit diesen drei Regeln nach innen, alle auf einmal.
:::
:::solution
```
push_cast
rw [add_zero, mul_one, mul_comm]
```
:::
:::solution
```
rw [mass_mul, mass_zero, mass_one, add_zero, mul_one, mul_comm]
```
:::
:::solution
```
rw [mass_zero, add_zero, mass_one, mul_one]
push_cast
rw [mul_comm]
```
:::
::::

::::leanonly (proof := "(p : I) : ↑(σ (σ p)) + (1 - ↑(σ p)) = (↑p + ↑p : ℝ≥0∞)") (new := "symm_twice, one_sub_symm") (uses := "symm_twice, one_sub_symm, push_cast, rw")
:::en
*The rest of the rest.* The rest of `σ p` to one is `p` again: `symm_twice : σ (σ p) = p`, and as
masses `one_sub_symm : 1 - ↑(σ p) = ↑p`. `push_cast` knows `symm_twice` too.
:::

:::de
*Der Rest vom Rest.* Der Rest von `σ p` bis eins ist wieder `p`: `symm_twice : σ (σ p) = p`, und als
Massen `one_sub_symm : 1 - ↑(σ p) = ↑p`. `push_cast` kennt auch `symm_twice`.
:::
:::solution
```
rw [symm_twice, one_sub_symm]
```
:::
:::solution
```
push_cast
rw [one_sub_symm]
```
:::
::::

::::leanonly (proof := "(p : I) (a : ℝ≥0∞) : ↑p + a - ↑p = a") (new := "mass_finite") (uses := "ENNReal.add_sub_cancel_left, mass_finite, exact, rw")
:::en
*A probability is finite.* `mass_finite p : ↑p ≠ ∞`: a number of `I` is at most one as a mass. So
what was added can be taken back.
:::

:::de
*Eine Wahrscheinlichkeit ist endlich.* `mass_finite p : ↑p ≠ ∞`: Eine Zahl aus `I` ist als Masse
höchstens eins. Was addiert wurde, kann man also wieder abziehen.
:::

:::proofen
`ENNReal.add_sub_cancel_left` needs `↑p ≠ ∞`; give it `mass_finite p`, behind the rule.
:::

:::proofde
`ENNReal.add_sub_cancel_left` braucht `↑p ≠ ∞`; gib ihr `mass_finite p`, hinter die Regel.
:::
:::solution
```
rw [ENNReal.add_sub_cancel_left (mass_finite p)]
```
:::
:::solution
```
rw [ENNReal.add_sub_cancel_left]
exact mass_finite p
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ)") (lemma := "mass_eq_ofReal") (uses := "rfl")
:::en
*A mass is a real number.* Masses live in $`[0, \infty]` (`ℝ≥0∞`): there is no minus there that would undo a plus, and `ring` cannot use $`p + (1 - p) = 1`. Real numbers (`ℝ`) can. The way there: `↑p` is the real number $`p`, made a mass by `ENNReal.ofReal`.
:::

:::de
*Eine Masse ist eine reelle Zahl.* Massen leben in $`[0, \infty]` (`ℝ≥0∞`): Dort gibt es kein Minus, das ein Plus rückgängig macht, und `ring` kann $`p + (1 - p) = 1` nicht benutzen. Reelle Zahlen (`ℝ`) können das. Der Weg dorthin: `↑p` ist die reelle Zahl $`p`, durch `ENNReal.ofReal` zur Masse gemacht.
:::

:::proofen
By definition. (Two arrows, two meanings: in `(p : ℝ)` the number $`p` of $`[0, 1]` as a real
number, in `(↑p : ℝ≥0∞)` as a mass.)
:::

:::proofde
Nach Definition. (Zwei Pfeile, zwei Bedeutungen: in `(p : ℝ)` die Zahl $`p` aus $`[0, 1]` als reelle
Zahl, in `(↑p : ℝ≥0∞)` als Masse.)
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(p q : I) : (↑p * ↑q : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) * q)") (new := "mass_mul_real") (uses := "mass_mul_real, mass_mul, exact, rfl, rw")
:::en
*Products.* A product of masses is the mass of the product of the real numbers.
:::

:::de
*Produkte.* Ein Produkt von Massen ist die Masse des Produkts der reellen Zahlen.
:::

:::proofen
`mass_mul_real : ↑p * ↑q = ENNReal.ofReal (p * q)`.
:::

:::proofde
`mass_mul_real : ↑p * ↑q = ENNReal.ofReal (p * q)`.
:::
:::solution
```
rw [mass_mul_real]
```
:::
:::solution
```
rw [← mass_mul]
rfl
```
:::
:::solution
```
exact mass_mul_real p q
```
:::
::::

::::leanonly (proof := "(p q r s : I) : ENNReal.ofReal ((p : ℝ) * q) + ENNReal.ofReal ((r : ℝ) * s) = ENNReal.ofReal ((p : ℝ) * q + r * s)") (new := "ENNReal.ofReal_add, real_mul_nonneg") (uses := "ENNReal.ofReal_add, real_mul_nonneg, <;>, apply, rw")
:::en
*Sums, with a condition.* `ENNReal.ofReal` turns a negative number into $`0`; so a sum goes through it only when both summands are $`\ge 0`. That is the hard part of the change: the conditions.
:::

:::de
*Summen, mit einer Bedingung.* `ENNReal.ofReal` macht aus einer negativen Zahl $`0`; deshalb geht eine Summe nur hindurch, wenn beide Summanden $`\ge 0` sind. Das ist das Schwierige am Wechsel: die Bedingungen.
:::

:::proofen
`ENNReal.ofReal_add (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal (a + b) = ENNReal.ofReal a + ENNReal.ofReal b`, here backwards (`←`). The two conditions go into the brackets: `real_mul_nonneg p q : 0 ≤ p * q` (a product of numbers in $`[0, 1]`).
:::

:::proofde
`ENNReal.ofReal_add (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal (a + b) = ENNReal.ofReal a + ENNReal.ofReal b`, hier rückwärts (`←`). Die zwei Bedingungen kommen in die Klammern: `real_mul_nonneg p q : 0 ≤ p * q` (ein Produkt von Zahlen aus $`[0, 1]`).
:::
:::solution
```
rw [← ENNReal.ofReal_add (real_mul_nonneg p q) (real_mul_nonneg r s)]
```
:::
:::solution
```
rw [ENNReal.ofReal_add (real_mul_nonneg p q) (real_mul_nonneg r s)]
```
:::
:::solution
```
rw [← ENNReal.ofReal_add]
apply real_mul_nonneg
apply real_mul_nonneg
```
:::
:::solution
```
rw [ENNReal.ofReal_add] <;> apply real_mul_nonneg
```
:::
::::

::::leanonly (proof := "(p : I) : (p : ℝ) + (σ p : I) = 1") (lemma := "add_symm_real") (new := "symm_real") (uses := "symm_real, ring, rw")
:::en
*1 − p, really.* In `ℝ`, `σ p` is really $`1 - p`, and now computing knows that $`p + (1 - p) = 1`.
:::

:::de
*1 − p, wirklich.* In `ℝ` ist `σ p` wirklich $`1 - p`, und jetzt weiß das Rechnen, dass $`p + (1 - p) = 1`.
:::

:::proofen
`symm_real : ↑(σ p) = 1 - ↑p` (as real numbers). What is left holds by computing: `ring`, from
*ℝ*. Your result becomes the lemma `add_symm_real`.
:::

:::proofde
`symm_real : ↑(σ p) = 1 - ↑p` (als reelle Zahlen). Was bleibt, gilt durch Rechnen: `ring`, aus
*ℝ*. Dein Ergebnis wird das Lemma `add_symm_real`.
:::
:::solution
```
rw [symm_real]
ring
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p + ↑(σ p) : ℝ≥0∞) = 1") (lemma := "add_symm_eq_one") (new := "real_nonneg, ENNReal.ofReal_one") (uses := "mass_eq_ofReal, ENNReal.ofReal_add, real_nonneg, add_symm_real, ENNReal.ofReal_one, rw, -add_symm_eq_one, -simp")
:::en
*p and its rest.* `σ p` is the rest of $`p` to one, also as masses. With masses as real numbers you
can prove it now; your result becomes the lemma `add_symm_eq_one`.
:::

:::de
*p und sein Rest.* `σ p` ist der Rest von $`p` bis eins, auch als Massen. Mit Massen als reellen
Zahlen kannst du das jetzt beweisen; dein Ergebnis wird das Lemma `add_symm_eq_one`.
:::

:::proofen
Write both masses as real numbers (`mass_eq_ofReal`) and the sum as one `ENNReal.ofReal`
(`ENNReal.ofReal_add`, which needs both `≥ 0`: the new rule `real_nonneg p : 0 ≤ (p : ℝ)`). Then your
lemma `add_symm_real` from the level before, and `ENNReal.ofReal_one : ENNReal.ofReal 1 = 1`. (`simp` is put away here.)
:::

:::proofde
Schreib beide Massen als reelle Zahlen (`mass_eq_ofReal`) und die Summe als ein `ENNReal.ofReal`
(`ENNReal.ofReal_add`, das beide `≥ 0` braucht: die neue Regel `real_nonneg p : 0 ≤ (p : ℝ)`). Dann
dein Lemma `add_symm_real` aus dem Level davor, und `ENNReal.ofReal_one : ENNReal.ofReal 1 = 1`. (`simp` ist hier weggelegt.)
:::
:::solution
```
rw [mass_eq_ofReal, mass_eq_ofReal, ← ENNReal.ofReal_add (real_nonneg p) (real_nonneg (σ p)), add_symm_real, ENNReal.ofReal_one]
```
:::
:::solution
```
rw [mass_eq_ofReal, mass_eq_ofReal]
rw [← ENNReal.ofReal_add (real_nonneg p) (real_nonneg (σ p))]
rw [add_symm_real]
rw [ENNReal.ofReal_one]
```
:::
::::

::::leanonly (proof := "(p : I) (b : ℝ≥0∞) : (↑p + b) * ↑(1 : I) - ↑p = 0 + b") (uses := "mass_one, mul_one, ENNReal.add_sub_cancel_left, mass_finite, zero_add, one_mul, add_zero, mul_zero, rw")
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
rw [mass_one, mul_one, ENNReal.add_sub_cancel_left (mass_finite p), zero_add]
```
:::
:::solution
```
rw [zero_add, mass_one, mul_one]
rw [ENNReal.add_sub_cancel_left (mass_finite p)]
```
:::
::::
