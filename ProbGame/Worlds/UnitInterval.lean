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

::::hint (anchor := "intro")
:::en
Probabilities are numbers in `I` = $`[0, 1]`. `↑p` is $`p` as a mass, and `σ p` is $`1 - p`, again
in `I`. This world proves the rules for them that the coins will need. In Lean:
:::

:::de
Wahrscheinlichkeiten sind Zahlen in `I` = $`[0, 1]`. `↑p` ist $`p` als Masse, und `σ p` ist $`1 - p`,
wieder in `I`. Diese Welt beweist die Regeln für sie, die die Münzen brauchen. In Lean:
:::

```
-- I
abbrev unitInterval : Set ℝ := Set.Icc 0 1
-- σ
def unitInterval.symm : I → I :=
  fun t => ⟨1 - t, …⟩
```
::::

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

:::::leanonly (proof := "(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)") (new := "push_cast, mass_mul, mass_zero, mass_one, mass_pow") (uses := "add_zero, mul_one, mul_comm, mass_mul, mass_pow, mass_zero, mass_one, zero_add, one_mul, push_cast, rw")
::::hint (anchor := "item:push_cast")
:::en
`push_cast` moves the arrows `↑` inward.
:::

:::de
`push_cast` schiebt die Pfeile `↑` nach innen.
:::
::::

::::hint (anchor := "item:mass_mul")
::::

::::hint (anchor := "item:mass_zero")
::::

::::hint (anchor := "item:mass_one")
::::

::::hint (anchor := "item:mass_pow")
::::

:::en
*Probabilities as masses.* A probability is a number `p` in `I`, the interval $`[0, 1]`; `↑p` is it
as a mass in `ℝ≥0∞`, and `σ p` is $`1 - p`, again in `I`. The product of two probabilities is again
one: `p * q` is in `I`. As masses: `mass_mul : ↑(p * q) = ↑p * ↑q`, `mass_zero : ↑(0 : I) = 0`,
`mass_one : ↑(1 : I) = 1` and `mass_pow : ↑(p ^ n) = ↑p ^ n`.
:::

:::de
*Wahrscheinlichkeiten als Massen.* Eine Wahrscheinlichkeit ist eine Zahl `p` in `I`, dem Intervall
$`[0, 1]`; `↑p` ist sie als Masse in `ℝ≥0∞`, und `σ p` ist $`1 - p`, wieder in `I`. Das Produkt zweier
Wahrscheinlichkeiten ist wieder eine: `p * q` liegt in `I`. Als Massen: `mass_mul : ↑(p * q) = ↑p *
↑q`, `mass_zero : ↑(0 : I) = 0`, `mass_one : ↑(1 : I) = 1` und `mass_pow : ↑(p ^ n) = ↑p ^ n`.
:::

:::proofen
The new tactic `push_cast` moves the arrows `↑` inward with these four rules, all at once.
:::

:::proofde
Die neue Taktik `push_cast` schiebt die Pfeile `↑` mit diesen vier Regeln nach innen, alle auf einmal.
:::
:::solution
```
push_cast
rw [add_zero, mul_one, mul_comm]
```
:::
:::solution
```
rw [mass_mul, mass_pow, mass_zero, mass_one, add_zero, mul_one, mul_comm]
```
:::
:::::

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

::::leanonly (proof := "(p q : I) : ↑p + ↑q - ↑q - ↑p = (0 : ℝ≥0∞)") (new := "lift, norm_cast, add_tsub_cancel_right") (uses := "mass_finite, add_tsub_cancel_right, tsub_self, add_comm, ENNReal.add_sub_cancel_left, add_assoc, lift, norm_cast, rw")
:::en
*Without ∞.* `lift (↑p : ℝ≥0∞) to ℝ≥0 using mass_finite p with x` writes the mass `↑p` as `↑x` with
`x : ℝ≥0`; `mass_finite p` pays for it. In `ℝ≥0` there is no `∞`, so taking away again works without
a condition: `add_tsub_cancel_right : a + b - b = a`. `norm_cast` moves the arrows outward, the other
way than `push_cast`, and the goal becomes one in `ℝ≥0`.
:::

:::de
*Ohne ∞.* `lift (↑p : ℝ≥0∞) to ℝ≥0 using mass_finite p with x` schreibt die Masse `↑p` als `↑x` mit
`x : ℝ≥0`; `mass_finite p` bezahlt dafür. In `ℝ≥0` gibt es kein `∞`, also klappt das Wieder-Abziehen
ohne Bedingung: `add_tsub_cancel_right : a + b - b = a`. `norm_cast` schiebt die Pfeile nach außen,
andersherum als `push_cast`, und das Ziel wird eines in `ℝ≥0`.
:::

:::proofen
Lift `↑p` and `↑q`, then `norm_cast`.
:::

:::proofde
Hebe `↑p` und `↑q` an, dann `norm_cast`.
:::
:::solution
```
lift (↑p : ℝ≥0∞) to ℝ≥0 using mass_finite p with x
lift (↑q : ℝ≥0∞) to ℝ≥0 using mass_finite q with y
norm_cast
rw [add_tsub_cancel_right, tsub_self]
```
:::
:::solution
```
lift (↑p : ℝ≥0∞) to ℝ≥0 using mass_finite p with x
lift (↑q : ℝ≥0∞) to ℝ≥0 using mass_finite q with y
norm_cast
rw [add_tsub_cancel_right]
rw [tsub_self]
```
:::
:::solution
```
rw [add_comm, ENNReal.add_sub_cancel_left (mass_finite q), tsub_self]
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

::::leanonly (proof := "(p q r s : I) : ENNReal.ofReal ((p : ℝ) * q) + ENNReal.ofReal ((r : ℝ) * s) = ENNReal.ofReal ((p : ℝ) * q + r * s)") (new := "real_mul_nonneg") (uses := "ENNReal.ofReal_add, real_mul_nonneg, <;>, apply, rw")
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

::::leanonly (proof := "(p : I) : (↑(σ p) : ℝ≥0∞) = 1 - ↑p ∧ 1 - (↑(σ p) : ℝ≥0∞) = ↑p") (lemma := "mass_symm, one_sub_symm") (new := "ENNReal.add_sub_cancel_right") (uses := "add_symm_eq_one, ENNReal.add_sub_cancel_left, mass_finite, ENNReal.add_sub_cancel_right, constructor, rw")
:::en
*The rest, as a mass.* `σ p` is $`1 - p`, also as masses: both ways round. The minus of `ℝ≥0∞` is
fine here, since `↑p` is finite.
:::

:::de
*Der Rest, als Masse.* `σ p` ist $`1 - p`, auch als Massen: in beide Richtungen. Das Minus von `ℝ≥0∞`
geht hier gut, weil `↑p` endlich ist.
:::

:::proofen
Write `1` as `↑p + ↑(σ p)` (your `add_symm_eq_one`, from right to left) and take back what was added:
`ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`, and the new rule
`ENNReal.add_sub_cancel_right (h : b ≠ ∞) : a + b - b = a`. Your result becomes the lemmas
`mass_symm` and `one_sub_symm`.
:::

:::proofde
Schreib `1` als `↑p + ↑(σ p)` (dein `add_symm_eq_one`, von rechts nach links) und nimm zurück, was
addiert wurde: `ENNReal.add_sub_cancel_left (h : a ≠ ∞) : a + b - a = b`, und die neue Regel
`ENNReal.add_sub_cancel_right (h : b ≠ ∞) : a + b - b = a`. Dein Ergebnis wird zu den Lemmas
`mass_symm` und `one_sub_symm`.
:::
:::solution
```
constructor
rw [← add_symm_eq_one p, ENNReal.add_sub_cancel_left (mass_finite p)]
rw [← add_symm_eq_one p, ENNReal.add_sub_cancel_right (mass_finite (σ p))]
```
:::
::::

::::leanonly (proof := "(a : ℝ≥0∞) (p : I) (h : a + ↑p = 1) : a = ↑(σ p)") (lemma := "eq_symm_of_add") (uses := "mass_symm, ENNReal.add_sub_cancel_right, mass_finite, rw")
:::en
*What is left to one.* If `a` and `p` add up to `1`, then `a` is the mass `σ p`, that is $`1 - p`.
:::

:::de
*Was zu eins fehlt.* Ergeben `a` und `p` zusammen `1`, dann ist `a` die Masse `σ p`, also $`1 - p`.
:::

:::proofen
`mass_symm`, then `h` from right to left, and take back what was added. Your result becomes the
lemma `eq_symm_of_add`.
:::

:::proofde
`mass_symm`, dann `h` von rechts nach links, und nimm zurück, was addiert wurde. Dein Ergebnis wird
das Lemma `eq_symm_of_add`.
:::
:::solution
```
rw [mass_symm, ← h, ENNReal.add_sub_cancel_right (mass_finite p)]
```
:::
::::

::::leanonly (proof := "(p : I) : ↑(σ (σ p)) + (1 - ↑(σ p)) = (↑p + ↑p : ℝ≥0∞)") (new := "symm_twice") (uses := "symm_twice, one_sub_symm, push_cast, rw")
:::en
*The rest of the rest.* The rest of `σ p` to one is `p` again: `symm_twice : σ (σ p) = p`; and your
`one_sub_symm : 1 - ↑(σ p) = ↑p`. `push_cast` knows `symm_twice` too.
:::

:::de
*Der Rest vom Rest.* Der Rest von `σ p` bis eins ist wieder `p`: `symm_twice : σ (σ p) = p`; und dein
`one_sub_symm : 1 - ↑(σ p) = ↑p`. `push_cast` kennt auch `symm_twice`.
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

::::leanonly (proof := "(p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a") (lemma := "mass_mul_div") (new := "mass_ne_zero, ENNReal.mul_div_cancel_right") (uses := "mul_comm, ENNReal.mul_div_cancel_right, mass_ne_zero, mass_finite, exact, rw")
:::en
*Taken and divided away.* A probability that is not $`0`: multiply by it and divide by it, and nothing
has changed.
:::

:::de
*Genommen und weggeteilt.* Eine Wahrscheinlichkeit, die nicht $`0` ist: Multiplizier mit ihr und teile
durch sie, und nichts hat sich geändert.
:::

:::proofen
`ENNReal.mul_div_cancel_right (h₀ : b ≠ 0) (h₁ : b ≠ ∞) : a * b / b = b`, so turn the product round
first. `↑p ≠ 0` is `mass_ne_zero h`, and `↑p ≠ ∞` is `mass_finite p`. Your result becomes the lemma
`mass_mul_div`.
:::

:::proofde
`ENNReal.mul_div_cancel_right (h₀ : b ≠ 0) (h₁ : b ≠ ∞) : a * b / b = b`, also dreh das Produkt zuerst
um. `↑p ≠ 0` ist `mass_ne_zero h`, und `↑p ≠ ∞` ist `mass_finite p`. Dein Ergebnis wird das Lemma
`mass_mul_div`.
:::
:::solution
```
rw [mul_comm]
exact ENNReal.mul_div_cancel_right (mass_ne_zero h) (mass_finite p)
```
:::
:::solution
```
rw [mul_comm, ENNReal.mul_div_cancel_right (mass_ne_zero h) (mass_finite p)]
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
