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
Probabilities are numbers in `I` = $`[0, 1]`, and `σ p` is $`1 - p`, again in `I`. This world proves
the rules for them that the coins will need. Its boss, in two parts: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` and
`1 - (↑(σ p) : ℝ≥0∞) = ↑p`, $`p` and its rest; every level before prepares it.

*Casts.* In Lean every number has a type, and `p : I` is not a real number: it is a pair, a real
number and the proof that it lies in $`[0, 1]`. To compute with `p` elsewhere, Lean brings it into
another type: a *cast*, written `↑p`. The same arrow stands for two casts here: `↑p : ℝ` is the real
number, without its proof, and `↑p : ℝ≥0∞` is $`p` as a mass (`ENNReal.ofReal` of the real number).
Which one is meant, the arrow does not say: the switch `↑:` in the tool bar shows the type at every
arrow. Rules such as `mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` carry a computation through a cast, and
`push_cast` moves the arrows inward. In Lean:
:::

:::de
Wahrscheinlichkeiten sind Zahlen in `I` = $`[0, 1]`, und `σ p` ist $`1 - p`, wieder in `I`. Diese Welt
beweist die Regeln für sie, die die Münzen brauchen. Ihr Endgegner, in zwei Teilen:
`(↑p + ↑(σ p) : ℝ≥0∞) = 1` und `1 - (↑(σ p) : ℝ≥0∞) = ↑p`, $`p` und sein Rest; jedes Level davor
bereitet darauf vor.

*Casts.* In Lean hat jede Zahl einen Typ, und `p : I` ist keine reelle Zahl: Es ist ein Paar, eine
reelle Zahl und der Beweis, dass sie in $`[0, 1]` liegt. Um mit `p` anderswo zu rechnen, bringt Lean
es in einen anderen Typ: ein *Cast*, geschrieben `↑p`. Derselbe Pfeil steht hier für zwei Casts:
`↑p : ℝ` ist die reelle Zahl, ohne ihren Beweis, und `↑p : ℝ≥0∞` ist $`p` als Masse (`ENNReal.ofReal`
der reellen Zahl). Welcher gemeint ist, sagt der Pfeil nicht: Der Schalter `↑:` in der Werkzeugleiste
zeigt den Typ an jedem Pfeil. Regeln wie `mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` tragen eine Rechnung durch
einen Cast, und `push_cast` schiebt die Pfeile nach innen. In Lean:
:::

```
-- I: the real numbers from 0 to 1, each with its proof
abbrev unitInterval : Set ℝ := Set.Icc 0 1
-- σ
def unitInterval.symm : I → I :=
  fun t => ⟨1 - t, …⟩
-- ↑p : ℝ    the real number of p
-- ↑p : ℝ≥0∞ the mass of p, ENNReal.ofReal ↑p
```
::::

:::en
Probabilities are numbers in `I` = $`[0, 1]`. A coin computes with them: `(↑p : ℝ≥0∞)` is $`p` as a mass in
`ℝ≥0∞`, `(p : ℝ)` the same number as a real number, and `σ p` is $`1 - p`, again in `I`. This world
practises the rules for them, as masses and as real numbers; the next worlds with coins use them.
In Lean only.
:::

:::de
Wahrscheinlichkeiten sind Zahlen in `I` = $`[0, 1]`. Eine Münze rechnet mit ihnen: `(↑p : ℝ≥0∞)` ist $`p` als
Masse in `ℝ≥0∞`, `(p : ℝ)` dieselbe Zahl als reelle Zahl, und `σ p` ist $`1 - p`, wieder in `I`.
Diese Welt übt die Regeln für sie, als Massen und als reelle Zahlen; die nächsten Welten mit Münzen
benutzen sie. Nur in Lean.
:::

:::::leanonly (proof := "(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)") (new := "push_cast, mass_mul, mass_zero, mass_one, mass_pow") (uses := "add_zero, mul_one, mul_comm, mass_mul, mass_pow, mass_zero, mass_one, zero_add, one_mul, push_cast, rw")
::::hint (anchor := "types")
:::en
New: the switch `↑:` shows the type at every arrow, `(↑p : ℝ)` or `(↑p : ℝ≥0∞)`. Tap it again to hide them.
:::

:::de
Neu: Der Schalter `↑:` zeigt an jedem Pfeil den Typ, `(↑p : ℝ)` oder `(↑p : ℝ≥0∞)`. Tippe ihn noch
einmal an, um sie wieder auszublenden.
:::
::::

::::hint (anchor := "item:push_cast")
:::en
`push_cast` turns `↑(p * q)` into `↑p * ↑q`: first each number a mass, then compute.
:::

:::de
`push_cast` macht aus `↑(p * q)` das Produkt `↑p * ↑q`: erst jede Zahl eine Masse, dann rechnen.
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
*Probabilities as masses.* A probability is a number `p` in `I`, the interval $`[0, 1]`; `(↑p : ℝ≥0∞)` is it
as a mass in `ℝ≥0∞`, and `σ p` is $`1 - p`, again in `I`. The product of two probabilities is again
one: `p * q` is in `I`. As masses: `mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q`, `mass_zero : (↑(0 : I) : ℝ≥0∞) = 0`,
`mass_one : (↑(1 : I) : ℝ≥0∞) = 1` and `mass_pow : (↑(p ^ n) : ℝ≥0∞) = ↑p ^ n`.
:::

:::de
*Wahrscheinlichkeiten als Massen.* Eine Wahrscheinlichkeit ist eine Zahl `p` in `I`, dem Intervall
$`[0, 1]`; `(↑p : ℝ≥0∞)` ist sie als Masse in `ℝ≥0∞`, und `σ p` ist $`1 - p`, wieder in `I`. Das Produkt zweier
Wahrscheinlichkeiten ist wieder eine: `p * q` liegt in `I`. Als Massen: `mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p *
↑q`, `mass_zero : (↑(0 : I) : ℝ≥0∞) = 0`, `mass_one : (↑(1 : I) : ℝ≥0∞) = 1` und `mass_pow : (↑(p ^ n) : ℝ≥0∞) = ↑p ^ n`.
:::

:::proofen
*`push_cast`.* `(↑(p * q) : ℝ≥0∞)` first computes `p * q` in `I` and then makes the result a mass;
`(↑p * ↑q : ℝ≥0∞)` first makes `p` and `q` masses and then multiplies in `ℝ≥0∞`. By `mass_mul` both
are the same. The new tactic `push_cast` rewrites the first form into the second, at every arrow
and with the four rules at once: the arrow moves inward, onto the single letters. Here
`↑(p ^ 2 * q)` becomes `↑p ^ 2 * ↑q`, `↑(0 : I)` becomes `0` and `↑(1 : I)` becomes `1`. After that
the rules of `ℝ≥0∞` such as `add_zero` and `mul_comm` apply; they do not look inside an arrow.
:::

:::proofde
*`push_cast`.* `(↑(p * q) : ℝ≥0∞)` rechnet erst `p * q` in `I` aus und macht das Ergebnis dann zu
einer Masse; `(↑p * ↑q : ℝ≥0∞)` macht erst `p` und `q` zu Massen und multipliziert dann in `ℝ≥0∞`.
Nach `mass_mul` ist beides dasselbe. Die neue Taktik `push_cast` schreibt die erste Form in die
zweite um, an jedem Pfeil und mit den vier Regeln auf einmal: Der Pfeil wandert nach innen, auf die
einzelnen Buchstaben. Hier wird `↑(p ^ 2 * q)` zu `↑p ^ 2 * ↑q`, `↑(0 : I)` zu `0` und `↑(1 : I)`
zu `1`. Danach greifen die Regeln von `ℝ≥0∞` wie `add_zero` und `mul_comm`; in einen Pfeil
hinein schauen sie nicht.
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

:::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) ∧ ((σ p : I) : ℝ) = 1 - p") (lemma := "mass_eq_ofReal, symm_real") (uses := "<;>, constructor, rfl, -norm")
::::hint (anchor := "word:σ p")
:::en
`σ p` is $`1 - p`, but of type `I`: the real number `1 - (↑p : ℝ)` with the proof that it lies in $`[0, 1]`
again.
:::

:::de
`σ p` ist $`1 - p`, aber vom Typ `I`: die reelle Zahl `1 - (↑p : ℝ)` mit dem Beweis, dass sie wieder in
$`[0, 1]` liegt.
:::
::::

:::en
*Two forms, one mass.* `(↑p : ℝ≥0∞)` is defined as `ENNReal.ofReal (↑p : ℝ)`: the same value, so `rfl`
proves it. `rw` does not see that; it looks for the written form. So from the next level on, the game
writes `ENNReal.ofReal (↑p : ℝ)` after each line as `(↑p : ℝ≥0∞)` again: one form for one mass.
`ENNReal.ofReal` stays only in front of a computation in `ℝ`, such as `ENNReal.ofReal (↑p * ↑q)`.
:::

:::de
*Zwei Schreibweisen, eine Masse.* `(↑p : ℝ≥0∞)` ist als `ENNReal.ofReal (↑p : ℝ)` definiert: derselbe
Wert, deshalb beweist `rfl` es. `rw` sieht das nicht; es sucht die geschriebene Form. Deshalb schreibt
das Spiel ab dem nächsten Level nach jeder Zeile `ENNReal.ofReal (↑p : ℝ)` wieder als `(↑p : ℝ≥0∞)`:
eine Schreibweise für eine Masse. `ENNReal.ofReal` bleibt nur vor einer Rechnung in `ℝ` stehen, etwa
`ENNReal.ofReal (↑p * ↑q)`.
:::
:::solution
```
constructor
rfl
rfl
```
:::
:::solution
```
constructor <;> rfl
```
:::
:::::

::::leanonly (proof := "(p : I) : σ (σ p) = p") (lemma := "symm_twice") (new := "Subtype.ext") (uses := "Subtype.ext, symm_real, apply, ring, rw")
:::en
*The rest of the rest.* The rest of `σ p` to one is `p` again: `σ (σ p) = p`. Both sides are numbers
of `I`, and two numbers of `I` are equal when their real numbers are:
`Subtype.ext : (↑a : ℝ) = ↑b → a = b`. After `apply Subtype.ext` the goal is in `ℝ`, where `symm_real`
and `ring` compute. Your result becomes the lemma `symm_twice`.
:::

:::de
*Der Rest vom Rest.* Der Rest von `σ p` bis eins ist wieder `p`: `σ (σ p) = p`. Beide Seiten sind
Zahlen in `I`, und zwei Zahlen in `I` sind gleich, wenn ihre reellen Zahlen gleich sind:
`Subtype.ext : (↑a : ℝ) = ↑b → a = b`. Nach `apply Subtype.ext` steht das Ziel in `ℝ`, wo `symm_real`
und `ring` rechnen. Dein Ergebnis wird zum Lemma `symm_twice`.
:::
:::solution
```
apply Subtype.ext
rw [symm_real, symm_real]
ring
```
:::
::::

::::leanonly (proof := "(p : I) : 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1") (lemma := "real_nonneg, real_le_one") (new := "p.2, p.2.1, p.2.2") (uses := "p.2, p.2.1, p.2.2, constructor, exact")
:::en
*Between 0 and 1.* A number `p : I` is a pair: the real number `(↑p : ℝ)` and the proof `p.2` that it lies
in $`[0, 1]`, that is `0 ≤ (↑p : ℝ) ∧ ↑p ≤ 1`. Its two halves are `p.2.1` and `p.2.2`. Your result becomes the
lemmas `real_nonneg` and `real_le_one`, for every number of `I`, also for `σ p`.
:::

:::de
*Zwischen 0 und 1.* Eine Zahl `p : I` ist ein Paar: die reelle Zahl `(↑p : ℝ)` und der Beweis `p.2`, dass
sie in $`[0, 1]` liegt, also `0 ≤ (↑p : ℝ) ∧ ↑p ≤ 1`. Seine zwei Hälften sind `p.2.1` und `p.2.2`. Dein Ergebnis wird
zu den Lemmas `real_nonneg` und `real_le_one`, für jede Zahl aus `I`, auch für `σ p`.
:::
:::solution
```
exact p.2
```
:::
:::solution
```
constructor
exact p.2.1
exact p.2.2
```
:::
::::

::::leanonly (proof := "(p q : I) : (↑p * ↑q : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) * q)") (lemma := "mass_mul_real") (new := "ENNReal.ofReal_mul") (uses := "ENNReal.ofReal_mul, real_nonneg, apply, rw")
:::en
*Products.* A product of masses is the mass of the product of the real numbers.
:::

:::de
*Produkte.* Ein Produkt von Massen ist die Masse des Produkts der reellen Zahlen.
:::

:::proofen
`ENNReal.ofReal_mul (hp : 0 ≤ a) : ENNReal.ofReal (a * b) = ENNReal.ofReal a * ENNReal.ofReal b` takes
the product on the right apart; its condition is `real_nonneg p`. After the line the game writes
`ENNReal.ofReal ↑p` as `↑p` again, and both sides agree. Your result becomes the lemma `mass_mul_real`.
:::

:::proofde
`ENNReal.ofReal_mul (hp : 0 ≤ a) : ENNReal.ofReal (a * b) = ENNReal.ofReal a * ENNReal.ofReal b` nimmt
das Produkt rechts auseinander; seine Bedingung ist `real_nonneg p`. Nach der Zeile schreibt das Spiel
`ENNReal.ofReal ↑p` wieder als `↑p`, und beide Seiten stimmen überein. Dein Ergebnis wird das Lemma
`mass_mul_real`.
:::
:::solution
```
rw [ENNReal.ofReal_mul (real_nonneg p)]
```
:::
:::solution
```
rw [ENNReal.ofReal_mul]
apply real_nonneg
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

::::leanonly (proof := "(x : ℝ) (p : I) (h : x = ↑p) : ENNReal.ofReal x = ↑p") (lemma := "ofReal_eq_mass") (uses := "rw")
:::en
*Back to a mass.* A computation in `ℝ` that comes out as the number of `p` is the mass `↑p`.
:::

:::de
*Zurück zur Masse.* Eine Rechnung in `ℝ`, die die Zahl von `p` ergibt, ist die Masse `↑p`.
:::

:::proofen
After `rw [h]` the left side is `ENNReal.ofReal ↑p`, and the game writes it as `↑p`. Your result becomes
the lemma `ofReal_eq_mass`: `apply ofReal_eq_mass` turns a goal `ENNReal.ofReal x = ↑p` into `x = ↑p`, in `ℝ`.
:::

:::proofde
Nach `rw [h]` steht links `ENNReal.ofReal ↑p`, und das Spiel schreibt es als `↑p`. Dein Ergebnis wird das
Lemma `ofReal_eq_mass`: `apply ofReal_eq_mass` macht aus einem Ziel `ENNReal.ofReal x = ↑p` das Ziel
`x = ↑p`, in `ℝ`.
:::
:::solution
```
rw [h]
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≤ 1") (lemma := "mass_I_le_one") (uses := "ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal, real_le_one, apply, exact, rw")
:::en
*At most one, as a mass.* Write `1` as `ENNReal.ofReal 1` (`ENNReal.ofReal_one`, backwards). `↑p` is
`ENNReal.ofReal ↑p` by definition, and `exact` and `apply` see through definitions: so
`ENNReal.ofReal_le_ofReal` carries `≤` over from `ℝ`.
:::

:::de
*Höchstens eins, als Masse.* Schreib `1` als `ENNReal.ofReal 1` (`ENNReal.ofReal_one`, rückwärts). `↑p`
ist nach Definition `ENNReal.ofReal ↑p`, und `exact` und `apply` sehen durch Definitionen hindurch: also
trägt `ENNReal.ofReal_le_ofReal` das `≤` aus `ℝ` herüber.
:::
:::solution
```
rw [← ENNReal.ofReal_one]
exact ENNReal.ofReal_le_ofReal (real_le_one p)
```
:::
:::solution
```
rw [← ENNReal.ofReal_one]
apply ENNReal.ofReal_le_ofReal
exact real_le_one p
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≠ ∞") (lemma := "mass_finite") (uses := "ne_top_of_le_one, mass_I_le_one, apply, exact")
:::en
*A probability is finite.* At most one, so not `∞`: your lemma `ne_top_of_le_one` from *ℝ≥0∞*.
:::

:::de
*Eine Wahrscheinlichkeit ist endlich.* Höchstens eins, also nicht `∞`: dein Lemma `ne_top_of_le_one`
aus *ℝ≥0∞*.
:::
:::solution
```
exact ne_top_of_le_one _ (mass_I_le_one p)
```
:::
:::solution
```
apply ne_top_of_le_one
exact mass_I_le_one p
```
:::
::::

::::leanonly (proof := "(p : I) : (↑(σ p) : ℝ≥0∞) = 1 - ↑p") (lemma := "mass_symm") (uses := "mass_eq_ofReal, symm_real, ENNReal.ofReal_sub, real_nonneg, ENNReal.ofReal_one, rw")
:::en
*The rest, as a mass.* `σ p` is $`1 - p` as a real number. Open the mass with `mass_eq_ofReal`, and
in the same line write `σ p` as `1 - p`; through `ENNReal.ofReal` the difference goes with
`ENNReal.ofReal_sub` from *ℝ*. Its condition: `0 ≤ p`.
:::

:::de
*Der Rest, als Masse.* `σ p` ist $`1 - p` als reelle Zahl. Öffne die Masse mit `mass_eq_ofReal` und
schreib in derselben Zeile `σ p` als `1 - p`; durch `ENNReal.ofReal` geht die Differenz mit
`ENNReal.ofReal_sub` aus *ℝ*. Seine Bedingung: `0 ≤ p`.
:::
:::solution
```
rw [mass_eq_ofReal, symm_real, ENNReal.ofReal_sub 1 (real_nonneg p), ENNReal.ofReal_one, mass_eq_ofReal]
```
:::
:::solution
```
rw [mass_eq_ofReal, symm_real]
rw [ENNReal.ofReal_sub 1 (real_nonneg p)]
rw [ENNReal.ofReal_one]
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
first. `(↑p : ℝ≥0∞) ≠ 0` is `mass_ne_zero h`, and `(↑p : ℝ≥0∞) ≠ ∞` is `mass_finite p`. Your result becomes the lemma
`mass_mul_div`.
:::

:::proofde
`ENNReal.mul_div_cancel_right (h₀ : b ≠ 0) (h₁ : b ≠ ∞) : a * b / b = b`, also dreh das Produkt zuerst
um. `(↑p : ℝ≥0∞) ≠ 0` ist `mass_ne_zero h`, und `(↑p : ℝ≥0∞) ≠ ∞` ist `mass_finite p`. Dein Ergebnis wird das Lemma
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

::::leanonly (proof := "(p : I) : (↑p + ↑(σ p) : ℝ≥0∞) = 1") (lemma := "add_symm_eq_one") (uses := "mass_symm, add_tsub_cancel_of_le, mass_I_le_one, mass_eq_ofReal, ENNReal.ofReal_add, symm_real, ENNReal.ofReal_one, real_nonneg, apply, congr, ring, rw, -simp")
:::hint (anchor := "none")
:::

:::en
*Boss, part 1: p and its rest.* What this world prepared, together: $`p` and its rest $`1 - p` make
one. Two ways. In `ℝ≥0∞`: `mass_symm` makes the rest `1 - ↑p`, and adding back what was taken away
needs `(↑p : ℝ≥0∞) ≤ 1`, `add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`. Or in `ℝ`: in one
`rw` both masses as `ENNReal.ofReal` and the sum inside (its conditions: `real_nonneg`), then `ring`.
:::

:::de
*Endgegner, Teil 1: p und sein Rest.* Was diese Welt vorbereitet hat, zusammen: $`p` und sein Rest
$`1 - p` ergeben eins. Zwei Wege. In `ℝ≥0∞`: `mass_symm` macht den Rest zu `1 - ↑p`, und das
Zurück-Addieren des Abgezogenen braucht `(↑p : ℝ≥0∞) ≤ 1`, `add_tsub_cancel_of_le (h : a ≤ b) : a +
(b - a) = b`. Oder in `ℝ`: in einem `rw` beide Massen als `ENNReal.ofReal` und die
Summe nach innen (ihre Bedingungen: `real_nonneg`), dann `ring`.
:::
:::solution
```
rw [mass_symm, add_tsub_cancel_of_le (mass_I_le_one p)]
```
:::
:::solution
```
rw [mass_symm]
rw [add_tsub_cancel_of_le (mass_I_le_one p)]
```
:::
:::solution
```
rw [mass_eq_ofReal p, mass_eq_ofReal (σ p), ← ENNReal.ofReal_add, symm_real, ← ENNReal.ofReal_one]
congr 1
ring
apply real_nonneg
apply real_nonneg
```
:::
::::

::::leanonly (proof := "(p : I) : 1 - (↑(σ p) : ℝ≥0∞) = ↑p") (lemma := "one_sub_symm") (uses := "mass_symm, ENNReal.sub_sub_cancel, ENNReal.one_ne_top, mass_I_le_one, mass_eq_ofReal, ENNReal.ofReal_one, ENNReal.ofReal_sub, real_nonneg, symm_real, ofReal_eq_mass, apply, ring, rw, -simp")
:::hint (anchor := "none")
:::

:::en
*Boss, part 2: the rest of the rest.* One minus the rest is $`p` again. In `ℝ≥0∞`: taking away twice
needs two conditions, `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`. Or in
`ℝ`: in one `rw` the difference inside (`ENNReal.ofReal_sub`, its condition `real_nonneg`), back with
`ofReal_eq_mass`, and `ring`.
:::

:::de
*Endgegner, Teil 2: der Rest vom Rest.* Eins minus der Rest ist wieder $`p`. In `ℝ≥0∞`: zweimal
abziehen braucht zwei Bedingungen, `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) =
a`. Oder in `ℝ`: in einem `rw` die Differenz nach innen (`ENNReal.ofReal_sub`, ihre Bedingung
`real_nonneg`), zurück mit `ofReal_eq_mass`, und `ring`.
:::
:::solution
```
rw [mass_symm, ENNReal.sub_sub_cancel ENNReal.one_ne_top (mass_I_le_one p)]
```
:::
:::solution
```
rw [mass_symm]
rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top (mass_I_le_one p)]
```
:::
:::solution
```
rw [mass_eq_ofReal (σ p), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (real_nonneg (σ p)), symm_real]
apply ofReal_eq_mass
ring
```
:::
::::
