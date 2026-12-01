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

:::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) ∧ ((σ p : I) : ℝ) = 1 - p") (lemma := "mass_eq_ofReal, symm_real") (new := "symm_twice, real_nonneg, real_le_one") (uses := "<;>, constructor, rfl, -norm")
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

*Given.* Three facts about `I` come with the game: `symm_twice : σ (σ p) = p`,
`real_nonneg p : 0 ≤ (↑p : ℝ)` and `real_le_one p : (↑p : ℝ) ≤ 1`.
:::

:::de
*Zwei Schreibweisen, eine Masse.* `(↑p : ℝ≥0∞)` ist als `ENNReal.ofReal (↑p : ℝ)` definiert: derselbe
Wert, deshalb beweist `rfl` es. `rw` sieht das nicht; es sucht die geschriebene Form. Deshalb schreibt
das Spiel ab dem nächsten Level nach jeder Zeile `ENNReal.ofReal (↑p : ℝ)` wieder als `(↑p : ℝ≥0∞)`:
eine Schreibweise für eine Masse. `ENNReal.ofReal` bleibt nur vor einer Rechnung in `ℝ` stehen, etwa
`ENNReal.ofReal (↑p * ↑q)`.

*Gegeben.* Drei Tatsachen über `I` bringt das Spiel mit: `symm_twice : σ (σ p) = p`,
`real_nonneg p : 0 ≤ (↑p : ℝ)` und `real_le_one p : (↑p : ℝ) ≤ 1`.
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

::::leanonly (proof := "(p q : I) : (↑p * ↑q : ℝ≥0∞) = ENNReal.ofReal ((p : ℝ) * q)") (lemma := "mass_mul_real") (new := "simp, ENNReal.ofReal_mul") (uses := "ENNReal.ofReal_mul, real_nonneg, rw, simp")
:::en
*Products.* A product of masses is the mass of the product of the real numbers.
:::

:::de
*Produkte.* Ein Produkt von Massen ist die Masse des Produkts der reellen Zahlen.
:::

:::proofen
*`simp` with a list.* New: `simp`, the simplifier. Tap it: a list of the statements at hand opens. `simp` rewrites with its own
rules anyway; tick those it needs besides, and it rewrites with them as long as it can. A rule with a
condition, such as `ENNReal.ofReal_mul (hp : 0 ≤ a)`, `simp` uses only where it can prove the
condition, again from what is ticked. Your result becomes the lemma `mass_mul_real`.
:::

:::proofde
*`simp` mit Liste.* Neu: `simp`, der Simplifier. Tippe ihn an: Eine Liste der Aussagen, die du hast, geht auf. `simp` schreibt
ohnehin mit seinen eigenen Regeln um; hake die an, die es zusätzlich braucht, und es schreibt mit ihnen
um, solange es geht. Eine Regel mit Bedingung, wie `ENNReal.ofReal_mul (hp : 0 ≤ a)`, benutzt `simp`
nur dort, wo es die Bedingung beweisen kann, wieder aus dem Angehakten. Dein Ergebnis wird das Lemma
`mass_mul_real`.
:::
:::solution
```
simp [ENNReal.ofReal_mul, real_nonneg]
```
:::
:::solution
```
rw [ENNReal.ofReal_mul (real_nonneg p)]
```
:::
::::

::::leanonly (proof := "(p q r s : I) : ENNReal.ofReal ((p : ℝ) * q) + ENNReal.ofReal ((r : ℝ) * s) = ENNReal.ofReal ((p : ℝ) * q + r * s)") (new := "real_mul_nonneg") (uses := "ENNReal.ofReal_add, real_mul_nonneg, rw, simp")
:::en
*Sums, with a condition.* `ENNReal.ofReal` turns a negative number into $`0`; so a sum goes through it
only when both summands are $`\ge 0`. `simp` proves such a condition when the statement for it is ticked.
:::

:::de
*Summen, mit einer Bedingung.* `ENNReal.ofReal` macht aus einer negativen Zahl $`0`; deshalb geht eine
Summe nur hindurch, wenn beide Summanden $`\ge 0` sind. `simp` beweist so eine Bedingung, wenn die
Aussage dafür angehakt ist.
:::
:::solution
```
simp [ENNReal.ofReal_add, real_mul_nonneg]
```
:::
:::solution
```
rw [ENNReal.ofReal_add (real_mul_nonneg p q) (real_mul_nonneg r s)]
```
:::
::::

::::leanonly (proof := "(x : ℝ) (p : I) (h : x = ↑p) : ENNReal.ofReal x = ↑p") (lemma := "ofReal_eq_mass") (uses := "rw, simp")
:::en
*Back to a mass.* A computation in `ℝ` that comes out as the number of `p` is the mass `↑p`. A fact of
the goal, such as `h`, is in the list of `simp` too.
:::

:::de
*Zurück zur Masse.* Eine Rechnung in `ℝ`, die die Zahl von `p` ergibt, ist die Masse `↑p`. Eine
Tatsache des Ziels wie `h` steht auch in der Liste von `simp`.
:::

:::proofen
Your result becomes the lemma `ofReal_eq_mass`: `apply ofReal_eq_mass` turns a goal
`ENNReal.ofReal x = ↑p` into `x = ↑p`, in `ℝ`.
:::

:::proofde
Dein Ergebnis wird das Lemma `ofReal_eq_mass`: `apply ofReal_eq_mass` macht aus einem Ziel
`ENNReal.ofReal x = ↑p` das Ziel `x = ↑p`, in `ℝ`.
:::
:::solution
```
simp [h]
```
:::
:::solution
```
rw [h]
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≤ 1") (lemma := "mass_I_le_one") (new := "ENNReal.ofReal_le_one") (uses := "mass_eq_ofReal, ENNReal.ofReal_le_one, real_le_one, rw, exact, simp, -norm")
:::en
*At most one, as a mass.* Open the mass `↑p` as `ENNReal.ofReal ↑p`; then `≤ 1` is a question about the
real number.
:::

:::de
*Höchstens eins, als Masse.* Öffne die Masse `↑p` als `ENNReal.ofReal ↑p`; dann ist `≤ 1` eine Frage
an die reelle Zahl.
:::
:::solution
```
simp [mass_eq_ofReal, ENNReal.ofReal_le_one, real_le_one]
```
:::
:::solution
```
rw [mass_eq_ofReal]
rw [ENNReal.ofReal_le_one]
exact real_le_one p
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≠ ∞") (lemma := "mass_finite") (uses := "ne_top_of_le_one, mass_I_le_one, exact, simp")
:::en
*A probability is finite.* At most one, so not `∞`: your lemma `ne_top_of_le_one` from *ℝ≥0∞*, with
its condition.
:::

:::de
*Eine Wahrscheinlichkeit ist endlich.* Höchstens eins, also nicht `∞`: dein Lemma `ne_top_of_le_one`
aus *ℝ≥0∞*, mit seiner Bedingung.
:::
:::solution
```
simp [ne_top_of_le_one, mass_I_le_one]
```
:::
:::solution
```
exact ne_top_of_le_one _ (mass_I_le_one p)
```
:::
::::

::::leanonly (proof := "(p : I) : (↑(σ p) : ℝ≥0∞) = 1 - ↑p") (lemma := "mass_symm") (uses := "mass_eq_ofReal, symm_real, ENNReal.ofReal_sub, real_nonneg, ENNReal.ofReal_one, rw, simp, -norm")
:::en
*The rest, as a mass.* The way goes through ℝ: open the mass `↑(σ p)`, write `σ p` as `1 - p`, take the
difference out of `ENNReal.ofReal`, with its condition, and close again: `ENNReal.ofReal 1` is `1`, and
the right side `↑p` opens to `ENNReal.ofReal ↑p` as well.
:::

:::de
*Der Rest, als Masse.* Der Weg führt über ℝ: Öffne die Masse `↑(σ p)`, schreib `σ p` als `1 - p`, hol
die Differenz aus `ENNReal.ofReal` heraus, mit ihrer Bedingung, und schließe wieder: `ENNReal.ofReal 1`
ist `1`, und auch die rechte Seite `↑p` öffnet sich zu `ENNReal.ofReal ↑p`.
:::
:::solution
```
simp [mass_eq_ofReal, symm_real, ENNReal.ofReal_sub, real_nonneg, ENNReal.ofReal_one]
```
:::
:::solution
```
rw [mass_eq_ofReal]
rw [symm_real]
rw [ENNReal.ofReal_sub 1 (real_nonneg p)]
rw [ENNReal.ofReal_one]
rw [mass_eq_ofReal]
```
:::
::::

::::leanonly (proof := "(a : ℝ≥0∞) (p : I) (h : a + ↑p = 1) : a = ↑(σ p)") (lemma := "eq_symm_of_add") (uses := "mass_symm, ENNReal.add_sub_cancel_right, mass_finite, rw, simp")
:::en
*What is left to one.* If `a` and `p` add up to `1`, then `a` is the mass `σ p`, that is $`1 - p`.
:::

:::de
*Was zu eins fehlt.* Ergeben `a` und `p` zusammen `1`, dann ist `a` die Masse `σ p`, also $`1 - p`.
:::

:::proofen
`σ p` as `1 - ↑p`, then `1` as `a + ↑p` (`h` backwards), and take back what was added: that needs a
finite mass. Your result becomes the lemma `eq_symm_of_add`.
:::

:::proofde
`σ p` als `1 - ↑p`, dann `1` als `a + ↑p` (`h` rückwärts), und nimm zurück, was addiert wurde: Das
braucht eine endliche Masse. Dein Ergebnis wird das Lemma `eq_symm_of_add`.
:::
:::solution
```
simp [mass_symm, ← h, ENNReal.add_sub_cancel_right, mass_finite]
```
:::
:::solution
```
rw [mass_symm, ← h, ENNReal.add_sub_cancel_right (mass_finite p)]
```
:::
::::

::::leanonly (proof := "(p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a") (lemma := "mass_mul_div") (new := "mass_ne_zero, ENNReal.mul_div_cancel_right") (uses := "mul_comm, ENNReal.mul_div_cancel_right, mass_ne_zero, mass_finite, rw, simp")
:::en
*Taken and divided away.* A probability that is not $`0`: multiply by it and divide by it, and nothing
has changed.
:::

:::de
*Genommen und weggeteilt.* Eine Wahrscheinlichkeit, die nicht $`0` ist: Multiplizier mit ihr und teile
durch sie, und nichts hat sich geändert.
:::

:::proofen
`ENNReal.mul_div_cancel_right (h₀ : b ≠ 0) (h₁ : b ≠ ∞) : a * b / b = a` has the factor on the right:
`simp` turns the product round with `mul_comm`. Its two conditions, for the mass `↑p`. Your result
becomes the lemma `mass_mul_div`.
:::

:::proofde
`ENNReal.mul_div_cancel_right (h₀ : b ≠ 0) (h₁ : b ≠ ∞) : a * b / b = a` hat den Faktor rechts: `simp`
dreht das Produkt mit `mul_comm` um. Dazu seine zwei Bedingungen, für die Masse `↑p`. Dein Ergebnis
wird das Lemma `mass_mul_div`.
:::
:::solution
```
simp [mul_comm, ENNReal.mul_div_cancel_right, mass_ne_zero, h, mass_finite]
```
:::
:::solution
```
rw [mul_comm, ENNReal.mul_div_cancel_right (mass_ne_zero h) (mass_finite p)]
```
:::
::::

::::leanonly (proof := "(p : I) : (↑p + ↑(σ p) : ℝ≥0∞) = 1") (lemma := "add_symm_eq_one") (uses := "mass_symm, add_tsub_cancel_of_le, mass_I_le_one, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Boss, part 1: p and its rest.* What this world prepared, together: $`p` and its rest $`1 - p` make
one. The rest is `1 - ↑p`; adding back what was taken away needs `(↑p : ℝ≥0∞) ≤ 1`:
`add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`.
:::

:::de
*Endgegner, Teil 1: p und sein Rest.* Was diese Welt vorbereitet hat, zusammen: $`p` und sein Rest
$`1 - p` ergeben eins. Der Rest ist `1 - ↑p`; das Abgezogene wieder dazuzuzählen braucht
`(↑p : ℝ≥0∞) ≤ 1`: `add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`.
:::
:::solution
```
simp [mass_symm, add_tsub_cancel_of_le, mass_I_le_one]
```
:::
:::solution
```
rw [mass_symm, add_tsub_cancel_of_le (mass_I_le_one p)]
```
:::
::::

::::leanonly (proof := "(p : I) : 1 - (↑(σ p) : ℝ≥0∞) = ↑p") (lemma := "one_sub_symm") (uses := "mass_symm, ENNReal.sub_sub_cancel, mass_I_le_one, ENNReal.one_ne_top, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Boss, part 2: the rest of the rest.* One minus the rest is $`p` again. Taking away twice needs two
conditions: `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`.
:::

:::de
*Endgegner, Teil 2: der Rest vom Rest.* Eins minus der Rest ist wieder $`p`. Zweimal abziehen braucht
zwei Bedingungen: `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`.
:::
:::solution
```
simp [mass_symm, ENNReal.sub_sub_cancel, mass_I_le_one]
```
:::
:::solution
```
rw [mass_symm, ENNReal.sub_sub_cancel ENNReal.one_ne_top (mass_I_le_one p)]
```
:::
::::
