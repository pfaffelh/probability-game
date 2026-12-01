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
Probabilities are numbers in `I` = $`[0, 1]`, and `σ p` is $`1 - p`, again in `I`. A coin computes with
them as masses, `↑p : ℝ≥0∞`. This world stays in `ℝ≥0∞`: the rules of the world *ℝ≥0∞*, now for
masses of `I`. Its boss, in two parts: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` and `1 - (↑(σ p) : ℝ≥0∞) = ↑p`,
$`p` and its rest.

*Casts.* In Lean every number has a type, and `p : I` is not a mass. To compute with `p` as a mass,
Lean brings it into `ℝ≥0∞`: a *cast*, written `↑p`. Rules such as
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` carry a computation through a cast, and `push_cast` moves the
arrows inward. In Lean:
:::

:::de
Wahrscheinlichkeiten sind Zahlen in `I` = $`[0, 1]`, und `σ p` ist $`1 - p`, wieder in `I`. Eine
Münze rechnet mit ihnen als Massen, `↑p : ℝ≥0∞`. Diese Welt bleibt in `ℝ≥0∞`: die Regeln der Welt
*ℝ≥0∞*, jetzt für Massen aus `I`. Ihr Endgegner, in zwei Teilen: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` und
`1 - (↑(σ p) : ℝ≥0∞) = ↑p`, $`p` und sein Rest.

*Casts.* In Lean hat jede Zahl einen Typ, und `p : I` ist keine Masse. Um mit `p` als Masse zu
rechnen, bringt Lean es nach `ℝ≥0∞`: ein *Cast*, geschrieben `↑p`. Regeln wie
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` tragen eine Rechnung durch einen Cast, und `push_cast`
schiebt die Pfeile nach innen. In Lean:
:::

```
-- I: the numbers from 0 to 1
abbrev unitInterval : Set ℝ := Set.Icc 0 1
-- σ p = 1 - p
def unitInterval.symm : I → I :=
  fun t => ⟨1 - t, …⟩
-- ↑p : ℝ≥0∞   p as a mass
```
::::

:::en
Probabilities are numbers in `I` = $`[0, 1]`. A coin computes with them: `(↑p : ℝ≥0∞)` is $`p` as a
mass, and `σ p` is $`1 - p`, again in `I`. This world practises the rules for them in `ℝ≥0∞`; the next
worlds with coins use them. In Lean only.
:::

:::de
Wahrscheinlichkeiten sind Zahlen in `I` = $`[0, 1]`. Eine Münze rechnet mit ihnen: `(↑p : ℝ≥0∞)` ist
$`p` als Masse, und `σ p` ist $`1 - p`, wieder in `I`. Diese Welt übt die Regeln für sie in `ℝ≥0∞`;
die nächsten Welten mit Münzen benutzen sie. Nur in Lean.
:::

:::::leanonly (proof := "(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)") (new := "push_cast, mass_mul, mass_zero, mass_one, mass_pow") (uses := "add_zero, mul_one, mul_comm, mass_mul, mass_pow, mass_zero, mass_one, zero_add, one_mul, push_cast, rw")
::::hint (anchor := "types")
:::en
New: the switch `↑:` shows the type at every arrow, here `(↑p : ℝ≥0∞)`. Tap it again to hide them.
:::

:::de
Neu: Der Schalter `↑:` zeigt an jedem Pfeil den Typ, hier `(↑p : ℝ≥0∞)`. Tippe ihn noch einmal an,
um sie wieder auszublenden.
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

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≠ ∞") (lemma := "mass_finite") (new := "simp, mass_I_le_one, mass_symm, symm_twice") (uses := "ne_top_of_le_one, mass_I_le_one, exact, simp")
:::en
*A probability is finite.* At most one, so not `∞`: your lemma `ne_top_of_le_one` from *ℝ≥0∞*, with
its condition.

*Given.* Three facts about `I` come with the game: `mass_I_le_one p : (↑p : ℝ≥0∞) ≤ 1`,
`mass_symm p : (↑(σ p) : ℝ≥0∞) = 1 - ↑p` and `symm_twice : σ (σ p) = p`. For `μ b` you had the
same in *DiscreteMeasure*: `mass_le_one` and `mass_not`.
:::

:::de
*Eine Wahrscheinlichkeit ist endlich.* Höchstens eins, also nicht `∞`: dein Lemma `ne_top_of_le_one`
aus *ℝ≥0∞*, mit seiner Bedingung.

*Gegeben.* Drei Tatsachen über `I` bringt das Spiel mit: `mass_I_le_one p : (↑p : ℝ≥0∞) ≤ 1`,
`mass_symm p : (↑(σ p) : ℝ≥0∞) = 1 - ↑p` und `symm_twice : σ (σ p) = p`. Für `μ b` hattest du
dasselbe in *DiscreteMeasure*: `mass_le_one` und `mass_not`.
:::

:::proofen
*`simp` with a list.* New: `simp`, the simplifier. Tap it: a list of the statements at hand opens.
`simp` rewrites with its own rules anyway; tick those it needs besides, and it rewrites with them as
long as it can. A rule with a condition, such as `ne_top_of_le_one (h : a ≤ 1) : a ≠ ∞`, `simp` uses
only where it can prove the condition, again from what is ticked. Your result becomes the lemma
`mass_finite`.
:::

:::proofde
*`simp` mit Liste.* Neu: `simp`, der Simplifier. Tippe ihn an: Eine Liste der Aussagen, die du hast,
geht auf. `simp` schreibt ohnehin mit seinen eigenen Regeln um; hake die an, die es zusätzlich
braucht, und es schreibt mit ihnen um, solange es geht. Eine Regel mit Bedingung, wie
`ne_top_of_le_one (h : a ≤ 1) : a ≠ ∞`, benutzt `simp` nur dort, wo es die Bedingung beweisen kann,
wieder aus dem Angehakten. Dein Ergebnis wird das Lemma `mass_finite`.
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
