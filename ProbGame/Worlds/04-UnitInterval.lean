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
In the mathematical literature, probabilities are numbers in $`[0, 1]`, and Lean has its own type
for them: `unitInterval`, which we abbreviate by `I` here. For `p : I` we have `σ p := 1 - p`, again
in `I`. However, this collides with the type of the values a measure takes on a set, `ℝ≥0∞`, so we have
to be able to go from `I` to `ℝ≥0∞`, and vice versa. We will have `↑p : ℝ≥0∞` in this world
(explanation below), and in the boss you will show in two parts: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` and
`1 - (↑(σ p) : ℝ≥0∞) = ↑p`. (Note that there is `1 : ℝ≥0∞` and `1 : ℝ`, which have different
types!)

*Subtypes.* `I` is a subtype of `ℝ`: a term `p : I` is a pair `⟨x, h⟩` of a real number `x` and a
proof `h` that `x` lies in $`[0, 1]`. Lean calls the two parts `p.1 : ℝ` (also written `↑p`) and
`p.2 : ↑p ∈ Set.Icc 0 1`. To build a term of `I`, one gives both, as `σ` does below.

*Casts.* In Lean every number has a type, and `p : I` is not a mass. To compute with `p` as a mass,
Lean brings it into `ℝ≥0∞`: a *cast*, written `↑p`. Rules such as
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` carry a computation through a cast, and `push_cast` moves the
arrows inward. In Lean:
:::

:::de
In der mathematischen Literatur sind Wahrscheinlichkeiten Zahlen in $`[0, 1]`, und Lean hat dafür
einen eigenen Typ: `unitInterval`, den wir hier mit `I` abkürzen. Für `p : I` ist `σ p := 1 - p`,
wieder in `I`. Das kollidiert allerdings mit dem Typ der Werte, die ein Maß auf einer Menge annimmt, `ℝ≥0∞`. Wir
müssen also von `I` nach `ℝ≥0∞` kommen können, und umgekehrt. In dieser Welt haben wir `↑p : ℝ≥0∞`
(Erklärung unten), und im Endgegner zeigst du in zwei Teilen: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` und
`1 - (↑(σ p) : ℝ≥0∞) = ↑p`. (Beachte: Es gibt `1 : ℝ≥0∞` und `1 : ℝ`, und sie haben verschiedene
Typen!)

*Subtypen.* `I` ist ein Subtyp von `ℝ`: Ein Term `p : I` ist ein Paar `⟨x, h⟩` aus einer reellen
Zahl `x` und einem Beweis `h`, dass `x` in $`[0, 1]` liegt. Lean nennt die beiden Teile `p.1 : ℝ`
(auch `↑p` geschrieben) und `p.2 : ↑p ∈ Set.Icc 0 1`. Einen Term von `I` baut man aus beiden, wie
`σ` unten.

*Casts.* In Lean hat jede Zahl einen Typ, und `p : I` ist keine Masse. Um mit `p` als Masse zu
rechnen, bringt Lean es nach `ℝ≥0∞`: ein *Cast*, geschrieben `↑p`. Regeln wie
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` tragen eine Rechnung durch einen Cast, und `push_cast`
schiebt die Pfeile nach innen. In Lean:
:::

```
-- the closed interval [a, b]
def Set.Icc (a b : α) : Set α := {x | a ≤ x ∧ x ≤ b}

-- the numbers from 0 to 1, a set of real numbers
abbrev unitInterval : Set ℝ := Set.Icc 0 1
-- its name in the game
notation "I" => unitInterval
-- as a type, a subtype: I = {x : ℝ // x ∈ Set.Icc 0 1}
-- p : I is a pair ⟨p.1, p.2⟩, p.1 : ℝ, p.2 : ↑p ∈ Set.Icc 0 1
-- σ p = 1 - p
def unitInterval.symm : I → I :=
  fun t => ⟨1 - t, …⟩
-- ↑p : ℝ≥0∞   p as a mass
```
::::


:::::leanonly (proof := "(p q : I) : ↑(p ^ 2 * q) + ↑(0 : I) = (↑q * ↑p ^ 2 : ℝ≥0∞) * ↑(1 : I)") (new := "push_cast, mass_mul, mass_zero, mass_one, mass_pow") (uses := "add_zero, mul_one, mul_comm, mass_mul, mass_pow, mass_zero, mass_one, zero_add, one_mul, mass_not, mass_total, zero_mul, add_comm, push_cast, ring, rw")
::::hint (anchor := "types")
:::en
`↑` is a coercion: a number of one type, read in another type. To see which type is meant, turn on
`↑:` (*Types*): Lean then writes the type at every arrow, `(↑p : ℝ≥0∞)`.
:::

:::de
`↑` ist eine Coercion: eine Zahl eines Typs, gelesen in einem anderen Typ. Welcher Typ gemeint ist,
zeigt der Schalter `↑:` (*Typen*): Lean schreibt dann an jeden Pfeil den Typ, `(↑p : ℝ≥0∞)`.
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
*Probabilities as masses.*
:::

:::de
*Wahrscheinlichkeiten als Massen.*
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
:::solution
```
push_cast
ring
```
:::
:::::

:::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≤ 1") (lemma := "mass_I_le_one") (new := "mass_le_mass, le_one_I") (uses := "mass_one, mass_le_mass, le_one_I, mass_mul, mass_zero, mass_not, mass_total, apply, exact, rw")
::::hint (anchor := "statement")
:::en
A number of `I` is at most one, and so is its mass.
:::

:::de
Eine Zahl aus `I` ist höchstens eins, und ihre Masse auch.
:::
::::

:::en
*At most one.*
:::

:::de
*Höchstens eins.*
:::

:::solution
```
rw [← mass_one]
apply mass_le_mass
exact le_one_I p
```
:::
:::solution
```
rw [← mass_one]
exact mass_le_mass (le_one_I p)
```
:::
:::::

::::leanonly (proof := "(p : I) : (↑p : ℝ≥0∞) ≠ ∞") (lemma := "mass_finite") (new := "mass_symm, symm_twice") (uses := "ne_top_of_le_one, mass_I_le_one, le_one_I, mass_ne_top, mass_le_one, top_add, apply, exact")
:::en
*A probability is finite.*
:::

:::de
*Eine Wahrscheinlichkeit ist endlich.*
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

:::::leanonly (proof := "(a : ℝ≥0∞) (p : I) (h : a + ↑p = 1) : a = ↑(σ p)") (lemma := "eq_symm_of_add") (uses := "mass_symm, ENNReal.add_sub_cancel_right, mass_finite, add_comm, ENNReal.add_sub_cancel_left, add_assoc, le_one_I, mass_I_le_one, mass_ne_top, mass_le_one, rw")
::::hint (anchor := "statement")
:::en
If `a` and `p` add up to `1`, then `a` is the mass `σ p`, that is $`1 - p`.
:::

:::de
Ergeben `a` und `p` zusammen `1`, dann ist `a` die Masse `σ p`, also $`1 - p`.
:::
::::

:::en
*What is left to one.*
:::

:::de
*Was zu eins fehlt.*
:::

:::solution
```
rw [mass_symm, ← h, ENNReal.add_sub_cancel_right (mass_finite p)]
```
:::
:::solution
```
rw [mass_symm, ← h, add_comm, ENNReal.add_sub_cancel_left (mass_finite p)]
```
:::
:::::

::::leanonly (proof := "(p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a") (lemma := "mass_mul_div") (new := "mass_ne_zero, ENNReal.mul_div_cancel_right") (uses := "mul_comm, ENNReal.mul_div_cancel_right, mass_ne_zero, mass_finite, mass_symm, le_one_I, mass_I_le_one, mass_ne_top, rw")
:::en
*Taken and divided away.*
:::

:::de
*Genommen und weggeteilt.*
:::

:::solution
```
rw [mul_comm, ENNReal.mul_div_cancel_right (mass_ne_zero h) (mass_finite p)]
```
:::
::::

:::::leanonly (proof := "(p : I) : (↑p + ↑(σ p) : ℝ≥0∞) = 1") (lemma := "add_symm_eq_one") (uses := "mass_symm, add_tsub_cancel_of_le, mass_I_le_one, mass_ne_zero, mass_finite, le_one_I, mass_ne_top, rw")
:::hint (anchor := "none")
:::

::::hint (anchor := "statement")
:::en
What this world prepared, together: $`p` and its rest $`1 - p` make
one. The rest is `1 - ↑p`; adding back what was taken away needs `(↑p : ℝ≥0∞) ≤ 1`:
`add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`.
:::

:::de
Was diese Welt vorbereitet hat, zusammen: $`p` und sein Rest
$`1 - p` ergeben eins. Der Rest ist `1 - ↑p`; das Abgezogene wieder dazuzuzählen braucht
`(↑p : ℝ≥0∞) ≤ 1`: `add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`.
:::
::::

:::en
*Boss, part 1: p and its rest.*
:::

:::de
*Endgegner, Teil 1: p und sein Rest.*
:::

:::solution
```
rw [mass_symm, add_tsub_cancel_of_le (mass_I_le_one p)]
```
:::
:::::

:::::leanonly (proof := "(p : I) : 1 - (↑(σ p) : ℝ≥0∞) = ↑p") (lemma := "one_sub_symm") (uses := "mass_symm, ENNReal.sub_sub_cancel, ENNReal.one_ne_top, mass_I_le_one, add_symm_eq_one, ENNReal.add_sub_cancel_right, mass_finite, ENNReal.add_sub_cancel_left, mass_ne_zero, le_one_I, mass_ne_top, add_tsub_cancel_of_le, rw")
:::hint (anchor := "none")
:::

::::hint (anchor := "statement")
:::en
One minus the rest is $`p` again. Taking away twice needs two
conditions: `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`.
:::

:::de
Eins minus der Rest ist wieder $`p`. Zweimal abziehen braucht
zwei Bedingungen: `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`.
:::
::::

:::en
*Boss, part 2: the rest of the rest.*
:::

:::de
*Endgegner, Teil 2: der Rest vom Rest.*
:::

:::solution
```
rw [mass_symm, ENNReal.sub_sub_cancel ENNReal.one_ne_top (mass_I_le_one p)]
```
:::
:::solution
```
rw [← add_symm_eq_one p, ENNReal.add_sub_cancel_right (mass_finite (σ p))]
```
:::
:::::
