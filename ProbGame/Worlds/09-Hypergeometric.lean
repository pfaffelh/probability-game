import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Hypergeometric" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
An urn with $`t` `true` and $`f` `false` balls, drawn one after the other without putting them back.
The chance of `true` is `frac t f`; the number of `true` balls drawn is `hyper t f n`. In Lean:
:::

:::de
Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln, eine nach der anderen gezogen, ohne
Zurücklegen. Die Chance für `true` ist `frac t f`; die Anzahl der gezogenen `true`-Kugeln ist
`hyper t f n`. In Lean:
:::

```
def frac (t f : ℕ) : I := ⟨t / (t + f), …⟩

def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      bif X then (do_rand let Y ← hyper … n; dirac (1 + Y))
      else hyper t (f - 1) n
-- (… : the urn after a `true` ball, Level 2 asks for it)

theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} * (t + f).choose (k + m) = t.choose k * f.choose m
```
::::

:::en
An urn with `true` and `false` balls; balls are drawn one after the other, without putting them back. The hypergeometric distribution, the number of `true` balls drawn, as a `do_rand` block that draws ball by ball: each draw is a stage, its chance depending on what was drawn before (as the waiting trials in *Discrete*). Then a balance (`Ber_stays` from *Bernoulli*): the second ball. Then one `true` ball: when it comes (a mid-boss). At the end, the hypergeometric formula, by counting the lists of draws, as the binomial formula in *Binomial*. In Lean only.
:::

:::de
Eine Urne mit `true`- und `false`-Kugeln; Kugeln werden eine nach der anderen gezogen, ohne sie zurückzulegen. Die hypergeometrische Verteilung, die Anzahl der gezogenen `true`-Kugeln, als `do_rand`-Block, der Kugel für Kugel zieht: Jeder Zug ist eine Stufe, ihre Chance hängt davon ab, was vorher gezogen wurde (wie die wartenden Versuche in *Discrete*). Dann ein Gleichgewicht (`Ber_stays` aus *Bernoulli*): die zweite Kugel. Dann eine `true`-Kugel: wann sie kommt (ein Zwischenboss). Am Ende die hypergeometrische Formel, durch Abzählen der Listen von Zügen, wie die Binomialformel in *Binomial*. Nur in Lean.
:::

::::leanonly (proof := "(t f : ℕ) : hyper t f 0 = dirac 0") (lemma := "hyper_zero") (group := "chance.count.hyper") (uses := "rfl")
:::en
*No draw.* An urn with $`t` `true` and $`f` `false` balls. `hyper t f n` is the number of `true` balls in $`n` draws, one after the other, without putting a ball back. With no draw: none.
:::

:::de
*Kein Zug.* Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln. `hyper t f n` ist die Anzahl der `true`-Kugeln in $`n` Zügen, einer nach dem anderen, ohne eine Kugel zurückzulegen. Ohne Zug: keine.
:::

:::proofen
Drawn ball by ball, as a `do_rand` block:

```
def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      bif X then (do_rand let Y ← hyper … n; dirac (1 + Y))
        else hyper t (f - 1) n
```

`frac t f` is $`t / (t + f)`, the chance of a `true` ball. (The urn after a `true` ball is left open: the next level asks for it.)

The first case of the definition.
:::

:::proofde
Kugel für Kugel gezogen, als `do_rand`-Block:

```
def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => do_rand
      let X ← Ber (frac t f)
      bif X then (do_rand let Y ← hyper … n; dirac (1 + Y))
        else hyper t (f - 1) n
```

`frac t f` ist $`t / (t + f)`, die Chance auf eine `true`-Kugel. (Die Urne nach einer `true`-Kugel bleibt offen: Das nächste Level fragt danach.)

Der erste Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(t f n : ℕ) : hyper t f (n + 1) = (do_rand let X ← Ber (frac t f); bif X then (do_rand let Y ← hyper ⟦t - 1 ‖ t, t - 1, t + 1⟧ ⟦f ‖ f - 1, f, f + 1⟧ n; dirac (1 + Y)) else hyper t (f - 1) n)") (lemma := "hyper_succ") (group := "chance.count.hyper") (uses := "hyper_zero, rfl")
:::en
*One ball after the other.* The first ball is `true` with chance $`t / (t + f)`, and then one more is counted. From which urn are the other $`n` balls drawn then: how many `true`, how many `false`? (After a `false` ball: one `false` less.)
:::

:::de
*Eine Kugel nach der anderen.* Die erste Kugel ist `true` mit Chance $`t / (t + f)`, und dann wird eins mehr gezählt. Aus welcher Urne werden dann die anderen $`n` Kugeln gezogen: wie viele `true`-, wie viele `false`-Kugeln? (Nach einer `false`-Kugel: eine `false`-Kugel weniger.)
:::

:::proofen
The second case of the definition.
:::

:::proofde
Der zweite Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

:::::leanonly (proof := "(t f : ℕ) : hyper t f 1 {1} = ⟦↑(frac t f) ‖ ↑(σ (frac t f)), ↑(frac t f), ↑(frac (t - 1) f), 1⟧ ∧ hyper t f 1 {0} = ⟦↑(σ (frac t f)) ‖ ↑(frac t f), 0, ↑(σ (frac t f)), ↑(frac t (f - 1))⟧") (lemma := "hyper_one_one, hyper_one_zero") (new := "dirac_one_zero, dirac_zero_succ") (group := "chance.count.hyper") (uses := "hyper_succ, hyper_zero, dirac_zero_succ, dirac_one_zero, dirac_bind, bind_dirac, bind_bind, bind_map, bind_dirac_eq_map, bind_apply, <;>, constructor, rw, simp")
::::hint (anchor := "gap")
:::en
One ball drawn: with which chance is it `true`, with which not?
:::

:::de
Eine Kugel gezogen: Mit welcher Chance ist sie `true`, mit welcher nicht?
:::
::::

:::en
*One draw.* One ball drawn: with which chance is it `true`, with which not?
:::

:::de
*Ein Zug.* Eine Kugel gezogen: Mit welcher Chance ist sie `true`, mit welcher nicht?
:::

:::proofen
`hyper_succ` writes the draw out; the rest is computing, with `hyper_zero` for the draws that are left. After a `true` ball the count is surely $`1`, and not $`0`: the new rule `dirac_one_zero : (dirac 1 : Measure ℕ) {0} = 0`; after a `false` ball it is surely $`0`: `dirac_zero_succ : (dirac 0 : Measure ℕ) {k + 1} = 0`. Both given to `simp` by hand. Your result becomes the lemmas `hyper_one_one` and `hyper_one_zero`.
:::

:::proofde
`hyper_succ` schreibt den Zug aus; der Rest ist Rechnen, mit `hyper_zero` für die Züge, die übrig sind. Nach einer `true`-Kugel ist die Anzahl sicher $`1`, und nicht $`0`: die neue Regel `dirac_one_zero : (dirac 1 : Measure ℕ) {0} = 0`; nach einer `false`-Kugel ist sie sicher $`0`: `dirac_zero_succ : (dirac 0 : Measure ℕ) {k + 1} = 0`. Beide `simp` von Hand mitgegeben. Dein Ergebnis wird zu den Lemmas `hyper_one_one` und `hyper_one_zero`.
:::
:::solution
```
rw [hyper_succ]
constructor
simp [hyper_zero, dirac_zero_succ]
simp [hyper_zero, dirac_one_zero]
```
:::
:::solution
```
constructor <;> simp [hyper_succ, hyper_zero, dirac_one_zero, dirac_zero_succ]
```
:::
:::solution
```
rw [hyper_succ, hyper_zero, hyper_zero, dirac_bind]
constructor
simp [dirac_zero_succ]
simp [dirac_one_zero]
```
:::
:::::

::::leanonly (proof := "(P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {k + 1} + (do_rand let Y ← P; dirac (1 + Y)) {0} = P {k}") (new := "shift_succ, shift_zero") (group := "chance.count.hyper") (uses := "shift_succ, shift_zero, add_zero, zero_add, hyper_one_one, hyper_one_zero, hyper_succ, add_right_comm, rw, simp")
:::en
*One more.* After a `true` ball the count goes up by one: `1 + Y`. Its mass at $`k + 1` is the mass
of `Y` at $`k`, and at $`0` it has none.
:::

:::de
*Eins mehr.* Nach einer `true`-Kugel steigt die Anzahl um eins: `1 + Y`. Ihre Masse bei $`k + 1`
ist die Masse von `Y` bei $`k`, und bei $`0` hat sie keine.
:::

:::solution
```
rw [shift_succ, shift_zero, add_zero]
```
:::
:::solution
```
rw [shift_succ, shift_zero]
simp
```
:::
:::solution
```
simp [shift_succ, shift_zero]
```
:::
:::solution
```
rw [shift_zero, add_zero, shift_succ]
```
:::
::::

:::::leanonly (proof := "(t f : ℕ) : hyper t f 2 {1} = (⟦↑(frac t f) * ↑(σ (frac (t - 1) f)) + ↑(σ (frac t f)) * ↑(frac t (f - 1)) ‖ ↑(frac t f) * ↑(σ (frac t f)) + ↑(σ (frac t f)) * ↑(frac t f), ↑(frac t f) * ↑(σ (frac (t - 1) f)) + ↑(σ (frac t f)) * ↑(frac t (f - 1)), ↑(frac t f) * ↑(σ (frac (t - 1) f))⟧ : ℝ≥0∞)") (group := "chance.count.hyper") (uses := "hyper_succ, hyper_one_zero, hyper_one_one, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_zero, shift_zero, Ber_stays, Ber_unused, Ber_total, Ber_true, rw, simp")
::::hint (anchor := "gap")
:::en
`true` and then `false`, or `false` and then `true`. The second ball comes from another urn than the first.
:::

:::de
`true` und dann `false`, oder `false` und dann `true`. Die zweite Kugel kommt aus einer anderen Urne als die erste.
:::
::::

:::en
*One of each.* Two draws, exactly one `true` ball: the first mass of the hypergeometric distribution with both kinds in it.
:::

:::de
*Eine von jeder.* Zwei Züge, genau eine `true`-Kugel: die erste Masse der hypergeometrischen Verteilung, in der beide Sorten vorkommen.
:::

:::proofen
The first draw as before. The second draws are your two lemmas, for the smaller urns.
:::

:::proofde
Der erste Zug wie eben. Die zweiten Züge sind deine zwei Lemmas, für die kleineren Urnen.
:::
:::solution
```
rw [hyper_succ]
simp [hyper_one_zero, hyper_one_one]
```
:::
:::solution
```
rw [hyper_succ]
simp
rw [hyper_one_zero, hyper_one_one]
```
:::
:::solution
```
rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_one_zero, hyper_one_one]
```
:::
:::::

::::leanonly (proof := "(t f : ℕ) : Ber (frac 0 f) = dirac false ∧ Ber (frac (t + 1) 0) = dirac true") (new := "frac_zero, frac_true, Ber_zero, Ber_one") (group := "chance.count.hyper") (uses := "frac_zero, Ber_zero, frac_true, Ber_one, Ber_bind_apply, Ber_stays, Ber_unused, Ber_total, constructor, rw, simp")
:::en
*No `true` ball, no `false` ball.* Without `true` balls, the ball drawn is surely `false`; without `false` balls (and with at least one `true` one), surely `true`.
:::

:::de
*Keine `true`-Kugel, keine `false`-Kugel.* Ohne `true`-Kugeln ist die gezogene Kugel sicher `false`; ohne `false`-Kugeln (und mit mindestens einer `true`-Kugel) sicher `true`.
:::

:::proofen
`frac_zero : frac 0 f = 0` and `Ber_zero : Ber 0 = dirac false`; `frac_true : frac (t + 1) 0 = 1` and `Ber_one : Ber 1 = dirac true`.
:::

:::proofde
`frac_zero : frac 0 f = 0` und `Ber_zero : Ber 0 = dirac false`; `frac_true : frac (t + 1) 0 = 1` und `Ber_one : Ber 1 = dirac true`.
:::
:::solution
```
constructor
rw [frac_zero, Ber_zero]
rw [frac_true, Ber_one]
```
:::
:::solution
```
constructor
simp [frac_zero, Ber_zero]
simp [frac_true, Ber_one]
```
:::
::::

:::::leanonly (proof := "(f n : ℕ) : hyper 0 f n = dirac 0") (lemma := "hyper_false") (new := "induction'") (group := "chance.count.hyper") (uses := "hyper_zero, hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, frac_true, Ber_one, bind_dirac, Bool.cond_true, Ber_bind_apply, Ber_stays, Ber_unused, Ber_total, apply, exact, induction', rfl, rw, simp")
::::hint (anchor := "after:induction'")
:::en
Without `generalizing f`, `ih` holds only for this `f`; the step needs it for `f - 1`.
:::

:::de
Ohne `generalizing f` gilt `ih` nur für dieses `f`; der Schritt braucht es für `f - 1`.
:::
::::

:::en
*Only `false`.* From an urn without `true` balls, no `true` one is ever drawn.
:::

:::de
*Nur `false`.* Aus einer Urne ohne `true`-Kugeln wird nie eine `true`-Kugel gezogen.
:::

:::proofen
Induction on $`n`: `induction' n with n ih` splits the goal, first for $`0`, then for $`n + 1`, with
the hypothesis `ih` for $`n`. Here for every $`f` (the urn gets smaller: `generalizing f`).
:::

:::proofde
Induktion über $`n`: `induction' n with n ih` teilt das Ziel, zuerst für $`0`, dann für $`n + 1`,
mit der Annahme `ih` für $`n`. Hier für jedes $`f` (die Urne wird kleiner: `generalizing f`).
:::
:::solution
```
induction' n with n ih generalizing f
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, ih]
```
:::
:::solution
```
induction' n with n ih generalizing f
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero]
simp [ih]
```
:::
:::solution
```
induction' n with n ih generalizing f
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false]
exact ih (f - 1)
```
:::
:::solution
```
induction' n with n ih generalizing f
rfl
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, ih]
```
:::
:::solution
```
induction' n with n ih generalizing f
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false]
apply ih
```
:::
:::::

::::leanonly (proof := "(t : ℕ) : hyper t 0 t = dirac t") (lemma := "hyper_true") (new := "Nat.add_sub_cancel") (group := "chance.count.hyper") (uses := "hyper_zero, hyper_succ, frac_true, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, add_comm, frac_zero, Ber_zero, bind_dirac, Bool.cond_false, add_assoc, Ber_bind_apply, Ber_stays, Ber_unused, Ber_total, induction', rfl, rw, simp")
:::en
*Only `true`.* $`t` draws from an urn with $`t` `true` balls: all of them, surely.
:::

:::de
*Nur `true`.* $`t` Züge aus einer Urne mit $`t` `true`-Kugeln: alle, sicher.
:::

:::proofen
Induction on $`t`. `Nat.add_sub_cancel : n + m - m = n` (one `true` ball taken out).
:::

:::proofde
Induktion über $`t`. `Nat.add_sub_cancel : n + m - m = n` (eine `true`-Kugel herausgenommen).
:::
:::solution
```
induction' t with t ih
rw [hyper_zero]
rw [hyper_succ, frac_true, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih, dirac_bind, add_comm]
```
:::
:::solution
```
induction' t with t ih
rw [hyper_zero]
rw [hyper_succ, frac_true, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih]
simp
rw [add_comm]
```
:::
:::solution
```
induction' t with t ih
rfl
rw [hyper_succ, frac_true, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih, dirac_bind, add_comm]
```
:::
::::

:::::leanonly (proof := "(t f : ℕ) : hyper t f (t + f) = dirac t") (lemma := "hyper_all") (new := "add_right_comm") (group := "chance.count.hyper") (uses := "zero_add, hyper_false, add_zero, hyper_true, add_assoc, hyper_succ, Nat.add_sub_cancel, add_right_comm, dirac_bind, add_comm, Bool.cond_self, Ber_unused, hyper_zero, bind_dirac, Ber_zero, Ber_one, Ber_bind_apply, Ber_stays, induction', rw, simp, simp_rw")
::::hint (anchor := "item:induction'")
:::en
Induction on `t`, for every `f`; in its step, another induction, on `f`.
:::

:::de
Induktion über `t`, für jedes `f`; in ihrem Schritt noch eine Induktion, über `f`.
:::
::::
::::hint (anchor := "item:hyper_succ")
:::en
`hyper_succ` needs `hyper t f (n + 1)`: first `← add_assoc` turns `t + 1 + (f + 1)` into `t + 1 + f + 1`.
:::

:::de
`hyper_succ` braucht `hyper t f (n + 1)`: Erst macht `← add_assoc` aus `t + 1 + (f + 1)` ein `t + 1 + f + 1`.
:::
::::

::::hint (anchor := "item:simp_rw")
:::en
`rw` does not rewrite under `let X ← Ber …`, where `X` is a bound name; `simp_rw` does.
:::

:::de
`rw` schreibt nicht unter `let X ← Ber …` um, wo `X` ein gebundener Name ist; `simp_rw` schon.
:::
::::

:::en
*Drawing all the balls.* Draw all $`t + f` balls, one after the other: whatever happens on the way, in the end you surely have all $`t` `true` ones.
:::

:::de
*Alle Kugeln ziehen.* Zieh alle $`t + f` Kugeln, eine nach der anderen: Was auch immer unterwegs passiert, am Ende hast du sicher alle $`t` `true`-Kugeln.
:::
:::proofen
Induction on $`t`, for every $`f`; in its step, an induction on $`f`. At the end both branches of the first draw are the same (`Bool.cond_self` from *Bool*, under the `do_rand`: `simp_rw`), and the draw is not used (`Ber_unused`).
:::

:::proofde
Induktion über $`t`, für jedes $`f`; in ihrem Schritt eine Induktion über $`f`. Am Ende sind beide Zweige des ersten Zugs gleich (`Bool.cond_self` aus *Bool*, unter dem `do_rand`: `simp_rw`), und der Zug wird nicht benutzt (`Ber_unused`).
:::
:::solution
```
induction' t with t ih generalizing f
rw [zero_add, hyper_false]
induction' f with f ih2
rw [add_zero, hyper_true]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih, dirac_bind, add_comm 1 t]
simp_rw [Bool.cond_self]
rw [Ber_unused]
```
:::
:::solution
```
induction' t with t ih generalizing f
rw [zero_add, hyper_false]
induction' f with f ih2
rw [add_zero, hyper_true]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih, dirac_bind, add_comm 1 t]
simp_rw [Bool.cond_self, Ber_unused]
```
:::
:::solution
```
induction' f with f ih generalizing t
rw [add_zero, hyper_true]
induction' t with t ih2
rw [zero_add, hyper_false]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih (t + 1), add_right_comm, add_assoc, ih2, dirac_bind, add_comm 1 t]
simp_rw [Bool.cond_self]
rw [Ber_unused]
```
:::
:::solution
```
induction' t with t ih generalizing f
rw [zero_add, hyper_false]
induction' f with f ih2
rw [add_zero, hyper_true]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih]
simp [Ber_unused, add_comm]
```
:::
:::::

::::leanonly (proof := "(t f : ℕ) : 1 - ((frac (t + 1) f : I) : ℝ) = (f : ℝ) / ((t : ℝ) + 1 + f)") (new := "frac_real, field_simp, Nat.cast_add, Nat.cast_one") (group := "chance.count.hyper") (uses := "frac_real, Nat.cast_add, Nat.cast_one, hyper_all, hyper_true, frac_zero, frac_true, field_simp, push_cast, ring, rw, simp")
:::en
*The share of `false` balls.* Chances are compared as real numbers. One minus the share of `true` balls is the share of `false` balls. ($`t + 1` `true` balls: an empty urn has no shares.)
:::

:::de
*Der Anteil der `false`-Kugeln.* Chancen werden als reelle Zahlen verglichen. Eins minus der Anteil der `true`-Kugeln ist der Anteil der `false`-Kugeln. ($`t + 1` `true`-Kugeln: Eine leere Urne hat keine Anteile.)
:::

:::proofen
`frac_real : (↑(frac t f) : ℝ) = ↑t / (↑t + ↑f)`, in `ℝ`; `Nat.cast_add` and `Nat.cast_one` write
`(↑(t + 1) : ℝ)` as `(↑t : ℝ) + 1`. Then an equation between fractions: `field_simp` clears the denominators, `ring` does the rest.
:::

:::proofde
`frac_real : (↑(frac t f) : ℝ) = ↑t / (↑t + ↑f)`, in `ℝ`; `Nat.cast_add` und `Nat.cast_one` schreiben
`(↑(t + 1) : ℝ)` als `(↑t : ℝ) + 1`. Dann eine Gleichung zwischen Brüchen: `field_simp` beseitigt die Nenner, `ring` macht den Rest.
:::
:::solution
```
rw [frac_real, Nat.cast_add, Nat.cast_one]
field_simp
ring
```
:::
:::solution
```
rw [frac_real]
push_cast
field_simp
ring
```
:::
:::solution
```
rw [frac_real]
simp [Nat.cast_add, Nat.cast_one]
field_simp
ring
```
:::
::::

:::::leanonly (proof := "(t f : ℕ) : (do_rand let X ← Ber (frac t f); bif X then Ber (frac t f) else Ber (frac t f)) = Ber (frac t f)") (group := "chance.count.hyper") (uses := "Ber_stays, mul_comm, Bool.cond_self, Ber_unused, hyper_all, hyper_true, Ber_zero, Ber_one, apply, ring, rw, simp, simp_rw")
::::hint (anchor := "item:simp_rw")
:::en
`rw` does not rewrite under `let X ← Ber …`, where `X` is a bound name; `simp_rw` does.
:::

:::de
`rw` schreibt nicht unter `let X ← Ber …` um, wo `X` ein gebundener Name ist; `simp_rw` schon.
:::
::::

:::en
*Put back.* The first ball is drawn, looked at, and put back. Then the urn is the same after `true` and after `false`, and the second ball is `true` with the same chance as the first.
:::

:::de
*Zurückgelegt.* Die erste Kugel wird gezogen, angeschaut und zurückgelegt. Dann ist die Urne nach `true` dieselbe wie nach `false`, und die zweite Kugel ist mit derselben Chance `true` wie die erste.
:::

:::proofen
A `Ber` that stays: your lemma `Ber_stays` from *Bernoulli*. What it asks for is the balance of the masses.
:::

:::proofde
Ein `Ber`, das bleibt: dein Lemma `Ber_stays` aus *Bernoulli*. Was es verlangt, ist das
Gleichgewicht der Massen.
:::
:::solution
```
apply Ber_stays
ring
```
:::
:::solution
```
apply Ber_stays
rw [mul_comm]
```
:::
:::solution
```
simp_rw [Bool.cond_self]
rw [Ber_unused]
```
:::
:::solution
```
simp [Bool.cond_self, Ber_unused]
```
:::
:::::

:::::leanonly (proof := "(x y : ℝ) (h : x + y = 1) : x * y + y * x = ⟦2 * x * (1 - x) ‖ x * (1 - x), 2 * x * (1 - x), 1 - x * x⟧") (group := "chance.count.hyper") (uses := "hyper_all, hyper_true, Ber_zero, Ber_one, ring, rw")
::::hint (anchor := "gap")
:::en
`true` then `false`, or `false` then `true`; and $`y` is $`1 - x`.
:::

:::de
Erst `true`, dann `false`, oder erst `false`, dann `true`; und $`y` ist $`1 - x`.
:::
::::

:::en
*Put back: two kinds.* Two draws, the first ball put back. $`x` is the share of `true` balls, $`y` the share of `false` balls (`h`: there are no other balls). The chance of two different kinds, in $`x` alone?
:::

:::de
*Zurückgelegt: zwei Sorten.* Zwei Züge, die erste Kugel zurückgelegt. $`x` ist der Anteil der `true`-Kugeln, $`y` der Anteil der `false`-Kugeln (`h`: Andere Kugeln gibt es nicht). Die Chance auf zwei verschiedene Sorten, nur in $`x`?
:::

:::proofen
A hypothesis and a computation: put `h` in where `1` stands, then `ring`.
:::

:::proofde
Eine Annahme und eine Rechnung: Setz `h` ein, wo `1` steht, dann `ring`.
:::
:::solution
```
rw [← h]
ring
```
:::
:::::

::::leanonly (proof := "(p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)") (group := "chance.count.hyper") (lemma := "balance_of_real") (new := "mass_mul_real, symm_real") (uses := "mass_mul_real, symm_real, hyper_all, hyper_true, mass_ne_zero, mass_mul_div, rw")
:::en
*From `ℝ` to the masses.* Fractions are computed in `ℝ`, so the next level states its balance there.
`Ber_stays` asks for it as masses: a balance in `ℝ` is one of the masses too.

*Given.* `mass_mul_real : ↑p * ↑q = ENNReal.ofReal (↑p * ↑q)`, a product of masses as the mass of
the product in `ℝ`, and `symm_real : (↑(σ p) : ℝ) = 1 - ↑p`.
:::

:::de
*Von `ℝ` zu den Massen.* Brüche rechnet man in `ℝ`, deshalb steht das Gleichgewicht im nächsten
Level dort. `Ber_stays` verlangt es als Massen: Ein Gleichgewicht in `ℝ` ist auch eines der Massen.

*Gegeben.* `mass_mul_real : ↑p * ↑q = ENNReal.ofReal (↑p * ↑q)`, ein Produkt von Massen als Masse des
Produkts in `ℝ`, und `symm_real : (↑(σ p) : ℝ) = 1 - ↑p`.
:::

:::proofen
Both products to `ℝ`, both `σ` as `1 - …`, then `h`. Your result becomes the lemma `balance_of_real`.
:::

:::proofde
Beide Produkte nach `ℝ`, beide `σ` als `1 - …`, dann `h`. Dein Ergebnis wird das Lemma
`balance_of_real`.
:::
:::solution
```
rw [mass_mul_real, mass_mul_real, symm_real, symm_real, h]
```
:::
:::solution
```
rw [mass_mul_real, mass_mul_real]
rw [symm_real, symm_real]
rw [h]
```
:::
::::

::::leanonly (proof := "(t f : ℕ) : (do_rand let X ← Ber (frac (t + 1) (f + 1)); bif X then Ber (frac t (f + 1)) else Ber (frac (t + 1) f)) = Ber (⟦frac (t + 1) (f + 1) ‖ frac t (f + 1), frac (t + 1) f, frac (t + 1) (f + 1), frac t f⟧)") (group := "chance.count.hyper") (uses := "Ber_stays, balance_of_real, frac_real, Nat.cast_add, Nat.cast_one, hyper_all, frac_zero, frac_true, Ber_zero, apply, field_simp, push_cast, ring, rw, simp, simp_rw")
:::en
*The second ball.* An urn with $`t + 1` `true` and $`f + 1` `false` balls. The first ball is drawn and put aside, unseen. The second ball: `true` with which chance?
:::

:::de
*Die zweite Kugel.* Eine Urne mit $`t + 1` `true`- und $`f + 1` `false`-Kugeln. Die erste Kugel wird gezogen und beiseitegelegt, ungesehen. Die zweite Kugel: mit welcher Chance `true`?
:::
:::solution
```
apply Ber_stays
apply balance_of_real
rw [frac_real, frac_real, frac_real]
simp
field_simp
ring
```
:::
:::solution
```
apply Ber_stays
apply balance_of_real
rw [frac_real, frac_real, frac_real]
push_cast
field_simp
ring
```
:::
:::solution
```
apply Ber_stays
apply balance_of_real
simp_rw [frac_real]
push_cast
field_simp
ring
```
:::
:::solution
```
apply Ber_stays
apply balance_of_real
rw [frac_real, frac_real, frac_real, Nat.cast_add, Nat.cast_add, Nat.cast_one]
field_simp
ring
```
:::
::::

::::leanonly (proof := "(p q r : I) (h : (p : ℝ) + (1 - p) * q = r) : ↑p + ↑(σ p) * ↑q = (↑r : ℝ≥0∞)") (group := "chance.count.hyper") (lemma := "mix_of_real") (new := "mass_add_mul_real") (uses := "mass_add_mul_real, symm_real, balance_of_real, hyper_all, mass_mul_real, mass_ne_zero, rfl, rw")
:::en
*A mixture of masses.* First a coin with chance $`p`; on `true` the event comes surely, on `false` with chance $`q`. Its chance $`p + (1 - p) q` is computed in `ℝ`, so the next level states it there.

*Given.* `mass_add_mul_real : ↑p + ↑q * ↑r = ENNReal.ofReal (↑p + ↑q * ↑r)`, as `mass_mul_real`.
:::

:::de
*Eine Mischung von Massen.* Erst eine Münze mit Chance $`p`; bei `true` tritt das Ereignis sicher ein, bei `false` mit Chance $`q`. Seine Chance $`p + (1 - p) q` rechnet man in `ℝ`, deshalb steht sie im nächsten Level dort.

*Gegeben.* `mass_add_mul_real : ↑p + ↑q * ↑r = ENNReal.ofReal (↑p + ↑q * ↑r)`, wie `mass_mul_real`.
:::

:::proofen
To `ℝ`, `σ` as `1 - …`, then `h`. What is left, `ENNReal.ofReal ↑r = ↑r`, holds by definition. Your result becomes the lemma `mix_of_real`.
:::

:::proofde
Nach `ℝ`, `σ` als `1 - …`, dann `h`. Was bleibt, `ENNReal.ofReal ↑r = ↑r`, gilt nach Definition. Dein Ergebnis wird das Lemma `mix_of_real`.
:::
:::solution
```
rw [mass_add_mul_real, symm_real, h]
rfl
```
:::
:::solution
```
rw [mass_add_mul_real]
rw [symm_real]
rw [h]
rfl
```
:::
::::

::::leanonly (proof := "(m n : ℕ) : hyper 1 (m + n) (n + 1) {1} = ↑(⟦frac (n + 1) m ‖ frac 1 (m + n), frac 1 m, frac (n + 1) m, frac (n + 1) (m + n)⟧)") (group := "chance.count.hyper") (uses := "add_zero, zero_add, hyper_one_one, add_assoc, hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, tsub_self, hyper_false, dirac_self, Nat.add_sub_cancel, mul_one, mix_of_real, frac_real, hyper_one_zero, add_comm, add_right_comm, hyper_zero, shift_zero, tsub_zero, hyper_true, one_mul, hyper_all, balance_of_real, frac_zero, frac_true, apply, field_simp, induction', push_cast, ring, rw, simp, simp_rw")
:::en
*Mid-boss: when the `true` ball comes.* An urn with one `true` and $`m + n` `false` balls, drawn one after the other. The `true` ball is among the first $`n + 1` draws: with which chance?
:::

:::de
*Zwischenboss: wann die `true`-Kugel kommt.* Eine Urne mit einer `true`- und $`m + n` `false`-Kugeln, eine nach der anderen gezogen. Die `true`-Kugel ist unter den ersten $`n + 1` Zügen: mit welcher Chance?
:::

:::proofen
$`(n + 1)` of $`m + n + 1` draws: the place of the `true` ball is uniform. Induction on $`n`; in the step the first ball is `true` (then only `false` ones are left) or `false` (then the hypothesis), and `mix_of_real` puts both together.
:::

:::proofde
$`(n + 1)` von $`m + n + 1` Zügen: Der Platz der `true`-Kugel ist gleichverteilt. Induktion über $`n`; im Schritt ist die erste Kugel `true` (dann sind nur noch `false`-Kugeln übrig) oder `false` (dann die Annahme), und `mix_of_real` setzt beides zusammen.
:::
:::solution
```
induction' n with n ih
rw [add_zero, zero_add, hyper_one_one]
rw [← add_assoc, hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, tsub_self, hyper_false, dirac_self, Nat.add_sub_cancel, ih, mul_one]
apply mix_of_real
rw [frac_real, frac_real, frac_real]
push_cast
field_simp
ring
```
:::
:::solution
```
induction' n with n ih
simp
rw [hyper_one_one]
rw [← add_assoc, hyper_succ]
simp
rw [hyper_false, dirac_self, Nat.add_sub_cancel, ih, mul_one]
apply mix_of_real
simp_rw [frac_real]
push_cast
field_simp
ring
```
:::
::::


:::::leanonly (proof := "(t f : ℕ) : urnSeq t f 1 = (do_rand let X ← Ber (frac t f); dirac [X])") (new := "urn_zero, urn_succ") (group := "chance.count.hyper") (uses := "urn_succ, urn_zero, Bool.cond_self, dirac_bind, bind_dirac, dirac_self, Bool.cond_true, Bool.cond_false, mix_of_real, rw, simp_rw")
::::hint (anchor := "lean")
:::en
The next levels prove the hypergeometric formula by counting, as the binomial formula in
*Binomial*: `hyper t f n` counts the `true` balls in the draws, every list with $`k` `true` and $`m`
`false` balls has the same mass, and there are $`\binom{k + m}{k}` of them.
:::

:::de
Die nächsten Level beweisen die hypergeometrische Formel durch Abzählen, wie die Binomialformel in
*Binomial*: `hyper t f n` zählt die `true`-Kugeln in den Zügen, jede Liste mit $`k` `true`- und $`m`
`false`-Kugeln hat dieselbe Masse, und es gibt $`\binom{k + m}{k}` davon.
:::
::::

:::en
*The draws as a list.* `urnSeq t f n` draws $`n` balls one after the other, without putting them
back, and gives them as a list of `true` and `false`. Unlike `iidSequence`, the draws depend on
each other: after a `true` ball the urn has one `true` ball less. Two rules say what it is: `urn_zero`,
no draw is the empty list; `urn_succ`, one draw `X` in front, then the draws from the urn without it.
:::

:::de
*Die Züge als Liste.* `urnSeq t f n` zieht $`n` Kugeln nacheinander, ohne Zurücklegen, und gibt ihre
Ergebnisse als Liste von `true` und `false`. Anders als bei `iidSequence` hängen die Züge voneinander ab:
Nach einer `true`-Kugel hat die Urne eine `true`-Kugel weniger. Zwei Regeln sagen, was das ist:
`urn_zero`, kein Zug ist die leere Liste; `urn_succ`, ein Zug `X` vorne, dann die Züge aus der Urne
ohne ihn.
:::

:::solution
```
rw [urn_succ, urn_zero, urn_zero]
simp_rw [Bool.cond_self, dirac_bind]
```
:::
:::::

:::::leanonly (proof := "(t f n : ℕ) : hyper t f n = (urnSeq t f n).map (fun l => l.count true)") (lemma := "hyper_eq_count") (new := "bind_bool_congr") (group := "chance.count.hyper") (uses := "hyper_zero, urn_zero, map_dirac, List.count_nil, hyper_succ, urn_succ, map_bind, bind_bool_congr, Bool.cond_true, bind_map, count_true_cons, Bool.toNat_true, Bool.cond_false, Bool.toNat_false, zero_add, bind_dirac_eq_map, List.length_nil, count_false_cons, add_zero, bind_dirac, Bool.cond_self, mix_of_real, balance_of_real, apply, induction', rw, simp_rw")
::::hint (anchor := "item:induction'")
:::en
Induction over `n`, for all `t` and `f` at once (`generalizing t f`): after the first draw the urn is another one.
:::

:::de
Induktion über `n`, für alle `t` und `f` zugleich (`generalizing t f`): Nach dem ersten Zug ist die Urne eine andere.
:::
::::
:::en
*Mid-boss: hyper counts.* `hyper t f n` was defined draw by draw. It is what one thinks: the number
of `true` balls in the draws.
:::

:::de
*Zwischenboss: hyper zählt.* `hyper t f n` war Zug für Zug definiert. Es ist, was man denkt: die
Anzahl der `true`-Kugeln in den Zügen.
:::

:::proofen
Induction over `n`, for all `t` and `f` at once (`generalizing t f`): after the first draw the urn is
another one. In the step both sides are `do_rand` blocks after the same trial `Ber (frac t f)`:
`apply bind_bool_congr` splits them into the case `true` and the case `false`.
:::

:::proofde
Induktion über `n`, für alle `t` und `f` zugleich (`generalizing t f`): Nach dem ersten Zug ist die
Urne eine andere. Im Schritt sind beide Seiten `do_rand`-Blöcke nach demselben Versuch
`Ber (frac t f)`: `apply bind_bool_congr` teilt sie in den Fall `true` und den Fall `false`.
:::
:::solution
```
induction' n with n ih generalizing t f
rw [hyper_zero, urn_zero, map_dirac, List.count_nil]
rw [hyper_succ, urn_succ, map_bind]
apply bind_bool_congr
rw [Bool.cond_true, Bool.cond_true, ih, map_bind, bind_map]
simp_rw [map_dirac, count_true_cons, Bool.toNat_true]
rw [Bool.cond_false, Bool.cond_false, ih, map_bind]
simp_rw [map_dirac, count_true_cons, Bool.toNat_false, zero_add, bind_dirac_eq_map]
```
:::
:::::

:::::leanonly (proof := "(l : List Bool) (t f : ℕ) : urnSeq t f l.length {l} * ((t + f).descFactorial l.length : ℝ≥0∞) = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞)") (lemma := "urn_mass") (new := "urn_zero_nil, urn_true, urn_false, urn_true_none, urn_false_none, Nat.descFactorial_zero, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.cast_zero") (group := "chance.count.hyper") (uses := "List.length_nil, urn_zero_nil, List.count_nil, Nat.descFactorial_zero, Nat.cast_one, mul_one, List.length_cons, count_true_cons, count_false_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm, add_zero, urn_false_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, urn_false, Nat.succ_descFactorial_succ, Bool.not_true, urn_true_none, zero_mul, urn_true, Nat.cast_add, one_mul, add_assoc, urn_zero, urn_succ, hyper_eq_count, mix_of_real, cases, induction', push_cast, ring, rw")
::::hint (anchor := "item:induction'")
:::en
Induction over the list, for all `t` and `f` at once (`generalizing t f`): after a draw the urn is another one.
:::

:::de
Induktion über die Liste, für alle `t` und `f` zugleich (`generalizing t f`): Nach einem Zug ist die Urne eine andere.
:::
::::
:::en
*The order does not matter.* The mass of a list of draws depends only on how many `true` and `false`
balls it has. Times the number of ways to draw so many balls in order, $`(t + f)(t + f - 1)\cdots`
(`descFactorial`), it is $`t (t - 1) \cdots` for the `true` ones times $`f (f - 1) \cdots` for the
`false` ones.
:::

:::de
*Die Reihenfolge ist egal.* Die Masse einer Liste von Zügen hängt nur davon ab, wie viele `true`- und
`false`-Kugeln sie hat. Mal der Anzahl der Arten, so viele Kugeln der Reihe nach zu ziehen,
$`(t + f)(t + f - 1)\cdots` (`descFactorial`), ist sie $`t (t - 1) \cdots` für die `true`-Kugeln mal
$`f (f - 1) \cdots` für die `false`-Kugeln.
:::

:::proofen
Induction over the list, for all `t` and `f` at once. In the step, `cases y`: a `false` or a `true` ball
first; then the urn has a ball of that kind or none (`induction' f with f ihf` as a case split).
`urn_false` and `urn_true` take one draw off, with one factor; `urn_false_none` and `urn_true_none`
say what an urn without that kind gives. `Nat.succ_descFactorial_succ` takes one factor out of
`descFactorial`; `push_cast` and `ring` finish.
:::

:::proofde
Induktion über die Liste, für alle `t` und `f` zugleich. Im Schritt `cases y`: zuerst eine `false`- oder eine `true`-Kugel; dann hat die Urne eine Kugel dieser Sorte oder keine (`induction' f with f ihf`
als Fallunterscheidung). `urn_false` und `urn_true` nehmen einen Zug weg, mit einem Faktor;
`urn_false_none` und `urn_true_none` sagen, was eine Urne ohne diese Sorte ergibt.
`Nat.succ_descFactorial_succ` nimmt einen Faktor aus `descFactorial`; `push_cast` und `ring` machen
den Rest.
:::
:::solution
```
induction' l with y l ih generalizing t f
rw [List.length_nil, urn_zero_nil, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
rw [List.length_cons, count_true_cons, count_false_cons]
cases y
rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1]
induction' f with f ihf
rw [add_zero, urn_false_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
rw [urn_false, ih, Nat.succ_descFactorial_succ]
push_cast
ring
rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1]
induction' t with t iht
rw [urn_true_none, zero_mul, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul]
rw [urn_true, ih, Nat.succ_descFactorial_succ]
push_cast
ring
```
:::
:::::

::::leanonly (proof := "(t f k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : urnSeq t f (k + m) {l} * ((t + f).descFactorial (k + m) : ℝ≥0∞) = (t.descFactorial k : ℝ≥0∞) * (f.descFactorial m : ℝ≥0∞)") (lemma := "urn_mass_of_count") (group := "chance.count.hyper") (uses := "urn_mass, count_false_eq, Nat.add_sub_cancel_left, urn_zero_nil, urn_true, urn_false, urn_true_none, rw")
:::en
*All the same.* Every list with $`k` `true` and $`m` `false` balls has the same mass.
:::

:::de
*Alle gleich.* Jede Liste mit $`k` `true`- und $`m` `false`-Kugeln hat dieselbe Masse.
:::

:::proofen
As `mass_of_count` in *Binomial*: `← h1`, then `urn_mass`, `count_false_eq`, and `h1`, `h2`.
:::

:::proofde
Wie `mass_of_count` in *Binomial*: `← h1`, dann `urn_mass`, `count_false_eq`, und `h1`, `h2`.
:::
:::solution
```
rw [← h1, urn_mass, count_false_eq, h2, h1, Nat.add_sub_cancel_left]
```
:::
::::

:::::leanonly (proof := "(t f k m : ℕ) : hyper t f (k + m) {k} * ((t + f).choose (k + m) : ℝ≥0∞) = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞)") (lemma := "hyper_formula") (new := "urn_count_apply, Finset.sum_mul, hyper_choose") (group := "chance.count.hyper") (uses := "hyper_choose, hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists, urn_mass_of_count, card_lists, count_false_eq, urn_mass, hyper_all, hyper_true, apply, rw")
::::hint (anchor := "solved")
:::en
*The end, for now.* You have counted twice: the lists of independent trials in *Binomial*, and the
lists of draws without putting back here. In both, every list with $`k` times `true` has the same
mass, and there are $`\binom{k + m}{k}` of them. Every step was checked by Lean. Thank you for playing!
:::

:::de
*Das Ende, fürs Erste.* Du hast zweimal abgezählt: die Listen unabhängiger Versuche in *Binomial* und
hier die Listen von Zügen ohne Zurücklegen. In beiden hat jede Liste mit $`k`-mal `true` dieselbe
Masse, und es gibt $`\binom{k + m}{k}` davon. Jeden Schritt hat Lean geprüft. Danke fürs Spielen!
:::
::::
:::en
*Boss: the hypergeometric formula.* $`k` `true` and $`m` `false` balls in $`k + m` draws: the mass, times
$`\binom{t + f}{k + m}`, is $`\binom{t}{k} \binom{f}{m}`. (Multiplied out, it holds without dividing,
also when more is drawn than the urn holds.)
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` `true`- und $`m` `false`-Kugeln in $`k + m` Zügen: Die
Masse, mal $`\binom{t + f}{k + m}`, ist $`\binom{t}{k} \binom{f}{m}`. (Ausmultipliziert gilt sie
ohne Teilen, auch wenn mehr gezogen wird, als in der Urne ist.)
:::

:::proofen
`apply hyper_choose` goes from draws in order to choices: it asks for the mass times
`(t + f).descFactorial (k + m)`. Then as in *Binomial*: `hyper_eq_count`, `urn_count_apply` (the
mass at $`k` is the sum over the lists with $`k` times `true`), `Finset.sum_mul` takes the factor into
the sum, `sum_lists (urn_mass_of_count t f k m)` and `card_lists`.
:::

:::proofde
`apply hyper_choose` geht von Zügen der Reihe nach zu Auswahlen: Es verlangt die Masse mal
`(t + f).descFactorial (k + m)`. Dann wie in *Binomial*: `hyper_eq_count`, `urn_count_apply` (die
Masse bei $`k` ist die Summe über die Listen mit $`k`-mal `true`), `Finset.sum_mul` nimmt den Faktor
in die Summe, `sum_lists (urn_mass_of_count t f k m)` und `card_lists`.
:::
:::solution
```
apply hyper_choose
rw [hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists (urn_mass_of_count t f k m), card_lists]
```
:::
:::solution
```
apply hyper_choose
rw [hyper_eq_count, urn_count_apply, Finset.sum_mul]
rw [sum_lists (urn_mass_of_count t f k m)]
rw [card_lists]
```
:::
:::::
