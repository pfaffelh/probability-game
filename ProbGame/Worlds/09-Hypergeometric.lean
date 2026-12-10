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
An urn with $`w` white and $`b` black balls, drawn one after the other without putting them back.
The chance of white is `frac w b`; the number of white balls drawn is `hyper w b n`. In Lean:
:::

:::de
Eine Urne mit $`w` weißen und $`b` schwarzen Kugeln, eine nach der anderen gezogen, ohne
Zurücklegen. Die Chance für Weiß ist `frac w b`; die Anzahl der gezogenen weißen Kugeln ist
`hyper w b n`. In Lean:
:::

```
def frac (w b : ℕ) : I := ⟨w / (w + b), …⟩

def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | w, b, n + 1 => do_rand
      let X ← Ber (frac w b)
      bif X then (do_rand let Y ← hyper … n; dirac (1 + Y))
      else hyper w (b - 1) n
-- (… : the urn after a white ball, Level 2 asks for it)

theorem hyper_formula (w b k m : ℕ) :
    hyper w b (k + m) {k} * (w + b).choose (k + m) = w.choose k * b.choose m
```
::::

:::en
An urn with white and black balls; balls are drawn one after the other, without putting them back. The hypergeometric distribution, the number of white balls drawn, as a `do_rand` block that draws ball by ball: each draw is a stage (as in *Multi-Stage Experiments*), its chance depending on what was drawn before. Then a balance (as in *A balance that stays*): the second ball. Then one white ball: when it comes (a mid-boss). At the end, the hypergeometric formula, by counting the lists of draws, as the binomial formula in *Binomial*. In Lean only.
:::

:::de
Eine Urne mit weißen und schwarzen Kugeln; Kugeln werden eine nach der anderen gezogen, ohne sie zurückzulegen. Die hypergeometrische Verteilung, die Anzahl der gezogenen weißen Kugeln, als `do_rand`-Block, der Kugel für Kugel zieht: Jeder Zug ist eine Stufe (wie in *Mehrstufige Experimente*), ihre Chance hängt davon ab, was vorher gezogen wurde. Dann ein Gleichgewicht (wie in *Ein Gleichgewicht, das bleibt*): die zweite Kugel. Dann eine weiße Kugel: wann sie kommt (ein Zwischenboss). Am Ende die hypergeometrische Formel, durch Abzählen der Listen von Zügen, wie die Binomialformel in *Binomial*. Nur in Lean.
:::

::::leanonly (proof := "(w b : ℕ) : hyper w b 0 = dirac 0") (lemma := "hyper_zero") (group := "chance.count.hyper") (uses := "rfl")
:::en
*No draw.* An urn with $`w` white and $`b` black balls. `hyper w b n` is the number of white balls in $`n` draws, one after the other, without putting a ball back. With no draw: none.
:::

:::de
*Kein Zug.* Eine Urne mit $`w` weißen und $`b` schwarzen Kugeln. `hyper w b n` ist die Anzahl der weißen Kugeln in $`n` Zügen, einer nach dem anderen, ohne eine Kugel zurückzulegen. Ohne Zug: keine.
:::

:::proofen
Drawn ball by ball, as a `do_rand` block:

```
def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | w, b, n + 1 => do_rand
      let X ← Ber (frac w b)
      bif X then (do_rand let Y ← hyper … n; dirac (1 + Y))
        else hyper w (b - 1) n
```

`frac w b` is $`w / (w + b)`, the chance of a white ball. (The urn after a white ball is left open: the next level asks for it.)

The first case of the definition.
:::

:::proofde
Kugel für Kugel gezogen, als `do_rand`-Block:

```
def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | w, b, n + 1 => do_rand
      let X ← Ber (frac w b)
      bif X then (do_rand let Y ← hyper … n; dirac (1 + Y))
        else hyper w (b - 1) n
```

`frac w b` ist $`w / (w + b)`, die Chance auf eine weiße Kugel. (Die Urne nach einer weißen Kugel bleibt offen: Das nächste Level fragt danach.)

Der erste Fall der Definition.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(w b n : ℕ) : hyper w b (n + 1) = (do_rand let X ← Ber (frac w b); bif X then (do_rand let Y ← hyper ⟦w - 1 ‖ w, w - 1, w + 1⟧ ⟦b ‖ b - 1, b, b + 1⟧ n; dirac (1 + Y)) else hyper w (b - 1) n)") (lemma := "hyper_succ") (group := "chance.count.hyper") (uses := "hyper_zero, rfl")
:::en
*One ball after the other.* The first ball is white with chance $`w / (w + b)`, and then one more is counted. From which urn are the other $`n` balls drawn then: how many white, how many black? (After a black ball: one black less.)
:::

:::de
*Eine Kugel nach der anderen.* Die erste Kugel ist weiß mit Chance $`w / (w + b)`, und dann wird eins mehr gezählt. Aus welcher Urne werden dann die anderen $`n` Kugeln gezogen: wie viele weiße, wie viele schwarze? (Nach einer schwarzen Kugel: eine schwarze weniger.)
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

:::::leanonly (proof := "(w b : ℕ) : hyper w b 1 {1} = ⟦↑(frac w b) ‖ ↑(σ (frac w b)), ↑(frac w b), ↑(frac b w), 1⟧ ∧ hyper w b 1 {0} = ⟦↑(σ (frac w b)) ‖ ↑(frac w b), 0, ↑(σ (frac w b)), ↑(frac w (b - 1))⟧") (lemma := "hyper_one_one, hyper_one_zero") (new := "dirac_one_zero, dirac_zero_succ") (group := "chance.count.hyper") (uses := "hyper_succ, hyper_zero, dirac_zero_succ, dirac_one_zero, dirac_bind, bind_dirac, bind_bind, bind_map, bind_dirac_eq_map, bind_apply, <;>, constructor, rw, simp")
::::hint (anchor := "gap")
:::en
One ball drawn: with which chance is it white, with which not?
:::

:::de
Eine Kugel gezogen: Mit welcher Chance ist sie weiß, mit welcher nicht?
:::
::::

:::en
*One draw.* One ball drawn: with which chance is it white, with which not?
:::

:::de
*Ein Zug.* Eine Kugel gezogen: Mit welcher Chance ist sie weiß, mit welcher nicht?
:::

:::proofen
`hyper_succ` writes the draw out; the rest is computing, with `hyper_zero` for the draws that are left. After a white ball the count is surely $`1`, and not $`0`: the new rule `dirac_one_zero : (dirac 1 : Measure ℕ) {0} = 0`; after a black ball it is surely $`0`: `dirac_zero_succ : (dirac 0 : Measure ℕ) {k + 1} = 0`. Both given to `simp` by hand. Your result becomes the lemmas `hyper_one_one` and `hyper_one_zero`.
:::

:::proofde
`hyper_succ` schreibt den Zug aus; der Rest ist Rechnen, mit `hyper_zero` für die Züge, die übrig sind. Nach einer weißen Kugel ist die Anzahl sicher $`1`, und nicht $`0`: die neue Regel `dirac_one_zero : (dirac 1 : Measure ℕ) {0} = 0`; nach einer schwarzen Kugel ist sie sicher $`0`: `dirac_zero_succ : (dirac 0 : Measure ℕ) {k + 1} = 0`. Beide `simp` von Hand mitgegeben. Dein Ergebnis wird zu den Lemmas `hyper_one_one` und `hyper_one_zero`.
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
*One more.* After a white ball the count goes up by one: `1 + Y`. Its mass at $`k + 1` is the mass
of `Y` at $`k`, and at $`0` it has none.
:::

:::de
*Eins mehr.* Nach einer weißen Kugel steigt die Anzahl um eins: `1 + Y`. Ihre Masse bei $`k + 1`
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

:::::leanonly (proof := "(w b : ℕ) : hyper w b 2 {1} = (⟦↑(frac w b) * ↑(σ (frac (w - 1) b)) + ↑(σ (frac w b)) * ↑(frac w (b - 1)) ‖ ↑(frac w b) * ↑(σ (frac w b)) + ↑(σ (frac w b)) * ↑(frac w b), ↑(frac w b) * ↑(σ (frac (w - 1) b)) + ↑(σ (frac w b)) * ↑(frac w (b - 1)), ↑(frac w b) * ↑(σ (frac (w - 1) b))⟧ : ℝ≥0∞)") (group := "chance.count.hyper") (uses := "hyper_succ, hyper_one_zero, hyper_one_one, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_zero, shift_zero, Ber_stays, Ber_unused, Ber_total, Ber_true, rw, simp")
::::hint (anchor := "gap")
:::en
White and then black, or black and then white. The second ball comes from another urn than the first.
:::

:::de
Weiß und dann schwarz, oder schwarz und dann weiß. Die zweite Kugel kommt aus einer anderen Urne als die erste.
:::
::::

:::en
*One of each.* Two draws, exactly one white ball: the first mass of the hypergeometric distribution with both colours in it.
:::

:::de
*Eine von jeder.* Zwei Züge, genau eine weiße Kugel: die erste Masse der hypergeometrischen Verteilung, in der beide Farben vorkommen.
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

::::leanonly (proof := "(w b : ℕ) : Ber (frac 0 b) = dirac false ∧ Ber (frac (w + 1) 0) = dirac true") (new := "frac_zero, frac_white, Ber_zero, Ber_one") (group := "chance.count.hyper") (uses := "frac_zero, Ber_zero, frac_white, Ber_one, Ber_stays, Ber_bind_apply, Ber_unused, Ber_total, constructor, rw, simp")
:::en
*No white ball, no black ball.* Without white balls, the ball drawn is surely black; without black balls (and with at least one white one), surely white.
:::

:::de
*Keine weiße Kugel, keine schwarze Kugel.* Ohne weiße Kugeln ist die gezogene Kugel sicher schwarz; ohne schwarze Kugeln (und mit mindestens einer weißen) sicher weiß.
:::

:::proofen
`frac_zero : frac 0 b = 0` and `Ber_zero : Ber 0 = dirac false`; `frac_white : frac (w + 1) 0 = 1` and `Ber_one : Ber 1 = dirac true`.
:::

:::proofde
`frac_zero : frac 0 b = 0` und `Ber_zero : Ber 0 = dirac false`; `frac_white : frac (w + 1) 0 = 1` und `Ber_one : Ber 1 = dirac true`.
:::
:::solution
```
constructor
rw [frac_zero, Ber_zero]
rw [frac_white, Ber_one]
```
:::
:::solution
```
constructor
simp [frac_zero, Ber_zero]
simp [frac_white, Ber_one]
```
:::
::::

:::::leanonly (proof := "(b n : ℕ) : hyper 0 b n = dirac 0") (lemma := "hyper_black") (new := "induction'") (group := "chance.count.hyper") (uses := "hyper_zero, hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, frac_white, Ber_one, bind_dirac, Bool.cond_true, Ber_stays, Ber_bind_apply, Ber_unused, Ber_total, apply, exact, induction', rfl, rw, simp")
::::hint (anchor := "after:induction'")
:::en
Without `generalizing b`, `ih` holds only for this `b`; the step needs it for `b - 1`.
:::

:::de
Ohne `generalizing b` gilt `ih` nur für dieses `b`; der Schritt braucht es für `b - 1`.
:::
::::

:::en
*Only black.* From an urn without white balls, no white one is ever drawn.
:::

:::de
*Nur schwarze.* Aus einer Urne ohne weiße Kugeln wird nie eine weiße gezogen.
:::

:::proofen
Induction on $`n`: `induction' n with n ih` splits the goal, first for $`0`, then for $`n + 1`, with
the hypothesis `ih` for $`n`. Here for every $`b` (the urn gets smaller: `generalizing b`).
:::

:::proofde
Induktion über $`n`: `induction' n with n ih` teilt das Ziel, zuerst für $`0`, dann für $`n + 1`,
mit der Annahme `ih` für $`n`. Hier für jedes $`b` (die Urne wird kleiner: `generalizing b`).
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, ih]
```
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero]
simp [ih]
```
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false]
exact ih (b - 1)
```
:::
:::solution
```
induction' n with n ih generalizing b
rfl
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, ih]
```
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false]
apply ih
```
:::
:::::

::::leanonly (proof := "(w : ℕ) : hyper w 0 w = dirac w") (lemma := "hyper_white") (new := "Nat.add_sub_cancel") (group := "chance.count.hyper") (uses := "hyper_zero, hyper_succ, frac_white, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, add_comm, frac_zero, Ber_zero, bind_dirac, Bool.cond_false, add_assoc, Ber_stays, Ber_bind_apply, Ber_unused, Ber_total, induction', rfl, rw, simp")
:::en
*Only white.* $`w` draws from an urn with $`w` white balls: all of them, surely.
:::

:::de
*Nur weiße.* $`w` Züge aus einer Urne mit $`w` weißen Kugeln: alle, sicher.
:::

:::proofen
Induction on $`w`. `Nat.add_sub_cancel : n + m - m = n` (one white ball taken out).
:::

:::proofde
Induktion über $`w`. `Nat.add_sub_cancel : n + m - m = n` (eine weiße Kugel herausgenommen).
:::
:::solution
```
induction' w with w ih
rw [hyper_zero]
rw [hyper_succ, frac_white, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih, dirac_bind, add_comm]
```
:::
:::solution
```
induction' w with w ih
rw [hyper_zero]
rw [hyper_succ, frac_white, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih]
simp
rw [add_comm]
```
:::
:::solution
```
induction' w with w ih
rfl
rw [hyper_succ, frac_white, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih, dirac_bind, add_comm]
```
:::
::::

:::::leanonly (proof := "(w b : ℕ) : hyper w b (w + b) = dirac w") (lemma := "hyper_all") (new := "add_right_comm") (group := "chance.count.hyper") (uses := "zero_add, hyper_black, add_zero, hyper_white, add_assoc, hyper_succ, Nat.add_sub_cancel, add_right_comm, dirac_bind, add_comm, Bool.cond_self, Ber_unused, hyper_zero, bind_dirac, Ber_zero, Ber_one, Ber_stays, Ber_bind_apply, induction', rw, simp, simp_rw")
::::hint (anchor := "item:induction'")
:::en
Induction on `w`, for every `b`; in its step, another induction, on `b`.
:::

:::de
Induktion über `w`, für jedes `b`; in ihrem Schritt noch eine Induktion, über `b`.
:::
::::
::::hint (anchor := "item:hyper_succ")
:::en
`hyper_succ` needs `hyper w b (n + 1)`: first `← add_assoc` turns `w + 1 + (b + 1)` into `w + 1 + b + 1`.
:::

:::de
`hyper_succ` braucht `hyper w b (n + 1)`: Erst macht `← add_assoc` aus `w + 1 + (b + 1)` ein `w + 1 + b + 1`.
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
*Drawing all the balls.* Draw all $`w + b` balls, one after the other: whatever happens on the way, in the end you surely have all $`w` white ones.
:::

:::de
*Alle Kugeln ziehen.* Zieh alle $`w + b` Kugeln, eine nach der anderen: Was auch immer unterwegs passiert, am Ende hast du sicher alle $`w` weißen.
:::
:::proofen
Induction on $`w`, for every $`b`; in its step, an induction on $`b`. At the end both branches of the first draw are the same (`Bool.cond_self` from *Bool*, under the `do_rand`: `simp_rw`), and the draw is not used (`Ber_unused`).
:::

:::proofde
Induktion über $`w`, für jedes $`b`; in ihrem Schritt eine Induktion über $`b`. Am Ende sind beide Zweige des ersten Zugs gleich (`Bool.cond_self` aus *Bool*, unter dem `do_rand`: `simp_rw`), und der Zug wird nicht benutzt (`Ber_unused`).
:::
:::solution
```
induction' w with w ih generalizing b
rw [zero_add, hyper_black]
induction' b with b ih2
rw [add_zero, hyper_white]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih, dirac_bind, add_comm 1 w]
simp_rw [Bool.cond_self]
rw [Ber_unused]
```
:::
:::solution
```
induction' w with w ih generalizing b
rw [zero_add, hyper_black]
induction' b with b ih2
rw [add_zero, hyper_white]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih, dirac_bind, add_comm 1 w]
simp_rw [Bool.cond_self, Ber_unused]
```
:::
:::solution
```
induction' b with b ih generalizing w
rw [add_zero, hyper_white]
induction' w with w ih2
rw [zero_add, hyper_black]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih (w + 1), add_right_comm, add_assoc, ih2, dirac_bind, add_comm 1 w]
simp_rw [Bool.cond_self]
rw [Ber_unused]
```
:::
:::solution
```
induction' w with w ih generalizing b
rw [zero_add, hyper_black]
induction' b with b ih2
rw [add_zero, hyper_white]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih]
simp [Ber_unused, add_comm]
```
:::
:::::

::::leanonly (proof := "(w b : ℕ) : 1 - ((frac (w + 1) b : I) : ℝ) = (b : ℝ) / ((w : ℝ) + 1 + b)") (new := "frac_real, field_simp, Nat.cast_add, Nat.cast_one") (group := "chance.count.hyper") (uses := "frac_real, Nat.cast_add, Nat.cast_one, hyper_all, hyper_white, frac_zero, frac_white, field_simp, push_cast, ring, rw, simp")
:::en
*The share of black.* Chances are compared as real numbers. One minus the share of white is the share of black. ($`w + 1` white balls: an empty urn has no shares.)
:::

:::de
*Der Anteil der schwarzen.* Chancen werden als reelle Zahlen verglichen. Eins minus der Anteil der weißen ist der Anteil der schwarzen. ($`w + 1` weiße Kugeln: Eine leere Urne hat keine Anteile.)
:::

:::proofen
`frac_real : (↑(frac w b) : ℝ) = ↑w / (↑w + ↑b)`, in `ℝ`; `Nat.cast_add` and `Nat.cast_one` write
`(↑(w + 1) : ℝ)` as `(↑w : ℝ) + 1`. Then an equation between fractions: `field_simp` clears the denominators, `ring` does the rest.
:::

:::proofde
`frac_real : (↑(frac w b) : ℝ) = ↑w / (↑w + ↑b)`, in `ℝ`; `Nat.cast_add` und `Nat.cast_one` schreiben
`(↑(w + 1) : ℝ)` als `(↑w : ℝ) + 1`. Dann eine Gleichung zwischen Brüchen: `field_simp` beseitigt die Nenner, `ring` macht den Rest.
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

:::::leanonly (proof := "(w b : ℕ) : (do_rand let X ← Ber (frac w b); bif X then Ber (frac w b) else Ber (frac w b)) = Ber (frac w b)") (group := "chance.count.hyper") (uses := "Ber_stays, mul_comm, Bool.cond_self, Ber_unused, hyper_all, hyper_white, Ber_zero, Ber_one, apply, ring, rw, simp, simp_rw")
::::hint (anchor := "item:simp_rw")
:::en
`rw` does not rewrite under `let X ← Ber …`, where `X` is a bound name; `simp_rw` does.
:::

:::de
`rw` schreibt nicht unter `let X ← Ber …` um, wo `X` ein gebundener Name ist; `simp_rw` schon.
:::
::::

:::en
*Put back.* The first ball is drawn, looked at, and put back. Then the urn is the same after white and after black, and the second ball is white with the same chance as the first.
:::

:::de
*Zurückgelegt.* Die erste Kugel wird gezogen, angeschaut und zurückgelegt. Dann ist die Urne nach Weiß dieselbe wie nach Schwarz, und die zweite Kugel ist mit derselben Chance weiß wie die erste.
:::

:::proofen
A `Ber` that stays: your lemma `Ber_stays` from *Multi-Stage Experiments*. What it asks for is the balance of the masses.
:::

:::proofde
Ein `Ber`, das bleibt: dein Lemma `Ber_stays` aus *Mehrstufige Experimente*. Was es verlangt, ist das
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

:::::leanonly (proof := "(x y : ℝ) (h : x + y = 1) : x * y + y * x = ⟦2 * x * (1 - x) ‖ x * (1 - x), 2 * x * (1 - x), 1 - x * x⟧") (group := "chance.count.hyper") (uses := "hyper_all, hyper_white, Ber_zero, Ber_one, ring, rw")
::::hint (anchor := "gap")
:::en
White then black, or black then white; and $`y` is $`1 - x`.
:::

:::de
Erst Weiß, dann Schwarz, oder erst Schwarz, dann Weiß; und $`y` ist $`1 - x`.
:::
::::

:::en
*Put back: two colours.* Two draws, the first ball put back. $`x` is the share of white, $`y` the share of black (`h`: there are no other balls). The chance of two different colours, in $`x` alone?
:::

:::de
*Zurückgelegt: zwei Farben.* Zwei Züge, die erste Kugel zurückgelegt. $`x` ist der Anteil der weißen, $`y` der Anteil der schwarzen (`h`: Andere Kugeln gibt es nicht). Die Chance auf zwei verschiedene Farben, nur in $`x`?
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

::::leanonly (proof := "(p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)") (group := "chance.count.hyper") (lemma := "balance_of_real") (new := "mass_mul_real, symm_real") (uses := "mass_mul_real, symm_real, hyper_all, hyper_white, mass_ne_zero, mass_mul_div, rw")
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

::::leanonly (proof := "(w b : ℕ) : (do_rand let X ← Ber (frac (w + 1) (b + 1)); bif X then Ber (frac w (b + 1)) else Ber (frac (w + 1) b)) = Ber (⟦frac (w + 1) (b + 1) ‖ frac w (b + 1), frac (w + 1) b, frac (w + 1) (b + 1), frac w b⟧)") (group := "chance.count.hyper") (uses := "Ber_stays, balance_of_real, frac_real, Nat.cast_add, Nat.cast_one, hyper_all, frac_zero, frac_white, Ber_zero, apply, field_simp, push_cast, ring, rw, simp, simp_rw")
:::en
*The second ball.* An urn with $`w + 1` white and $`b + 1` black balls. The first ball is drawn and put aside, unseen. The second ball: white with which chance?
:::

:::de
*Die zweite Kugel.* Eine Urne mit $`w + 1` weißen und $`b + 1` schwarzen Kugeln. Die erste Kugel wird gezogen und beiseitegelegt, ungesehen. Die zweite Kugel: mit welcher Chance weiß?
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

::::leanonly (proof := "(m n : ℕ) : hyper 1 (m + n) (n + 1) {1} = ↑(⟦frac (n + 1) m ‖ frac 1 (m + n), frac 1 m, frac (n + 1) m, frac (n + 1) (m + n)⟧)") (group := "chance.count.hyper") (uses := "add_zero, zero_add, hyper_one_one, add_assoc, hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, tsub_self, hyper_black, dirac_self, Nat.add_sub_cancel, mul_one, mix_of_real, frac_real, hyper_one_zero, add_comm, add_right_comm, hyper_zero, shift_zero, tsub_zero, hyper_white, one_mul, hyper_all, balance_of_real, frac_zero, frac_white, apply, field_simp, induction', push_cast, ring, rw, simp, simp_rw")
:::en
*Mid-boss: when the white ball comes.* An urn with one white and $`m + n` black balls, drawn one after the other. The white ball is among the first $`n + 1` draws: with which chance?
:::

:::de
*Zwischenboss: wann die weiße Kugel kommt.* Eine Urne mit einer weißen und $`m + n` schwarzen Kugeln, eine nach der anderen gezogen. Die weiße Kugel ist unter den ersten $`n + 1` Zügen: mit welcher Chance?
:::

:::proofen
$`(n + 1)` of $`m + n + 1` draws: the place of the white ball is uniform. Induction on $`n`; in the step the first ball is white (then only black ones are left) or black (then the hypothesis), and `mix_of_real` puts both together.
:::

:::proofde
$`(n + 1)` von $`m + n + 1` Zügen: Der Platz der weißen Kugel ist gleichverteilt. Induktion über $`n`; im Schritt ist die erste Kugel weiß (dann sind nur noch schwarze übrig) oder schwarz (dann die Annahme), und `mix_of_real` setzt beides zusammen.
:::
:::solution
```
induction' n with n ih
rw [add_zero, zero_add, hyper_one_one]
rw [← add_assoc, hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, tsub_self, hyper_black, dirac_self, Nat.add_sub_cancel, ih, mul_one]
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
rw [hyper_black, dirac_self, Nat.add_sub_cancel, ih, mul_one]
apply mix_of_real
simp_rw [frac_real]
push_cast
field_simp
ring
```
:::
::::


:::::leanonly (proof := "(w b : ℕ) : urnSeq w b 1 = (do_rand let X ← Ber (frac w b); dirac [X])") (new := "urn_zero, urn_succ") (group := "chance.count.hyper") (uses := "urn_succ, urn_zero, Bool.cond_self, dirac_bind, bind_dirac, dirac_self, Bool.cond_true, Bool.cond_false, mix_of_real, rw, simp_rw")
::::hint (anchor := "lean")
:::en
The next levels prove the hypergeometric formula by counting, as the binomial formula in
*Binomial*: `hyper w b n` counts the white balls in the draws, every list with $`k` white and $`m`
black balls has the same mass, and there are $`\binom{k + m}{k}` of them.
:::

:::de
Die nächsten Level beweisen die hypergeometrische Formel durch Abzählen, wie die Binomialformel in
*Binomial*: `hyper w b n` zählt die weißen Kugeln in den Zügen, jede Liste mit $`k` weißen und $`m`
schwarzen Kugeln hat dieselbe Masse, und es gibt $`\binom{k + m}{k}` davon.
:::
::::

:::en
*The draws as a list.* `urnSeq w b n` draws $`n` balls one after the other, without putting them
back, and gives their colours as a list (`true` is white). Unlike `iidSequence`, the draws depend on
each other: after a white ball the urn has one white ball less. Two rules say what it is: `urn_zero`,
no draw is the empty list; `urn_succ`, one draw `X` in front, then the draws from the urn without it.
:::

:::de
*Die Züge als Liste.* `urnSeq w b n` zieht $`n` Kugeln nacheinander, ohne Zurücklegen, und gibt ihre
Farben als Liste (`true` ist weiß). Anders als bei `iidSequence` hängen die Züge voneinander ab:
Nach einer weißen Kugel hat die Urne eine weiße Kugel weniger. Zwei Regeln sagen, was das ist:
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

:::::leanonly (proof := "(w b n : ℕ) : hyper w b n = (urnSeq w b n).map (fun l => l.count true)") (lemma := "hyper_eq_count") (new := "bind_bool_congr") (group := "chance.count.hyper") (uses := "hyper_zero, urn_zero, map_dirac, List.count_nil, hyper_succ, urn_succ, map_bind, bind_bool_congr, Bool.cond_true, bind_map, count_true_cons, Bool.toNat_true, Bool.cond_false, Bool.toNat_false, zero_add, bind_dirac_eq_map, List.length_nil, count_false_cons, add_zero, bind_dirac, Bool.cond_self, mix_of_real, balance_of_real, apply, induction', rw, simp_rw")
::::hint (anchor := "item:induction'")
:::en
Induction over `n`, for all `w` and `b` at once (`generalizing w b`): after the first draw the urn is another one.
:::

:::de
Induktion über `n`, für alle `w` und `b` zugleich (`generalizing w b`): Nach dem ersten Zug ist die Urne eine andere.
:::
::::
:::en
*Mid-boss: hyper counts.* `hyper w b n` was defined draw by draw. It is what one thinks: the number
of white balls in the draws.
:::

:::de
*Zwischenboss: hyper zählt.* `hyper w b n` war Zug für Zug definiert. Es ist, was man denkt: die
Anzahl der weißen Kugeln in den Zügen.
:::

:::proofen
Induction over `n`, for all `w` and `b` at once (`generalizing w b`): after the first draw the urn is
another one. In the step both sides are `do_rand` blocks after the same trial `Ber (frac w b)`:
`apply bind_bool_congr` splits them into the case `true` and the case `false`.
:::

:::proofde
Induktion über `n`, für alle `w` und `b` zugleich (`generalizing w b`): Nach dem ersten Zug ist die
Urne eine andere. Im Schritt sind beide Seiten `do_rand`-Blöcke nach demselben Versuch
`Ber (frac w b)`: `apply bind_bool_congr` teilt sie in den Fall `true` und den Fall `false`.
:::
:::solution
```
induction' n with n ih generalizing w b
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

:::::leanonly (proof := "(l : List Bool) (w b : ℕ) : urnSeq w b l.length {l} * ((w + b).descFactorial l.length : ℝ≥0∞) = (w.descFactorial (l.count true) : ℝ≥0∞) * (b.descFactorial (l.count false) : ℝ≥0∞)") (lemma := "urn_mass") (new := "urn_zero_nil, urn_white, urn_black, urn_white_none, urn_black_none, Nat.descFactorial_zero, Nat.zero_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.cast_zero") (group := "chance.count.hyper") (uses := "List.length_nil, urn_zero_nil, List.count_nil, Nat.descFactorial_zero, Nat.cast_one, mul_one, List.length_cons, count_true_cons, count_false_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm, add_zero, urn_black_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero, urn_black, Nat.succ_descFactorial_succ, Bool.not_true, urn_white_none, zero_mul, urn_white, Nat.cast_add, one_mul, add_assoc, urn_zero, urn_succ, hyper_eq_count, mix_of_real, cases, induction', push_cast, ring, rw")
::::hint (anchor := "item:induction'")
:::en
Induction over the list, for all `w` and `b` at once (`generalizing w b`): after a draw the urn is another one.
:::

:::de
Induktion über die Liste, für alle `w` und `b` zugleich (`generalizing w b`): Nach einem Zug ist die Urne eine andere.
:::
::::
:::en
*The order does not matter.* The mass of a list of draws depends only on how many white and black
balls it has. Times the number of ways to draw so many balls in order, $`(w + b)(w + b - 1)\cdots`
(`descFactorial`), it is $`w (w - 1) \cdots` for the white ones times $`b (b - 1) \cdots` for the
black ones.
:::

:::de
*Die Reihenfolge ist egal.* Die Masse einer Liste von Zügen hängt nur davon ab, wie viele weiße und
schwarze Kugeln sie hat. Mal der Anzahl der Arten, so viele Kugeln der Reihe nach zu ziehen,
$`(w + b)(w + b - 1)\cdots` (`descFactorial`), ist sie $`w (w - 1) \cdots` für die weißen mal
$`b (b - 1) \cdots` für die schwarzen.
:::

:::proofen
Induction over the list, for all `w` and `b` at once. In the step, `cases y`: a black or a white ball
first; then the urn has a ball of that colour or none (`induction' b with b ihb` as a case split).
`urn_black` and `urn_white` take one draw off, with one factor; `urn_black_none` and `urn_white_none`
say what an urn without that colour gives. `Nat.succ_descFactorial_succ` takes one factor out of
`descFactorial`; `push_cast` and `ring` finish.
:::

:::proofde
Induktion über die Liste, für alle `w` und `b` zugleich. Im Schritt `cases y`: zuerst eine schwarze
oder eine weiße Kugel; dann hat die Urne eine Kugel dieser Farbe oder keine (`induction' b with b ihb`
als Fallunterscheidung). `urn_black` und `urn_white` nehmen einen Zug weg, mit einem Faktor;
`urn_black_none` und `urn_white_none` sagen, was eine Urne ohne diese Farbe ergibt.
`Nat.succ_descFactorial_succ` nimmt einen Faktor aus `descFactorial`; `push_cast` und `ring` machen
den Rest.
:::
:::solution
```
induction' l with y l ih generalizing w b
rw [List.length_nil, urn_zero_nil, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
rw [List.length_cons, count_true_cons, count_false_cons]
cases y
rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1]
induction' b with b ihb
rw [add_zero, urn_black_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
rw [urn_black, ih, Nat.succ_descFactorial_succ]
push_cast
ring
rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1]
induction' w with w ihw
rw [urn_white_none, zero_mul, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul]
rw [urn_white, ih, Nat.succ_descFactorial_succ]
push_cast
ring
```
:::
:::::

::::leanonly (proof := "(w b k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) : urnSeq w b (k + m) {l} * ((w + b).descFactorial (k + m) : ℝ≥0∞) = (w.descFactorial k : ℝ≥0∞) * (b.descFactorial m : ℝ≥0∞)") (lemma := "urn_mass_of_count") (group := "chance.count.hyper") (uses := "urn_mass, count_false_eq, Nat.add_sub_cancel_left, urn_zero_nil, urn_white, urn_black, urn_white_none, rw")
:::en
*All the same.* Every list with $`k` white and $`m` black balls has the same mass.
:::

:::de
*Alle gleich.* Jede Liste mit $`k` weißen und $`m` schwarzen Kugeln hat dieselbe Masse.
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

:::::leanonly (proof := "(w b k m : ℕ) : hyper w b (k + m) {k} * ((w + b).choose (k + m) : ℝ≥0∞) = (w.choose k : ℝ≥0∞) * (b.choose m : ℝ≥0∞)") (lemma := "hyper_formula") (new := "urn_count_apply, Finset.sum_mul, hyper_choose") (group := "chance.count.hyper") (uses := "hyper_choose, hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists, urn_mass_of_count, card_lists, count_false_eq, urn_mass, hyper_all, hyper_white, apply, rw")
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
*Boss: the hypergeometric formula.* $`k` white and $`m` black balls in $`k + m` draws: the mass, times
$`\binom{w + b}{k + m}`, is $`\binom{w}{k} \binom{b}{m}`. (Multiplied out, it holds without dividing,
also when more is drawn than the urn holds.)
:::

:::de
*Endgegner: die hypergeometrische Formel.* $`k` weiße und $`m` schwarze Kugeln in $`k + m` Zügen: Die
Masse, mal $`\binom{w + b}{k + m}`, ist $`\binom{w}{k} \binom{b}{m}`. (Ausmultipliziert gilt sie
ohne Teilen, auch wenn mehr gezogen wird, als in der Urne ist.)
:::

:::proofen
`apply hyper_choose` goes from draws in order to choices: it asks for the mass times
`(w + b).descFactorial (k + m)`. Then as in *Binomial*: `hyper_eq_count`, `urn_count_apply` (the
mass at $`k` is the sum over the lists with $`k` times `true`), `Finset.sum_mul` takes the factor into
the sum, `sum_lists (urn_mass_of_count w b k m)` and `card_lists`.
:::

:::proofde
`apply hyper_choose` geht von Zügen der Reihe nach zu Auswahlen: Es verlangt die Masse mal
`(w + b).descFactorial (k + m)`. Dann wie in *Binomial*: `hyper_eq_count`, `urn_count_apply` (die
Masse bei $`k` ist die Summe über die Listen mit $`k`-mal `true`), `Finset.sum_mul` nimmt den Faktor
in die Summe, `sum_lists (urn_mass_of_count w b k m)` und `card_lists`.
:::
:::solution
```
apply hyper_choose
rw [hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists (urn_mass_of_count w b k m), card_lists]
```
:::
:::solution
```
apply hyper_choose
rw [hyper_eq_count, urn_count_apply, Finset.sum_mul]
rw [sum_lists (urn_mass_of_count w b k m)]
rw [card_lists]
```
:::
:::::
