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

def hyper : ℕ → ℕ → ℕ → DiscreteMeasure ℕ
  | _, _, 0 => pure 0
  | w, b, n + 1 => do
      let X ← coin (frac w b)
      bif X then (do let Y ← hyper (w - 1) b n; pure (1 + Y))
      else hyper w (b - 1) n
```
::::

:::en
An urn with white and black balls; balls are drawn one after the other, without putting them back. The hypergeometric distribution, the number of white balls drawn, as a `do` block that draws ball by ball: each draw is a stage (as in *Multi-Stage Experiments*), its chance depending on what was drawn before. At the end, a balance (as in *Balance*): the second ball. In Lean only.
:::

:::de
Eine Urne mit weißen und schwarzen Kugeln; Kugeln werden eine nach der anderen gezogen, ohne sie zurückzulegen. Die hypergeometrische Verteilung, die Anzahl der gezogenen weißen Kugeln, als `do`-Block, der Kugel für Kugel zieht: Jeder Zug ist eine Stufe (wie in *Mehrstufige Experimente*), ihre Chance hängt davon ab, was vorher gezogen wurde. Am Ende ein Gleichgewicht (wie in *Gleichgewicht*): die zweite Kugel. Nur in Lean.
:::

::::leanonly (proof := "(w b : ℕ) : hyper w b 0 = pure 0") (lemma := "hyper_zero") (group := "chance.count") (uses := "rfl")
:::en
*No draw.* An urn with $`w` white and $`b` black balls. `hyper w b n` is the number of white balls in $`n` draws, one after the other, without putting a ball back. With no draw: none.
:::

:::de
*Kein Zug.* Eine Urne mit $`w` weißen und $`b` schwarzen Kugeln. `hyper w b n` ist die Anzahl der weißen Kugeln in $`n` Zügen, einer nach dem anderen, ohne eine Kugel zurückzulegen. Ohne Zug: keine.
:::

:::proofen
Drawn ball by ball, as a `do` block:

```
def hyper : ℕ → ℕ → ℕ → DiscreteMeasure ℕ
  | _, _, 0 => pure 0
  | w, b, n + 1 => do
      let X ← coin (frac w b)
      bif X then (do let Y ← hyper … n; pure (1 + Y))
        else hyper w (b - 1) n
```

`frac w b` is $`w / (w + b)`, the chance of a white ball. (The urn after a white ball is left open: the next level asks for it.)

The first case of the definition.
:::

:::proofde
Kugel für Kugel gezogen, als `do`-Block:

```
def hyper : ℕ → ℕ → ℕ → DiscreteMeasure ℕ
  | _, _, 0 => pure 0
  | w, b, n + 1 => do
      let X ← coin (frac w b)
      bif X then (do let Y ← hyper … n; pure (1 + Y))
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

::::leanonly (proof := "(w b n : ℕ) : hyper w b (n + 1) = (do let X ← coin (frac w b); bif X then (do let Y ← hyper ⟦w - 1 ‖ w, w - 1, w + 1⟧ ⟦b ‖ b - 1, b, b + 1⟧ n; pure (1 + Y)) else hyper w (b - 1) n)") (lemma := "hyper_succ") (group := "chance.count") (uses := "rfl")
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

:::::leanonly (proof := "(w b : ℕ) : hyper w b 1 1 = ⟦↑(frac w b) ‖ ↑(σ (frac w b)), ↑(frac w b), ↑(frac b w), 1⟧ ∧ hyper w b 1 0 = ⟦↑(σ (frac w b)) ‖ ↑(frac w b), 0, ↑(σ (frac w b)), ↑(frac w (b - 1))⟧") (lemma := "hyper_one_one, hyper_one_zero") (new := "pure_one_zero") (group := "chance.count") (uses := "hyper_succ, hyper_zero, pure_one_zero, <;>, constructor, rw, simp")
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
`hyper_succ` writes the draw out; the rest is computing, as in *Binomial*, with `hyper_zero` for the draws that are left. After a white ball the count is surely $`1`, and not $`0`: the new rule `pure_one_zero : (pure 1) 0 = 0`, given to `simp` by hand. Your result becomes the lemmas `hyper_one_one` and `hyper_one_zero`.
:::

:::proofde
`hyper_succ` schreibt den Zug aus; der Rest ist Rechnen, wie in *Binomial*, mit `hyper_zero` für die Züge, die übrig sind. Nach einer weißen Kugel ist die Anzahl sicher $`1`, und nicht $`0`: die neue Regel `pure_one_zero : (pure 1) 0 = 0`, `simp` von Hand mitgegeben. Dein Ergebnis wird zu den Lemmas `hyper_one_one` und `hyper_one_zero`.
:::
:::solution
```
rw [hyper_succ]
constructor
simp [hyper_zero]
simp [hyper_zero, pure_one_zero]
```
:::
:::solution
```
constructor <;> simp [hyper_succ, hyper_zero, pure_one_zero]
```
:::
:::::

:::::leanonly (proof := "(w b : ℕ) : hyper w b 2 1 = (⟦↑(frac w b) * ↑(σ (frac (w - 1) b)) + ↑(σ (frac w b)) * ↑(frac w (b - 1)) ‖ ↑(frac w b) * ↑(σ (frac w b)) + ↑(σ (frac w b)) * ↑(frac w b), ↑(frac w b) * ↑(σ (frac (w - 1) b)) + ↑(σ (frac w b)) * ↑(frac w (b - 1)), ↑(frac w b) * ↑(σ (frac (w - 1) b))⟧ : ℝ≥0∞)") (group := "chance.count") (uses := "hyper_succ, hyper_one_zero, hyper_one_one, coin_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_zero, shift_zero, rw, simp")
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
rw [hyper_succ, coin_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_one_zero, hyper_one_one]
```
:::
:::::

::::leanonly (proof := "(w b : ℕ) : coin (frac 0 b) = pure false ∧ coin (frac (w + 1) 0) = pure true") (new := "frac_zero, frac_white") (group := "chance.count") (uses := "frac_zero, coin_zero, frac_white, coin_one, constructor, rw, simp")
:::en
*No white ball, no black ball.* Without white balls, the ball drawn is surely black; without black balls (and with at least one white one), surely white.
:::

:::de
*Keine weiße Kugel, keine schwarze Kugel.* Ohne weiße Kugeln ist die gezogene Kugel sicher schwarz; ohne schwarze Kugeln (und mit mindestens einer weißen) sicher weiß.
:::

:::proofen
`frac_zero : frac 0 b = 0` and `coin_zero : coin 0 = pure false`; `frac_white : frac (w + 1) 0 = 1` and `coin_one : coin 1 = pure true`.
:::

:::proofde
`frac_zero : frac 0 b = 0` und `coin_zero : coin 0 = pure false`; `frac_white : frac (w + 1) 0 = 1` und `coin_one : coin 1 = pure true`.
:::
:::solution
```
constructor
rw [frac_zero, coin_zero]
rw [frac_white, coin_one]
```
:::
:::solution
```
constructor
simp [frac_zero, coin_zero]
simp [frac_white, coin_one]
```
:::
::::

:::::leanonly (proof := "(b n : ℕ) : hyper 0 b n = pure 0") (lemma := "hyper_black") (group := "chance.count") (uses := "hyper_zero, hyper_succ, frac_zero, coin_zero, pure_bind, Bool.cond_false, frac_white, coin_one, bind_pure, Bool.cond_true, exact, induction', rfl, rw, simp")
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
Induction on $`n`, for every $`b` (the urn gets smaller: `generalizing b`).
:::

:::proofde
Induktion über $`n`, für jedes $`b` (die Urne wird kleiner: `generalizing b`).
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, coin_zero, pure_bind, Bool.cond_false, ih]
```
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, coin_zero]
simp [ih]
```
:::
:::solution
```
induction' n with n ih generalizing b
rw [hyper_zero]
rw [hyper_succ, frac_zero, coin_zero, pure_bind, Bool.cond_false]
exact ih (b - 1)
```
:::
:::solution
```
induction' n with n ih generalizing b
rfl
rw [hyper_succ, frac_zero, coin_zero, pure_bind, Bool.cond_false, ih]
```
:::
:::::

::::leanonly (proof := "(w : ℕ) : hyper w 0 w = pure w") (lemma := "hyper_white") (new := "Nat.add_sub_cancel") (group := "chance.count") (uses := "hyper_zero, hyper_succ, frac_white, coin_one, pure_bind, Bool.cond_true, Nat.add_sub_cancel, add_comm, frac_zero, coin_zero, bind_pure, Bool.cond_false, add_assoc, induction', rfl, rw, simp")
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
rw [hyper_succ, frac_white, coin_one, pure_bind, Bool.cond_true, Nat.add_sub_cancel, ih, pure_bind, add_comm]
```
:::
:::solution
```
induction' w with w ih
rw [hyper_zero]
rw [hyper_succ, frac_white, coin_one, pure_bind, Bool.cond_true, Nat.add_sub_cancel, ih]
simp
rw [add_comm]
```
:::
:::solution
```
induction' w with w ih
rfl
rw [hyper_succ, frac_white, coin_one, pure_bind, Bool.cond_true, Nat.add_sub_cancel, ih, pure_bind, add_comm]
```
:::
::::

:::::leanonly (proof := "(w b : ℕ) : hyper w b (w + b) = pure w") (lemma := "hyper_all") (group := "chance.count") (uses := "zero_add, hyper_black, add_zero, hyper_white, add_assoc, hyper_succ, Nat.add_sub_cancel, add_right_comm, pure_bind, add_comm, Bool.cond_self, coin_unused, mul_zero, hyper_zero, bind_pure, induction', rw, simp, simp_rw")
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
`rw` does not rewrite under `let X ← coin …`, where `X` is a bound name; `simp_rw` does.
:::

:::de
`rw` schreibt nicht unter `let X ← coin …` um, wo `X` ein gebundener Name ist; `simp_rw` schon.
:::
::::

:::en
*Drawing all the balls.* Draw all $`w + b` balls, one after the other: whatever happens on the way, in the end you surely have all $`w` white ones.
:::

:::de
*Alle Kugeln ziehen.* Zieh alle $`w + b` Kugeln, eine nach der anderen: Was auch immer unterwegs passiert, am Ende hast du sicher alle $`w` weißen.
:::
:::proofen
Induction on $`w`, for every $`b`; in its step, an induction on $`b`. At the end both branches of the first draw are the same (`Bool.cond_self` from *Bool*, under the `do`: `simp_rw`), and the draw is not used (`coin_unused`).
:::

:::proofde
Induktion über $`w`, für jedes $`b`; in ihrem Schritt eine Induktion über $`b`. Am Ende sind beide Zweige des ersten Zugs gleich (`Bool.cond_self` aus *Bool*, unter dem `do`: `simp_rw`), und der Zug wird nicht benutzt (`coin_unused`).
:::
:::solution
```
induction' w with w ih generalizing b
rw [zero_add, hyper_black]
induction' b with b ih2
rw [add_zero, hyper_white]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih, pure_bind, add_comm 1 w]
simp_rw [Bool.cond_self]
rw [coin_unused]
```
:::
:::solution
```
induction' w with w ih generalizing b
rw [zero_add, hyper_black]
induction' b with b ih2
rw [add_zero, hyper_white]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc, ih, pure_bind, add_comm 1 w]
simp_rw [Bool.cond_self, coin_unused]
```
:::
:::solution
```
induction' w with w ih generalizing b
rw [zero_add, hyper_black]
induction' b with b ih2
rw [add_zero, hyper_white]
rw [← add_assoc, hyper_succ]
simp
rw [ih2, add_right_comm, add_assoc, ih]
simp
rw [add_comm 1 w]
simp_rw [Bool.cond_self]
rw [coin_unused]
```
:::
:::solution
```
induction' b with b ih generalizing w
rw [add_zero, hyper_white]
induction' w with w ih2
rw [zero_add, hyper_black]
rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih (w + 1), add_right_comm, add_assoc, ih2, pure_bind, add_comm 1 w]
simp_rw [Bool.cond_self]
rw [coin_unused]
```
:::
:::::

::::leanonly (proof := "(w b : ℕ) : 1 - ((frac (w + 1) b : I) : ℝ) = (b : ℝ) / ((w : ℝ) + 1 + b)") (new := "frac_real") (group := "chance.count") (uses := "frac_real, Nat.cast_add, Nat.cast_one, field_simp, push_cast, ring, rw, simp")
:::en
*The share of black.* As in *ℝ*, chances are compared as real numbers. One minus the share of white is the share of black. ($`w + 1` white balls: an empty urn has no shares.)
:::

:::de
*Der Anteil der schwarzen.* Wie in *ℝ* werden Chancen als reelle Zahlen verglichen. Eins minus der Anteil der weißen ist der Anteil der schwarzen. ($`w + 1` weiße Kugeln: Eine leere Urne hat keine Anteile.)
:::

:::proofen
`frac_real : (↑(frac w b) : ℝ) = ↑w / (↑w + ↑b)`, in `ℝ`; `Nat.cast_add` and `Nat.cast_one` write
`(↑(w + 1) : ℝ)` as `(↑w : ℝ) + 1`. Then an equation between fractions, as in *ℝ*.
:::

:::proofde
`frac_real : (↑(frac w b) : ℝ) = ↑w / (↑w + ↑b)`, in `ℝ`; `Nat.cast_add` und `Nat.cast_one` schreiben
`(↑(w + 1) : ℝ)` als `(↑w : ℝ) + 1`. Dann eine Gleichung zwischen Brüchen, wie in *ℝ*.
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
simp
field_simp
ring
```
:::
::::

:::::leanonly (proof := "(w b : ℕ) : (do let X ← coin (frac w b); bif X then coin (frac w b) else coin (frac w b)) = coin (frac w b)") (group := "chance.count") (uses := "coin_stays, mul_comm, Bool.cond_self, coin_unused, apply, ring, rw, simp, simp_rw")
::::hint (anchor := "item:simp_rw")
:::en
`rw` does not rewrite under `let X ← coin …`, where `X` is a bound name; `simp_rw` does.
:::

:::de
`rw` schreibt nicht unter `let X ← coin …` um, wo `X` ein gebundener Name ist; `simp_rw` schon.
:::
::::

:::en
*Put back.* The first ball is drawn, looked at, and put back. Then the urn is the same after white and after black, and the second ball is white with the same chance as the first.
:::

:::de
*Zurückgelegt.* Die erste Kugel wird gezogen, angeschaut und zurückgelegt. Dann ist die Urne nach Weiß dieselbe wie nach Schwarz, und die zweite Kugel ist mit derselben Chance weiß wie die erste.
:::

:::proofen
A coin that stays: your lemma `coin_stays` from *Multi-Stage Experiments*. What it asks for is the balance of the masses.
:::

:::proofde
Eine Münze, die bleibt: dein Lemma `coin_stays` aus *Mehrstufige Experimente*. Was es verlangt, ist das
Gleichgewicht der Massen.
:::
:::solution
```
apply coin_stays
ring
```
:::
:::solution
```
apply coin_stays
rw [mul_comm]
```
:::
:::solution
```
simp_rw [Bool.cond_self]
rw [coin_unused]
```
:::
:::solution
```
simp [Bool.cond_self, coin_unused]
```
:::
:::::

:::::leanonly (proof := "(x y : ℝ) (h : x + y = 1) : x * y + y * x = ⟦2 * x * (1 - x) ‖ x * (1 - x), 2 * x * (1 - x), 1 - x * x⟧") (group := "chance.count") (uses := "ring, rw")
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
A hypothesis and a computation: put `h` in where `1` stands, then `ring`, from *ℝ*.
:::

:::proofde
Eine Annahme und eine Rechnung: Setz `h` ein, wo `1` steht, dann `ring`, aus *ℝ*.
:::
:::solution
```
rw [← h]
ring
```
:::
:::::

::::leanonly (proof := "(p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)") (group := "chance.count") (lemma := "balance_of_real") (new := "mass_mul_real, symm_real") (uses := "mass_mul_real, symm_real, rw")
:::en
*From `ℝ` to the masses.* Fractions are computed in `ℝ`, so the next level states its balance there.
`coin_stays` asks for it as masses: a balance in `ℝ` is one of the masses too.

*Given.* `mass_mul_real : ↑p * ↑q = ENNReal.ofReal (↑p * ↑q)`, a product of masses as the mass of
the product in `ℝ`, and `symm_real : (↑(σ p) : ℝ) = 1 - ↑p`.
:::

:::de
*Von `ℝ` zu den Massen.* Brüche rechnet man in `ℝ`, deshalb steht das Gleichgewicht im nächsten
Level dort. `coin_stays` verlangt es als Massen: Ein Gleichgewicht in `ℝ` ist auch eines der Massen.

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

::::leanonly (proof := "(w b : ℕ) : (do let X ← coin (frac (w + 1) (b + 1)); bif X then coin (frac w (b + 1)) else coin (frac (w + 1) b)) = coin (⟦frac (w + 1) (b + 1) ‖ frac w (b + 1), frac (w + 1) b, frac (w + 1) (b + 1), frac w b⟧)") (group := "chance.count") (uses := "coin_stays, balance_of_real, frac_real, Nat.cast_add, Nat.cast_one, apply, field_simp, push_cast, ring, rw, simp, simp_rw")
:::en
*Boss: the second ball.* An urn with $`w + 1` white and $`b + 1` black balls. The first ball is drawn and put aside, unseen. The second ball: white with which chance?
:::

:::de
*Endgegner: die zweite Kugel.* Eine Urne mit $`w + 1` weißen und $`b + 1` schwarzen Kugeln. Die erste Kugel wird gezogen und beiseitegelegt, ungesehen. Die zweite Kugel: mit welcher Chance weiß?
:::
:::solution
```
apply coin_stays
apply balance_of_real
rw [frac_real, frac_real, frac_real]
simp
field_simp
ring
```
:::
:::solution
```
apply coin_stays
apply balance_of_real
rw [frac_real, frac_real, frac_real]
push_cast
field_simp
ring
```
:::
:::solution
```
apply coin_stays
apply balance_of_real
simp_rw [frac_real]
push_cast
field_simp
ring
```
:::
:::solution
```
apply coin_stays
apply balance_of_real
rw [frac_real, frac_real, frac_real, Nat.cast_add, Nat.cast_add, Nat.cast_one]
field_simp
ring
```
:::
::::
