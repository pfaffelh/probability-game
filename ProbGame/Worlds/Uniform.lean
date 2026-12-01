import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Uniform" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
One ticket out of $`0, \dots, n`, each with the same chance: `unif n`. It is built as the tickets
come in: the newest is taken with chance one in $`n + 2`, else the old draw stays. In Lean:
:::

:::de
Ein Los aus $`0, \dots, n`, jedes mit derselben Chance: `unif n`. Es wird gebaut, während die Lose
ankommen: Das neueste wird mit Chance eins zu $`n + 2` genommen, sonst bleibt der alte Zug. In Lean:
:::

```
def unif : ℕ → DiscreteMeasure ℕ
  | 0 => pure 0
  | n + 1 => do
    let X ← coin (frac 1 (n + 1))
    bif X then pure (n + 1) else unif n
```
::::

:::en
*A draft.* Tickets numbered $`0, 1, \dots, n`, one of them drawn, each with the same chance
$`1 / (n + 1)`: the uniform distribution `unif n`. It is built as the tickets come in: when ticket
$`n + 1` arrives, it is taken with chance $`1 / (n + 2)`, else the one taken so far stays. Is the
result still uniform? The boss says yes.
:::

:::de
*Ein Entwurf.* Lose mit den Nummern $`0, 1, \dots, n`, eines davon gezogen, jedes mit derselben
Chance $`1 / (n + 1)`: die Gleichverteilung `unif n`. Sie wird gebaut, während die Lose ankommen:
Kommt Los $`n + 1` dazu, wird es mit Chance $`1 / (n + 2)` genommen, sonst bleibt das bisher
gezogene. Ist das Ergebnis noch gleichverteilt? Der Endgegner sagt ja.
:::

:::::leanonly (proof := ": unif 0 0 = 1") (group := "chance.count") (new := "unif_zero") (uses := "unif_zero, pure_self, pure_zero_succ, rw")
::::hint (anchor := "word:unif")
:::en
`unif n` draws one of the numbers $`0, \dots, n`, each with the same chance.
:::

:::de
`unif n` zieht eine der Zahlen $`0, \dots, n`, jede mit derselben Chance.
:::
::::

:::en
*One ticket.* With only ticket $`0`, it is drawn for sure: `unif_zero : unif 0 = pure 0`.
:::

:::de
*Ein Los.* Gibt es nur Los $`0`, wird es sicher gezogen: `unif_zero : unif 0 = pure 0`.
:::
:::solution
```
rw [unif_zero, pure_self]
```
:::
:::::

::::leanonly (proof := "(n k : ℕ) : unif (n + 1) k = ↑(frac 1 (n + 1)) * (pure (n + 1) : DiscreteMeasure ℕ) k + ↑(σ (frac 1 (n + 1))) * unif n k") (group := "chance.count") (lemma := "unif_succ_apply") (new := "unif_succ") (uses := "unif_succ, coin_bind_apply, Bool.cond_true, Bool.cond_false, rw, simp")
:::en
*A new ticket.* `unif_succ`: ticket $`n + 1` comes in and is taken with chance `frac 1 (n + 1)`, one
in $`n + 2`; else `unif n` stays. The mass at `k` comes on two ways.
:::

:::de
*Ein neues Los.* `unif_succ`: Los $`n + 1` kommt dazu und wird mit Chance `frac 1 (n + 1)` genommen,
eins zu $`n + 2`; sonst bleibt `unif n`. Die Masse bei `k` kommt auf zwei Wegen.
:::

:::proofen
A draw that starts with a coin: `coin_bind_apply`. What you prove becomes `unif_succ_apply`.
:::

:::proofde
Ein Zug, der mit einer Münze beginnt: `coin_bind_apply`. Was du beweist, wird `unif_succ_apply`.
:::
:::solution
```
rw [unif_succ, coin_bind_apply, Bool.cond_true, Bool.cond_false]
```
:::
:::solution
```
rw [unif_succ, coin_bind_apply]
simp
```
:::
::::

::::leanonly (proof := "(n k : ℕ) : unif n (n + k + 1) = 0") (group := "chance.count") (lemma := "unif_above") (new := "pure_above") (uses := "zero_add, unif_zero, pure_zero_succ, unif_succ_apply, pure_above, add_right_comm, add_assoc, mul_zero, add_zero, pure_self, add_comm, induction', rw")
:::en
*No ticket above n.* As `binom_above` in *Binomial*: by induction on $`n`, for every $`k` at once.
:::

:::de
*Kein Los über n.* Wie `binom_above` in *Binomial*: durch Induktion nach $`n`, für jedes $`k` zugleich.
:::

:::proofen
`induction' n with n ih generalizing k`. In the step, `pure_above : pure n (n + k + 1) = 0`, and `ih`
wants its index as `n + (k + 1) + 1`.
:::

:::proofde
`induction' n with n ih generalizing k`. Im Schritt `pure_above : pure n (n + k + 1) = 0`, und `ih`
will seinen Index als `n + (k + 1) + 1`.
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, unif_zero, pure_zero_succ]
rw [unif_succ_apply, pure_above, add_right_comm n 1 k, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]
```
:::
::::

::::leanonly (proof := "(n : ℕ) : unif n n = ↑(frac 1 n)") (group := "chance.count") (lemma := "unif_top") (uses := "unif_zero, pure_self, frac_white, mass_one, unif_succ_apply, unif_above, mul_one, mul_zero, add_zero, pure_zero_succ, frac_zero, one_mul, zero_add, cases, rw")
:::en
*The newest ticket.* Ticket $`n` is drawn with chance `frac 1 n`, one in $`n + 1`.
:::

:::de
*Das neueste Los.* Los $`n` wird mit Chance `frac 1 n` gezogen, eins zu $`n + 1`.
:::

:::proofen
`cases n`: no ticket before it, or it came in last. Then `unif_above n 0` (Lean reads `n + 0 + 1` as
`n + 1`).
:::

:::proofde
`cases n`: kein Los davor, oder es kam zuletzt. Dann `unif_above n 0` (Lean liest `n + 0 + 1` als
`n + 1`).
:::
:::solution
```
cases n
rw [unif_zero, pure_self, frac_white, mass_one]
rw [unif_succ_apply, pure_self, unif_above _ 0, mul_one, mul_zero, add_zero]
```
:::
::::

::::leanonly (proof := "(n : ℕ) : ↑(σ (frac 1 (n + 1))) * ↑(frac 1 n) = (↑(frac 1 (n + 1)) : ℝ≥0∞)") (group := "chance.count") (lemma := "frac_step") (new := "ofReal_eq_mass") (uses := "mass_mul_real, ofReal_eq_mass, symm_real, frac_real, Nat.cast_add, Nat.cast_one, apply, field_simp, ring, rw")
:::en
*Not taken, then taken.* The new ticket is not taken, chance $`(n + 1) / (n + 2)`, and before it
ticket $`k` was, chance $`1 / (n + 1)`: together one in $`n + 2`.
:::

:::de
*Nicht genommen, dann genommen.* Das neue Los wird nicht genommen, Chance $`(n + 1) / (n + 2)`, und
davor war es Los $`k`, Chance $`1 / (n + 1)`: zusammen eins zu $`n + 2`.
:::

:::proofen
To `ℝ` with `mass_mul_real`, as in *Hypergeometric*, and back with `ofReal_eq_mass` (given);
then `symm_real`, `frac_real`, the casts, and fractions.
:::

:::proofde
Nach `ℝ` mit `mass_mul_real`, wie in *Hypergeometrisch*, und zurück mit `ofReal_eq_mass` (gegeben);
dann `symm_real`, `frac_real`, die Casts und Brüche.
:::
:::solution
```
rw [mass_mul_real]
apply ofReal_eq_mass
rw [symm_real, frac_real, frac_real, Nat.cast_add, Nat.cast_one]
field_simp
ring
```
:::
::::

::::leanonly (proof := "(k m : ℕ) : unif (k + m) k = ↑(frac 1 (k + m))") (group := "chance.count") (lemma := "unif_apply") (new := "pure_below") (uses := "add_zero, unif_top, add_assoc, unif_succ_apply, pure_below, mul_zero, zero_add, frac_step, add_comm, add_right_comm, induction', rw")
:::en
*Boss: uniform.* Every ticket $`k \le n` is drawn with chance one in $`n + 1`; here $`n = k + m`.
:::

:::de
*Endgegner: gleichverteilt.* Jedes Los $`k \le n` wird mit Chance eins zu $`n + 1` gezogen; hier
$`n = k + m`.
:::

:::proofen
Induction on $`m`, the number of tickets after $`k`. In the step the newest ticket is not $`k`:
`pure_below : pure (k + m + 1) k = 0`.
:::

:::proofde
Induktion nach $`m`, der Zahl der Lose nach $`k`. Im Schritt ist das neueste Los nicht $`k`:
`pure_below : pure (k + m + 1) k = 0`.
:::
:::solution
```
induction' m with m ih
rw [add_zero, unif_top]
rw [← add_assoc, unif_succ_apply, pure_below, ih, mul_zero, zero_add, frac_step]
```
:::
::::

::::leanonly (proof := "(k m : ℕ) : cond (unif (k + m + 1)) {i | i ≤ k + m} k = unif (k + m) k") (new := "unif_tail, mem_le, symm_frac_ne_zero") (group := "chance.count") (uses := "cond_apply, ite_eq_left, mem_le, unif_succ_apply, pure_below, mul_zero, zero_add, unif_tail, mass_mul_div, symm_frac_ne_zero, add_zero, rw")
:::en
*Encore: throw the last ticket back.* Draw from $`0, \dots, n + 1`, and draw again when it is
$`n + 1`. What you keep is `unif n`: rejecting keeps the draw uniform.
:::

:::de
*Zugabe: das letzte Los zurückwerfen.* Zieh aus $`0, \dots, n + 1`, und zieh neu, wenn es $`n + 1`
ist. Was du behältst, ist `unif n`: Verwerfen lässt den Zug gleichverteilt.
:::

:::proofen
`cond_apply`; `k` is in the event, `mem_le k m : k ∈ {i | i ≤ k + m}`, as for `geom` in *Geometric*. The mass of the tickets up to $`n` is the
new rule `unif_tail : (unif (n + 1)).prob {i | i ≤ n} = (↑(σ (frac 1 (n + 1))) : ℝ≥0∞)`,
and that is not $`0`: `symm_frac_ne_zero`.
:::

:::proofde
`cond_apply`; `k` liegt im Ereignis, `mem_le k m : k ∈ {i | i ≤ k + m}`, wie bei `geom` in *Geometrisch*. Die Masse der Lose bis $`n` ist die
neue Regel `unif_tail : (unif (n + 1)).prob {i | i ≤ n} = (↑(σ (frac 1 (n + 1))) : ℝ≥0∞)`,
und die ist nicht $`0`: `symm_frac_ne_zero`.
:::
:::solution
```
rw [cond_apply, ite_eq_left (mem_le k m), unif_succ_apply, pure_below, mul_zero, zero_add, unif_tail, mass_mul_div _ (symm_frac_ne_zero _)]
```
:::
::::
