import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Binomial" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
The masses of `binom p n`: Pascal's triangle for masses, and at the end the binomial formula. The
boss of this world:
:::

:::de
Die Massen von `binom p n`: das Pascalsche Dreieck für Massen, und am Ende die Binomialformel. Der
Endgegner dieser Welt:
:::

```
theorem binom_formula (p : I) (k m : ℕ) :
    binom p (k + m) k = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k)
```
::::

:::en
`binom p n` is the number of `true` in $`n` throws of a coin `p`, defined by recursion on $`n` (in *Counting*). Here its masses: by induction, Pascal's triangle with masses, up to the binomial formula.
:::

:::de
`binom p n` ist die Anzahl der `true` in $`n` Würfen einer Münze `p`, durch Rekursion über $`n` definiert (in *Zählen*). Hier ihre Massen: durch Induktion, das Pascalsche Dreieck mit Massen, bis zur Binomialformel.
:::

::::leanonly (proof := "{β : Type} (p : I) (f : Bool → DiscreteMeasure β) (x : β) : (do let b ← coin p; f b) x = ↑p * f true x + ↑(σ p) * f false x") (lemma := "coin_bind_apply") (group := "chance.count") (uses := "bind_apply, Fintype.sum_bool, coin_true, coin_false, coin_total, rfl, rw, simp")
:::en
*A coin first.* A draw that starts with a coin `p`: the mass at any point `x` comes through `true`
(mass $`p`) and through `false` (mass $`1 - p`). That is `bind_true` again, now at any point.
:::

:::de
*Erst eine Münze.* Ein Ziehen, das mit einer Münze `p` beginnt: Die Masse an jedem Punkt `x` kommt
über `true` (Masse $`p`) und über `false` (Masse $`1 - p`). Das ist wieder `bind_true`, jetzt an jedem
Punkt.
:::

:::proofen
As for `bind_true`, now at any point `b` and for a coin. What you prove is unlocked as
`coin_bind_apply`, with the mark *simp*: from now on `simp` uses it by itself.
:::

:::proofde
Wie bei `bind_true`, jetzt an jedem Punkt `b` und für eine Münze. Was du beweist, wird als
`coin_bind_apply` freigeschaltet, mit der Marke *simp*: Ab jetzt benutzt `simp` es von selbst.
:::
:::solution
```
rw [bind_apply, Fintype.sum_bool, coin_true, coin_false]
```
:::
:::solution
```
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
simp [bind_apply, Fintype.sum_bool]
```
:::
:::solution
```
rw [bind_apply, Fintype.sum_bool]
rfl
```
:::
::::

::::leanonly (proof := "{α : Type} [DecidableEq α] (a : α) : (pure a : DiscreteMeasure α) a = 1") (lemma := "pure_self") (group := "chance.count") (uses := "pure_apply, beq_self_eq_true, Bool.cond_true, Bool.cond_false, rfl, rw, simp")
:::en
*At its point.* A point mass has mass one at its point, now on any type.
:::

:::de
*An ihrem Punkt.* Eine Punktmasse hat an ihrem Punkt die Masse eins, jetzt auf jedem Typ.
:::

:::proofen
`pure_apply : (pure a) b = bif a == b then 1 else 0`, from *DiscreteMeasure*. What you prove is unlocked as
`pure_self`, with the mark *simp*.
:::

:::proofde
`pure_apply : (pure a) b = bif a == b then 1 else 0`, aus *DiscreteMeasure*. Was du beweist, wird als
`pure_self` freigeschaltet, mit der Marke *simp*.
:::
:::solution
```
rw [pure_apply, beq_self_eq_true, Bool.cond_true]
```
:::
:::solution
```
rw [pure_apply]
simp
```
:::
:::solution
```
simp [pure_apply]
```
:::
:::solution
```
rw [pure_apply, beq_self_eq_true]
rfl
```
:::
::::

:::::leanonly (proof := "(p : I) (k : ℕ) : binom p 0 0 = ⟦1 ‖ 1, 0, ↑p⟧ ∧ binom p 0 (k + 1) = ⟦0 ‖ 0, 1, ↑p⟧") (new := "pure_zero_succ") (group := "chance.count") (uses := "binom_zero, pure_self, pure_zero_succ, binom_succ, constructor, rfl, rw, simp")
::::hint (anchor := "gap")
:::en
With no throw: how often `true`?
:::

:::de
Ohne Wurf: wie oft `true`?
:::
::::

:::en
*No throw.*
:::

:::de
*Kein Wurf.*
:::

:::solution
```
constructor
rw [binom_zero, pure_self]
rw [binom_zero, pure_zero_succ]
```
:::
:::solution
```
rw [binom_zero]
constructor
rw [pure_self]
rw [pure_zero_succ]
```
:::
:::solution
```
constructor
simp [binom_zero]
simp [binom_zero, pure_zero_succ]
```
:::
:::solution
```
rw [binom_zero, pure_self, pure_zero_succ]
constructor
rfl
rfl
```
:::
:::::

::::leanonly (proof := "(P : DiscreteMeasure ℕ) (k : ℕ) : (do let Y ← P; pure (1 + Y)) (k + 1) + (do let Y ← P; pure (1 + Y)) 0 = P k") (new := "shift_succ, shift_zero") (group := "chance.count") (uses := "shift_succ, shift_zero, add_zero, zero_add, rw, simp")
:::en
*One more.*
:::

:::de
*Eins mehr.*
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

::::leanonly (proof := "(p : I) (n : ℕ) : binom p (n + 1) 0 = ↑(σ p) * binom p n 0") (lemma := "binom_succ_zero") (group := "chance.count") (uses := "binom_succ, mul_zero, coin_bind_apply, Bool.toNat_true, Bool.toNat_false, zero_add, bind_pure, shift_zero, binom_zero, add_zero, pure_bind, shift_succ, rw, simp, simp_rw")
:::en
*No true in one throw more.* No `true` in $`n + 1` throws: the first is `false`, and none in the other $`n`.
:::

:::de
*Kein true in einem Wurf mehr.* Kein `true` in $`n + 1` Würfen: Der erste ist `false`, und in den anderen $`n` keins.
:::

:::proofen
`binom_succ` writes the first throw out. The rest is computing, and the rules for it carry the mark
*simp*. One rule is new: `mul_zero : a * 0 = 0`. `simp` does not use a rule by itself in the level
that brings it; you give it to `simp` with `simp [h]`.
:::

:::proofde
`binom_succ` schreibt den ersten Wurf aus. Der Rest ist Rechnen, und die Regeln dafür tragen die
Marke *simp*. Eine Regel ist neu: `mul_zero : a * 0 = 0`. In dem Level, das eine Regel bringt,
benutzt `simp` sie nicht von selbst; du gibst sie ihm mit `simp [h]`.
:::
:::solution
```
rw [binom_succ]
simp [mul_zero]
```
:::
:::solution
```
simp [binom_succ, mul_zero]
```
:::
:::solution
```
rw [binom_succ, coin_bind_apply]
simp [mul_zero]
```
:::
:::solution
```
rw [binom_succ, coin_bind_apply, Bool.toNat_true, Bool.toNat_false]
simp_rw [zero_add]
rw [bind_pure, shift_zero, mul_zero, zero_add]
```
:::
::::

::::leanonly (proof := "(p : I) (n k : ℕ) : binom p (n + 1) (k + 1) = ↑p * binom p n k + ↑(σ p) * binom p n (k + 1)") (lemma := "binom_succ_succ") (group := "chance.count") (uses := "binom_succ, coin_bind_apply, Bool.toNat_true, Bool.toNat_false, shift_succ, zero_add, bind_pure, binom_zero, shift_zero, add_zero, mul_zero, pure_bind, rw, simp, simp_rw")
:::en
*Pascal for masses.* $`k + 1` times `true` in $`n + 1` throws: the first is `true` and $`k` of the others are, or the first is `false` and $`k + 1` of the others are. Pascal's triangle, with masses.
:::

:::de
*Pascal für Massen.* $`k + 1`-mal `true` in $`n + 1` Würfen: Der erste ist `true` und $`k` der anderen sind es, oder der erste ist `false` und $`k + 1` der anderen sind es. Das Pascalsche Dreieck, mit Massen.
:::

:::proofen
As in the level before, now with `shift_succ`, which `simp` also knows. What you prove is unlocked as
`binom_succ_succ`.
:::

:::proofde
Wie im Level davor, jetzt mit `shift_succ`, das `simp` auch kennt. Was du beweist, wird als
`binom_succ_succ` freigeschaltet.
:::
:::solution
```
rw [binom_succ]
simp
```
:::
:::solution
```
simp [binom_succ]
```
:::
:::solution
```
rw [binom_succ, coin_bind_apply]
simp
```
:::
:::solution
```
rw [binom_succ, coin_bind_apply, Bool.toNat_true, Bool.toNat_false, shift_succ]
simp_rw [zero_add]
rw [bind_pure]
```
:::
::::

::::circuit (height := "600") (route := "count") (inputs := "x y z") (gates := "and, or, not") (coins := "p p p") (target := "bool true:(1-p)^3 false:1-(1-p)^3") (context := "Lean/Rules.lean") (proof := "(p : I) (n : ℕ) : binom p n 0 = ↑(σ p) ^ n") (lemma := "binom_all_false") (new := "pow_succ, pow_succ', mul_assoc") (play := "a=or; b=or; c=not; x>a.0; y>a.1; a>b.0; z>b.1; b>c.0; c>out") (uses := "binom_zero, pure_self, pow_zero, binom_succ_zero, pow_succ, mul_comm, pow_succ', binom_succ, pure_zero_succ, binom_succ_succ, induction', ring, rw, simp")
:::en
*All false.* $`n` throws, all `false`: mass $`(1 - p)^n`.

On the board, three throws: build `true` exactly when all three are `false`.
:::

:::de
*Alle false.* $`n` Würfe, alle `false`: Masse $`(1 - p)^n`.

Auf dem Spielfeld drei Würfe: Bau `true` genau dann, wenn alle drei `false` sind.
:::

:::solution
```
induction' n with n ih
rw [binom_zero, pure_self, pow_zero]
rw [binom_succ_zero, ih, pow_succ, mul_comm]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, pure_self, pow_zero]
rw [binom_succ_zero, ih, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, pure_self, pow_zero]
rw [binom_succ_zero, ih]
ring
```
:::
:::solution
```
induction' n with n ih
simp [binom_zero]
rw [binom_succ_zero, ih, pow_succ']
```
:::
::::

:::::leanonly (proof := "(p : I) (n k : ℕ) : binom p n (n + k + 1) = 0") (lemma := "binom_above") (new := "add_right_comm") (group := "chance.count") (uses := "zero_add, binom_zero, pure_zero_succ, binom_succ_succ, add_right_comm, add_assoc, mul_zero, add_zero, add_comm, binom_succ, pure_self, binom_succ_zero, induction', rw, simp")
::::hint (anchor := "item:add_right_comm")
:::en
To use `ih`, first bring the index into its form `n + k + 1`: `add_right_comm n 1 k` turns `n + 1 + k` into it.
:::

:::de
Um `ih` zu benutzen, bring den Index zuerst in seine Form `n + k + 1`: `add_right_comm n 1 k` macht sie aus `n + 1 + k`.
:::
::::

::::hint (anchor := "after:induction'")
:::en
Without `generalizing k`, `ih` holds only for this one `k`, and the step needs it for `k + 1` too.
:::

:::de
Ohne `generalizing k` gilt `ih` nur für dieses eine `k`, und der Schritt braucht es auch für `k + 1`.
:::
::::

:::en
*Never more true than throws.*
:::

:::de
*Nie mehr true als Würfe.*
:::

:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, pure_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]
```
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, pure_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih]
simp
```
:::
:::solution
```
induction' n with n ih generalizing k
simp [binom_zero, pure_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih]
simp
```
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, pure_zero_succ]
rw [binom_succ_succ, add_assoc n 1 k, add_comm 1 k, ← add_assoc n k 1, ih, add_assoc n k 1, ih]
simp
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p n n = ↑p ^ n") (lemma := "binom_diag") (group := "chance.count") (uses := "binom_zero, pure_self, pow_zero, binom_succ_succ, binom_above, mul_zero, add_zero, pow_succ, mul_comm, pow_succ', binom_succ, pure_zero_succ, binom_succ_zero, zero_add, induction', ring, rw, simp")
::::hint (anchor := "item:binom_above")
:::en
`binom_above` needs the index in the form `n + k + 1`; here `n + 1` is `n + 0 + 1`, so write `binom_above p n 0`.
:::

:::de
`binom_above` braucht den Index in der Form `n + k + 1`; hier ist `n + 1` gleich `n + 0 + 1`, also schreib `binom_above p n 0`.
:::
::::

:::en
*All true.*
:::

:::de
*Alle true.*
:::

:::solution
```
induction' n with n ih
rw [binom_zero, pure_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ, mul_comm]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, pure_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, pure_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0]
ring
```
:::
:::solution
```
induction' n with n ih
simp [binom_zero]
rw [binom_succ_succ, ih, binom_above p n 0]
simp
ring
```
:::
:::::

::::leanonly (proof := "(n : ℕ) : (n.choose 0 : ℝ≥0∞) = 1 ∧ 1 * (n.choose n : ℝ≥0∞) = 1") (new := "Nat.choose_zero_right, Nat.choose_self, Nat.cast_one") (group := "chance.count") (uses := "Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self, mul_one, Nat.cast_add, <;>, constructor, rfl, rw, simp")
:::en
*The edges of Pascal's triangle.*
:::

:::de
*Die Ränder des Pascalschen Dreiecks.*
:::

:::solution
```
constructor
rw [Nat.choose_zero_right, Nat.cast_one]
rw [one_mul, Nat.choose_self, Nat.cast_one]
```
:::
:::solution
```
rw [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
constructor
rfl
rfl
```
:::
:::solution
```
constructor <;> simp [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
```
:::
:::solution
```
constructor
rw [Nat.choose_zero_right, Nat.cast_one]
rw [Nat.choose_self, Nat.cast_one, mul_one]
```
:::
::::

:::::leanonly (proof := "(n k : ℕ) : ((n + 1).choose (k + 1) : ℝ≥0∞) = (n.choose ⟦k ‖ k, k + 1, k + 2⟧ : ℝ≥0∞) + (n.choose (k + 1) : ℝ≥0∞)") (new := "Nat.choose_succ_succ', Nat.cast_add") (group := "chance.count") (uses := "Nat.choose_succ_succ', Nat.cast_add, Nat.cast_one, push_cast, rfl, rw, simp")
::::hint (anchor := "item:push_cast")
:::en
`push_cast` moves the arrow `↑` inward, as `Nat.cast_add` does.
:::

:::de
`push_cast` schiebt den Pfeil `↑` nach innen, wie `Nat.cast_add`.
:::
::::

::::hint (anchor := "gap")
:::en
One of the $`n + 1` is the first. It is chosen, or it is not: how many are then still to choose among the other $`n`?
:::

:::de
Eines der $`n + 1` ist das erste. Es wird gewählt oder nicht: Wie viele sind dann noch unter den anderen $`n` zu wählen?
:::
::::

:::en
*Pascal's triangle.*
:::

:::de
*Das Pascalsche Dreieck.*
:::

:::solution
```
rw [Nat.choose_succ_succ', Nat.cast_add]
```
:::
:::solution
```
rw [Nat.choose_succ_succ']
push_cast
rfl
```
:::
:::solution
```
rw [← Nat.cast_add, Nat.choose_succ_succ']
```
:::
:::solution
```
simp [Nat.choose_succ_succ', Nat.cast_add]
```
:::
:::::

::::leanonly (proof := "(a b x y : ℝ≥0∞) (k m : ℕ) : a * (a ^ k * b ^ (m + 1) * x) + b * (a ^ (k + 1) * b ^ m * y) = a ^ (k + 1) * b ^ (m + 1) * (x + y)") (group := "chance.count") (uses := "pow_succ, mul_add, pow_zero, ring, rw")
:::en
*Computing with powers.* Both summands have the same powers of `a` and `b`. Seen at once, tedious rule by rule.
:::

:::de
*Rechnen mit Potenzen.* Beide Summanden haben dieselben Potenzen von `a` und `b`. Auf einen Blick zu sehen, Regel für Regel mühsam.
:::

:::proofen
An equation that holds by computing with `+`, `*` and powers alone: the tactic for that is from *Coins*.
:::

:::proofde
Eine Gleichung, die allein durch Rechnen mit `+`, `*` und Potenzen gilt: Die Taktik dafür ist aus *Münzen*.
:::
:::solution
```
ring
```
:::
:::solution
```
rw [pow_succ, pow_succ]
ring
```
:::
:::solution
```
rw [mul_add]
ring
```
:::
::::

::::leanonly (proof := "(p : I) (k m : ℕ) : binom p (k + m) k = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)") (lemma := "binom_formula") (group := "chance.count") (uses := "add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, zero_add, binom_all_false, one_mul, Nat.choose_zero_right, add_assoc, binom_succ_succ, add_right_comm, Nat.choose_succ_succ', Nat.cast_add, pow_succ, mul_zero, add_comm, binom_succ_zero, induction', push_cast, ring, rw, simp")
:::en
*Boss: the binomial formula.* $`k` times `true` and $`m` times `false` in $`k + m` throws has the mass $`p^k (1 - p)^m \binom{k + m}{k}`. (Written with $`k + m` throws, there is no $`n - k`.)
:::

:::de
*Endgegner: die Binomialformel.* $`k`-mal `true` und $`m`-mal `false` in $`k + m` Würfen hat die Masse $`p^k (1 - p)^m \binom{k + m}{k}`. (Mit $`k + m` Würfen geschrieben, gibt es kein $`n - k`.)
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
induction' k with k ih2
rw [zero_add, binom_all_false, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag]
simp
induction' k with k ih2
rw [zero_add, binom_all_false]
simp
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
:::solution
```
induction' m with m ih generalizing k
rw [add_zero, binom_diag]
simp
induction' k with k ih2
rw [zero_add, binom_all_false]
simp
rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2]
rw [Nat.choose_succ_succ']
push_cast
ring
```
:::
:::solution
```
induction' k with k ih generalizing m
rw [zero_add, binom_all_false]
simp
induction' m with m ih2
rw [add_zero, binom_diag]
simp
rw [← add_assoc, binom_succ_succ, ih2, add_right_comm k 1 m, add_assoc k m 1, ih (m + 1), Nat.choose_succ_succ', Nat.cast_add]
ring
```
:::
::::

::::circuit (height := "700") (size := "big") (route := "count") (inputs := "x y z") (gates := "not, toNat, plus") (coins := "p p p") (target := "nat 0:p^3 1:3p^2(1-p) 2:3p(1-p)^2 3:(1-p)^3") (context := "Lean/Rules.lean") (proof := "(p : I) (k m : ℕ) : binom (σ p) (k + m) m = binom p (k + m) k") (lemma := "binom_symm") (new := "Nat.choose_symm_add") (play := "a=not; b=not; c=not; d=toNat; e=toNat; f=toNat; g=plus; h=plus; x>a.0; y>b.0; z>c.0; a>d.0; b>e.0; c>f.0; d>g.0; e>g.1; g>h.0; f>h.1; h>out") (uses := "add_comm, binom_formula, symm_twice, Nat.choose_symm_add, add_assoc, ring, rw")
:::en
*Encore: true and false swapped.*
:::

:::de
*Zugabe: true und false getauscht.*
:::

:::solution
```
rw [add_comm k m, binom_formula, add_comm m k, binom_formula, symm_twice, Nat.choose_symm_add]
ring
```
:::
:::solution
```
rw [binom_formula, add_comm k m, binom_formula, symm_twice, add_comm m k, Nat.choose_symm_add]
ring
```
:::
:::solution
```
rw [add_comm k m, binom_formula, symm_twice, add_comm m k, binom_formula, Nat.choose_symm_add]
ring
```
:::
::::
