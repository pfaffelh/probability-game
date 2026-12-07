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
`binom p n`: the number of `true` in $`n` trials `Ber p`, built one trial after the other. Then its
masses: Pascal's triangle for masses, and at the end the binomial formula. In Lean:
:::

:::de
`binom p n`: die Anzahl der `true` in $`n` Versuchen `Ber p`, Versuch für Versuch gebaut. Dann ihre
Massen: das Pascalsche Dreieck für Massen, und am Ende die Binomialformel. In Lean:
:::

```
def binom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do
    let X ← Ber p
    let Y ← binom p n
    dirac (X.toNat + Y)

theorem binom_formula (p : I) (k m : ℕ) :
    binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k)
```
::::


:::::leanonly (proof := "(p : I) : binom p 0 = dirac 0") (lemma := "binom_zero") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "none")
::::

:::en
*No trial.*
:::

:::de
*Kein Versuch.*
:::

:::solution
```
rfl
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p (n + 1) = (do_rand let X ← Ber p; let Y ← binom p n; dirac ⟦X.toNat + Y ‖ X.toNat + Y, Y, X.toNat⟧)") (lemma := "binom_succ") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "gap")
:::en
One trial `X`, the count `Y` of the other $`n`: what is the count of all $`n + 1`?
:::

:::de
Ein Versuch `X`, die Anzahl `Y` der anderen $`n`: Was ist die Anzahl aller $`n + 1`?
:::
::::

:::en
*One trial more.*
:::

:::de
*Ein Versuch mehr.*
:::

:::solution
```
rfl
```
:::
:::::

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p p") (target := "nat 0:(1-p)^2 1:2p(1-p) 2:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) = binom p 2") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "binom_succ, binom_zero, bind_bind, dirac_bind, add_zero, bind_dirac, zero_add, rw, simp, simp_rw")
:::en
*The number of `true`.*
:::

:::de
*Die Anzahl `true`.*
:::

:::proofen
`binom p 2`, written out by its two rules, is a `do_rand` block in a `do_rand` block. Your laws `bind_bind`
and `dirac_bind` from *Discrete*, and `add_zero`, clean it up (under bound names: `simp_rw`).
:::

:::proofde
`binom p 2`, mit seinen zwei Regeln ausgeschrieben, ist ein `do_rand`-Block in einem `do_rand`-Block. Deine
Gesetze `bind_bind` und `dirac_bind` aus *Discrete*, und `add_zero`, räumen ihn auf (unter
gebundenen Namen: `simp_rw`).
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [bind_bind, dirac_bind, add_zero]
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [bind_bind]
simp
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp [bind_bind]
```
:::
:::solution
```
simp [binom_succ, binom_zero, bind_bind]
```
:::
::::

::::quiz (tactic := "simp [binom_succ, binom_zero, bind_bind]") (statements := "(p : I) : binom p 2 = (do_rand let x ← Ber p; let y ← Ber p; dirac (x.toNat + y.toNat)) ;; (p : I) : binom p 2 = (do_rand let x ← Ber p; dirac (x.toNat + x.toNat)) ;; (p : I) : binom p 1 = (do_rand let x ← Ber p; dirac x.toNat) ;; (p : I) : binom p 2 = (do_rand let x ← Ber p; let y ← Ber p; dirac (x && y).toNat) ;; (p : I) : binom p 2 = (do_rand let x ← Ber p; let y ← Ber (σ p); dirac (x.toNat + y.toNat)) ;; (p : I) : binom p 3 = (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac (x.toNat + (y.toNat + z.toNat)))") (answer := "1, 3, 6") (context := "Lean/Rules.lean") (group := "chance.count")

::::

::::circuit (height := "660") (route := "count") (size := "big") (inputs := "x y z") (gates := "toNat, plus") (coins := "p p p") (target := "nat 0:(1-p)^3 1:3p(1-p)^2 2:3p^2(1-p) 3:p^3") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac (x.toNat + y.toNat + z.toNat)) = binom p 3") (play := "a=toNat; b=toNat; c=toNat; d=plus; e=plus; x>a.0; y>b.0; z>c.0; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "binom_succ, binom_zero, bind_bind, dirac_bind, add_zero, add_assoc, bind_dirac, zero_add, add_comm, add_right_comm, rw, simp, simp_rw")
:::en
*Three times `Ber p`.* Count the `true`s among three trials. Draw $`n` trials and count how often `true`
comes up: that is the *binomial distribution* $`B(n, p)`, with
$`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`. Later in this world, $`B(2, p)` comes already built.
:::

:::de
*Dreimal `Ber p`.* Zähle die `true` unter drei Versuchen. Zieh $`n` Versuche und zähle, wie oft `true`
kommt: Das ist die *Binomialverteilung* $`B(n, p)`, mit $`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`.
Später in dieser Welt kommt $`B(2, p)` schon gebaut.
:::

:::proofen
Three trials are `binom p 3`: as for two, now with `add_assoc` (from *ℝ≥0∞*) as well.
:::

:::proofde
Drei Versuche sind `binom p 3`: wie bei zweien, jetzt auch mit `add_assoc` (aus *ℝ≥0∞*).
:::
:::solution
```
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp_rw [bind_bind, dirac_bind, add_zero, add_assoc]
```
:::
:::solution
```
simp_rw [add_assoc]
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp_rw [bind_bind, dirac_bind, add_zero]
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp [bind_bind, add_assoc]
```
:::
::::

::::circuit (height := "660") (route := "count") (size := "big") (inputs := "x y z") (gates := "toNat, plus") (coins := "p q r") (target := "nat 0:(1-p)(1-q)(1-r) 1:p(1-q)(1-r)+(1-p)q(1-r)+(1-p)(1-q)r 2:pq(1-r)+p(1-q)r+(1-p)qr 3:pqr") (context := "Lean/Rules.lean") (proof := "(p q r : I) : (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (x.toNat + y.toNat + z.toNat)) {2} = ↑p * ↑q * ↑(σ r) + ↑p * ↑(σ q) * ↑r + ↑(σ p) * ↑q * ↑r") (play := "a=toNat; b=toNat; c=toNat; d=plus; e=plus; x>a.0; y>b.0; z>c.0; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, dirac_apply, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, ring, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Three coins.* `Ber p`, `Ber q` and `Ber r`: twice `true`, in three ways.
:::

:::de
*Drei Münzen.* `Ber p`, `Ber q` und `Ber r`: zweimal `true`, auf drei Weisen.
:::
:::solution
```
simp [dirac_apply]
ring
```
:::
:::solution
```
rw [Ber_bind_apply, Ber_bind_apply, Ber_bind_apply]
simp [dirac_apply]
ring
```
:::
::::

::::leanonly (proof := "(x y z : Bool) : decide (2 ≤ x.toNat + (y.toNat + z.toNat)) = (x && y || x && z || y && z)") (lemma := "majority_count") (uses := "<;>, cases, rfl")
:::en
*The majority, counted.* At least two of three `true`s: counted with `toNat`, or with `&&` and `||`.
Both give the same, in all eight cases.
:::

:::de
*Die Mehrheit, gezählt.* Mindestens zwei von drei `true`: gezählt mit `toNat`, oder mit `&&` und `||`.
Beides ergibt dasselbe, in allen acht Fällen.
:::

:::proofen
Eight cases: `cases x <;> cases y <;> cases z`, and each by `rfl`. Your result becomes the lemma
`majority_count`.
:::

:::proofde
Acht Fälle: `cases x <;> cases y <;> cases z`, und jeder mit `rfl`. Dein Ergebnis wird das Lemma
`majority_count`.
:::
:::solution
```
cases x <;> cases y <;> cases z <;> rfl
```
:::
::::

::::circuit (height := "720") (route := "count") (size := "big") (inputs := "x y z") (gates := "toNat, plus, atLeast2") (coins := "p q r") (target := "bool true:pq+pr+qr-2pqr false:1-pq-pr-qr+2pqr") (context := "Lean/Rules.lean") (proof := "(p q r : I) : (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (decide (2 ≤ x.toNat + (y.toNat + z.toNat)))) = (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (x && y || x && z || y && z))") (play := "a=toNat; b=toNat; c=toNat; d=plus; e=plus; g=atLeast2; x>a.0; y>b.0; z>c.0; b>d.0; c>d.1; a>e.0; d>e.1; e>g.0; g>out") (uses := "majority_count, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*At least two.* `true` when at least two of three trials give `true`: count them.
:::

:::de
*Mindestens zwei.* `true`, wenn mindestens zwei von drei Versuchen `true` ergeben: Zähl sie.
:::
:::solution
```
simp_rw [majority_count]
```
:::
:::solution
```
simp [majority_count]
```
:::
::::

::::leanonly (proof := "(p q r : I) : (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (decide (2 ≤ x.toNat + (y.toNat + z.toNat)))) {true} = ↑p * ↑q + ↑p * ↑(σ q) * ↑r + ↑(σ p) * ↑q * ↑r") (group := "chance.count") (uses := "majority_count, Ber_bind_apply, dirac_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, add_symm_eq_one, ring, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*The majority, weighed.* At least two `true` of three coins of their own: with which mass?
:::

:::de
*Die Mehrheit, gewogen.* Mindestens zwei `true` von drei eigenen Münzen: mit welcher Masse?
:::
:::solution
```
simp_rw [majority_count]
simp [dirac_true]
ring
```
:::
::::

::::leanonly (proof := "(n : ℕ) : binom 0 n = dirac 0") (lemma := "binom_never") (new := "induction', Ber_zero") (group := "chance.count") (uses := "binom_zero, binom_succ, Ber_zero, dirac_bind, Ber_one, bind_dirac, induction', rfl, rw, simp")
:::en
*`Ber 0` never shows `true`.*
:::

:::de
*`Ber 0` zeigt nie `true`.*
:::

:::solution
```
induction' n with n ih
rw [binom_zero]
rw [binom_succ, Ber_zero, dirac_bind, ih, dirac_bind]
rfl
```
:::
:::solution
```
induction' n with n ih
rfl
rw [binom_succ, Ber_zero, dirac_bind, ih, dirac_bind]
rfl
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero]
rw [binom_succ, Ber_zero, ih]
simp
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero]
rw [binom_succ, ih, Ber_zero, dirac_bind, dirac_bind]
rfl
```
:::
::::

::::circuit (route := "count") (inputs := "x y z") (gates := "toNat, plus") (coins := "p p p") (target := "nat 0:(1-p)^3 1:3p(1-p)^2 2:3p^2(1-p) 3:p^3") (start := "a=toNat@120,160; b=toNat@240,160; c=plus@180,270; x>a.0; y>b.0; a>c.0; b>c.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n : ℕ) : (do_rand let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1)") (lemma := "binom_succ'") (play := "d=toNat; e=plus; z>d.0; c>e.0; d>e.1; e>out") (uses := "binom_zero, binom_succ, dirac_bind, zero_add, add_zero, bind_bind, add_assoc, bind_dirac, mul_zero, add_comm, add_right_comm, induction', rw, simp, simp_rw")
:::en
*A new building block.* $`B(2, p)` is already built: the two trials on the left, counted and added
(it stays). Add one more trial `z`: one more chance to count, and $`B(3, p)` comes out.
:::

:::de
*Ein neuer Baustein.* $`B(2, p)` ist schon gebaut: die zwei Versuche links, gezählt und addiert (das
bleibt). Nimm einen weiteren Versuch `z` dazu: eine Chance mehr zu zählen, und $`B(3, p)`
kommt heraus.
:::

:::proofen
`binom_succ` draws the new trial first; here it comes last, for every `n`: induction, as in the
level before. Rules can be given their arguments: `binom_succ p n` is the rule for this `n` only.
The lemma is called `binom_succ'`.
:::

:::proofde
`binom_succ` zieht den neuen Versuch zuerst; hier kommt er zuletzt, für jedes `n`: Induktion, wie im
Level davor. Regeln kann man ihre Argumente mitgeben: `binom_succ p n` ist die Regel nur für dieses
`n`. Das Lemma heißt `binom_succ'`.
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp_rw [dirac_bind, zero_add, add_zero]
rw [binom_succ p n, binom_succ p (n + 1), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp
rw [binom_succ p n, binom_succ p (n + 1), ← ih]
simp [bind_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp_rw [dirac_bind, zero_add, add_zero]
rw [binom_succ, binom_succ, ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
::::

::::circuit (height := "540") (route := "count") (inputs := "x y z w") (gates := "plus") (coins := "p p p p") (target := "nat 0:(1-p)^4 1:4p(1-p)^3 2:6p^2(1-p)^2 3:4p^3(1-p) 4:p^4") (start := "a=toNat@62,150; b=toNat@176,150; c=plus@119,255; d=toNat@304,150; e=toNat@418,150; f=plus@361,255; x>a.0; y>b.0; a>c.0; b>c.1; z>d.0; w>e.0; d>f.0; e>f.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n m : ℕ) : (do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m)") (lemma := "binom_add") (play := "g=plus; c>g.0; f>g.1; g>out") (uses := "binom_zero, dirac_bind, add_zero, bind_dirac, binom_succ', add_assoc, bind_bind, binom_succ, zero_add, add_comm, add_right_comm, induction', rw, simp, simp_rw")
:::en
*$`B(2, p) * B(2, p) = B(4, p)`.* Two independent binomials, both already built: add them. The sum
of independent random numbers has the *convolution* $`*` of their distributions as its distribution.
:::

:::de
*$`B(2, p) * B(2, p) = B(4, p)`.* Zwei unabhängige Binomialverteilungen, beide schon gebaut: Addiere
sie. Die Summe unabhängiger Zufallszahlen hat die *Faltung* $`*` ihrer Verteilungen als Verteilung.
:::

:::proofen
*For all $`n` and $`m`.* On the board it was $`B(2, p) * B(2, p) = B(4, p)`; here it is for all $`n` and $`m`: the
sum of independent binomials is binomial. Your result becomes the lemma `binom_add`.
:::

:::proofde
*Für alle $`n` und $`m`.* Auf dem Spielfeld war es $`B(2, p) * B(2, p) = B(4, p)`; hier gilt es für alle $`n`
und $`m`: Die Summe unabhängiger Binomialverteilungen ist binomial. Dein Ergebnis wird das Lemma `binom_add`.
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp_rw [dirac_bind, add_zero, bind_dirac]
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← add_assoc, ← binom_succ', ← binom_succ', ← ih]
simp_rw [bind_bind, dirac_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp [bind_bind, add_assoc]
```
:::
::::

::::leanonly (proof := "(b : Bool) : dirac b {b} = 1") (lemma := "dirac_self") (group := "chance.count") (uses := "dirac_apply, beq_self_eq_true, Bool.cond_true, Bool.cond_false, dirac_true, dirac_false, <;>, cases, rfl, rw, simp")
:::en
*At its point.* A point mass has mass one at its point.
:::

:::de
*An ihrem Punkt.* Eine Punktmasse hat an ihrem Punkt die Masse eins.
:::

:::proofen
On `Bool`. The same proof works on every type, so what you prove is unlocked as `dirac_self` for
every type (also for numbers), with the mark *simp*.
:::

:::proofde
Auf `Bool`. Derselbe Beweis geht auf jedem Typ, darum wird, was du beweist, als `dirac_self` für
jeden Typ freigeschaltet (auch für Zahlen), mit der Marke *simp*.
:::
:::solution
```
rw [dirac_apply, beq_self_eq_true, Bool.cond_true]
```
:::
:::solution
```
rw [dirac_apply]
simp
```
:::
:::solution
```
simp [dirac_apply]
```
:::
:::solution
```
rw [dirac_apply, beq_self_eq_true]
rfl
```
:::
:::solution
```
cases b
rw [dirac_false]
rfl
rw [dirac_true]
rfl
```
:::
:::solution
```
cases b <;> simp
```
:::
::::

:::::leanonly (proof := "(p : I) (k : ℕ) : binom p 0 {0} = ⟦1 ‖ 1, 0, ↑p⟧ ∧ binom p 0 {k + 1} = ⟦0 ‖ 0, 1, ↑p⟧") (new := "dirac_zero_succ") (group := "chance.count") (uses := "binom_zero, dirac_self, dirac_zero_succ, binom_succ, constructor, rfl, rw, simp")
::::hint (anchor := "gap")
:::en
With no trial: how often `true`?
:::

:::de
Ohne Versuch: wie oft `true`?
:::
::::

:::en
*No trial.*
:::

:::de
*Kein Versuch.*
:::

:::solution
```
constructor
rw [binom_zero, dirac_self]
rw [binom_zero, dirac_zero_succ]
```
:::
:::solution
```
rw [binom_zero]
constructor
rw [dirac_self]
rw [dirac_zero_succ]
```
:::
:::solution
```
constructor
simp [binom_zero]
simp [binom_zero, dirac_zero_succ]
```
:::
:::solution
```
rw [binom_zero, dirac_self, dirac_zero_succ]
constructor
rfl
rfl
```
:::
:::::

::::leanonly (proof := "(P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {k + 1} + (do_rand let Y ← P; dirac (1 + Y)) {0} = P {k}") (new := "shift_succ, shift_zero") (group := "chance.count") (uses := "shift_succ, shift_zero, add_zero, zero_add, rw, simp")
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

::::leanonly (proof := "(p : I) (n : ℕ) : binom p (n + 1) {0} = ↑(σ p) * binom p n {0}") (lemma := "binom_succ_zero") (group := "chance.count") (uses := "binom_succ, mul_zero, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac, shift_zero, binom_zero, add_zero, dirac_bind, shift_succ, rw, simp, simp_rw")
:::en
*No true in one trial more.* No `true` in $`n + 1` trials: the first is `false`, and none in the other $`n`.
:::

:::de
*Kein true in einem Versuch mehr.* Kein `true` in $`n + 1` Versuchen: Der erste ist `false`, und in den anderen $`n` keins.
:::

:::proofen
`binom_succ` writes the first trial out. The rest is computing, and the rules for it carry the mark
*simp*. One rule is new: `mul_zero : a * 0 = 0`. `simp` does not use a rule by itself in the level
that brings it; you give it to `simp` with `simp [h]`.
:::

:::proofde
`binom_succ` schreibt den ersten Versuch aus. Der Rest ist Rechnen, und die Regeln dafür tragen die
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
rw [binom_succ, Ber_bind_apply]
simp [mul_zero]
```
:::
:::solution
```
rw [binom_succ, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false]
simp_rw [zero_add]
rw [bind_dirac, shift_zero, mul_zero, zero_add]
```
:::
::::

::::leanonly (proof := "(p : I) (n k : ℕ) : binom p (n + 1) {k + 1} = ↑p * binom p n {k} + ↑(σ p) * binom p n {k + 1}") (lemma := "binom_succ_succ") (group := "chance.count") (uses := "binom_succ, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, shift_succ, zero_add, bind_dirac, binom_zero, shift_zero, add_zero, mul_zero, dirac_bind, rw, simp, simp_rw")
:::en
*Pascal for masses.* $`k + 1` times `true` in $`n + 1` trials: the first is `true` and $`k` of the others are, or the first is `false` and $`k + 1` of the others are. Pascal's triangle, with masses.
:::

:::de
*Pascal für Massen.* $`k + 1`-mal `true` in $`n + 1` Versuchen: Der erste ist `true` und $`k` der anderen sind es, oder der erste ist `false` und $`k + 1` der anderen sind es. Das Pascalsche Dreieck, mit Massen.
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
rw [binom_succ, Ber_bind_apply]
simp
```
:::
:::solution
```
rw [binom_succ, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, shift_succ]
simp_rw [zero_add]
rw [bind_dirac]
```
:::
::::

::::circuit (height := "600") (route := "count") (inputs := "x y z") (gates := "and, or, not") (coins := "p p p") (target := "bool true:(1-p)^3 false:1-(1-p)^3") (context := "Lean/Rules.lean") (proof := "(p : I) (n : ℕ) : binom p n {0} = ↑(σ p) ^ n") (lemma := "binom_all_false") (new := "pow_zero, pow_succ, pow_succ', mul_assoc") (play := "a=or; b=or; c=not; x>a.0; y>a.1; a>b.0; z>b.1; b>c.0; c>out") (uses := "binom_zero, dirac_self, pow_zero, binom_succ_zero, pow_succ, mul_comm, pow_succ', binom_succ, dirac_zero_succ, binom_succ_succ, induction', ring, rw, simp")
:::en
*All false.* $`n` trials, all `false`: mass $`(1 - p)^n`.

On the board, three trials: build `true` exactly when all three are `false`.
:::

:::de
*Alle false.* $`n` Versuche, alle `false`: Masse $`(1 - p)^n`.

Auf dem Spielfeld drei Versuche: Bau `true` genau dann, wenn alle drei `false` sind.
:::

:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_zero, ih, pow_succ, mul_comm]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_zero, ih, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_zero, ih]
ring
```
:::
:::solution
```
induction' n with n ih
simp [binom_zero, pow_zero]
rw [binom_succ_zero, ih, pow_succ']
```
:::
::::

:::::leanonly (proof := "(p : I) (n k : ℕ) : binom p n {n + k + 1} = 0") (lemma := "binom_above") (new := "add_right_comm") (group := "chance.count") (uses := "zero_add, binom_zero, dirac_zero_succ, binom_succ_succ, add_right_comm, add_assoc, mul_zero, add_zero, add_comm, binom_succ, dirac_self, binom_succ_zero, induction', rw, simp")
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
*Never more true than trials.*
:::

:::de
*Nie mehr true als Versuche.*
:::

:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]
```
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih]
simp
```
:::
:::solution
```
induction' n with n ih generalizing k
simp [binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih]
simp
```
:::
:::solution
```
induction' n with n ih generalizing k
rw [zero_add, binom_zero, dirac_zero_succ]
rw [binom_succ_succ, add_assoc n 1 k, add_comm 1 k, ← add_assoc n k 1, ih, add_assoc n k 1, ih]
simp
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p n {n} = ↑p ^ n") (lemma := "binom_diag") (group := "chance.count") (uses := "binom_zero, dirac_self, pow_zero, binom_succ_succ, binom_above, mul_zero, add_zero, pow_succ, mul_comm, pow_succ', binom_succ, dirac_zero_succ, binom_succ_zero, zero_add, induction', ring, rw, simp")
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
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ, mul_comm]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ']
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, dirac_self, pow_zero]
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

:::::leanonly (proof := "(n k : ℕ) : (n.choose 0 : ℝ≥0∞) = 1 ∧ (n.choose n : ℝ≥0∞) = 1 ∧ ((n + 1).choose (k + 1) : ℝ≥0∞) = (n.choose ⟦k ‖ k, k + 1, k + 2⟧ : ℝ≥0∞) + (n.choose (k + 1) : ℝ≥0∞)") (new := "Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.choose_succ_succ', Nat.cast_add") (group := "chance.count") (uses := "Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.choose_succ_succ', Nat.cast_add, constructor, push_cast, rfl, rw")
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
*Pascal's triangle.* At its edges stands $`1`; inside, each number is the sum of the two above it.
:::

:::de
*Das Pascalsche Dreieck.* An seinen Rändern steht $`1`; innen ist jede Zahl die Summe der beiden
darüber.
:::

:::solution
```
constructor
rw [Nat.choose_zero_right, Nat.cast_one]
constructor
rw [Nat.choose_self, Nat.cast_one]
rw [Nat.choose_succ_succ', Nat.cast_add]
```
:::
:::solution
```
rw [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.choose_succ_succ', Nat.cast_add]
constructor
rfl
constructor
rfl
rfl
```
:::
:::solution
```
constructor
rw [Nat.choose_zero_right, Nat.cast_one]
constructor
rw [Nat.choose_self, Nat.cast_one]
rw [Nat.choose_succ_succ']
push_cast
```
:::
:::::

:::::leanonly (proof := "(p : I) (k m : ℕ) : binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ℝ≥0∞)") (lemma := "binom_formula") (group := "chance.count") (uses := "add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, zero_add, binom_all_false, one_mul, Nat.choose_zero_right, add_assoc, binom_succ_succ, add_right_comm, Nat.choose_succ_succ', Nat.cast_add, pow_succ, mul_zero, add_comm, binom_succ_zero, induction', push_cast, ring, rw, simp")
::::hint (anchor := "solved")
:::en
*The end, for now.* You have seen what `binom p n` is: $`n` independent Bernoulli trials, and the
number of `true` among them. And you computed its masses: Pascal's triangle for masses and the
binomial formula. Every step was checked by Lean. Thank you for playing!
:::

:::de
*Das Ende, fürs Erste.* Du hast gesehen, was `binom p n` ist: $`n` unabhängige Bernoulli-Versuche,
und die Anzahl der `true` darunter. Und du hast seine Massen berechnet: das Pascalsche Dreieck für
Massen und die Binomialformel. Jeden Schritt hat Lean geprüft. Danke fürs Spielen!
:::
::::
:::en
*Boss: the binomial formula.* $`k` times `true` and $`m` times `false` in $`k + m` trials has the mass $`p^k (1 - p)^m \binom{k + m}{k}`. (Written with $`k + m` trials, there is no $`n - k`.)
:::

:::de
*Endgegner: die Binomialformel.* $`k`-mal `true` und $`m`-mal `false` in $`k + m` Versuchen hat die Masse $`p^k (1 - p)^m \binom{k + m}{k}`. (Mit $`k + m` Versuchen geschrieben, gibt es kein $`n - k`.)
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
:::::
