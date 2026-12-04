import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Counting" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
Count the `true`: `Bool.toNat` turns them into numbers, and the number of `true` in $`n` trials is
`binom p n`, built one trial after the other. In Lean:
:::

:::de
Zähl die `true`: `Bool.toNat` macht Zahlen aus ihnen, und die Anzahl der `true` in $`n` Versuchen ist
`binom p n`, Versuch für Versuch gebaut. In Lean:
:::

```
def binom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do
    let X ← Ber p
    let Y ← binom p n
    dirac (X.toNat + Y)
```
::::


::::circuit (height := "440") (route := "count") (inputs := "x") (gates := "not, toNat") (coins := "p") (target := "nat 0:1-p 1:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (Ber p).map Bool.toNat = (Ber p).map (fun b => if b then 1 else 0)") (play := "a=toNat; x>a.0; a>out") (new := "Bool.toNat_true, Bool.toNat_false") (uses := "<;>, cases, congr, decide, ext, revert, rfl")
:::en
*From sides to numbers.*
:::

:::de
*Von Seiten zu Zahlen.*
:::

:::proofen
`Bool.toNat` counts `true` as $`1` and `false` as $`0`. Both sides move the same trial, with two maps
that agree: `congr`, as in *Multi-Stage Experiments*.
:::

:::proofde
`Bool.toNat` zählt `true` als $`1` und `false` als $`0`. Beide Seiten bewegen denselben Versuch, mit
zwei Abbildungen, die übereinstimmen: `congr`, wie in *Mehrstufige Experimente*.
:::
:::solution
```
congr
ext b
cases b <;> rfl
```
:::
:::solution
```
congr
ext b
revert b
decide
```
:::
::::

::::circuit (height := "540") (route := "count") (inputs := "x") (gates := "not, alwaysT, alwaysF, toNat") (coins := "p") (target := "pure 0") (context := "Lean/Rules.lean") (proof := "(p : I) : ((Ber p).map (fun _ => false)).map Bool.toNat = dirac 0") (play := "a=alwaysF; b=toNat; x>a.0; a>b.0; b>out") (uses := "map_map, bind_dirac_eq_map, Ber_unused, rfl, rw")
:::en
*Surely zero.*
:::

:::de
*Sicher null.*
:::

:::proofen
As in *Surely `false`* (of *Bernoulli*) and *From sides to numbers*, now with a number.
:::

:::proofde
Wie in *Sicher `false`* (aus *Bernoulli*) und *Von Seiten zu Zahlen*, jetzt mit einer Zahl.
:::
:::solution
```
rw [map_map, ← bind_dirac_eq_map, Ber_unused]
rfl
```
:::
::::

:::::leanonly (proof := "(p : I) : binom p 0 = dirac 0") (lemma := "binom_zero") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "statement")
:::en
`binom p n`: the number of `true` in $`n` trials `Ber p`. Lean defines it by recursion on $`n`:

```
def binom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do
    let X ← Ber p
    let Y ← binom p n
    dirac (X.toNat + Y)
```
:::

:::de
`binom p n`: die Anzahl der `true` in $`n` Versuchen `Ber p`. Lean definiert sie durch Rekursion über $`n`:

```
def binom (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do
    let X ← Ber p
    let Y ← binom p n
    dirac (X.toNat + Y)
```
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
and `dirac_bind` from *Multi-Stage Experiments*, and `add_zero`, clean it up (under bound names: `simp_rw`).
:::

:::proofde
`binom p 2`, mit seinen zwei Regeln ausgeschrieben, ist ein `do_rand`-Block in einem `do_rand`-Block. Deine
Gesetze `bind_bind` und `dirac_bind` aus *Mehrstufige Experimente*, und `add_zero`, räumen ihn auf (unter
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

::::circuit (height := "660") (route := "count") (size := "big") (inputs := "x y z") (gates := "and, or") (coins := "p p p") (target := "bool true:3p^2-2p^3 false:1-3p^2+2p^3") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; let z ← Ber p; dirac ((x && y) || (x && z) || (y && z))) = (binom p 3).map (fun n => decide (2 ≤ n))") (play := "a=and; b=and; c=and; d=or; e=or; x>a.0; y>a.1; x>b.0; z>b.1; y>c.0; z>c.1; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "binom_succ, binom_zero, map_bind, bind_bind, dirac_bind, map_dirac, add_zero, majority_count, bind_map, bind_dirac, zero_add, rw, simp_rw")
:::en
*The majority of three.* `true` when at least two of three trials give `true`. Each trial has
to go into two functions.
:::

:::de
*Die Mehrheit von dreien.* `true`, wenn mindestens zwei von drei Versuchen `true` ergeben. Jeder
Versuch muss in zwei Funktionen gehen.
:::
:::proofen
The majority is a move on the number of `true`: at least two of three. The move at the end goes into
the `do_rand` block, with `map_bind` and `map_dirac` from *Multi-Stage Experiments*. Then both sides draw the same
three trials and differ only in what they compute: `majority_count` from the level before.
:::

:::proofde
Die Mehrheit ist ein Zug auf der Anzahl der `true`: mindestens zwei von dreien. Der Zug am Ende
wandert in den `do_rand`-Block, mit `map_bind` und `map_dirac` aus *Mehrstufige Experimente*. Dann ziehen beide
Seiten dieselben drei Versuche und unterscheiden sich nur darin, was sie rechnen: `majority_count` aus
dem Level davor.
:::
:::solution
```
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp_rw [map_bind, bind_bind, dirac_bind, map_dirac, add_zero, majority_count]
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
*Boss: $`B(2, p) * B(2, p) = B(4, p)`.* Two independent binomials, both already built: add them. The sum
of independent random numbers has the *convolution* $`*` of their distributions as its distribution.
:::

:::de
*Endgegner: $`B(2, p) * B(2, p) = B(4, p)`.* Zwei unabhängige Binomialverteilungen, beide schon gebaut: Addiere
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
