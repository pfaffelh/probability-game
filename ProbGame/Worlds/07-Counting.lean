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
Count the `true`: `Bool.toNat` turns them into numbers, and the number of `true` in $`n` throws is
`binom p n`, built one throw after the other. In Lean:
:::

:::de
Zähl die `true`: `Bool.toNat` macht Zahlen aus ihnen, und die Anzahl der `true` in $`n` Würfen ist
`binom p n`, Wurf für Wurf gebaut. In Lean:
:::

```
def binom (p : I) : ℕ → DiscreteMeasure ℕ
  | 0 => pure 0
  | n + 1 => do
    let X ← coin p
    let Y ← binom p n
    pure (X.toNat + Y)
```
::::

:::en
From coins to numbers: the gate *toNat* makes `false` into $`0` and `true` into $`1`, and *plus*
adds numbers (on blue wires). Count how many of $`n` coins show `true`: that number has the *binomial
distribution* $`B(n, p)`, in Lean `binom p n`. Its bars stand over $`0, 1, …, n`.
An application of the laws of *Multi-Stage Experiments*.
:::

:::proofen
`binom p n` is defined like the natural numbers of the Natural Number Game: `binom p 0` is
`pure 0` (no coin, surely no `true`), and `binom p (n + 1)` throws $`n` coins, then one more, and
adds: the rules `binom_zero` and `binom_succ`. Unfolding them gives a `do` block, and the monad laws
(`bind_assoc`, `pure_bind`) bring it into the form of the board. For all $`n` at once you need
*induction*, as in the Natural Number Game.
:::

:::de
Von Münzen zu Zahlen: Der Baustein *toNat* macht aus `false` die $`0` und aus `true` die $`1`, und
*plus* addiert Zahlen (auf blauen Leitungen). Zähle, wie viele von $`n` Münzen `true` zeigen: Diese
Zahl hat die *Binomialverteilung* $`B(n, p)`, in Lean `binom p n`. Ihre Säulen stehen über
$`0, 1, …, n`.
Eine Anwendung der Gesetze aus *Mehrstufige Experimente*.
:::

:::proofde
`binom p n` ist definiert wie die natürlichen Zahlen im Natural Number Game: `binom p 0` ist `pure 0`
(keine Münze, sicher kein `true`), und `binom p (n + 1)` wirft $`n` Münzen, dann eine weitere, und
addiert: die Regeln `binom_zero` und `binom_succ`. Ausgewickelt ergibt das einen `do`-Block, und die
Monadengesetze (`bind_assoc`, `pure_bind`) bringen ihn in die Form des Spielfelds. Für alle $`n` auf
einmal brauchst du *Induktion*, wie im Natural Number Game.
:::

::::circuit (height := "440") (route := "count") (inputs := "x") (gates := "not, toNat") (coins := "p") (target := "nat 0:1-p 1:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (coin p).map Bool.toNat = (coin p).map (fun b => if b then 1 else 0)") (play := "a=toNat; x>a.0; a>out") (uses := "<;>, cases, congr, decide, ext, revert, rfl")
:::en
*From sides to numbers.*
:::

:::de
*Von Seiten zu Zahlen.*
:::

:::proofen
`Bool.toNat` counts `true` as $`1` and `false` as $`0`. Both sides move the same coin, with two maps
that agree: `congr`, as in *Multi-Stage Experiments*.
:::

:::proofde
`Bool.toNat` zählt `true` als $`1` und `false` als $`0`. Beide Seiten bewegen dieselbe Münze, mit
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

::::circuit (height := "540") (route := "count") (inputs := "x") (gates := "not, alwaysT, alwaysF, toNat") (coins := "p") (target := "pure 0") (context := "Lean/Rules.lean") (proof := "(p : I) : ((coin p).map (fun _ => false)).map Bool.toNat = pure 0") (play := "a=alwaysF; b=toNat; x>a.0; a>b.0; b>out") (uses := "map_map, map_eq_pure_bind, coin_unused, rfl, rw")
:::en
*Surely zero.*
:::

:::de
*Sicher null.*
:::

:::proofen
As in *Surely `false`* (of *Coins*) and *From sides to numbers*, now with a number.
:::

:::proofde
Wie in *Sicher `false`* (aus *Münzen*) und *Von Seiten zu Zahlen*, jetzt mit einer Zahl.
:::
:::solution
```
rw [map_map, map_eq_pure_bind, coin_unused]
rfl
```
:::
::::

:::::leanonly (proof := "(p : I) : binom p 0 = pure 0") (lemma := "binom_zero") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "statement")
:::en
`binom p n`: the number of `true` in $`n` throws of `coin p`. Lean defines it by recursion on $`n`:

```
def binom (p : I) : ℕ → DiscreteMeasure ℕ
  | 0 => pure 0
  | n + 1 => do
    let X ← coin p
    let Y ← binom p n
    pure (X.toNat + Y)
```
:::

:::de
`binom p n`: die Anzahl der `true` in $`n` Würfen von `coin p`. Lean definiert sie durch Rekursion über $`n`:

```
def binom (p : I) : ℕ → DiscreteMeasure ℕ
  | 0 => pure 0
  | n + 1 => do
    let X ← coin p
    let Y ← binom p n
    pure (X.toNat + Y)
```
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
rfl
```
:::
:::::

:::::leanonly (proof := "(p : I) (n : ℕ) : binom p (n + 1) = (do let X ← coin p; let Y ← binom p n; pure ⟦X.toNat + Y ‖ X.toNat + Y, Y, X.toNat⟧)") (lemma := "binom_succ") (group := "chance.count") (uses := "rfl")
::::hint (anchor := "gap")
:::en
One coin `X`, the count `Y` of the other $`n`: what is the count of all $`n + 1`?
:::

:::de
Eine Münze `X`, die Anzahl `Y` der anderen $`n`: Was ist die Anzahl aller $`n + 1`?
:::
::::

:::en
*One throw more.*
:::

:::de
*Ein Wurf mehr.*
:::

:::solution
```
rfl
```
:::
:::::

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p p") (target := "nat 0:(1-p)^2 1:2p(1-p) 2:p^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do let x ← coin p; let y ← coin p; pure (x.toNat + y.toNat)) = binom p 2") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "binom_succ, binom_zero, bind_assoc, pure_bind, add_zero, bind_pure, zero_add, rw, simp, simp_rw")
:::en
*The number of `true`.*
:::

:::de
*Die Anzahl `true`.*
:::

:::proofen
`binom p 2`, written out by its two rules, is a `do` block in a `do` block. Your laws `bind_assoc`
and `pure_bind` from *Multi-Stage Experiments*, and `add_zero`, clean it up (under bound names: `simp_rw`).
:::

:::proofde
`binom p 2`, mit seinen zwei Regeln ausgeschrieben, ist ein `do`-Block in einem `do`-Block. Deine
Gesetze `bind_assoc` und `pure_bind` aus *Mehrstufige Experimente*, und `add_zero`, räumen ihn auf (unter
gebundenen Namen: `simp_rw`).
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [bind_assoc, pure_bind, add_zero]
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp_rw [bind_assoc]
simp
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_zero]
simp [bind_assoc]
```
:::
:::solution
```
simp [binom_succ, binom_zero, bind_assoc]
```
:::
::::

::::quiz (tactic := "simp [binom_succ, binom_zero, bind_assoc]") (statements := "(p : I) : binom p 2 = (do let x ← coin p; let y ← coin p; pure (x.toNat + y.toNat)) ;; (p : I) : binom p 2 = (do let x ← coin p; pure (x.toNat + x.toNat)) ;; (p : I) : binom p 1 = (do let x ← coin p; pure x.toNat) ;; (p : I) : binom p 2 = (do let x ← coin p; let y ← coin p; pure (x && y).toNat) ;; (p : I) : binom p 2 = (do let x ← coin p; let y ← coin (σ p); pure (x.toNat + y.toNat)) ;; (p : I) : binom p 3 = (do let x ← coin p; let y ← coin p; let z ← coin p; pure (x.toNat + (y.toNat + z.toNat)))") (answer := "1, 3, 6") (context := "Lean/Rules.lean") (group := "chance.count")

::::

::::circuit (height := "660") (route := "count") (size := "big") (inputs := "x y z") (gates := "toNat, plus") (coins := "p p p") (target := "nat 0:(1-p)^3 1:3p(1-p)^2 2:3p^2(1-p) 3:p^3") (context := "Lean/Rules.lean") (proof := "(p : I) : (do let x ← coin p; let y ← coin p; let z ← coin p; pure (x.toNat + y.toNat + z.toNat)) = binom p 3") (play := "a=toNat; b=toNat; c=toNat; d=plus; e=plus; x>a.0; y>b.0; z>c.0; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "binom_succ, binom_zero, bind_assoc, pure_bind, add_zero, add_assoc, bind_pure, zero_add, add_comm, add_right_comm, rw, simp, simp_rw")
:::en
*Three coins.* Count the `true`s among three coins. Throw $`n` coins and count how often `true`
comes up: that is the *binomial distribution* $`B(n, p)`, with
$`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`. Later in this world, $`B(2, p)` comes already built.
:::

:::de
*Drei Münzen.* Zähle die `true` unter drei Münzen. Wirf $`n` Münzen und zähle, wie oft `true`
kommt: Das ist die *Binomialverteilung* $`B(n, p)`, mit $`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`.
Später in dieser Welt kommt $`B(2, p)` schon gebaut.
:::

:::proofen
Three throws are `binom p 3`: as for two, now with `add_assoc` (from *ℝ≥0∞*) as well.
:::

:::proofde
Drei Würfe sind `binom p 3`: wie bei zweien, jetzt auch mit `add_assoc` (aus *ℝ≥0∞*).
:::
:::solution
```
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp_rw [bind_assoc, pure_bind, add_zero, add_assoc]
```
:::
:::solution
```
simp_rw [add_assoc]
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp_rw [bind_assoc, pure_bind, add_zero]
```
:::
:::solution
```
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp [bind_assoc, add_assoc]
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

::::circuit (height := "660") (route := "count") (size := "big") (inputs := "x y z") (gates := "and, or") (coins := "p p p") (target := "bool true:3p^2-2p^3 false:1-3p^2+2p^3") (context := "Lean/Rules.lean") (proof := "(p : I) : (do let x ← coin p; let y ← coin p; let z ← coin p; pure ((x && y) || (x && z) || (y && z))) = (binom p 3).map (fun n => decide (2 ≤ n))") (play := "a=and; b=and; c=and; d=or; e=or; x>a.0; y>a.1; x>b.0; z>b.1; y>c.0; z>c.1; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "binom_succ, binom_zero, map_bind, bind_assoc, pure_bind, map_pure, add_zero, majority_count, bind_map_left, bind_pure, zero_add, rw, simp_rw")
:::en
*The majority of three.* `true` when at least two of three coins show `true`. Each coin has to
go into two functions.
:::

:::de
*Die Mehrheit von dreien.* `true`, wenn mindestens zwei von drei Münzen `true` zeigen. Jede Münze
muss in zwei Funktionen gehen.
:::
:::proofen
The majority is a move on the number of `true`: at least two of three. The move at the end goes into
the `do` block, with `map_bind` and `map_pure` from *Multi-Stage Experiments*. Then both sides throw the same
three coins and differ only in what they compute: `majority_count` from the level before.
:::

:::proofde
Die Mehrheit ist ein Zug auf der Anzahl der `true`: mindestens zwei von dreien. Der Zug am Ende
wandert in den `do`-Block, mit `map_bind` und `map_pure` aus *Mehrstufige Experimente*. Dann werfen beide
Seiten dieselben drei Münzen und unterscheiden sich nur darin, was sie rechnen: `majority_count` aus
dem Level davor.
:::
:::solution
```
rw [binom_succ, binom_succ, binom_succ, binom_zero]
simp_rw [map_bind, bind_assoc, pure_bind, map_pure, add_zero, majority_count]
```
:::
::::

::::leanonly (proof := "(n : ℕ) : binom 0 n = pure 0") (lemma := "binom_never") (new := "induction', coin_zero") (group := "chance.count") (uses := "binom_zero, binom_succ, coin_zero, pure_bind, coin_one, bind_pure, induction', rfl, rw, simp")
:::en
*A coin that never shows `true`.*
:::

:::de
*Eine Münze, die nie `true` zeigt.*
:::

:::solution
```
induction' n with n ih
rw [binom_zero]
rw [binom_succ, coin_zero, pure_bind, ih, pure_bind]
rfl
```
:::
:::solution
```
induction' n with n ih
rfl
rw [binom_succ, coin_zero, pure_bind, ih, pure_bind]
rfl
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero]
rw [binom_succ, coin_zero, ih]
simp
rfl
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero]
rw [binom_succ, ih, coin_zero, pure_bind, pure_bind]
rfl
```
:::
::::

::::circuit (route := "count") (inputs := "x y z") (gates := "toNat, plus") (coins := "p p p") (target := "nat 0:(1-p)^3 1:3p(1-p)^2 2:3p^2(1-p) 3:p^3") (start := "a=toNat@120,160; b=toNat@240,160; c=plus@180,270; x>a.0; y>b.0; a>c.0; b>c.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n : ℕ) : (do let X ← binom p n; let Y ← coin p; pure (X + Y.toNat)) = binom p (n + 1)") (lemma := "binom_succ'") (play := "d=toNat; e=plus; z>d.0; c>e.0; d>e.1; e>out") (uses := "binom_zero, binom_succ, pure_bind, zero_add, add_zero, bind_assoc, add_assoc, bind_pure, mul_zero, add_comm, add_right_comm, induction', rw, simp, simp_rw")
:::en
*A new building block.* $`B(2, p)` is already built: the two coins on the left, counted and added
(it stays). Add one more coin `z`: one more throw, one more chance to count, and $`B(3, p)` comes out.
:::

:::de
*Ein neuer Baustein.* $`B(2, p)` ist schon gebaut: die zwei Münzen links, gezählt und addiert (das
bleibt). Nimm eine weitere Münze `z` dazu: ein Wurf mehr, eine Chance mehr zu zählen, und $`B(3, p)`
kommt heraus.
:::

:::proofen
`binom_succ` throws the new coin first; here it comes last, for every `n`: induction, as in the
level before. Rules can be given their arguments: `binom_succ p n` is the rule for this `n` only.
The lemma is called `binom_succ'`.
:::

:::proofde
`binom_succ` wirft die neue Münze zuerst; hier kommt sie zuletzt, für jedes `n`: Induktion, wie im
Level davor. Regeln kann man ihre Argumente mitgeben: `binom_succ p n` ist die Regel nur für dieses
`n`. Das Lemma heißt `binom_succ'`.
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp_rw [pure_bind, zero_add, add_zero]
rw [binom_succ p n, binom_succ p (n + 1), ← ih]
simp_rw [bind_assoc, pure_bind, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp
rw [binom_succ p n, binom_succ p (n + 1), ← ih]
simp [bind_assoc, add_assoc]
```
:::
:::solution
```
induction' n with n ih
rw [binom_zero, binom_succ, binom_zero]
simp_rw [pure_bind, zero_add, add_zero]
rw [binom_succ, binom_succ, ← ih]
simp_rw [bind_assoc, pure_bind, add_assoc]
```
:::
::::

::::circuit (height := "540") (route := "count") (inputs := "x y z w") (gates := "plus") (coins := "p p p p") (target := "nat 0:(1-p)^4 1:4p(1-p)^3 2:6p^2(1-p)^2 3:4p^3(1-p) 4:p^4") (start := "a=toNat@62,150; b=toNat@176,150; c=plus@119,255; d=toNat@304,150; e=toNat@418,150; f=plus@361,255; x>a.0; y>b.0; a>c.0; b>c.1; z>d.0; w>e.0; d>f.0; e>f.1") (context := "Lean/Rules.lean") (proof := "(p : I) (n m : ℕ) : (do let X ← binom p n; let Y ← binom p m; pure (X + Y)) = binom p (n + m)") (lemma := "binom_add") (play := "g=plus; c>g.0; f>g.1; g>out") (uses := "binom_zero, pure_bind, add_zero, bind_pure, binom_succ', add_assoc, bind_assoc, binom_succ, zero_add, add_comm, add_right_comm, induction', rw, simp, simp_rw")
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
simp_rw [pure_bind, add_zero, bind_pure]
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp_rw [bind_assoc, pure_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp_rw [bind_assoc, pure_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← add_assoc, ← binom_succ', ← binom_succ', ← ih]
simp_rw [bind_assoc, pure_bind, add_assoc]
```
:::
:::solution
```
induction' m with m ih
rw [binom_zero]
simp
rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
simp [bind_assoc, add_assoc]
```
:::
::::
