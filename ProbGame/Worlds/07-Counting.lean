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
Count the `true`: `Bool.toNat` turns them into numbers, $`1` for `true` and $`0` for `false`, and
added up they count. With coins of their own, `Ber p`, `Ber q` and `Ber r`: the masses of the count.
:::

:::de
Zähl die `true`: `Bool.toNat` macht Zahlen aus ihnen, $`1` für `true` und $`0` für `false`, und
addiert zählen sie. Mit eigenen Münzen, `Ber p`, `Ber q` und `Ber r`: die Massen der Anzahl.
:::
::::


::::circuit (height := "440") (route := "count") (inputs := "x") (gates := "not, toNat") (coins := "p") (target := "nat 0:1-p 1:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (Ber p).map Bool.toNat = (Ber p).map (fun b => if b then 1 else 0)") (play := "a=toNat; x>a.0; a>out") (new := "Bool.toNat_true, Bool.toNat_false") (uses := "<;>, cases, congr, decide, ext, revert, rfl")
:::hint (anchor := "none")
:::

:::en
*From sides to numbers.*
:::

:::de
*Von Seiten zu Zahlen.*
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

::::circuit (height := "540") (route := "count") (inputs := "x") (gates := "not, alwaysT, alwaysF, toNat") (coins := "p") (target := "pure 0") (context := "Lean/Rules.lean") (proof := "(p : I) : ((Ber p).map (fun _ => false)).map Bool.toNat = dirac 0") (play := "a=alwaysF; b=toNat; x>a.0; a>b.0; b>out") (uses := "map_map, bind_dirac_eq_map, Ber_unused, map_const, map_dirac, Bool.toNat_false, Bool.toNat_true, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*Surely zero.*
:::

:::de
*Sicher null.*
:::

:::solution
```
rw [map_map, ← bind_dirac_eq_map, Ber_unused]
rfl
```
:::
:::solution
```
rw [map_const, map_dirac]
rfl
```
:::
:::solution
```
rw [map_const, map_dirac, Bool.toNat_false]
```
:::
::::

::::leanonly (proof := "{β : Type} (p : I) (f : Bool → Measure β) (x : β) : (do_rand let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x}") (lemma := "Ber_bind_apply") (group := "chance.count") (uses := "bind_apply, Fintype.sum_bool, Ber_true, Ber_false, Ber_total, rfl, rw, simp")
:::en
*`Ber p` first.* A draw that starts with `Ber p`: the mass at any point `x` comes through `true`
(mass $`p`) and through `false` (mass $`1 - p`). That is `bind_true` again, now at any point.
:::

:::de
*Erst `Ber p`.* Ein Ziehen, das mit `Ber p` beginnt: Die Masse an jedem Punkt `x` kommt
über `true` (Masse $`p`) und über `false` (Masse $`1 - p`). Das ist wieder `bind_true`, jetzt an jedem
Punkt.
:::

:::proofen
As for `bind_true`, now at any point `b` and for `Ber p`. What you prove is unlocked as
`Ber_bind_apply`, with the mark *simp*: from now on `simp` uses it by itself.
:::

:::proofde
Wie bei `bind_true`, jetzt an jedem Punkt `b` und für `Ber p`. Was du beweist, wird als
`Ber_bind_apply` freigeschaltet, mit der Marke *simp*: Ab jetzt benutzt `simp` es von selbst.
:::
:::solution
```
rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false]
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
::::

::::circuit (route := "count") (inputs := "x y") (gates := "toNat, plus, and, or, not") (coins := "p q") (target := "nat 0:(1-p)(1-q) 1:p(1-q)+(1-p)q 2:pq") (context := "Lean/Rules.lean") (proof := "(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x.toNat + y.toNat)) {1} = ↑p * ↑(σ q) + ↑(σ p) * ↑q") (play := "a=toNat; b=toNat; c=plus; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "Ber_bind_apply, Bool.toNat_true, Bool.toNat_false, dirac_apply, Bool.cond_true, Bool.cond_false, mul_one, mul_zero, add_zero, zero_add, rw, simp")
:::hint (anchor := "none")
:::

:::en
*Two coins, counted.* `Ber p` and `Ber q`: how often does `true` come?
:::

:::de
*Zwei Münzen, gezählt.* `Ber p` und `Ber q`: Wie oft kommt `true`?
:::

:::proofen
`simp` also computes with numbers: `1 + 1 == 1` becomes `false`.
:::

:::proofde
`simp` rechnet auch mit Zahlen: Aus `1 + 1 == 1` wird `false`.
:::
:::solution
```
simp [dirac_apply]
```
:::
:::solution
```
rw [Ber_bind_apply, Ber_bind_apply, Ber_bind_apply, Bool.toNat_true, Bool.toNat_false]
simp [dirac_apply]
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

::::circuit (height := "660") (route := "count") (size := "big") (inputs := "x y z") (gates := "and, or") (coins := "p q r") (target := "bool true:pq+pr+qr-2pqr false:1-pq-pr-qr+2pqr") (context := "Lean/Rules.lean") (proof := "(p q r : I) : (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac ((x && y) || (x && z) || (y && z))) = (do_rand let x ← Ber p; let y ← Ber q; let z ← Ber r; dirac (decide (2 ≤ x.toNat + (y.toNat + z.toNat))))") (play := "a=and; b=and; c=and; d=or; e=or; x>a.0; y>a.1; x>b.0; z>b.1; y>c.0; z>c.1; a>d.0; b>d.1; d>e.0; c>e.1; e>out") (uses := "majority_count, rw, simp, simp_rw")
:::hint (anchor := "none")
:::

:::en
*The majority of three.* `true` when at least two of three trials give `true`. Each trial has
to go into two functions.
:::

:::de
*Die Mehrheit von dreien.* `true`, wenn mindestens zwei von drei Versuchen `true` ergeben. Jeder
Versuch muss in zwei Funktionen gehen.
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
*Boss: the majority, weighed.* At least two `true` of three coins of their own: with which mass?
:::

:::de
*Endgegner: die Mehrheit, gewogen.* Mindestens zwei `true` von drei eigenen Münzen: mit welcher Masse?
:::
:::solution
```
simp_rw [majority_count]
simp [dirac_true]
ring
```
:::
::::
