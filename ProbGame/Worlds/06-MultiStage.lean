import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Multi-Stage Experiments" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
A second stage that depends on the first: which trial comes second depends on what the first
showed, as in a tree diagram. The mass at the end is a sum over the ways, $`p q + (1 - p) r` (total
probability), and chains of such stages keep a distribution or forget where they started; at the end, chains of any length, by induction. It comes
after *Binomial* and leads to *Hypergeometric*, where the balls are drawn stage by stage. In Lean the stages are `bind`:
:::

:::de
Eine zweite Stufe, die von der ersten abhängt: Welcher Versuch als zweiter kommt, hängt davon ab, was
der erste zeigte, wie im Baumdiagramm. Die Masse am Ende ist eine Summe über die Wege,
$`p q + (1 - p) r` (totale Wahrscheinlichkeit), und Ketten solcher Stufen halten eine Verteilung
oder vergessen, wo sie anfingen; am Ende Ketten beliebiger Länge, mit Induktion. Sie kommt nach *Binomial* und führt zu *Hypergeometrisch*, wo die Kugeln Stufe für Stufe gezogen werden. In Lean sind die
Stufen `bind`:
:::

```
def bind (P : Measure α) (f : α → Measure β) : Measure β
-- (do_rand let x ← P; f x) {b} = ∑' a, P {a} * f a {b}
```
::::

::::circuit (height := "540") (inputs := "x y") (gates := "") (table := "0110") (goal := "x ^^ y") (proof := "(x y : Bool) : (bif x then !y else y) = (x ^^ y)") (start := "a=bind@240,250; x>a.0; y>a.1; a>out") (play := "a.T=not; a.F=id") (route := "count") (uses := "<;>, cases, decide, revert, rfl")
:::en
*A gate of your own.* New gate: `bind`. `x` decides which map is chosen, `y` goes through it. Here
`true` when exactly one input is: xor. Four maps for each field: sixteen gates with two inputs, all
of them.
:::

:::de
*Ein eigener Baustein.* Neuer Baustein: `bind`. `x` entscheidet, welche Abbildung gewählt wird, `y`
geht hindurch. Hier `true`, wenn genau ein Eingang es ist: xor. Vier Abbildungen für jedes Feld:
sechzehn Bausteine mit zwei Eingängen, alle.
:::

:::solution
```
revert x y
decide
```
:::
:::solution
```
cases x <;> cases y <;> rfl
```
:::
::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:p^2 false:1-p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else dirac false)) {true} = (↑p * ↑p : ℝ≥0∞)") (play := "y.T=p; y.F=0") (route := "count") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, dirac_true, mul_zero, add_zero, Ber_bind_apply, dirac_false, zero_mul, zero_add, add_right_comm, Ber_unused, Ber_total, Ber_apply_true, rw, simp")
:::en
*Only after true.* `bind` for Bernoulli trials: the result of the trial `x` decides which trial is taken
for the next experiment.
:::

:::de
*Nur nach true.* `bind` für Bernoulli-Versuche: Das Ergebnis des Versuchs `x` entscheidet, welcher Versuch für
das nächste Experiment genommen wird.
:::

:::proofen
The mass at `true` comes two ways, `bind_true`; what is left is computing: which trial each way takes, its mass
at `true`, products and sums.
:::

:::proofde
Die Masse bei `true` kommt auf zwei Wegen, `bind_true`; was bleibt, ist Rechnen: welchen Versuch jeder Weg nimmt,
seine Masse bei `true`, Produkte und Summen.
:::
:::solution
```
rw [bind_true]
simp
```
:::
:::solution
```
simp [bind_true]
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
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [Ber_true, Ber_false, dirac_true, Bool.cond_false, mul_zero, add_zero]
```
:::
:::solution
```
rw [Ber_bind_apply]
simp
```
:::
:::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:2p-p^2 false:(1-p)^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then dirac true else Ber p)) = (do_rand let x ← Ber p; let y ← Ber p; dirac (x || y))") (play := "y.T=1; y.F=p") (route := "count") (uses := "bool_ext, bind_true, bind_apply, bind_bind, bind_map, bind_dirac_eq_map, apply, rw, simp")
:::en
*One more try.* When `x` gave `true`, that is enough: `y` is surely `true`. When it gave `false`,
try again. In Lean: this is the same experiment as two trials and `x || y`, though the second trial
is only drawn when it is needed.
:::

:::de
*Noch ein Versuch.* Ergab `x` `true`, reicht das: `y` ist sicher `true`. Ergab es `false`, versuch
es noch einmal. In Lean: Das ist dasselbe Experiment wie zwei Versuche und `x || y`, auch wenn der
zweite Versuch nur gezogen wird, wenn er gebraucht wird.
:::

:::proofen
Two distributions on `Bool` with the same mass at `true` are the same (`bool_ext`).
:::

:::proofde
Zwei Verteilungen auf `Bool` mit derselben Masse bei `true` sind gleich (`bool_ext`).
:::
:::solution
```
apply bool_ext
simp [bind_true]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true]
simp [bind_true]
```
:::
:::::

:::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bool true:1-2p+2p^2 false:2p-2p^2") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber p else Ber (σ p))) {true} = (↑p * ↑p + ↑(σ p) * ↑(σ p) : ℝ≥0∞)") (play := "y.T=p; y.F=1-p") (route := "count") (uses := "bind_true, bind_apply, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, Ber_bind_apply, bind_bind, bind_map, bind_dirac_eq_map, Ber_unused, rw, simp")
:::en
*A `Ber` that remembers.* After `true` again `Ber p`, after `false` the flipped `Ber (σ p)`:
the second trial tends to repeat the first.
:::

:::de
*Ein `Ber`, das sich erinnert.* Nach `true` wieder `Ber p`, nach `false` das umgedrehte
`Ber (σ p)`: Der zweite Versuch wiederholt eher den ersten.
:::

:::proofen
Two different trials in the two ways now, `Ber p` and `Ber (σ p)`; `simp` knows the masses of
both.
:::

:::proofde
Jetzt zwei verschiedene Versuche in den zwei Wegen, `Ber p` und `Ber (σ p)`; `simp` kennt die
Massen beider.
:::
:::solution
```
rw [bind_true]
simp
```
:::
:::solution
```
simp [bind_true]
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
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [Ber_true, Ber_false, Ber_true]
```
:::
:::solution
```
rw [Ber_bind_apply]
simp
```
:::
:::::

::::leanonly (proof := "(x : Bool) : (bif x then dirac false else dirac true) = dirac (!x)") (lemma := "not_dirac") (group := "chance.count") (uses := "Ber_bind_apply, Ber_unused, Ber_true, Ber_false, <;>, cases, rfl")
:::en
*A step that is sure.* A trial with mass $`0` at `T` and $`1` at `F` is no trial: it surely
flips, from `true` to `false` and from `false` to `true`. In Lean that is a point mass, at `!x`.
:::

:::de
*Ein sicherer Schritt.* Ein Versuch mit Masse $`0` bei `T` und $`1` bei `F` ist kein Versuch: Er
dreht sicher um, von `true` nach `false` und von `false` nach `true`. In Lean ist das eine Punktmasse,
bei `!x`.
:::

:::proofen
Two cases for `x`, and in each both sides are the same.
:::

:::proofde
Zwei Fälle für `x`, und in jedem sind beide Seiten gleich.
:::
:::solution
```
cases x <;> rfl
```
:::
:::solution
```
cases x
rfl
rfl
```
:::
::::

:::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bernoulli p") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac false else dirac true); (bif y then dirac false else dirac true)) = Ber p") (play := "y.T=0; y.F=1; z.T=0; z.F=1") (route := "count") (uses := "not_dirac, dirac_bind, Bool.not_not, bind_dirac, bind_bind, bind_map, bind_dirac_eq_map, bind_apply, rw, simp_rw")
:::en
*A chain: flip, and flip back.* A *Markov chain* goes step by step, and each step depends only on
where the chain is now: `y` comes after `x`, `z` after `y`. Make each step flip: from `true` to
`false`, from `false` to `true`. Where is the chain after two steps? In Lean not only its mass at
`true`: the whole distribution is `Ber p` again.
:::

:::de
*Eine Kette: umdrehen, und zurück.* Eine *Markov-Kette* geht Schritt für Schritt, und jeder Schritt
hängt nur davon ab, wo die Kette gerade ist: `y` kommt nach `x`, `z` nach `y`. Lass jeden Schritt
umdrehen: von `true` nach `false`, von `false` nach `true`. Wo ist die Kette nach zwei Schritten? In
Lean nicht nur ihre Masse bei `true`: Die ganze Verteilung ist wieder `Ber p`.
:::

:::proofen
No computing: the experiment is rewritten, each sure step a point mass. Under `do_rand` that is
`simp_rw`, not `rw`.
:::

:::proofde
Kein Rechnen: Das Experiment wird umgeschrieben, jeder sichere Schritt eine Punktmasse. Unter
`do_rand` geht das mit `simp_rw`, nicht mit `rw`.
:::
:::solution
```
simp_rw [not_dirac, dirac_bind, Bool.not_not, bind_dirac]
```
:::
:::solution
```
simp_rw [not_dirac]
simp_rw [dirac_bind]
simp_rw [Bool.not_not]
rw [bind_dirac]
```
:::
:::::

::::circuit (height := "480") (inputs := "x y") (gates := "") (coins := "p ?|?") (target := "bernoulli 1-p") (start := "x>y.0; y>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; (bif x then Ber (σ p) else Ber (σ p))) {true} = (↑(σ p) : ℝ≥0∞)") (play := "y.T=1-p; y.F=1-p") (route := "count") (uses := "Bool.cond_self, Ber_unused, Ber_true, bind_true, add_mul, add_symm_eq_one, Bool.cond_true, Bool.cond_false, Ber_total, one_mul, Ber_false, mul_add, mass_total, mul_one, bind_bind, bind_map, bind_dirac_eq_map, bind_dirac, rw, simp, simp_rw")
:::en
*A chain that forgets.* The target is `Ber (1 - p)`, whatever `x` shows. Fill both fields of `y`
with the same trial: then it does not matter where the chain was, and the start is forgotten after
one step.
:::

:::de
*Eine Kette, die vergisst.* Das Ziel ist `Ber (1 - p)`, was auch immer `x` zeigt. Füll beide Felder
von `y` mit demselben Versuch: Dann spielt es keine Rolle, wo die Kette war, und der Start ist nach einem
Schritt vergessen.
:::

:::proofen
Both branches are the same: `Bool.cond_self` from *Bool*, here under the `do_rand`. Then the trial `x` is
not used.
:::

:::proofde
Beide Zweige sind gleich: `Bool.cond_self` aus *Bool*, hier unter dem `do_rand`. Dann wird der Versuch `x`
nicht benutzt.
:::
:::solution
```
simp_rw [Bool.cond_self]
rw [Ber_unused, Ber_true]
```
:::
:::solution
```
rw [bind_true]
simp
rw [← add_mul, add_symm_eq_one]
simp
```
:::
:::solution
```
simp [Ber_unused]
```
:::
:::solution
```
rw [bind_true, Bool.cond_true, Bool.cond_false, ← add_mul, Ber_total, one_mul, Ber_true]
```
:::
::::

::::leanonly (proof := "(p q r : I) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) {true} = (↑p * ↑q + ↑(σ p) * ↑r : ℝ≥0∞) ∧ (do_rand let x ← Ber p; bif x then Ber q else Ber r) {false} = (↑p * ↑(σ q) + ↑(σ p) * ↑(σ r) : ℝ≥0∞)") (group := "chance.count") (uses := "bind_true, bind_apply, Fintype.sum_bool, bind_bind, bind_map, bind_dirac_eq_map, bind_dirac, <;>, constructor, rw, simp")
:::en
*One step forward.* A chain starts with `Ber p`. From `true` the next step is `Ber q`, from `false` it is `Ber r`. The start distribution is carried one step forward: at `true` arrives $`p q + (1 - p) r`, at `false` $`p (1 - q) + (1 - p)(1 - r)`.
:::

:::de
*Ein Schritt nach vorn.* Eine Kette startet mit `Ber p`. Von `true` aus ist der nächste Schritt `Ber q`, von `false` aus `Ber r`. Die Startverteilung wird einen Schritt nach vorn getragen: Bei `true` kommt $`p q + (1 - p) r` an, bei `false` $`p (1 - q) + (1 - p)(1 - r)`.
:::

:::proofen
As on the boards before: split by the first trial, then compute. At `false` with `bind_apply` and the sum over `Bool`, as `bind_true` came about in *Discrete*.
:::

:::proofde
Wie auf den Spielfeldern davor: nach dem ersten Versuch teilen, dann rechnen. Bei `false` mit `bind_apply` und der Summe über `Bool`, so wie `bind_true` in *Discrete* entstand.
:::
:::solution
```
constructor
rw [bind_true]
simp
rw [bind_apply, Fintype.sum_bool]
simp
```
:::
:::solution
```
constructor <;> simp [bind_apply, Fintype.sum_bool]
```
:::
::::

::::leanonly (proof := "(p q r : I) (h : ↑p * ↑q + ↑(σ p) * ↑r = (↑p : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (group := "chance.count") (uses := "bool_ext, bind_true, eq_Ber, Bool.cond_true, Bool.cond_false, Ber_true, Ber_false, bind_bind, bind_map, bind_dirac_eq_map, bind_dirac, apply, exact, rw, simp")
:::en
*A distribution that stays.* When does the step carry `Ber p` to itself? When the mass at `true` after the step is $`p` again: $`p = p q + (1 - p) r`. Then `Ber p` is *stationary*: the chain started there stays there, step after step.
:::

:::de
*Eine Verteilung, die bleibt.* Wann trägt der Schritt `Ber p` zu sich selbst? Wenn die Masse bei `true` nach dem Schritt wieder $`p` ist: $`p = p q + (1 - p) r`. Dann ist `Ber p` *stationär*: Die dort gestartete Kette bleibt dort, Schritt für Schritt.
:::

:::proofen
Two distributions on `Bool` with the same mass at `true` are the same. Then the computation of *One
step forward*, and the hypothesis `h`.
:::

:::proofde
Zwei Verteilungen auf `Bool` mit derselben Masse bei `true` sind gleich. Dann die Rechnung aus *Ein
Schritt nach vorn*, und die Annahme `h`.
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
exact h
```
:::
:::solution
```
apply eq_Ber
rw [bind_true]
simp
exact h
```
:::
:::solution
```
apply bool_ext
simp [bind_true, h]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
rw [Bool.cond_true, Bool.cond_false]
rw [Ber_true, Ber_true, Ber_true, Ber_false]
exact h
```
:::
::::

::::leanonly (proof := "(p q r : I) (h : ↑(σ p) * ↑r = (↑p * ↑(σ q) : ℝ≥0∞)) : (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p") (lemma := "Ber_stays") (group := "chance.count") (uses := "bool_ext, bind_true, mul_add, add_symm_eq_one, mul_one, eq_Ber, add_mul, one_mul, bind_bind, bind_map, bind_dirac_eq_map, bind_dirac, apply, rw, simp")
:::en
*A balance that stays.* The same question, the hypothesis now a balance: what flows from `false` to
`true`, $`(1 - p) r`, is what flows back, $`p (1 - q)`. Then `Ber p` stays.
:::

:::de
*Ein Gleichgewicht, das bleibt.* Dieselbe Frage, die Annahme jetzt ein Gleichgewicht: Was von
`false` nach `true` fließt, $`(1 - p) r`, ist gleich dem, was zurückfließt, $`p (1 - q)`. Dann bleibt
`Ber p`.
:::

:::proofen
As in the level before, up to the mass at `true`. Then `h`, `p` taken out of the sum (`mul_add`
backwards), and `q` with its rest is `1`.
:::

:::proofde
Wie im Level davor, bis zur Masse bei `true`. Dann `h`, `p` aus der Summe herausgezogen (`mul_add`
rückwärts), und `q` mit seinem Rest ist `1`.
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
rw [h, ← mul_add, add_symm_eq_one, mul_one]
```
:::
:::solution
```
apply eq_Ber
rw [bind_true]
simp
rw [h, ← mul_add, add_symm_eq_one, mul_one]
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) (K : Bool → Measure Bool) (n : ℕ) : chain P K (n + 1) = (do_rand let x ← chain P K n; K x)") (lemma := "chain_succ") (new := "chain_zero") (group := "chance.count") (uses := "Ber_stays, not_dirac, eq_Ber, add_symm_eq_one, rfl")
:::en
*A chain, step by step.* A Markov chain on `Bool`, started with `P`, each step drawn by `K` from
where the chain is: `chain P K n` is where it is after `n` steps.

```
def chain (P : Measure Bool) (K : Bool → Measure Bool) : ℕ → Measure Bool
  | 0 => P
  | n + 1 => do_rand let x ← chain P K n; K x
```
:::

:::de
*Eine Kette, Schritt für Schritt.* Eine Markov-Kette auf `Bool`, gestartet mit `P`, jeder Schritt
von `K` gezogen, je nachdem, wo die Kette ist: `chain P K n` ist, wo sie nach `n` Schritten ist.

```
def chain (P : Measure Bool) (K : Bool → Measure Bool) : ℕ → Measure Bool
  | 0 => P
  | n + 1 => do_rand let x ← chain P K n; K x
```
:::

:::proofen
This is the definition, as it stands.
:::

:::proofde
Das ist die Definition, wie sie dasteht.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) (K : Bool → Measure Bool) (h : (do_rand let x ← P; K x) = P) (n : ℕ) : chain P K n = P") (lemma := "chain_stays") (group := "chance.count") (uses := "chain_succ, chain_zero, Ber_stays, not_dirac, eq_Ber, add_symm_eq_one, exact, induction', rfl, rw")
:::en
*Stays for ever.* When one step carries `P` to itself, as `Ber p` in *A balance that stays*, then
so does every step: the chain started with `P` is at `P` after any number of steps.
:::

:::de
*Bleibt für immer.* Trägt ein Schritt `P` zu sich selbst, wie `Ber p` in *Ein Gleichgewicht, das
bleibt*, dann auch jeder Schritt: Die mit `P` gestartete Kette ist nach beliebig vielen Schritten
bei `P`.
:::

:::proofen
Induction over `n`: `ih` says where the chain is before its last step.
:::

:::proofde
Induktion über `n`: `ih` sagt, wo die Kette vor ihrem letzten Schritt ist.
:::
:::solution
```
induction' n with n ih
rfl
rw [chain_succ, ih, h]
```
:::
:::solution
```
induction' n with n ih
rw [chain_zero]
rw [chain_succ, ih]
exact h
```
:::
::::

::::circuit (inputs := "x y z") (gates := "") (coins := "p ?|? ?|?") (target := "bool true:3p-3p^2+p^3 false:(1-p)^3") (start := "x>y.0; y>z.0; z>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← (bif x then dirac true else Ber p); (bif y then dirac true else Ber p)) = chain (dirac false) (fun y => bif y then dirac true else Ber p) 3") (play := "y.T=1; y.F=p; z.T=1; z.F=p") (route := "count") (uses := "chain_succ, chain_zero, dirac_bind, Bool.cond_false, bind_bind, bind_dirac, Bool.cond_true, chain_stays, bind_map, bind_dirac_eq_map, bind_apply, rw, simp_rw")
:::en
*Mid-boss: three tries.* Try until `true` comes, at most three times. `y` comes after `x`, and `z`
after `y`: a chain, started at `false` (no success yet), each step `bif y then dirac true else Ber p`,
so that `true` stays `true`. `false` only when all three tries fail: $`(1 - p)^3`.
:::

:::de
*Zwischenboss: drei Versuche.* Versuch es, bis `true` kommt, höchstens dreimal. `y` kommt nach `x`,
und `z` nach `y`: eine Kette, gestartet bei `false` (noch kein Erfolg), jeder Schritt
`bif y then dirac true else Ber p`, sodass `true` `true` bleibt. `false` nur, wenn alle drei Versuche
scheitern: $`(1 - p)^3`.
:::

:::proofen
Unfold the chain step by step; its start `dirac false` is no draw.
:::

:::proofde
Entfalte die Kette Schritt für Schritt; ihr Start `dirac false` ist kein Zug.
:::
:::solution
```
simp_rw [chain_succ, chain_zero, dirac_bind, Bool.cond_false, bind_bind]
```
:::
:::solution
```
rw [chain_succ, chain_succ, chain_succ, chain_zero, dirac_bind, Bool.cond_false, bind_bind]
```
:::
::::

:::::leanonly (proof := "(p : I) (n : ℕ) : chain (dirac false) (fun y => bif y then dirac true else Ber p) n {false} = ↑(σ p) ^ n") (new := "pow_succ") (group := "chance.count") (uses := "chain_zero, pow_zero, dirac_false, Bool.cond_false, chain_succ, bind_apply, Fintype.sum_bool, Bool.cond_true, mul_zero, zero_add, Ber_false, pow_succ, dirac_true, zero_mul, add_zero, Ber_true, chain_stays, bind_bind, bind_map, dirac_bind, induction', rw, simp")
::::hint (anchor := "item:bind_apply")
:::en
In the step, split the last step of the chain by where the chain was before.
:::

:::de
Im Schritt teilst du den letzten Schritt der Kette danach, wo die Kette davor war.
:::
::::
::::hint (anchor := "item:pow_succ")
:::en
One factor more: `a ^ (n + 1) = a ^ n * a`.
:::

:::de
Ein Faktor mehr: `a ^ (n + 1) = a ^ n * a`.
:::
::::
:::en
*Boss: $`n` tries.* The chain of *three tries*, now $`n` steps long: try until `true` comes, at most
$`n` times. `false` only when all $`n` tries fail, with mass $`(1 - p)^n`.
:::

:::de
*Endgegner: $`n` Versuche.* Die Kette aus *drei Versuche*, jetzt $`n` Schritte lang: Versuch es,
bis `true` kommt, höchstens $`n`-mal. `false` nur, wenn alle $`n` Versuche scheitern, mit Masse
$`(1 - p)^n`.
:::

:::solution
```
induction' n with n ih
rw [chain_zero, pow_zero, dirac_false, Bool.cond_false]
rw [chain_succ, bind_apply, Fintype.sum_bool, ih]
rw [Bool.cond_true, Bool.cond_false, dirac_false, Bool.cond_true, mul_zero, zero_add, Ber_false, pow_succ]
```
:::
:::solution
```
induction' n with n ih
rw [chain_zero, pow_zero]
simp
rw [chain_succ, bind_apply, Fintype.sum_bool]
simp
rw [ih, pow_succ]
```
:::
:::::
