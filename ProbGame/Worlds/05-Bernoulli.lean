import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Bernoulli" =>

%%%
htmlSplit := .never
%%%

::::hint (anchor := "intro")
:::en
A distribution on `Bool` is a coin: `Ber p` has mass $`p` at `true` and $`1 - p` at `false`, and
every distribution on `Bool` is one. Here you compute concretely: the masses of circuits with coins,
`do` blocks, and the simplifier. In Lean:
:::

:::de
Eine Verteilung auf `Bool` ist eine Münze: `Ber p` hat Masse $`p` bei `true` und $`1 - p` bei
`false`, und jede Verteilung auf `Bool` ist eine. Hier wird konkret gerechnet: die Massen von
Schaltungen mit Münzen, `do`-Blöcke und der Simplifier. In Lean:
:::

```
def Ber (p : I) : Measure Bool where
  weight := fun
    | true => ↑p
    | false => ↑(σ p)
```
::::


:::::circuit (height := "400") (inputs := "x") (gates := "") (coins := "p") (target := "bool true:p false:1-p") (context := "Lean/Rules.lean") (proof := "(p : I) : Ber p {true} = p") (lemma := "Ber_true") (play := "x>out") (new := "Ber_apply_true") (uses := "Ber_apply_true, exact")
:::en
*The mass at true.*
:::

:::de
*Die Masse bei true.*
:::

::::hint (anchor := "input")
:::en
A coin shows `true` (heads) or `false` (tails); `Ber p` is the coin that shows `true` with
probability $`p` and `false` with probability $`1 - p`. As a distribution on `Bool` it has two
masses: $`p` at `true` and $`1 - p` at `false`.
:::

:::de
Eine Münze zeigt `true` (Kopf) oder `false` (Zahl); `Ber p` ist die Münze, die mit
Wahrscheinlichkeit $`p` `true` zeigt und mit Wahrscheinlichkeit $`1 - p` `false`. Als Verteilung
auf `Bool` hat sie zwei Massen: $`p` bei `true` und $`1 - p` bei `false`.
:::
::::

:::proofen
`Ber p {true}` is the mass of the coin at `true`. The coin is defined by its two masses:

```
def Ber (p : I) : Measure Bool where
  weight := fun
    | true => ↑p
    | false => ↑(σ p)
```

`I` is the unit interval $`[0, 1]`, where the probability `p` lies; `σ p` is $`1 - p`, again in
`I`. The arrow `↑` makes a number of `I` a mass in `ℝ≥0∞`. So the statement holds by definition. The
statement is the rule `Ber_true`; once proved, it is in your inventory.
:::

:::proofde
`Ber p {true}` ist die Masse der Münze bei `true`. Die Münze ist durch ihre zwei Massen definiert:

```
def Ber (p : I) : Measure Bool where
  weight := fun
    | true => ↑p
    | false => ↑(σ p)
```

`I` ist das Einheitsintervall $`[0, 1]`, in dem die Wahrscheinlichkeit `p` liegt; `σ p` ist $`1 - p`,
wieder in `I`. Der Pfeil `↑` macht aus einer Zahl aus `I` eine Masse in `ℝ≥0∞`. Also gilt die Aussage nach Definition.
Die Aussage ist die Regel `Ber_true`; bewiesen, ist sie in deinem Inventar.
:::
:::solution
```
exact Ber_apply_true p
```
:::
:::::

:::::leanonly (proof := "(p : I) : Ber p {false} = ⟦σ p ‖ p, σ p, 1, 0⟧") (lemma := "Ber_false") (new := "Ber_apply_false") (uses := "Ber_apply_false, exact")
::::hint (anchor := "statement")
:::en
`σ p` is $`1 - p`.

Only the type differs: `σ p : I`, but `1 - ↑p : ℝ≥0∞`.
:::

:::de
`σ p` ist $`1 - p`.

Nur der Typ ist ein anderer: `σ p : I`, aber `1 - ↑p : ℝ≥0∞`.
:::
::::

:::en
*The mass at false.*
:::

:::de
*Die Masse bei false.*
:::

:::solution
```
exact Ber_apply_false p
```
:::
:::::

::::leanonly (proof := "(p : I) : Ber p {true} + Ber p {false} = ⟦1 ‖ 0, 1, p⟧") (lemma := "Ber_total") (uses := "Ber_true, Ber_false, add_symm_eq_one, Ber_total, rw")
:::en
*`Ber p` is whole.* $`p + (1 - p) = 1`: the two masses of the coin add up to one.
:::

:::de
*`Ber p` ist ganz.* $`p + (1 - p) = 1`: Die beiden Massen der Münze ergeben zusammen eins.
:::

:::proofen
The rule `add_symm_eq_one p : (↑p : ℝ≥0∞) + ↑(σ p) = 1` from *\[0, 1\]*. First write the masses of the coin as
`(↑p : ℝ≥0∞)` and `(↑(σ p) : ℝ≥0∞)`. What you prove is unlocked as `Ber_total`.
:::

:::proofde
Die Regel `add_symm_eq_one p : (↑p : ℝ≥0∞) + ↑(σ p) = 1` aus *\[0, 1\]*. Schreib zuerst die Massen der Münze als
`(↑p : ℝ≥0∞)` und `(↑(σ p) : ℝ≥0∞)`. Was du beweist, wird als `Ber_total`
freigeschaltet.
:::
:::solution
```
rw [Ber_true, Ber_false, add_symm_eq_one]
```
:::
:::solution
```
rw [Ber_true, Ber_false]
rw [add_symm_eq_one p]
```
:::
:::solution
```
rw [← add_symm_eq_one p, Ber_true, Ber_false]
```
:::
::::

::::leanonly (proof := "(p : I) : IsProbabilityMeasure (Ber p)") (lemma := "prob_Ber") (uses := "prob_bool, Ber_total, mass_total, Ber_true, Ber_false, exact, rw")
:::en
*`Ber p` is a distribution.* Its two masses add up to one: you have just proved it.
:::

:::de
*`Ber p` ist eine Verteilung.* Ihre beiden Massen ergeben zusammen eins: Das hast du gerade
bewiesen.
:::

:::proofen
`prob_bool` (from *DiscreteMeasure*) makes `IsProbabilityMeasure (Ber p)` a statement about the two masses. What
you prove is unlocked as `prob_Ber`: where a `[IsProbabilityMeasure …]` is asked for, Lean now knows it for
`Ber p` by itself.
:::

:::proofde
`prob_bool` (aus *DiscreteMeasure*) macht `IsProbabilityMeasure (Ber p)` zu einer Aussage über die beiden Massen.
Was du beweist, wird als `prob_Ber` freigeschaltet: Wo ein `[IsProbabilityMeasure …]` verlangt ist, weiß Lean es
für `Ber p` jetzt von selbst.
:::
:::solution
```
rw [prob_bool]
exact Ber_total p
```
:::
:::solution
```
rw [prob_bool, Ber_total]
```
:::
::::


::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = p) : P = Ber ⟦p ‖ p, σ p⟧") (lemma := "eq_Ber") (uses := "bool_ext, Ber_true, Ber_false, Ber_total, apply, exact, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*Every distribution is a `Ber`.* A distribution on `Bool` with mass `p` at `true` is the coin `p`.
So the coins are all there is on `Bool`.
:::

:::de
*Jede Verteilung ist ein `Ber`.* Eine Verteilung auf `Bool` mit Masse `p` bei `true` ist die Münze
`p`. Mehr als Münzen gibt es auf `Bool` also nicht.
:::

:::proofen
Your lemma `bool_ext` says: `P = Q`, if `P {true} = Q {true}`. The goal here is `P = Ber p`, an
equation of two distributions on `Bool`: `apply` (from *ℝ≥0∞*) uses the lemma from its end.
:::

:::proofde
Dein Lemma `bool_ext` sagt: `P = Q`, wenn `P {true} = Q {true}`. Das Ziel hier ist `P = Ber p`, eine
Gleichung zweier Verteilungen auf `Bool`: `apply` (aus *ℝ≥0∞*) benutzt das Lemma von seinem Ende
her.
:::
:::solution
```
apply bool_ext
rw [Ber_true, h]
```
:::
:::solution
```
apply bool_ext
rw [Ber_true]
exact h
```
:::
:::solution
```
apply bool_ext
rw [h, Ber_true]
```
:::
::::

:::::leanonly (proof := ": Ber 1 = ⟦dirac true ‖ dirac true, dirac false⟧") (lemma := "Ber_one") (uses := "bool_ext, Ber_true, dirac_true, Bool.cond_true, mass_one, Ber_false, Ber_total, Bool.cond_false, apply, rw")
::::hint (anchor := "item:mass_one")
:::en
`(↑1 : ℝ≥0∞)` in the goal is `(↑(1 : I) : ℝ≥0∞)`, the number one of `I` as a mass: `mass_one` makes it `1`.
:::

:::de
`(↑1 : ℝ≥0∞)` im Ziel ist `(↑(1 : I) : ℝ≥0∞)`, die Zahl eins aus `I` als Masse: `mass_one` macht daraus `1`.
:::
::::

:::en
*A sure `Ber`.*
:::

:::de
*Ein sicheres `Ber`.*
:::

:::solution
```
apply bool_ext
rw [Ber_true, dirac_true, Bool.cond_true, mass_one]
```
:::
:::solution
```
apply bool_ext
rw [Ber_true, mass_one, dirac_true, Bool.cond_true]
```
:::
:::::

::::circuit (height := "540") (inputs := "x") (gates := "not, alwaysT") (coins := "p") (target := "pure false") (context := "Lean/Rules.lean") (proof := "(p : I) : ((Ber p).map (fun _ => true)).map not = dirac false") (play := "a=alwaysT; b=not; x>a.0; a>b.0; b>out") (uses := "map_map, bool_ext, map_true, Bool.not_true, Bool.cond_false, zero_add, dirac_true, map_not_true, map_bool, Bool.true_beq, Bool.not_false, Bool.cond_true, add_zero, mul_zero, apply, rw")
:::hint (anchor := "none")
:::

:::en
*Surely `false`, but there is no “always `false`”.*
:::

:::de
*Sicher `false`, aber es gibt kein „immer `false`“.*
:::

:::proofen
Two moves are one (`map_map`, from *DiscreteMeasure*); or compare the masses at `true` (`bool_ext`) right away. The last gate is `not`: your lemma `map_not_true` from
*DiscreteMeasure*. Before it, *always `true`* sends no mass to `false`: `map_bool`.
:::

:::proofde
Zwei Züge sind einer (`map_map`, aus *DiscreteMeasure*); oder vergleiche gleich die Massen bei `true` (`bool_ext`). Der letzte Baustein ist `not`: dein Lemma
`map_not_true` aus *DiscreteMeasure*. Davor schickt *immer `true`* keine Masse nach `false`: `map_bool`.
:::
:::solution
```
rw [map_map]
apply bool_ext
rw [map_true, Bool.not_true, Bool.cond_false, Bool.cond_false, zero_add, dirac_true, Bool.cond_false]
```
:::
:::solution
```
apply bool_ext
rw [map_not_true, map_bool, Bool.true_beq, Bool.cond_false, Bool.cond_false, zero_add, dirac_true, Bool.cond_false]
```
:::
:::solution
```
apply bool_ext
rw [map_not_true, dirac_true, Bool.cond_false]
rw [map_bool, Bool.true_beq, Bool.cond_false, Bool.cond_false, zero_add]
```
:::
::::

:::::circuit (height := "440") (inputs := "x") (gates := "not") (coins := "p") (target := "bool true:1-p false:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (Ber p).map not = Ber ⟦σ p ‖ p, σ p⟧") (lemma := "Ber_not") (play := "a=not; x>a.0; a>out") (uses := "eq_Ber, map_not_true, Ber_false, bool_ext, Ber_true, map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, Ber_total, add_zero, mul_zero, apply, rw")
::::hint (anchor := "gap")
:::en
Flip the coin `p`: what is its mass at `true` now?
:::

:::de
Dreh die Münze `p` um: Was ist jetzt ihre Masse bei `true`?
:::
::::

:::en
*Flip `Ber p`.* The coin `x` is thrown at the top; below, the output with the target: `false`
with mass $`p`, `true` with $`1 - p`. Put a `not` between them: the mass at `true` came from `false`.
:::

:::de
*Dreh `Ber p` um.* Oben wird die Münze `x` geworfen; unten der Ausgang mit dem Ziel:
`false` mit Masse $`p`, `true` mit $`1 - p`. Setz ein `nicht` dazwischen: Die Masse bei `true` kam
von `false`.
:::

:::solution
```
apply eq_Ber
rw [map_not_true, Ber_false]
```
:::
:::solution
```
apply bool_ext
rw [map_not_true, Ber_false, Ber_true]
```
:::
:::solution
```
apply bool_ext
rw [map_true]
rw [Bool.not_true, Bool.not_false]
rw [Bool.cond_false, Bool.cond_true, zero_add]
rw [Ber_false, Ber_true]
```
:::
:::::

:::::circuit (height := "440") (inputs := "x y") (gates := "") (coins := "p p") (target := "bool true:p false:1-p") (start := "a=and; a>out") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; dirac (x && x)) = Ber p") (new := "bind_dirac") (play := "x>a.0; x>a.1") (uses := "Bool.and_self, bind_dirac, dirac_bind, exact, rw, simp_rw")
::::hint (anchor := "statement")
:::en
`x` is not a random variable: it is the name of one draw from `Ber p`, and the whole `do` block is a
distribution.
:::

:::de
`x` ist keine Zufallsvariable: Es ist der Name eines Zugs aus `Ber p`, und der ganze `do`-Block ist
eine Verteilung.
:::
::::

:::en
*One draw, used twice.* An `and` lies on the board already, and the target is the coin itself:
`true` with $`p`.
:::

:::de
*Ein Zug, zweimal benutzt.* Ein `and` liegt schon auf dem Spielfeld, und das Ziel ist die Münze
selbst: `true` mit $`p`.
:::

:::solution
```
simp_rw [Bool.and_self, bind_dirac]
```
:::
:::solution
```
simp_rw [Bool.and_self]
rw [bind_dirac]
```
:::
:::solution
```
simp_rw [Bool.and_self]
exact bind_dirac (Ber p)
```
:::
:::::

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) = P.bind f") (uses := "rfl")
:::en
*`do` is `bind`.* `do_rand let x ← P; f x` draws `x` from `P` and goes on with `f x`: `f` says, for each
result of the first draw, how to go on. As a distribution, this is `P.bind f`, as `Measure.bind` for
measures. `do` is only a way to write it, easier to read when several draws follow each other.
:::

:::de
*`do` ist `bind`.* `do_rand let x ← P; f x` zieht `x` aus `P` und macht mit `f x` weiter: `f` sagt für
jedes Ergebnis des ersten Zugs, wie es weitergeht. Als Verteilung ist das `P.bind f`, wie
`Measure.bind` für Maße. `do` ist nur eine Schreibweise dafür, leichter zu lesen, wenn mehrere Züge
aufeinander folgen.
:::

:::proofen
Both sides are the same, only written differently.
:::

:::proofde
Beide Seiten sind dasselbe, nur anders geschrieben.
:::
:::solution
```
rfl
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) : (do_rand let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true}") (new := "bind_apply") (lemma := "bind_true") (board := "bind") (uses := "bind_apply, Fintype.sum_bool, exact, rw, simp_rw")
:::en
*Two ways to true.* The mass of `do_rand let x ← P; f x` at `true` comes two ways: the first draw is
`true`, or it is `false`. On the board, `Ber p` is thrown first; then a second coin, at `T` when
the first showed `true`, at `F` else. The way through `T` has weight $`p`, the way through `F`
$`1 - p`; each times the mass at `true` of the coin thrown then. Fill in these masses for each of the
four second coins.
:::

:::de
*Zwei Wege zu true.* Die Masse von `do_rand let x ← P; f x` bei `true` kommt auf zwei Wegen: Der erste
Zug ist `true`, oder er ist `false`. Auf dem Spielfeld wird zuerst `Ber p` geworfen, dann eine
zweite Münze: die bei `T`, wenn die erste `true` zeigte, sonst die bei `F`. Der Weg über `T` hat das
Gewicht $`p`, der über `F` $`1 - p`; jeweils mal die Masse bei `true` der Münze, die dann geworfen
wird. Trag diese Massen für jede der vier zweiten Münzen ein.
:::

:::solution
```
rw [bind_apply, Fintype.sum_bool]
```
:::
:::solution
```
simp_rw [bind_apply, Fintype.sum_bool]
```
:::
:::solution
```
rw [bind_apply]
exact Fintype.sum_bool _
```
:::
::::

::::leanonly (proof := "(P : Measure Bool) (f : Bool → Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure (f true)] [IsProbabilityMeasure (f false)] : IsProbabilityMeasure (do_rand let x ← P; f x)") (lemma := "prob_bind") (new := "add_add_add_comm") (uses := "prob_bool, bind_true, bind_apply, Fintype.sum_bool, add_add_add_comm, mul_add, mass_total, mul_one, Ber_total, one_mul, exact, rw")
:::en
*Two draws, one distribution.*
:::

:::de
*Zwei Züge, eine Verteilung.*
:::

:::solution
```
rw [prob_bool, bind_true, bind_apply, Fintype.sum_bool]
rw [add_add_add_comm, ← mul_add, ← mul_add]
rw [mass_total (f true), mass_total (f false), mul_one, mul_one]
exact mass_total P
```
:::
:::solution
```
rw [prob_bool, bind_true, bind_apply, Fintype.sum_bool, add_add_add_comm]
rw [← mul_add, ← mul_add, mass_total, mass_total, mul_one, mul_one, mass_total]
```
:::
::::


:::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p-p^2 false:(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac (x || y)) {true} = (↑p + ↑(σ p) * ↑p : ℝ≥0∞)") (play := "a=or; x>a.0; y>a.1; a>out") (new := "simp") (uses := "bind_true, Ber_true, Ber_false, Ber_total, rw, simp, simp_rw")
::::hint (anchor := "item:simp")
:::en
`simp`: the simplifier, with all rules marked simp.
:::

:::de
`simp`: der Simplifier, mit allen Regeln, die simp tragen.
:::
::::

:::en
*At least one true.* Split by the first coin: two ways to `true`.
:::

:::de
*Mindestens einmal true.* Nach der ersten Münze geteilt: zwei Wege zu `true`.
:::

:::solution
```
rw [bind_true, bind_true, bind_true]
simp
```
:::
:::solution
```
simp_rw [bind_true]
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
rw [bind_true, bind_true, bind_true]
rw [Ber_true, Ber_false]
simp
```
:::
:::::

::::quiz (tactic := "simp") (statements := "(p : I) : Ber p {true} = ↑p ;; (p : I) : (Ber p).map not = Ber (σ p) ;; (b : Bool) : dirac b {true} + dirac b {false} = 1 ;; (p : I) : Ber p {true} + Ber p {false} = 1 ;; (x : Bool) : (x && !x) = false ;; (x y : Bool) : (x && y) = (y && x)") (answer := "1, 4, 5") (context := "Lean/Rules.lean") (group := "chance")

::::

:::::leanonly (proof := "(P : Measure Bool) [IsProbabilityMeasure P] (f : Bool → Bool) : (do_rand let x ← P; ⟦dirac (f x) ‖ dirac (f x), dirac x, P.map f⟧) = P.map f") (lemma := "bind_dirac_eq_map") (uses := "map_bool, bind_apply, Fintype.sum_bool, dirac_apply, bool_ext, map_true, bind_true, <;>, apply, cases, ext, rw, simp, simp_rw")
::::hint (anchor := "statement")
:::en
A move `P.map f` is a `do` block: draw `x` from `P`, then `f x` for sure.
:::

:::de
Ein Zug `P.map f` ist ein `do`-Block: `x` aus `P` ziehen, dann sicher `f x`.
:::
::::

:::en
*A move is a `do` block.*
:::

:::de
*Ein Zug ist ein `do`-Block.*
:::

:::solution
```
ext b
rw [map_bool, bind_apply]
simp_rw [Fintype.sum_bool, dirac_apply]
cases f true <;> cases f false <;> cases b <;> simp
```
:::
:::solution
```
apply bool_ext
rw [map_true, bind_true]
cases f true <;> cases f false <;> simp
```
:::
:::solution
```
ext b
rw [map_bool, bind_apply, Fintype.sum_bool]
cases b <;> simp <;> cases f true <;> cases f false <;> simp
```
:::
:::solution
```
apply bool_ext
simp [map_true, bind_true]
cases f true <;> cases f false <;> simp
```
:::
:::::

:::::circuit (height := "440") (inputs := "x") (gates := "not, and, or") (coins := "p") (target := "bool true:1-p false:p") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; dirac (!x)) = Ber (σ p)") (play := "a=not; x>a.0; a>out") (uses := "bind_dirac_eq_map, Ber_not, bool_ext, bind_true, eq_Ber, apply, rw, simp")
:::en
*A gate is a draw.* One coin, one `not`.
:::

:::de
*Ein Baustein ist eine Ziehung.* Eine Münze, ein `not`.
:::

:::proofen
Your law `← bind_dirac_eq_map`, read the other way round: a `do` block that only applies a gate is a move.
:::

:::proofde
Dein Gesetz `← bind_dirac_eq_map`, andersherum gelesen: Ein `do`-Block, der nur einen Baustein anwendet, ist ein Zug.
:::
:::solution
```
rw [bind_dirac_eq_map, Ber_not]
```
:::
:::solution
```
apply bool_ext
rw [bind_true]
simp
```
:::
:::solution
```
apply eq_Ber
rw [bind_true]
simp
```
:::
:::solution
```
rw [← Ber_not, ← bind_dirac_eq_map]
```
:::
:::::

::::circuit (height := "440") (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:p^2 false:1-p^2") (context := "Lean/Rules.lean") (proof := "(p q : I) : (do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q)") (lemma := "Ber_and") (play := "a=and; x>a.0; y>a.1; a>out") (uses := "bool_ext, bind_true, mass_mul, eq_Ber, apply, rw, simp")
:::en
*Both `true`.* Two coins, and `true` only when both show `true`.
:::

:::de
*Beide `true`.* Zwei Münzen, und `true` nur, wenn beide `true` zeigen.
:::

:::proofen
Your circuit, read from top to bottom, is a `do` block: `let x ← Ber p` throws a coin and calls its
result `x`, and `dirac` at the end is the result. Each `←` is a new throw, independent of the others.
Prove it for two coins `p` and `q` (on the board both were `p`): both `true` with probability
$`p \cdot q`. It becomes your lemma `Ber_and`, independence itself.

Compare the masses at `true`; every draw splits into its two ways (`bind_true`). The rule
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` from *\[0, 1\]* carries no mark simp: `simp [h]` takes a rule `h` along for one call.
:::

:::proofde
Dein Schaltplan, von oben nach unten gelesen, ist ein `do`-Block: `let x ← Ber p` wirft eine Münze
und nennt ihr Ergebnis `x`, und `dirac` am Ende ist das Ergebnis. Jedes `←` ist ein neuer Wurf,
unabhängig von den anderen. Beweise es für zwei Münzen `p` und `q` (auf dem Spielfeld waren beide
`p`): beide `true` mit Wahrscheinlichkeit $`p \cdot q`. Es wird dein Lemma `Ber_and`, die
Unabhängigkeit selbst.

Vergleiche die Massen bei `true`; jeder Zug teilt sich in seine zwei Wege (`bind_true`). Die Regel
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` aus *\[0, 1\]* trägt keine Marke simp: `simp [h]` nimmt eine Regel `h` für einen Aufruf mit.
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp [mass_mul]
```
:::
:::solution
```
apply eq_Ber
rw [bind_true, bind_true, bind_true]
simp [mass_mul]
```
:::
:::solution
```
apply bool_ext
simp [bind_true, mass_mul]
```
:::
:::solution
```
apply bool_ext
rw [bind_true, bind_true, bind_true]
simp
rw [mass_mul]
```
:::
::::

::::leanonly (proof := "(a b : ℝ≥0∞) : a * b + b * a = 2 * a * b") (new := "ring") (uses := "ring")
:::en
*The same product twice.*
:::

:::de
*Zweimal dasselbe Produkt.*
:::

:::solution
```
ring
```
:::
::::

::::circuit (inputs := "x y") (gates := "and, or, not") (coins := "p p") (target := "bool true:2p(1-p) false:p^2+(1-p)^2") (context := "Lean/Rules.lean") (proof := "(p : I) : (do_rand let x ← Ber p; let y ← Ber p; dirac ((x || y) && !(x && y))) {true} = (2 * ↑p * ↑(σ p) : ℝ≥0∞)") (play := "a=or; b=and; c=not; d=and; x>a.0; y>a.1; x>b.0; y>b.1; b>c.0; a>d.0; c>d.1; d>out") (uses := "bind_true, Ber_true, Ber_false, Ber_total, ring, rw, simp, simp_rw")
:::en
*Boss: exactly one `true`*, without a function for it: at least one, but not both.
:::

:::de
*Endgegner: genau einmal `true`*, ohne eine Funktion dafür: mindestens einmal, aber nicht beide.
:::

:::proofen
*With which mass?* Not the whole distribution this time: its mass at `true`, computed.
:::

:::proofde
*Mit welcher Masse?* Diesmal nicht die ganze Verteilung: ihre Masse bei `true`, ausgerechnet.
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
simp
ring
```
:::
:::solution
```
simp_rw [bind_true]
simp
ring
```
:::
:::solution
```
simp [bind_true]
ring
```
:::
:::solution
```
rw [bind_true, bind_true, bind_true]
rw [Ber_true, Ber_false]
simp
ring
```
:::
::::
