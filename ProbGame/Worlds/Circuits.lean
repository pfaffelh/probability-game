import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Bool" =>

%%%
htmlSplit := .never
file := "Circuits"
number := false
%%%

::::hint (anchor := "intro")
:::en
The simplest random experiments can be a success or a failure. The generic type with two elements
is `Bool`, so we study its basics first. We will learn about `!` (not), `&&` (∧), `||` (∨), `^^`
(xor), the map `not`, and that there are exactly four maps `Bool → Bool`. In Lean, `Bool` is
defined by its two elements:
:::

:::de
Die einfachsten Zufallsexperimente gehen gut oder schief: Erfolg oder Misserfolg. Der allgemeine Typ
mit zwei Elementen ist `Bool`, deshalb lernen wir zuerst seine Grundlagen. Wir lernen `!` (nicht),
`&&` (∧), `||` (∨), `^^` (xor), die Abbildung `not` kennen, und dass es genau vier Abbildungen
`Bool → Bool` gibt. In Lean ist `Bool` durch seine zwei Elemente definiert:
:::

```
inductive Bool : Type where
  | false : Bool
  | true : Bool
```
::::

:::en
Maps built from gates, as circuits are. The inputs are above, the output below. Drag gates from the side onto the board (or tap them), and draw wires: from an output,
the dot below a block, to an input, the circle above one (tap the one and then the other, or drag).
The target is a *truth table*: the output for every row of inputs, a column in the box below. Tap a
column, and its values are on the board.

Each level has a second half in Lean: there your circuit is a function of its inputs, and the
statement says that it is the target table. The Lean half is short here; it grows in the worlds that
follow.
:::

:::de
Abbildungen, gebaut aus Bausteinen, wie Schaltungen. Die Eingänge sind oben, der Ausgang unten. Zieh Bausteine vom Rand aufs Spielfeld (oder tippe sie an) und ziehe
Drähte: von einem Ausgang, dem Punkt unter einem Baustein, zu einem Eingang, dem Kreis darüber (tippe
den einen und dann den anderen an, oder zieh). Das Ziel ist eine *Wahrheitstafel*: der Ausgang für
jede Zeile der Eingänge, eine Spalte im Kasten unten. Tippe eine Spalte an, und ihre Werte stehen auf
dem Spielfeld.

Jedes Level hat eine zweite Hälfte in Lean: Dort ist deine Schaltung eine Funktion ihrer Eingänge,
und die Aussage sagt, dass sie die Zieltafel ist. Die Lean-Hälfte ist hier kurz; sie wächst in den
Welten danach.
:::

:::::circuit (height := "300") (inputs := "x") (gates := "") (table := "01") (goal := "x") (shape := "x") (proof := "(x : Bool) : x = x") (new := "rfl") (play := "x>out") (uses := "rfl")
:::en
*A wire.* The output is to be the input itself. Wire `x` to the output: tap `x`, then the output.
:::

:::de
*Ein Draht.* Der Ausgang soll der Eingang selbst sein. Verdrahte `x` mit dem Ausgang: Tippe `x` an,
dann den Ausgang.
:::

::::hint (anchor := "output")
:::en
This is the game piece. `F` is for `false`, `T` is for `true`, `?` is for either of them. Connect
the input `x` to the game piece such that *Target* and *Output* match.
:::

:::de
Das ist der Spielstein. `F` steht für `false`, `T` für `true`, `?` für eins von beiden. Verbinde
den Eingang `x` so mit dem Spielstein, dass *Ziel* und *Ausgang* übereinstimmen.
:::
::::

::::hint (anchor := "lean")
:::en
Let us prove this in Lean!
:::

:::de
Beweisen wir das in Lean!
:::
::::

:::proofen
Let us start easy and translate the last level to Lean. The board reads: the output, `x`, is the
target, `x`. In Lean, `example (x : Bool) : x = x` says *for every `x` of type `Bool`, `x = x`*.
Before the colon stand the variables (and later the hypotheses), after it what is claimed. Below the
statement Lean shows the *goal*: the variables on top, and after `⊢` what is still to be shown. A
*tactic*, one line, changes the goal, until nothing is left.

`rfl` is a tactic that proves an equation whose two sides are the same (*reflexivity*: everything is
equal to itself).
:::

:::proofde
Fangen wir leicht an und übersetzen das letzte Level nach Lean. Das Spielfeld sagt: Der Ausgang, `x`,
ist das Ziel, `x`. In Lean sagt `example (x : Bool) : x = x`: *für jedes `x` vom Typ `Bool` ist
`x = x`*. Vor dem Doppelpunkt stehen die Variablen (und später die Annahmen), danach das, was
behauptet wird. Unter der Aussage zeigt Lean das *Ziel*: oben die Variablen, und nach `⊢` das, was
noch zu zeigen ist. Eine *Taktik*, eine Zeile, ändert das Ziel, bis nichts mehr übrig ist.

`rfl` ist eine Taktik, die eine Gleichung beweist, deren beide Seiten gleich sind (*Reflexivität*:
alles ist sich selbst gleich).
:::
:::solution
```
rfl
```
:::
:::::

:::::circuit (height := "400") (inputs := "x") (gates := "not") (table := "10") (goal := "!x") (shape := "!x") (proof := ": (!true) = false ∧ (!false) = true") (lemma := "Bool.not_true, Bool.not_false") (new := "constructor") (play := "a=not; x>a.0; a>out") (uses := "constructor, rfl")
:::en
*Not.* The output is to be the other value: `false` for `true`, and `true` for `false`. Drag `not`
onto the board, then wire `x` to it and it to the output.
:::

:::de
*Nicht.* Der Ausgang soll der andere Wert sein: `false` für `true`, und `true` für `false`. Zieh
`nicht` aufs Spielfeld, dann verdrahte `x` mit ihm und ihn mit dem Ausgang.
:::

::::hint (anchor := "move:not")
:::en
Click on a game piece or drag it in order to use it!
:::

:::de
Tippe einen Spielstein an oder zieh ihn aufs Spielfeld, um ihn zu benutzen!
:::
::::

::::hint (anchor := "after:constructor")
:::en
`constructor` has made two new goals out of one: first `(!true) = false`, then `(!false) = true`.
Prove them one after the other.
:::

:::de
`constructor` hat aus einem Ziel zwei neue gemacht: erst `(!true) = false`, dann `(!false) = true`.
Beweise sie nacheinander.
:::
::::

::::hint (anchor := "item:rfl")
:::en
*Equal* means here: *equal after reduction*. `not` (abbreviated `!` here) is defined as the function
`fun | true => false | false => true`.
:::

:::de
*Gleich* heißt hier: *gleich nach Reduktion*. `not` (hier abgekürzt `!`) ist definiert als die
Funktion `fun | true => false | false => true`.
:::
::::

:::proofen
In Lean, both columns at once, joined by `∧` (and): `(!true) = false ∧ (!false) = true`. The new
tactic `constructor` splits `A ∧ B` into two goals, first `A`, then `B`. In each, the two sides are not the same as they stand: `!true` on the left, `false` on the right. But
`rfl` also *reduces*: it computes with the definitions. `not` is defined by its two cases,

`fun | true => false | false => true`

(a function given by cases: `true` goes to `false`, `false` to `true`). Here Lean knows the values,
so it takes those cases: `!true` reduces to `false`, `!false` to `true`. Then both sides are the
same. Your result becomes two lemmas, `Bool.not_true` and `Bool.not_false`.
:::

:::proofde
In Lean beide Spalten auf einmal, verbunden mit `∧` (und): `(!true) = false ∧ (!false) = true`. Die
neue Taktik `constructor` teilt `A ∧ B` in zwei Ziele, erst `A`, dann `B`. In jedem sind die beiden Seiten nicht so, wie sie dastehen, gleich: links `!true`, rechts `false`. Aber
`rfl` *reduziert* auch: Es rechnet mit den Definitionen. `not` ist durch seine zwei Fälle definiert,

`fun | true => false | false => true`

(eine Funktion, durch Fälle gegeben: `true` geht nach `false`, `false` nach `true`). Hier kennt Lean
die Werte, also nimmt es diese Fälle: `!true` reduziert zu `false`, `!false` zu `true`. Danach sind
beide Seiten gleich. Dein Ergebnis wird zu zwei Lemmas, `Bool.not_true` und `Bool.not_false`.
:::
:::solution
```
constructor
rfl
rfl
```
:::
:::::

:::::circuit (height := "500") (inputs := "x") (gates := "not") (table := "01") (goal := "x") (shape := "!(!x)") (start := "a=not; x>a.0") (proof := "(x : Bool) : (!(!x)) = x") (lemma := "Bool.not_not") (new := "cases, rw") (play := "b=not; a>b.0; b>out") (uses := "Bool.not_false, Bool.not_true, cases, rfl, rw")
::::hint (anchor := "item:rw")
:::en
`rw [h]` rewrites the goal with a theorem `h : a = b`: every `a` becomes `b`.
:::

:::de
`rw [h]` schreibt das Ziel mit einem Satz `h : a = b` um: Jedes `a` wird zu `b`.
:::
::::

:::hint (anchor := "none")
:::

:::en
*Flipped twice.* One `not` is already on the board and stays there. Add a second one, so that the output is the input again.
:::

:::de
*Zweimal umgedreht.* Ein `nicht` liegt schon auf dem Spielfeld und bleibt dort. Füge ein zweites hinzu, sodass der Ausgang wieder der Eingang ist.
:::

::::hint (anchor := "item:cases")
:::en
`rfl` can only unfold definitions if no variables (`x` here) are involved. `cases x` makes Lean
distinguish the two cases, `x = false` and `x = true`.
:::

:::de
`rfl` kann Definitionen nur auflösen, wenn keine Variablen (hier `x`) beteiligt sind. `cases x` lässt
Lean die zwei Fälle unterscheiden, `x = false` und `x = true`.
:::
::::

::::hint (anchor := "after:cases")
:::en
Again two goals: in the first `x` is `false`, in the second `true`.
:::

:::de
Wieder zwei Ziele: Im ersten ist `x` gleich `false`, im zweiten `true`.
:::
::::

:::proofen
`!(!x) = x` for every `x`. Now `rfl` does not help: `not` is defined by its cases, and Lean cannot
reduce `!x` as long as it does not know `x`. The tactic `cases x` splits into the cases `false` and
`true`, two goals one after the other, as the two rows of the table. Your result becomes the lemma
`Bool.not_not`, as it is called in Lean. Instead of `rfl`, also `rw [h]`: it rewrites the goal with a theorem
`h : a = b`, every `a` becomes `b`; when both sides are then the same, `rw` closes the goal.
:::

:::proofde
`!(!x) = x` für jedes `x`. Jetzt hilft `rfl` nicht: `not` ist durch seine Fälle definiert, und Lean
kann `!x` nicht reduzieren, solange es `x` nicht kennt. Die Taktik `cases x` teilt in die Fälle
`false` und `true`, zwei Ziele nacheinander, wie die zwei Zeilen der Tafel. Dein Ergebnis wird das
Lemma `Bool.not_not`, wie es in Lean heißt. Statt `rfl` geht auch `rw [h]`: Es schreibt das Ziel mit einem Satz
`h : a = b` um, jedes `a` wird zu `b`; sind dann beide Seiten gleich, schließt `rw` das Ziel.
:::
:::solution
```
cases x
rfl
rfl
```
:::
:::solution
```
cases x
rw [Bool.not_false, Bool.not_true]
rw [Bool.not_true, Bool.not_false]
```
:::
:::solution
```
cases x
rfl
rw [Bool.not_true, Bool.not_false]
```
:::
:::solution
```
cases x
rw [Bool.not_false]
rfl
rw [Bool.not_true]
rfl
```
:::
:::::

:::::circuit (height := "500") (inputs := "x") (gates := "not, or, and") (table := "11") (goal := "true") (shape := "x || !x") (proof := "(x : Bool) : (x || !x) = true") (lemma := "Bool.or_not_self") (play := "a=not; b=or; x>a.0; x>b.0; a>b.1; b>out") (uses := "Bool.not_false, Bool.not_true, cases, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*Always true, without always true.* An output can feed several inputs: wire `x` twice.
:::

:::de
*Immer true, ohne immer true.* Ein Ausgang kann mehrere Eingänge speisen: Verdrahte `x` zweimal.
:::

:::proofen
`||` is defined by cases of its left side: `false || b` reduces to `b`, and `true || b` to `true`.
Your result becomes the lemma `Bool.or_not_self`.
:::

:::proofde
`||` ist durch Fälle seiner linken Seite definiert: `false || b` reduziert zu `b`, und `true || b`
zu `true`. Dein Ergebnis wird das Lemma `Bool.or_not_self`.
:::
:::solution
```
cases x
rfl
rfl
```
:::
:::solution
```
cases x
rw [Bool.not_false]
rfl
rw [Bool.not_true]
rfl
```
:::
:::solution
```
cases x
rw [Bool.not_false]
rfl
rfl
```
:::
:::solution
```
cases x
rfl
rw [Bool.not_true]
rfl
```
:::
:::::

::::leanonly (proof := "(a b : Bool) : (bif true then a else b) = ⟦a ‖ a, b, true, false⟧ ∧ (bif false then a else b) = ⟦b ‖ a, b, true, false⟧") (lemma := "Bool.cond_true, Bool.cond_false") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "cases, constructor, rfl")
:::en
*bif with true and with false.* `bif` is Lean's *Boolean if*: `bif c then a else b` is if-then-else with a
condition `c : Bool`. Both cases, joined by `∧`.
:::

:::de
*bif mit true und mit false.* `bif` ist Leans *Boolean if*: `bif c then a else b` ist Wenn-dann-sonst mit einer
Bedingung `c : Bool`. Beide Fälle, verbunden mit `∧`.
:::
:::solution
```
constructor
rfl
rfl
```
:::
:::solution
```
constructor
cases a
rfl
rfl
rfl
```
:::
::::

:::::circuit (height := "500") (inputs := "x") (gates := "not, or, and") (table := "01") (goal := "x") (start := "a=and; a>out") (shape := "x && x") (proof := "(x : Bool) : (x && x) = x") (lemma := "Bool.and_self") (play := "x>a.0; x>a.1") (new := "<;>") (uses := "<;>, cases, rfl")
::::hint (anchor := "item:<;>")
:::en
`t₁ <;> t₂` runs `t₂` on every goal that `t₁` leaves.
:::

:::de
`t₁ <;> t₂` führt `t₂` auf jedem Ziel aus, das `t₁` übrig lässt.
:::
::::

:::en
*Twice the same.* `x` and `x`: the `and` is in place, wire `x` into both its inputs.
:::

:::de
*Zweimal dasselbe.* `x` und `x`: Das `und` steht schon, verdrahte `x` in seine beiden Eingänge.
:::

:::proofen
`&&` is defined by cases of its left side, as `||`. Your result becomes the lemma `Bool.and_self`.
:::

:::proofde
`&&` ist durch Fälle seiner linken Seite definiert, wie `||`. Dein Ergebnis wird das Lemma
`Bool.and_self`.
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
:::::

:::::circuit (height := "500") (inputs := "x") (gates := "not, or, and") (table := "00") (goal := "false") (start := "b=and; b>out") (shape := "x && !x") (proof := "(x : Bool) : (x && !x) = false") (lemma := "Bool.and_not_self") (play := "a=not; x>a.0; x>b.0; a>b.1") (uses := "Bool.not_false, Bool.not_true, <;>, cases, rfl, rw")
::::hint (anchor := "none")
::::

:::en
*Never both.* Always `false`, without always `false`: `x` and its opposite. The `and` at the output
is already on the board and stays there.
:::

:::de
*Nie beides.* Immer `false`, ohne immer `false`: `x` und sein Gegenteil. Das `und` am Ausgang liegt
schon auf dem Spielfeld und bleibt dort.
:::

:::proofen
The counterpart of *Always true, without always true*, with `&&` instead of `||`. Your result becomes
the lemma `Bool.and_not_self`.
:::

:::proofde
Das Gegenstück zu *Immer true, ohne immer true*, mit `&&` statt `||`. Dein Ergebnis wird das Lemma
`Bool.and_not_self`.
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
:::solution
```
cases x
rw [Bool.not_false]
rfl
rw [Bool.not_true]
rfl
```
:::
:::solution
```
cases x
rfl
rw [Bool.not_true]
rfl
```
:::
:::::

:::::leanonly (proof := "(x : Bool) : (true && x) = ⟦x ‖ x, true, false⟧ ∧ (false && x) = ⟦false ‖ false, true, x⟧ ∧ (true || x) = ⟦true ‖ true, false, x⟧ ∧ (false || x) = ⟦x ‖ x, true, false⟧") (lemma := "Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or") (context := "Lean/WorldBool.lean") (group := "bool") (new := "decide") (uses := "<;>, cases, constructor, decide, rfl")
::::hint (anchor := "gap")
:::en
`&&` and `||` look at their left side first.
:::

:::de
`&&` und `||` schauen zuerst auf ihre linke Seite.
:::
::::

:::en
*The tables of `&&` and `||`, as rules.* Both look at their left side first. `true && x`: the right
side decides. `false && x`: the right side does not matter. And for `||` the other way round. With
these four rules you compute `&&` and `||` step by step.
:::

:::de
*Die Tabellen von `&&` und `||`, als Regeln.* Beide schauen zuerst auf ihre linke Seite. `true && x`:
Die rechte Seite entscheidet. `false && x`: Die rechte Seite spielt keine Rolle. Und bei `||`
umgekehrt. Mit diesen vier Regeln rechnest du `&&` und `||` Schritt für Schritt aus.
:::

:::proofen
Four statements joined by `∧`: `constructor` splits off the first. `&&` is defined by cases of its *left* side: `true && b` is `b`,
`false && b` is `false`; `||` likewise. So `rfl` computes `true && x`, with `true` on the left, but
not `x && true`: there the left side is `x`, and Lean does not know it. Faster with the new tactic
`decide`: it computes a whole statement, `∧` included, until it is `true` or `false`; but only
without variables, so `cases x` first. Your result becomes four
lemmas: `Bool.true_and`, `Bool.false_and`, `Bool.true_or`, `Bool.false_or`.
:::

:::proofde
Vier Aussagen, verbunden mit `∧`: `constructor` trennt die erste ab. `&&` ist durch Fälle seiner *linken* Seite definiert: `true && b`
ist `b`, `false && b` ist `false`; `||` ebenso. Also rechnet `rfl` `true && x` aus, mit `true` links,
aber nicht `x && true`: Dort ist die linke Seite `x`, und Lean kennt es nicht. Schneller mit der neuen
Taktik `decide`: Sie rechnet eine ganze Aussage aus, `∧` eingeschlossen, bis sie `true` oder `false`
ist; aber nur ohne Variablen, also erst `cases x`. Dein Ergebnis wird zu
vier Lemmas: `Bool.true_and`, `Bool.false_and`, `Bool.true_or`, `Bool.false_or`.
:::
:::solution
```
constructor
rfl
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
cases x <;> rfl
constructor
cases x <;> rfl
constructor
cases x <;> rfl
cases x <;> rfl
```
:::
:::solution
```
cases x <;> decide
```
:::
:::::

:::::quiz (tactic := "rfl") (statements := "(x : Bool) : (true && x) = x ;; (x : Bool) : (x && true) = x ;; (x : Bool) : (false || x) = x ;; (x : Bool) : (x || false) = x ;; (x : Bool) : (bif true then x else false) = x ;; (x : Bool) : (!(!x)) = x") (answer := "1, 3, 5") (context := "Lean/WorldBool.lean") (group := "bool")
:::en
*What does `rfl` see?* `rfl` closes a goal whose two sides are the same after computing. Which of
these does it prove?
:::

:::de
*Was sieht `rfl`?* `rfl` schließt ein Ziel, dessen Seiten nach dem Ausrechnen gleich sind. Welche
davon beweist es?
:::

::::hint (anchor := "solved")
:::en
`&&`, `||` and `bif` are defined by cases of the value on the *left*: `true && x` computes to `x`. In
`x && true` the left value `x` is unknown, so nothing computes; there `cases x` helps. The same for
`!(!x)`.
:::

:::de
`&&`, `||` und `bif` sind durch Fälle des Werts *links* definiert: `true && x` rechnet sich zu `x`. In
`x && true` ist der linke Wert `x` unbekannt, also rechnet sich nichts; dort hilft `cases x`. Ebenso
bei `!(!x)`.
:::
::::
:::::

::::leanonly (proof := "(c a : Bool) : (bif c then a else a) = ⟦a ‖ a, c, true, false⟧") (lemma := "Bool.cond_self") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.cond_false, Bool.cond_true, cases, rw, rfl")
:::hint (anchor := "none")
:::

:::en
*bif with the same twice.* When both branches are the same, the condition does not matter.
:::

:::de
*bif mit zweimal demselben.* Sind beide Zweige gleich, ist die Bedingung egal.
:::
:::solution
```
cases c
rw [Bool.cond_false]
rw [Bool.cond_true]
```
:::
::::

:::::leanonly (proof := "(b : Bool) : (b == b) = ⟦true ‖ true, false, b⟧ ∧ (b == true) = ⟦b ‖ b, !b, true⟧ ∧ (true == b) = ⟦b ‖ b, !b, true⟧ ∧ (false == b) = ⟦!b ‖ !b, b, false⟧") (lemma := "beq_self_eq_true, beq_true, Bool.true_beq, Bool.false_beq") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "<;>, cases, constructor, decide, rfl")
::::hint (anchor := "word:b == b")
:::en
`a == b` compares `a` and `b` and gives `true` or `false`.
:::

:::de
`a == b` vergleicht `a` und `b` und liefert `true` oder `false`.
:::
::::

:::en
*Tests.* `a == b` asks whether `a` and `b` are equal, and answers `true` or `false`: a test, itself
a `Bool`. Tested against itself; tested against `true`; with `true` in front; with `false` in front,
where the test turns `b` round.
:::

:::de
*Tests.* `a == b` fragt, ob `a` und `b` gleich sind, und antwortet `true` oder `false`: ein Test,
selbst ein `Bool`. Mit sich selbst verglichen; mit `true` verglichen; mit `true` vorne; mit `false`
vorne, wo der Test `b` umdreht.
:::

:::proofen
`==` on `Bool` is defined by cases, as `&&` and `||`: two cases for `b`, and in each Lean computes
both sides. Your result becomes four lemmas: `beq_self_eq_true`, `beq_true`, `Bool.true_beq`,
`Bool.false_beq`.
:::

:::proofde
`==` ist auf `Bool` durch Fälle definiert, wie `&&` und `||`: zwei Fälle für `b`, und in jedem rechnet
Lean beide Seiten aus. Dein Ergebnis wird zu vier Lemmas: `beq_self_eq_true`, `beq_true`,
`Bool.true_beq`, `Bool.false_beq`.
:::
:::solution
```
constructor
cases b <;> rfl
constructor
cases b <;> rfl
constructor
cases b <;> rfl
cases b <;> rfl
```
:::
:::solution
```
cases b <;> decide
```
:::
:::::

::::leanonly (proof := "(x y : ℕ) : ∑ a, (bif a then x else y) = x + y") (new := "Fintype.sum_bool") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Fintype.sum_bool, Bool.cond_true, Bool.cond_false, rw, -rfl")
:::en
*A sum over Bool.* `∑ a, g a` is the sum of `g a` over all points `a` of a finite type; over `Bool`
there are two, and the rule (from Mathlib) is

`Fintype.sum_bool : ∑ a, g a = g true + g false`.

Later the masses of a distribution are added up this way.
:::

:::de
*Eine Summe über Bool.* `∑ a, g a` ist die Summe der `g a` über alle Punkte `a` eines endlichen Typs;
über `Bool` sind es zwei, und die Regel (aus Mathlib) ist

`Fintype.sum_bool : ∑ a, g a = g true + g false`.

Später werden so die Massen einer Verteilung addiert.
:::

:::proofen
Here `g a` is `bif a then x else y`.
:::

:::proofde
Hier ist `g a` gleich `bif a then x else y`.
:::
:::solution
```
rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false]
```
:::
:::solution
```
rw [Fintype.sum_bool, Bool.cond_false, Bool.cond_true]
```
:::
::::

::::leanonly (proof := "(x y : ℕ) : ∑' a, (bif a then x else y) = y + x") (new := "tsum_bool") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "tsum_bool, Bool.cond_false, Bool.cond_true, rw, -rfl")
:::en
*A sum over all points.* `∑' a, g a`, with a prime, is the sum over all points of any type, also of
infinitely many (in Mathlib `tsum`). Over `Bool` it is the sum of two terms, `false` first:

`tsum_bool : ∑' a, g a = g false + g true`.
:::

:::de
*Eine Summe über alle Punkte.* `∑' a, g a`, mit Strich, ist die Summe über alle Punkte eines
beliebigen Typs, auch über unendlich viele (in Mathlib `tsum`). Über `Bool` ist es die Summe zweier
Summanden, `false` zuerst:

`tsum_bool : ∑' a, g a = g false + g true`.
:::
:::solution
```
rw [tsum_bool, Bool.cond_false, Bool.cond_true]
```
:::
:::solution
```
rw [tsum_bool, Bool.cond_true, Bool.cond_false]
```
:::
::::

::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : f (f (f b)) = ⟦f b ‖ b, f b, f (f b)⟧") (lemma := "Bool.apply_apply_apply") (new := "revert") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "<;>, cases, decide, revert")
:::en
*Three times.* Whatever map `f : Bool → Bool` is: what does it do, applied three times? Check it for
`not` and for always `true`. In Lean the new tactic `revert` and `decide` check it, in every case at once.
:::

:::de
*Dreimal.* Welche Abbildung `f : Bool → Bool` auch immer: Was tut sie, dreimal angewandt? Prüf es
für `not` und für immer `true`. In Lean prüfen es die neue Taktik `revert` und `decide`, in allen Fällen auf einmal.
:::

:::proofen
No rule says what `f` does, so there is nothing to rewrite. But there are only four maps
`Bool → Bool`, and with the two values of `b` these are eight cases. The new tactic `revert f b`
takes the variables back into the statement, here `∀ f b, f (f (f b)) = f b`; then there is no
variable left, and `decide` checks the statement about finitely many cases, every case. (For one
unknown `f` there is nothing to compute: `decide` alone does not work.) Your result is unlocked
as `Bool.apply_apply_apply`.
:::

:::proofde
Keine Regel sagt, was `f` tut; es gibt also nichts umzuschreiben. Aber es gibt nur vier Abbildungen
`Bool → Bool`, und mit den zwei Werten von `b` sind das acht Fälle. Die neue Taktik `revert f b`
nimmt die Variablen zurück in die Aussage, hier `∀ f b, f (f (f b)) = f b`; dann ist keine Variable
mehr übrig, und `decide` prüft die Aussage über endlich viele Fälle, jeden Fall. (Für ein unbekanntes
`f` gibt es nichts auszurechnen: `decide` allein geht nicht.) Dein Ergebnis wird als
`Bool.apply_apply_apply` freigeschaltet.
:::
:::solution
```
revert f b
decide
```
:::
:::solution
```
revert f
cases b <;> decide
```
:::
::::

::::quiz (tactic := "revert f b; decide") (statements := "(f : Bool → Bool) (b : Bool) : f (f b) = b ;; (f : Bool → Bool) (b : Bool) : f (f (f (f b))) = f (f b) ;; (f : Bool → Bool) (b : Bool) : f (f b) = f b ;; (f : Bool → Bool) (b : Bool) : (f b && !f b) = false ;; (f : Bool → Bool) (b : Bool) : (f b || f (!b)) = true") (answer := "2, 4") (context := "Lean/WorldBool.lean") (group := "bool")
:::hint (anchor := "none")
:::

:::en
*For every map?* Which of these statements hold for every map `f : Bool → Bool` and every `b`? Go through the four maps. Lean checks your choice with `revert f b` and `decide`.
:::

:::de
*Für jede Abbildung?* Welche dieser Aussagen gelten für jede Abbildung `f : Bool → Bool` und jedes `b`? Geh die vier Abbildungen durch. Lean prüft deine Wahl mit `revert f b` und `decide`.
:::
::::

::::quiz (tactic := "cases x <;> rfl") (statements := "(x : Bool) : (x && x) = x ;; (x : Bool) : x = true ;; (x : Bool) : (x || !x) = true ;; (x y : Bool) : (x && y) = (y && x) ;; (x : Bool) : (!x) = x ;; (x : Bool) : (true && x) = x") (answer := "1, 3, 6")
:::en
*Which ones?* Which of these statements does `cases x <;> rfl` prove?
:::

:::de
*Welche?* Welche dieser Aussagen beweist `cases x <;> rfl`?
:::
::::

::::circuit (inputs := "x y") (gates := "not, or") (table := "1110") (goal := "!(x && y)") (shape := "!x || !y") (proof := "(x y : Bool) : (!(x && y)) = (!x || !y)") (lemma := "Bool.not_and") (play := "a=not; b=not; c=or; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or, <;>, cases, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*De Morgan.* Not both `true` means: at least one of them is not `true`. Build it without `and`: from
`not` and `or` alone. Two inputs now, and four rows.
:::

:::de
*De Morgan.* Nicht beide `true` heißt: Mindestens eines von ihnen ist nicht `true`. Bau es ohne `und`:
nur aus `nicht` und `oder`. Jetzt mit zwei Eingängen und vier Zeilen.
:::

:::proofen
Two variables, so four cases: with `<;>` in one line. Your result becomes the lemma `Bool.not_and`.
:::

:::proofde
Zwei Variablen, also vier Fälle: mit `<;>` in einer Zeile. Dein Ergebnis wird das Lemma `Bool.not_and`.
:::
:::solution
```
cases x <;> cases y <;> rfl
```
:::
:::solution
```
cases x
rw [Bool.false_and, Bool.not_false, Bool.true_or]
rw [Bool.true_and, Bool.not_true, Bool.false_or]
```
:::
:::solution
```
cases x <;> rfl
```
:::
:::solution
```
cases x
rw [Bool.false_and, Bool.not_false, Bool.true_or]
rfl
```
:::
::::

::::circuit (inputs := "x y") (gates := "and, or, not") (table := "0110") (goal := "x ^^ y") (proof := "(x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y)") (play := "a=or; b=and; c=not; d=and; x>a.0; y>a.1; x>b.0; y>b.1; b>c.0; a>d.0; c>d.1; d>out") (uses := "Bool.false_or, Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_and, Bool.not_true, <;>, cases, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*The boss: exactly one.* Two inputs now, and four rows: one for each pair of values. `true` when exactly one
input is `true`: at least one, but not both. In Lean this is `xor`, written `x ^^ y`.
:::

:::de
*Der Endgegner: genau eines.* Jetzt zwei Eingänge und vier Zeilen: eine für jedes Paar von Werten. `true`, wenn
genau ein Eingang `true` ist: mindestens einer, aber nicht beide. In Lean ist das `xor`, geschrieben
`x ^^ y`.
:::

:::proofen
`x ^^ y` (*xor*) is `true` when exactly one of `x` and `y` is `true`.
:::

:::proofde
`x ^^ y` (*xor*) ist `true`, wenn genau eines von `x` und `y` `true` ist.
:::
:::solution
```
cases x <;> cases y <;> rfl
```
:::
:::solution
```
cases x
cases y
rfl
rfl
cases y
rfl
rfl
```
:::
:::solution
```
cases x
rw [Bool.false_or, Bool.false_and, Bool.not_false]
cases y <;> rfl
rw [Bool.true_or, Bool.true_and, Bool.true_and]
cases y <;> rfl
```
:::
:::solution
```
rw [Bool.not_and]
cases x
rw [Bool.false_or, Bool.not_false, Bool.true_or]
cases y <;> rfl
rw [Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or]
cases y <;> rfl
```
:::
::::
