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
(xor), the map `not`, and that there are exactly four maps `Bool → Bool`. In Lean, we say that `Bool` is an inductive type defined by its two elements:
:::

:::de
Die einfachsten Zufallsexperimente gehen gut oder schief: Erfolg oder Misserfolg. Der allgemeine Typ
mit zwei Elementen ist `Bool`, deshalb lernen wir zuerst seine Grundlagen. Wir lernen `!` (nicht),
`&&` (∧), `||` (∨), `^^` (xor), die Abbildung `not` kennen, und dass es genau vier Abbildungen
`Bool → Bool` gibt. In Lean sagen wir, dass `Bool` ein induktiver Typ ist, definiert durch seine
zwei Elemente:
:::

```
inductive Bool : Type where
  | false : Bool
  | true : Bool
```
::::


:::::circuit (height := "300") (inputs := "x") (gates := "") (table := "01") (goal := "x") (shape := "x") (proof := "(x : Bool) : x = x") (new := "rfl") (play := "x>out") (uses := "rfl")
:::en
*A wire.*
:::

:::de
*Ein Draht.*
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

::::hint (anchor := "statement")
:::en
Now in Lean. A statement: before the last `:` the variables (and assumptions), after it the claim,
here `x = x`. `example` states it without a name; a `theorem` has a name and goes into your
inventory, to be used later.
:::

:::de
Jetzt in Lean. Eine Aussage: vor dem letzten `:` die Variablen (und Annahmen), danach die
Behauptung, hier `x = x`. `example` stellt sie ohne Namen auf; ein `theorem` hat einen Namen und
kommt in dein Inventar, zum späteren Gebrauch.
:::
::::

::::hint (anchor := "word:x : Bool")
:::en
`x : Bool` reads: `x` is a term of type `Bool`. Likewise `p : ℝ` is a real number `p`.
:::

:::de
`x : Bool` heißt: `x` ist ein Term vom Typ `Bool`. Ebenso ist `p : ℝ` eine reelle Zahl `p`.
:::
::::

::::hint (anchor := "goal")
:::en
Above `⊢` is what you have, below it what is to be shown: the goal. A proof is a line of tactics, one
step each; Lean checks every line and shows the new goal, until none is left.
:::

:::de
Über `⊢` steht, was du hast, darunter, was zu zeigen ist: das Ziel. Ein Beweis ist eine Folge von
Taktiken, eine pro Zeile; Lean prüft jede Zeile und zeigt das neue Ziel, bis keins mehr übrig ist.
:::
::::

:::solution
```
rfl
```
:::
:::::

:::::circuit (height := "400") (inputs := "x") (gates := "not") (table := "10") (goal := "!x") (shape := "!x") (proof := ": (!true) = false ∧ (!false) = true") (lemma := "Bool.not_true, Bool.not_false") (new := "constructor") (play := "a=not; x>a.0; a>out") (uses := "constructor, rfl")
:::en
*Not.*
:::

:::de
*Nicht.*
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
`A ∧ B` is the statement *`A` and `B`*. `constructor` has made two new goals out of one: first
`(!true) = false`, then `(!false) = true`. Prove them one after the other.
:::

:::de
`A ∧ B` ist die Aussage *`A` und `B`*. `constructor` hat aus einem Ziel zwei neue gemacht: erst
`(!true) = false`, dann `(!false) = true`. Beweise sie nacheinander.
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
*Always true, without always true.*
:::

:::de
*Immer true, ohne immer true.*
:::

::::hint (anchor := "word:||")
:::en
`||` is *or*: `false || b` reduces to `b`, and `true || b` to `true`.
:::

:::de
`||` ist *oder*: `false || b` reduziert zu `b`, und `true || b` zu `true`.
:::
::::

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

:::::leanonly (proof := "(a b : Bool) : (bif true then a else b) = ⟦a ‖ a, b, true, false⟧ ∧ (bif false then a else b) = ⟦b ‖ a, b, true, false⟧") (lemma := "Bool.cond_true, Bool.cond_false") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "cases, constructor, rfl")
::::hint (anchor := "word:bif")
:::en
`bif` is Lean's *Boolean if*: `bif c then a else b` is if-then-else with a condition `c : Bool`.
:::

:::de
`bif` ist Leans *Boolean if*: `bif c then a else b` ist Wenn-dann-sonst mit einer Bedingung
`c : Bool`.
:::
::::

:::en
*bif with true and with false.*
:::

:::de
*bif mit true und mit false.*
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
:::::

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
::::hint (anchor := "word:&&")
:::en
`&&` is *and*: `a && b` is `true` when `a` and `b` are both `true`, else `false`.
:::

:::de
`&&` ist *und*: `a && b` ist `true`, wenn `a` und `b` beide `true` sind, sonst `false`.
:::
::::

:::en
*The tables of `&&` and `||`, as rules.*
:::

:::de
*Die Tabellen von `&&` und `||`, als Regeln.*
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

::::leanonly (proof := "(c a : Bool) : (bif c then a else a) = ⟦a ‖ a, c, true, false⟧") (lemma := "Bool.cond_self") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.cond_false, Bool.cond_true, cases, rw")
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

::::leanonly (proof := "(c a b : Bool) : (bif !c then a else b) = ⟦bif c then b else a ‖ bif c then b else a, bif c then a else b, bif !c then b else a, a⟧") (lemma := "Bool.cond_not") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.not_false, Bool.not_true, Bool.cond_false, Bool.cond_true, <;>, cases, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*bif with !c.*
:::

:::de
*bif mit !c.*
:::
:::solution
```
cases c
rw [Bool.not_false, Bool.cond_true, Bool.cond_false]
rw [Bool.not_true, Bool.cond_false, Bool.cond_true]
```
:::
:::solution
```
cases c <;> rfl
```
:::
::::

:::::leanonly (proof := "(b : Bool) : (b == b) = ⟦true ‖ true, false, b⟧ ∧ (b == true) = ⟦b ‖ b, !b, true⟧ ∧ (true == b) = ⟦b ‖ b, !b, true⟧ ∧ (false == b) = ⟦!b ‖ !b, b, false⟧ ∧ (b == false) = ⟦!b ‖ !b, b, false⟧") (lemma := "beq_self_eq_true, beq_true, Bool.true_beq, Bool.false_beq, beq_false") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "<;>, cases, constructor, decide, rfl")
::::hint (anchor := "word:b == b")
:::en
`a == b` compares `a` and `b` and gives `true` or `false`: a `Bool`, which can be computed.
`a = b` is a statement (a `Prop`), which is proved.
:::

:::de
`a == b` vergleicht `a` und `b` und liefert `true` oder `false`: ein `Bool`, das man ausrechnen
kann. `a = b` ist eine Aussage (ein `Prop`), die man beweist.
:::
::::

:::en
*Tests.*
:::

:::de
*Tests.*
:::

:::solution
```
constructor
cases b <;> rfl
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
*A sum over Bool.*
:::

:::de
*Eine Summe über Bool.*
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

:::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : f (f (f b)) = ⟦f b ‖ b, f b, f (f b)⟧") (lemma := "Bool.apply_apply_apply") (new := "revert") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "<;>, cases, decide, revert")
::::hint (anchor := "word:f : Bool → Bool")
:::en
`f : Bool → Bool` is a function from `Bool` to `Bool`. `f b` applies it to `b`, without brackets;
`f (f b)` needs them, to group.
:::

:::de
`f : Bool → Bool` ist eine Funktion von `Bool` nach `Bool`. `f b` wendet sie auf `b` an, ohne
Klammern; `f (f b)` braucht sie, zum Gruppieren.
:::
::::

::::hint (anchor := "item:revert")
:::en
`revert x` takes the variable `x` back into the statement: from `x : Bool` and `⊢ P x` it makes
`⊢ ∀ x, P x`. After `revert x`, `x` is no longer a free variable, and `decide` might work.
:::

:::de
`revert x` nimmt die Variable `x` zurück in die Aussage: Aus `x : Bool` und `⊢ P x` macht es
`⊢ ∀ x, P x`. Nach `revert x` ist `x` keine freie Variable mehr, und `decide` kann funktionieren.
:::
::::

:::en
*Three times.*
:::

:::de
*Dreimal.*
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
:::::

::::quiz (tactic := "revert f b; decide") (statements := "(f : Bool → Bool) (b : Bool) : f (f b) = b ;; (f : Bool → Bool) (b : Bool) : f (f (f (f b))) = f (f b) ;; (f : Bool → Bool) (b : Bool) : f (f b) = f b ;; (f : Bool → Bool) (b : Bool) : (f b && !f b) = false ;; (f : Bool → Bool) (b : Bool) : (f b || f (!b)) = true") (answer := "2, 4") (context := "Lean/WorldBool.lean") (group := "bool")
:::hint (anchor := "none")
:::

::::

::::quiz (tactic := "cases x <;> rfl") (statements := "(x : Bool) : (x && x) = x ;; (x : Bool) : x = true ;; (x : Bool) : (x || !x) = true ;; (x y : Bool) : (x && y) = (y && x) ;; (x : Bool) : (!x) = x ;; (x : Bool) : (true && x) = x") (answer := "1, 3, 6")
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

:::::circuit (inputs := "x y") (gates := "and, or, not") (table := "0110") (goal := "x ^^ y") (proof := "(x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y)") (play := "a=or; b=and; c=not; d=and; x>a.0; y>a.1; x>b.0; y>b.1; b>c.0; a>d.0; c>d.1; d>out") (uses := "Bool.false_or, Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_and, Bool.not_true, <;>, cases, rfl, rw")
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

::::hint (anchor := "word:^^")
:::en
`^^` is *xor*: `x ^^ y` is `true` when exactly one of `x` and `y` is `true`.
:::

:::de
`^^` ist *xor*: `x ^^ y` ist `true`, wenn genau eines von `x` und `y` `true` ist.
:::
::::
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
:::::
