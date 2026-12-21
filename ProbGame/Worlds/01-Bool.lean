import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Bool" =>

%%%
htmlSplit := .never
file := "Bool"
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
Now in Lean, but we need to explain a few basics. In general, read `a : b` as `a` is a term of type `b`, e.g. read `x : Bool` as `x` is a Boolean variable. The type can also be a proposition, in the target this is `x = x`. Here, `(x : Bool)` is called the context (i.e. the assumptions of the statement). For the name of such a statement, there is `example`, which comes without an explicit name, and `theorem`, which has a name.
:::

:::de
Jetzt in Lean, dafür brauchen wir ein paar Grundlagen. Allgemein liest man `a : b` als: `a` ist ein Term vom Typ `b`; `x : Bool` etwa heißt: `x` ist eine boolesche Variable. Der Typ kann auch eine Aussage sein, im Ziel ist das `x = x`. Hier heißt `(x : Bool)` der Kontext (also die Annahmen der Aussage). Für den Namen einer solchen Aussage gibt es `example`, das ohne ausdrücklichen Namen auskommt, und `theorem`, das einen Namen hat.
:::
::::

::::hint (anchor := "goal")
:::en
The goal, i.e. the statement you want to prove, always comes after the turnstile (the `⊢`). Above it, we have the context, consisting of all assumptions. In the proof, you provide steps (tactics), which are read by Lean, and change context and goal. Lean checks every line and shows the new goal, until none is left.
:::

:::de
Das Ziel, also die Aussage, die du beweisen willst, steht immer nach dem Drehkreuz (dem `⊢`). Darüber steht der Kontext, also alle Annahmen. Im Beweis gibst du Schritte (Taktiken) an, die Lean liest und die Kontext und Ziel verändern. Lean prüft jede Zeile und zeigt das neue Ziel, bis keins mehr übrig ist.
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
Tap a game piece or drag it onto the board to use it!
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
`fun | true => false | false => true`. (In mathematical terms, this is a function `f : Bool → Bool` such that `true ↦ false` and `false ↦ true`.)
:::

:::de
*Gleich* heißt hier: *gleich nach Reduktion*. `not` (hier abgekürzt `!`) ist definiert als die
Funktion `fun | true => false | false => true`. (Mathematisch ist das eine Funktion `f : Bool → Bool` mit `true ↦ false` und `false ↦ true`.)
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

:::::circuit (height := "500") (inputs := "x") (gates := "not, or, and") (table := "11") (goal := "true") (shape := "x || !x") (proof := "(x : Bool) : (x || !x) = true") (lemma := "Bool.or_not_self") (play := "a=not; b=or; x>a.0; x>b.0; a>b.1; b>out") (uses := "Bool.not_false, Bool.not_true, Bool.not_not, cases, rfl, rw")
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
`||` is the Boolean *or*.
:::

:::de
`||` ist das boolesche *oder*.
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

:::::leanonly (proof := "(a b : Bool) : (bif true then a else b) = ⟦a ‖ a, b, true, false⟧ ∧ (bif false then a else b) = ⟦b ‖ a, b, true, false⟧") (lemma := "Bool.cond_true, Bool.cond_false") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.or_not_self, Bool.not_not, Bool.not_true, Bool.not_false, cases, constructor, rfl")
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

:::::circuit (height := "500") (inputs := "x") (gates := "not, or, and") (table := "01") (goal := "x") (start := "a=and; a>out") (shape := "x && x") (proof := "(x : Bool) : (x && x) = x") (lemma := "Bool.and_self") (play := "x>a.0; x>a.1") (new := "<;>") (uses := "Bool.cond_true, Bool.cond_false, Bool.or_not_self, Bool.not_not, Bool.not_true, Bool.not_false, <;>, cases, rfl")
::::hint (anchor := "none")
::::
::::hint (anchor := "word:&&")
:::en
`&&` is Boolean *and*.
:::

:::de
`&&` ist das boolesche *und*.
:::
::::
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

:::::circuit (height := "500") (inputs := "x") (gates := "not, or, and") (table := "00") (goal := "false") (start := "b=and; b>out") (shape := "x && !x") (proof := "(x : Bool) : (x && !x) = false") (lemma := "Bool.and_not_self") (play := "a=not; x>a.0; x>b.0; a>b.1") (uses := "Bool.not_false, Bool.not_true, Bool.or_not_self, Bool.not_not, Bool.and_self, Bool.cond_true, Bool.cond_false, <;>, cases, rfl, rw")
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

:::::leanonly (proof := "(x : Bool) : (true && x) = ⟦x ‖ x, true, false⟧ ∧ (false && x) = ⟦false ‖ false, true, x⟧ ∧ (true || x) = ⟦true ‖ true, false, x⟧ ∧ (false || x) = ⟦x ‖ x, true, false⟧") (lemma := "Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or") (context := "Lean/WorldBool.lean") (group := "bool") (new := "decide") (uses := "Bool.and_not_self, Bool.and_self, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false, Bool.not_not, Bool.or_not_self, <;>, cases, constructor, decide, rfl")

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

::::leanonly (proof := "(c a : Bool) : (bif c then a else a) = ⟦a ‖ a, c, true, false⟧") (lemma := "Bool.cond_self") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.cond_false, Bool.cond_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.not_true, Bool.not_false, Bool.not_not, Bool.or_not_self, Bool.and_self, Bool.and_not_self, <;>, cases, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*Both branches the same.* The name is Lean's: `self` means the same term twice, here `a` in both branches, as in `ite_self` (the same for `if`) or `and_self` (`(a && a) = a`).
:::

:::de
*Beide Zweige gleich.* Der Name ist der von Lean: `self` heißt zweimal derselbe Term, hier `a` in beiden Zweigen, wie bei `ite_self` (dasselbe für `if`) oder `and_self` (`(a && a) = a`).
:::

:::solution
```
cases c
rw [Bool.cond_false]
rw [Bool.cond_true]
```
:::
:::solution
```
cases c <;> rfl
```
:::
::::

::::leanonly (proof := "(c a b : Bool) : (bif !c then a else b) = ⟦bif c then b else a ‖ bif c then b else a, bif c then a else b, bif !c then b else a, a⟧") (lemma := "Bool.cond_not") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.not_false, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.and_not_self, Bool.or_not_self, Bool.not_not, Bool.cond_self, Bool.and_self, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, <;>, cases, rfl, rw")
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

:::::leanonly (proof := "(b : Bool) : (b == b) = ⟦true ‖ true, false, b⟧ ∧ (b == true) = ⟦b ‖ b, !b, true⟧ ∧ (true == b) = ⟦b ‖ b, !b, true⟧ ∧ (false == b) = ⟦!b ‖ !b, b, false⟧ ∧ (b == false) = ⟦!b ‖ !b, b, false⟧") (lemma := "beq_self_eq_true, beq_true, Bool.true_beq, Bool.false_beq, beq_false") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Bool.cond_not, Bool.cond_self, Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false, Bool.not_not, Bool.or_not_self, Bool.cond_true, Bool.cond_false, Bool.and_self, Bool.and_not_self, Bool.true_or, Bool.false_or, <;>, cases, constructor, decide, rfl")
:::hint (anchor := "none")
:::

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

:::::leanonly (proof := "(x y : ℕ) : ∑ a, (bif a then x else y) = x + y") (new := "Fintype.sum_bool") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Bool.cond_not, Bool.cond_self, beq_self_eq_true, beq_true, Bool.not_true, Bool.not_false, Bool.not_not, Bool.or_not_self, Bool.and_self, Bool.and_not_self, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.true_beq, Bool.false_beq, beq_false, rw, -rfl")
::::hint (anchor := "item:Fintype.sum_bool")
:::en
Occasionally, we provide new results without showing them. They appear as white boxes in your inventory.
:::

:::de
Gelegentlich stellen wir neue Resultate bereit, ohne sie zu zeigen. Sie erscheinen als weiße Kästen in deinem Inventar.
:::
::::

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
:::::

:::::leanonly (proof := "(f : Bool → Bool) (b : Bool) : f (f (f b)) = ⟦f b ‖ b, f b, f (f b)⟧") (lemma := "Bool.apply_apply_apply") (new := "revert") (context := "Lean/WorldBool.lean") (group := "bool") (uses := "beq_self_eq_true, beq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false, Bool.not_not, Bool.or_not_self, Bool.cond_true, Bool.cond_false, Bool.and_self, Bool.and_not_self, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.cond_self, Bool.cond_not, beq_false, <;>, cases, decide, revert")
::::hint (anchor := "word:f : Bool → Bool")
:::en
`f : Bool → Bool` is a function from `Bool` to `Bool`. Lean leaves out many brackets: `f b` is
$`f(b)`. Brackets only group: `f (f b)` is $`f(f(b))`.
:::

:::de
`f : Bool → Bool` ist eine Funktion von `Bool` nach `Bool`. Lean lässt viele Klammern weg: `f b`
ist $`f(b)`. Klammern gruppieren nur: `f (f b)` ist $`f(f(b))`.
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

::::circuit (inputs := "x y") (gates := "not, or") (table := "1110") (goal := "!(x && y)") (shape := "!x || !y") (proof := "(x y : Bool) : (!(x && y)) = (!x || !y)") (lemma := "Bool.not_and") (play := "a=not; b=not; c=or; x>a.0; y>b.0; a>c.0; b>c.1; c>out") (uses := "Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_true, Bool.false_or, Bool.and_not_self, Bool.and_self, Bool.or_not_self, Bool.not_not, Bool.cond_true, Bool.cond_false, Bool.cond_self, Bool.cond_not, beq_self_eq_true, beq_true, Bool.true_beq, Bool.false_beq, beq_false, Bool.apply_apply_apply, <;>, cases, decide, revert, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*De Morgan.*
:::

:::de
*De Morgan.*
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
:::solution
```
revert x y
decide
```
:::
::::

:::::circuit (inputs := "x y") (gates := "and, or, not") (table := "0110") (goal := "x ^^ y") (proof := "(x y : Bool) : ((x || y) && !(x && y)) = (x ^^ y)") (play := "a=or; b=and; c=not; d=and; x>a.0; y>a.1; x>b.0; y>b.1; b>c.0; a>d.0; c>d.1; d>out") (uses := "Bool.false_or, Bool.false_and, Bool.not_false, Bool.true_or, Bool.true_and, Bool.not_and, Bool.not_true, Bool.and_not_self, Bool.and_self, Bool.or_not_self, Bool.not_not, Bool.cond_true, Bool.cond_false, Bool.cond_self, Bool.cond_not, beq_self_eq_true, beq_true, Bool.true_beq, Bool.false_beq, beq_false, Bool.apply_apply_apply, <;>, cases, decide, revert, rfl, rw")
:::hint (anchor := "none")
:::

:::en
*Exactly one.*
:::

:::de
*Genau eines.*
:::

::::hint (anchor := "word:^^")
:::en
`^^` is Boolean *xor*: `x ^^ y` is `true` when exactly one of `x` and `y` is `true`.
:::

:::de
`^^` ist das boolesche *xor*: `x ^^ y` ist `true`, wenn genau eines von `x` und `y` `true` ist.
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
:::solution
```
revert x y
decide
```
:::
:::::
