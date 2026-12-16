import VersoManual
import ProbGame.Level

open Verso.Genre Manual
open ProbGame

#doc (Manual) "Lexicon" =>

%%%
htmlSplit := .never
number := false
%%%

:::en
Everything the game offers, in one place: the building blocks of the circuits, and the tactics,
rules and lemmas of the proofs, each with what it does. The same texts are in the tips of the levels
that bring them.
:::

:::de
Alles, was das Spiel anbietet, an einem Ort: die Bausteine der Schaltpläne und die Taktiken, Regeln
und Lemmas der Beweise, jeweils mit dem, was sie tun. Dieselben Texte stehen in den Tipps der Level,
die sie bringen.
:::

:::en
*Basic notions of Lean*, as the game uses them:

- `a : b` — `a` is a term of type `b`: `x : Bool`, `p : ℝ`, `P : Measure Bool`.
- A statement, `example (x : Bool) : x = x`: before the last `:` the variables and assumptions,
  after it the claim. `theorem name …` gives it a name, to be used later (your inventory).
- The goal: above `⊢` what you have, below it what is to be shown. A tactic is one step, one per
  line; Lean checks each line and shows the new goal, until none is left.
- Proofs are terms too: `h : P {true} = p` is a proof of `P {true} = p` with the name `h`, used like
  a rule (`rw [h]`, `exact h`).
- Applying a function needs no brackets: `f x`, `Ber p`, `P {true}`; `f true {true}` is
  `(f true) {true}`. Brackets only group: `Ber (σ p)`.
- Three kinds of brackets: `( )` arguments you give, `{ }` arguments Lean finds itself, `[ ]`
  assumptions Lean looks up, `[IsProbabilityMeasure P]`. But `{true}` in `P {true}` is a set, the
  set with the one point `true`.
- `→` for functions, `Bool → Bool`, and for *then*, `A → B`: the same arrow; `apply` with a rule
  `A → B` turns the goal `B` into `A`.
- `fun x => e` is a function; `x` in it is a bound name: `fun x => !x` and `fun y => !y` are the same.
- The dot: `P.map f` is `Measure.map f P`.
- `=` is a statement (a `Prop`), proved; `==` computes a `Bool`. Likewise `if` and `bif`.
- `rfl`: both sides are the same, after computing.
- `rw [h]` rewrites from left to right, `rw [← h]` the other way; a rule with arguments, such as
  `mass_total P`, is applied to something definite; `?b` is a place holder to be filled.
- Number types: `p : I` is a number in $`[0, 1]`, `↑p` the same `p` in `ℝ≥0∞`; `1` is another
  object in each type.
- Names: an assumption in `[ ]` without a name shows as `inst✝`; in this game each has a name, as
  `hP : IsProbabilityMeasure P`. `Bool.not_not` is the name `not_not` in the namespace `Bool`.
- A line Lean does not take: the message says why, e.g. *unsolved goals* (something is left to
  show) or *did not find pattern* (`rw` found nothing to rewrite).
- `A ∧ B` (*and*): `constructor` makes two goals. `A ↔ B` (*exactly when*): `rw` rewrites with it.
  `∀ x, P x` (*for all*): `revert x` makes it out of `x` and `P x`.
- `do_draw let x ← P; κ x`: draw `x` from `P`, then go on with `κ x`; `x` is the name of one draw.
:::

:::de
*Grundbegriffe von Lean*, wie das Spiel sie benutzt:

- `a : b` — `a` ist ein Term vom Typ `b`: `x : Bool`, `p : ℝ`, `P : Measure Bool`.
- Eine Aussage, `example (x : Bool) : x = x`: vor dem letzten `:` die Variablen und Annahmen,
  danach die Behauptung. `theorem name …` gibt ihr einen Namen, zum späteren Gebrauch (dein
  Inventar).
- Das Ziel: über `⊢` steht, was du hast, darunter, was zu zeigen ist. Eine Taktik ist ein Schritt,
  einer pro Zeile; Lean prüft jede Zeile und zeigt das neue Ziel, bis keins mehr übrig ist.
- Auch Beweise sind Terme: `h : P {true} = p` ist ein Beweis von `P {true} = p` mit dem Namen `h`,
  benutzt wie eine Regel (`rw [h]`, `exact h`).
- Anwenden braucht keine Klammern: `f x`, `Ber p`, `P {true}`; `f true {true}` ist
  `(f true) {true}`. Klammern gruppieren nur: `Ber (σ p)`.
- Drei Arten von Klammern: `( )` Argumente, die du angibst, `{ }` Argumente, die Lean selbst findet,
  `[ ]` Annahmen, die Lean nachschlägt, `[IsProbabilityMeasure P]`. Aber `{true}` in `P {true}` ist
  eine Menge, die Menge mit dem einen Punkt `true`.
- `→` für Funktionen, `Bool → Bool`, und für *dann*, `A → B`: derselbe Pfeil; `apply` mit einer
  Regel `A → B` macht aus dem Ziel `B` das Ziel `A`.
- `fun x => e` ist eine Funktion; `x` darin ist ein gebundener Name: `fun x => !x` und
  `fun y => !y` sind dieselbe.
- Der Punkt: `P.map f` ist `Measure.map f P`.
- `=` ist eine Aussage (ein `Prop`), die man beweist; `==` rechnet ein `Bool` aus. Ebenso `if` und
  `bif`.
- `rfl`: beide Seiten sind gleich, nach dem Ausrechnen.
- `rw [h]` schreibt von links nach rechts um, `rw [← h]` andersherum; eine Regel mit Argumenten, etwa
  `mass_total P`, wird auf etwas Bestimmtes angewandt; `?b` ist ein Platzhalter, den man füllt.
- Zahltypen: `p : I` ist eine Zahl in $`[0, 1]`, `↑p` dasselbe `p` in `ℝ≥0∞`; `1` ist in jedem Typ
  ein anderes Objekt.
- Namen: Eine Annahme in `[ ]` ohne Namen erscheint als `inst✝`; in diesem Spiel hat jede einen
  Namen, etwa `hP : IsProbabilityMeasure P`. `Bool.not_not` ist der Name `not_not` im Namensraum `Bool`.
- Eine Zeile, die Lean nicht annimmt: Die Meldung sagt, warum, etwa *unsolved goals* (es bleibt
  etwas zu zeigen) oder *did not find pattern* (`rw` fand nichts zum Umschreiben).
- `A ∧ B` (*und*): `constructor` macht zwei Ziele. `A ↔ B` (*genau dann, wenn*): `rw` schreibt
  damit um. `∀ x, P x` (*für alle*): `revert x` macht es aus `x` und `P x`.
- `do_draw let x ← P; κ x`: Ziehe `x` aus `P`, dann geht es mit `κ x` weiter; `x` ist der Name
  einer Ziehung.
:::

::::lexicon
::::

:::en
*All texts of the game*, world by world: the intro of each world, the text of each level and its tips. To search in (Ctrl+F).
:::

:::de
*Alle Texte des Spiels*, Welt für Welt: die Einführung jeder Welt, der Text jedes Levels und seine Tipps. Zum Durchsuchen (Strg+F).
:::

:::en
*World Bool*
:::

:::de
*Welt Bool*
:::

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

:::en
*Level 1.* *A wire.*
:::

:::de
*Level 1.* *Ein Draht.*
:::

:::en
- This is the game piece. `F` is for `false`, `T` is for `true`, `?` is for either of them. Connect
  the input `x` to the game piece such that *Target* and *Output* match.
:::

:::de
- Das ist der Spielstein. `F` steht für `false`, `T` für `true`, `?` für eins von beiden. Verbinde
  den Eingang `x` so mit dem Spielstein, dass *Ziel* und *Ausgang* übereinstimmen.
:::

:::en
- Now in Lean, but we need to explain a few basics. In general, read `a : b` as `a` is a term of type `b`, e.g. read `x : Bool` as `x` is a Boolean variable. The type can also be a proposition, in the target this is `x = x`. Here, `(x : Bool)` is called the context (i.e. the assumptions of the statement). For the name of such a statement, there is `example`, which comes without an explicit name, and `theorem`, which has a name.
:::

:::de
- Jetzt in Lean, dafür brauchen wir ein paar Grundlagen. Allgemein liest man `a : b` als: `a` ist ein Term vom Typ `b`; `x : Bool` etwa heißt: `x` ist eine boolesche Variable. Der Typ kann auch eine Aussage sein, im Ziel ist das `x = x`. Hier heißt `(x : Bool)` der Kontext (also die Annahmen der Aussage). Für den Namen einer solchen Aussage gibt es `example`, das ohne ausdrücklichen Namen auskommt, und `theorem`, das einen Namen hat.
:::

:::en
- The goal, i.e. the statement you want to prove, always comes after the turnstile (the `⊢`). Above it, we have the context, consisting of all assumptions. In the proof, you provide steps (tactics), which are read by Lean, and change context and goal. Lean checks every line and shows the new goal, until none is left.
:::

:::de
- Das Ziel, also die Aussage, die du beweisen willst, steht immer nach dem Drehkreuz (dem `⊢`). Darüber steht der Kontext, also alle Annahmen. Im Beweis gibst du Schritte (Taktiken) an, die Lean liest und die Kontext und Ziel verändern. Lean prüft jede Zeile und zeigt das neue Ziel, bis keins mehr übrig ist.
:::

:::en
*Level 2.* *Not.*
:::

:::de
*Level 2.* *Nicht.*
:::

:::en
- Click on a game piece or drag it in order to use it!
:::

:::de
- Tippe einen Spielstein an oder zieh ihn aufs Spielfeld, um ihn zu benutzen!
:::

:::en
- `A ∧ B` is the statement *`A` and `B`*. `constructor` has made two new goals out of one: first
  `(!true) = false`, then `(!false) = true`. Prove them one after the other.
:::

:::de
- `A ∧ B` ist die Aussage *`A` und `B`*. `constructor` hat aus einem Ziel zwei neue gemacht: erst
  `(!true) = false`, dann `(!false) = true`. Beweise sie nacheinander.
:::

:::en
- *Equal* means here: *equal after reduction*. `not` (abbreviated `!` here) is defined as the function
  `fun | true => false | false => true`. (In mathematical terms, this is a function `f : Bool → Bool` such that `true ↦ false` and `false ↦ true`.)
:::

:::de
- *Gleich* heißt hier: *gleich nach Reduktion*. `not` (hier abgekürzt `!`) ist definiert als die
  Funktion `fun | true => false | false => true`. (Mathematisch ist das eine Funktion `f : Bool → Bool` mit `true ↦ false` und `false ↦ true`.)
:::

:::en
*Level 3.* *Flipped twice.* One `not` is already on the board and stays there. Add a second one, so that the output is the input again.
:::

:::de
*Level 3.* *Zweimal umgedreht.* Ein `nicht` liegt schon auf dem Spielfeld und bleibt dort. Füge ein zweites hinzu, sodass der Ausgang wieder der Eingang ist.
:::

:::en
- `rw [h]` rewrites the goal with a theorem `h : a = b`: every `a` becomes `b`.
:::

:::de
- `rw [h]` schreibt das Ziel mit einem Satz `h : a = b` um: Jedes `a` wird zu `b`.
:::

:::en
- `rfl` can only unfold definitions if no variables (`x` here) are involved. `cases x` makes Lean
  distinguish the two cases, `x = false` and `x = true`.
:::

:::de
- `rfl` kann Definitionen nur auflösen, wenn keine Variablen (hier `x`) beteiligt sind. `cases x` lässt
  Lean die zwei Fälle unterscheiden, `x = false` und `x = true`.
:::

:::en
- Again two goals: in the first `x` is `false`, in the second `true`.
:::

:::de
- Wieder zwei Ziele: Im ersten ist `x` gleich `false`, im zweiten `true`.
:::

:::en
*Level 4.* *Always true, without always true.*
:::

:::de
*Level 4.* *Immer true, ohne immer true.*
:::

:::en
- `||` is the Boolean *or*.
:::

:::de
- `||` ist das boolesche *oder*.
:::

:::en
*Level 5.* *bif with true and with false.*
:::

:::de
*Level 5.* *bif mit true und mit false.*
:::

:::en
- `bif` is Lean's *Boolean if*: `bif c then a else b` is if-then-else with a condition `c : Bool`.
:::

:::de
- `bif` ist Leans *Boolean if*: `bif c then a else b` ist Wenn-dann-sonst mit einer Bedingung
  `c : Bool`.
:::

:::en
*Level 6.* *Twice the same.* `x` and `x`: the `and` is in place, wire `x` into both its inputs.
:::

:::de
*Level 6.* *Zweimal dasselbe.* `x` und `x`: Das `und` steht schon, verdrahte `x` in seine beiden Eingänge.
:::

:::en
- `&&` is Boolean *and*.
:::

:::de
- `&&` ist das boolesche *und*.
:::

:::en
- `t₁ <;> t₂` runs `t₂` on every goal that `t₁` leaves.
:::

:::de
- `t₁ <;> t₂` führt `t₂` auf jedem Ziel aus, das `t₁` übrig lässt.
:::

:::en
*Level 7.* *Never both.* Always `false`, without always `false`: `x` and its opposite. The `and` at the output
is already on the board and stays there.
:::

:::de
*Level 7.* *Nie beides.* Immer `false`, ohne immer `false`: `x` und sein Gegenteil. Das `und` am Ausgang liegt
schon auf dem Spielfeld und bleibt dort.
:::

:::en
*Level 8.* *The tables of `&&` and `||`, as rules.*
:::

:::de
*Level 8.* *Die Tabellen von `&&` und `||`, als Regeln.*
:::

:::en
*Level 9.*
:::

:::de
*Level 9.*
:::

:::en
*Level 10.* *bif with !c.*
:::

:::de
*Level 10.* *bif mit !c.*
:::

:::en
*Level 11.* *Tests.*
:::

:::de
*Level 11.* *Tests.*
:::

:::en
*Level 12.* *A sum over Bool.*
:::

:::de
*Level 12.* *Eine Summe über Bool.*
:::

:::en
- Occasionally, we provide new results without showing them. They appear as white boxes in your inventory.
:::

:::de
- Gelegentlich stellen wir neue Resultate bereit, ohne sie zu zeigen. Sie erscheinen als weiße Kästen in deinem Inventar.
:::

:::en
*Level 13.* *Three times.*
:::

:::de
*Level 13.* *Dreimal.*
:::

:::en
- `f : Bool → Bool` is a function from `Bool` to `Bool`. Lean leaves out many brackets: `f b` is
  $`f(b)`. Brackets only group: `f (f b)` is $`f(f(b))`.
:::

:::de
- `f : Bool → Bool` ist eine Funktion von `Bool` nach `Bool`. Lean lässt viele Klammern weg: `f b`
  ist $`f(b)`. Klammern gruppieren nur: `f (f b)` ist $`f(f(b))`.
:::

:::en
- `revert x` takes the variable `x` back into the statement: from `x : Bool` and `⊢ P x` it makes
  `⊢ ∀ x, P x`. After `revert x`, `x` is no longer a free variable, and `decide` might work.
:::

:::de
- `revert x` nimmt die Variable `x` zurück in die Aussage: Aus `x : Bool` und `⊢ P x` macht es
  `⊢ ∀ x, P x`. Nach `revert x` ist `x` keine freie Variable mehr, und `decide` kann funktionieren.
:::

:::en
*Level 14.*
:::

:::de
*Level 14.*
:::

:::en
*Level 15.*
:::

:::de
*Level 15.*
:::

:::en
*Level 16.*
:::

:::de
*Level 16.*
:::

:::en
*Level 17.*
:::

:::de
*Level 17.*
:::

:::en
- `^^` is Boolean *xor*: `x ^^ y` is `true` when exactly one of `x` and `y` is `true`.
:::

:::de
- `^^` ist das boolesche *xor*: `x ^^ y` ist `true`, wenn genau eines von `x` und `y` `true` ist.
:::

:::en
*World ℝ≥0∞*
:::

:::de
*Welt ℝ≥0∞*
:::

:::en
Measures in Lean take values in $`[0, \infty]` ≡ `ℝ≥0∞`. This has the advantage that summability in
`ℝ≥0∞` always holds, and (non-probability) measures must allow for $`\infty` anyway. This has the disadvantage that concrete calculations do not happen in the field
$`\mathbb{R}`. In particular, $`a - b = 0` if $`b > a`, by definition. We will learn how to deal
with this in this world. In Lean:
:::

:::de
Maße nehmen in Lean Werte in $`[0, \infty]` ≡ `ℝ≥0∞` an. Das hat den Vorteil, dass Summierbarkeit in
`ℝ≥0∞` immer gilt, und (Nicht-Wahrscheinlichkeits-)Maße müssen $`\infty` ohnehin zulassen. Das hat den Nachteil, dass konkrete Rechnungen nicht im Körper $`\mathbb{R}`
stattfinden. Insbesondere ist $`a - b = 0` für $`b > a`, per Definition. Wie man damit umgeht,
lernen wir in dieser Welt. In Lean:
:::

```
-- written ℝ≥0: the real numbers r with 0 ≤ r
def NNReal := { r : ℝ // 0 ≤ r }
-- written ℝ≥0∞: [0, ∞), and ∞ on top
def ENNReal := WithTop ℝ≥0
```

:::en
*Level 1.* *Adding.*
:::

:::de
*Level 1.* *Addieren.*
:::

:::en
*Level 2.* *Zero on the right.*
:::

:::de
*Level 2.* *Null rechts.*
:::

:::en
- You have `zero_add : 0 + a = a`, with the zero on the left. Here it stands on
  the right.
:::

:::de
- Du hast `zero_add : 0 + a = a`, mit der Null links. Hier steht sie rechts.
:::

:::en
*Level 3.*
:::

:::de
*Level 3.*
:::

:::en
- For Lean, `a + b + c` is `(a + b) + c`.
:::

:::de
- Für Lean ist `a + b + c` dasselbe wie `(a + b) + c`.
:::

:::en
- New: `←`. `rw [← h]` rewrites from right to left: it puts the left side of `h` where its right side
  stands. Tap `←`, or type `\l`.
:::

:::de
- Neu: `←`. `rw [← h]` schreibt von rechts nach links um: Es setzt die linke Seite von `h` dorthin, wo
  ihre rechte steht. Tippe `←` an, oder tippe `\l`.
:::

:::en
*Level 4.*
:::

:::de
*Level 4.*
:::

:::en
- `rw [add_comm]` turns round the *first* sum it finds, reading from the left, and then every copy of
  exactly that sum. In `a + (b + c)` that is the whole left side, not `b + c`; for the inner sum, give
  the rule its blanks: `rw [add_comm b c]`.
:::

:::de
- `rw [add_comm]` dreht die *erste* Summe um, die es von links gelesen findet, und dann jede Kopie genau
  dieser Summe. In `a + (b + c)` ist das die ganze linke Seite, nicht `b + c`; für die innere Summe gib
  der Regel ihre Leerstellen: `rw [add_comm b c]`.
:::

:::en
*Level 5.*
:::

:::de
*Level 5.*
:::

:::en
*Level 6.* *Multiplying out.*
:::

:::de
*Level 6.* *Ausmultiplizieren.*
:::

:::en
- Recall that `add_mul : (a + b) * c = a * c + b * c` and
  `mul_add : a * (b + c) = a * b + a * c`.
:::

:::de
- Erinnere dich: `add_mul : (a + b) * c = a * c + b * c` und
  `mul_add : a * (b + c) = a * b + a * c`.
:::

:::en
*Level 7.* *Subtracting masses.*
:::

:::de
*Level 7.* *Massen abziehen.*
:::

:::en
- In Lean, masses are numbers in `ℝ≥0∞ = [0, ∞]` (`ENNReal`). Adding is as
  usual, with `a + ∞ = ∞`. But `a - b : ℝ≥0∞` cannot be negative: `a - b = 0` when `b > a`. And with
  `∞`: `∞ - b = ∞` for a finite `b`, `a - ∞ = 0`, in particular `∞ - ∞ = 0`.
:::

:::de
- In Lean sind Massen Zahlen in `ℝ≥0∞ = [0, ∞]` (`ENNReal`). Addieren geht wie
  gewohnt, mit `a + ∞ = ∞`. Aber `a - b : ℝ≥0∞` kann nicht negativ sein: `a - b = 0`, wenn `b > a`. Und
  mit `∞`: `∞ - b = ∞` für ein endliches `b`, `a - ∞ = 0`, insbesondere `∞ - ∞ = 0`.
:::

:::en
- This does not hold for all `a b`: try `a = ∞`.
:::

:::de
- Das gilt nicht für alle `a b`: Probier `a = ∞`.
:::

:::en
- This does not hold for all `a b`: try `b < a`.
:::

:::de
- Das gilt nicht für alle `a b`: Probier `b < a`.
:::

:::en
*Level 8.* *Taking back.*
:::

:::de
*Level 8.* *Zurücknehmen.*
:::

:::en
- An assumption with the name `h`. Proofs are terms too: `h` is a proof of `a ≠ ∞`, and you use it
  like a rule, `rw [… h]` or `exact h`.
:::

:::de
- Eine Annahme mit dem Namen `h`. Auch Beweise sind Terme: `h` ist ein Beweis von `a ≠ ∞`, und du
  benutzt ihn wie eine Regel, `rw [… h]` oder `exact h`.
:::

:::en
- `exact h`: closes a goal that is exactly `h`.
:::

:::de
- `exact h`: schließt ein Ziel, das genau `h` ist.
:::

:::en
*Level 9.* *At most.*
:::

:::de
*Level 9.* *Höchstens.*
:::

:::en
- `≤` on masses: a summand is at most the sum. New rules about `≤` and `∞` are in your inventory.
:::

:::de
- `≤` bei Massen: Ein Summand ist höchstens die Summe. Neue Regeln zu `≤` und `∞` sind in deinem Inventar.
:::

:::en
*Level 10.* *Finite.*
:::

:::de
*Level 10.* *Endlich.*
:::

:::en
- `apply` works backwards: a rule `A → B` (from `A` follows `B`) turns the goal `B` into the goal `A`;
  `→` is the same arrow as in functions. `?b` is a place holder: Lean in principle knows what you mean,
  but you have to provide a concrete value for `?b` in the next step. (Maybe it is `1`.)
:::

:::de
- `apply` arbeitet rückwärts: Eine Regel `A → B` (aus `A` folgt `B`) macht aus dem Ziel `B` das Ziel
  `A`; `→` ist derselbe Pfeil wie bei Funktionen. `?b` ist ein Platzhalter: Lean weiß im Prinzip, was du
  meinst, aber du musst im nächsten Schritt einen konkreten Wert für `?b` angeben. (Vielleicht ist es `1`.)
:::

:::en
*Level 11.* *Boss.*
:::

:::de
*Level 11.* *Endgegner.*
:::

:::en
- A rule with a condition also goes into `rw` without its argument: Lean then asks for the condition afterwards, as a goal of its own.
:::

:::de
- Eine Regel mit Bedingung geht auch ohne ihr Argument in `rw`: Dann fragt Lean die Bedingung danach ab, als eigenes Ziel.
:::

:::en
- Compute, take back, at most: the rules of this world together. What may be taken back here?
:::

:::de
- Rechnen, zurücknehmen, höchstens: die Regeln dieser Welt zusammen. Was darf man hier
  zurücknehmen?
:::

:::en
*World Discrete*
:::

:::de
*Welt Discrete*
:::

:::en
A distribution is a measure: `P : Measure α` gives every set `A` of points a mass `P A` in `ℝ≥0∞`,
such that the mass of the total space is `1`. **Masses are numbers in `ℝ≥0∞`**, and we practised
working with them in the last world. A discrete distribution is fixed by its masses at the points:
`Discrete w` has mass `w a` at each point `a`.

Note the important distinction (between set and type theory): the set consisting of all terms of
type `α` is called `Set.univ : Set α` (and not `α` itself). In Lean (Mathlib):
:::

:::de
Eine Verteilung ist ein Maß: `P : Measure α` gibt jeder Menge `A` von Punkten eine Masse `P A` in
`ℝ≥0∞`, so dass der ganze Raum die Masse `1` hat. **Massen sind Zahlen in `ℝ≥0∞`**, und mit ihnen
zu rechnen haben wir in der letzten Welt geübt. Eine diskrete Verteilung ist durch ihre Massen an
den Punkten festgelegt: `Discrete w` hat die Masse `w a` an jedem Punkt `a`.

Beachte den wichtigen Unterschied (zwischen Mengen- und Typentheorie): Die Menge aller Terme vom
Typ `α` heißt `Set.univ : Set α` (und nicht `α` selbst). In Lean (Mathlib):
:::

```
-- for P : Measure α
IsProbabilityMeasure P ↔ P (Set.univ : Set α) = 1

/-- The discrete measure with the masses `w`: mass `w a` at each
point `a` (Mathlib: `discreteMeasure w id`). -/
def Discrete (w : α → ℝ≥0∞) : Measure α :=
  ∑' a, w a • dirac a

IsProbabilityMeasure (Discrete w) ↔ ∑' a, w a = 1
```

:::en
*Level 1.* *What a distribution is.*
:::

:::de
*Level 1.* *Was eine Verteilung ist.*
:::

:::en
- `P : Measure Bool` is a distribution on `Bool`: a mass in $`[0, \infty]` at each point,
  `P {true}` and `P {false}`.
:::

:::de
- `P : Measure Bool` ist eine Verteilung auf `Bool`: eine Masse in $`[0, \infty]` an jedem
  Punkt, `P {true}` und `P {false}`.
:::

:::en
- `P {true}` is `P` applied to `{true}`: applying needs no brackets. Here `{true}` is a set, the set
  with the one point `true`.
:::

:::de
- `P {true}` ist `P` angewandt auf `{true}`: Anwenden braucht keine Klammern. Hier ist `{true}` eine
  Menge, die Menge mit dem einen Punkt `true`.
:::

:::en
- Square brackets `[ ]` hold an assumption that Lean looks up by itself (round ones `( )` what you
  give). In this game each of them has a name: here `hP`, and `hP` says that `P` is a distribution.
  `rw [ … ] at hP` rewrites `hP` instead of the goal.
:::

:::de
- Eckige Klammern `[ ]` enthalten eine Annahme, die Lean selbst nachschlägt (runde `( )` das, was du
  angibst). In diesem Spiel hat jede einen Namen: Hier heißt sie `hP`, und `hP` sagt, dass `P` eine
  Verteilung ist. `rw [ … ] at hP` schreibt `hP` um statt des Ziels.
:::

:::en
- `A ↔ B`: `A` holds exactly when `B` holds. `rw` rewrites with `↔` as with `=`.
:::

:::de
- `A ↔ B`: `A` gilt genau dann, wenn `B` gilt. `rw` schreibt mit `↔` um wie mit `=`.
:::

:::en
*Level 2.*
:::

:::de
*Level 2.*
:::

:::en
- `exact` does not turn round: `P {false} + P {true}` and `1 = …` are not the form of `mass_total`. The
  blank `_` takes any distribution, `Q` too, but one and the same at `true` and at `false`:
  `P {true} + Q {false}` is not of its form.
:::

:::de
- `exact` dreht nichts um: `P {false} + P {true}` und `1 = …` haben nicht die Form von `mass_total`. Die
  Leerstelle `_` nimmt jede Verteilung, auch `Q`, aber bei `true` und bei `false` dieselbe:
  `P {true} + Q {false}` hat nicht ihre Form.
:::

:::en
*Level 3.* *At most one.*
:::

:::de
*Level 3.* *Höchstens eins.*
:::

:::en
*Level 4.* *Finite.*
:::

:::de
*Level 4.* *Endlich.*
:::

:::en
*Level 5.* *The rest of the mass.*
:::

:::de
*Level 5.* *Der Rest der Masse.*
:::

:::en
*Level 6.* *One bar is enough.*
:::

:::de
*Level 6.* *Eine Säule reicht.*
:::

:::en
*Level 7.* *Surely `b`.*
:::

:::de
*Level 7.* *Sicher `b`.*
:::

:::en
- `dirac b` describes an experiment with a sure outcome: it always shows `b`. Its distribution,
  `dirac b : Measure Bool`, puts mass `1` on `b` and `0` on the other point.
:::

:::de
- `dirac b` beschreibt ein Experiment mit sicherem Ausgang: Es zeigt immer `b`. Seine Verteilung,
  `dirac b : Measure Bool`, legt Masse `1` auf `b` und `0` auf den anderen Punkt.
:::

:::en
- `rw [dirac_apply]` writes the mass of `dirac b` at `true` as `bif b == true then 1 else 0`.
:::

:::de
- `rw [dirac_apply]` schreibt die Masse von `dirac b` bei `true` als `bif b == true then 1 else 0`.
:::

:::en
*Level 8.* *At its point.*
:::

:::de
*Level 8.* *An ihrem Punkt.*
:::

:::en
- A point mass has mass one at its point.
:::

:::de
- Eine Punktmasse hat an ihrem Punkt die Masse eins.
:::

:::en
*Level 9.* *Where the mass goes.*
:::

:::de
*Level 9.* *Wohin die Masse geht.*
:::

:::en
- For a probability measure `P` and a map `f`, `P.map f` describes: draw a random variable `x` from
  `P` and apply `f`. The result `f x` is a random variable, and its distribution is called `P.map f`
  (the image measure). The dot is short: `P.map f` is `Measure.map f P`.
:::

:::de
- Für ein Wahrscheinlichkeitsmaß `P` und eine Abbildung `f` beschreibt `P.map f`: Ziehe eine
  Zufallsvariable `x` aus `P` und wende `f` an. Das Ergebnis `f x` ist eine Zufallsvariable, und ihre
  Verteilung heißt `P.map f` (das Bildmaß). Der Punkt kürzt ab: `P.map f` ist `Measure.map f P`.
:::

:::en
*Level 10.* *Doing nothing.*
:::

:::de
*Level 10.* *Nichts tun.*
:::

:::en
- `fun x => x` is a function: it takes `x` and gives `x`, so it leaves every point where it is. The
  `x` is a bound name: `fun y => y` is the same function.
:::

:::de
- `fun x => x` ist eine Funktion: Sie nimmt `x` und gibt `x`, lässt also jeden Punkt, wo er ist. Das
  `x` ist ein gebundener Name: `fun y => y` ist dieselbe Funktion.
:::

:::en
*Level 11.* *Turned over twice, in one move.*
:::

:::de
*Level 11.* *Zweimal umgedreht, in einem Zug.*
:::

:::en
*Level 12.* *The simplifier.*
:::

:::de
*Level 12.* *Der Simplifier.*
:::

:::en
- `simp`: the simplifier, with all rules marked simp. `simp [h]` takes your rule `h` as well.
:::

:::de
- `simp`: der Simplifier, mit allen Regeln, die simp tragen. `simp [h]` nimmt deine Regel `h` dazu.
:::

:::en
*Level 13.* *Where does the mass go?*
:::

:::de
*Level 13.* *Wohin geht die Masse?*
:::

:::en
*Level 14.* *A sure thing, moved.*
:::

:::de
*Level 14.* *Eine sichere Sache, bewegt.*
:::

:::en
*Level 15.* *Always the same.*
:::

:::de
*Level 15.* *Immer dasselbe.*
:::

:::en
*Level 16.* *Two moves are one.*
:::

:::de
*Level 16.* *Zwei Züge sind einer.*
:::

:::en
*Level 17.* *Two steps: `bind`.*
:::

:::de
*Level 17.* *Zwei Schritte: `bind`.*
:::

:::en
- *A two-step experiment.* For probability measures `P`, `κ true` and `κ false`, this describes a
  two-step experiment: first, draw a random variable from `P`. If it shows `true`, draw a second
  random variable from `κ true`; if it shows `false`, draw it from `κ false`. The result is a random
  variable, and its distribution is called `P.bind κ`, or `do_draw let x ← P; κ x`. On the board, `P`
  has mass $`p` at `true`, and the second trial waits for the first: at `T` the trial for `true`, at
  `F` the one for `false`.
:::

:::de
- *Ein zweistufiges Experiment.* Für Wahrscheinlichkeitsmaße `P`, `κ true` und `κ false` beschreibt
  das ein zweistufiges Experiment: Zuerst ziehst du eine Zufallsvariable aus `P`. Zeigt sie `true`,
  ziehst du eine zweite Zufallsvariable aus `κ true`; zeigt sie `false`, aus `κ false`. Das Ergebnis
  ist eine Zufallsvariable, und ihre Verteilung heißt `P.bind κ`, oder `do_draw let x ← P; κ x`. Auf
  dem Spielfeld hat `P` die Masse $`p` bei `true`, und der zweite Versuch wartet auf den ersten: bei
  `T` der Versuch für `true`, bei `F` der für `false`.
:::

:::en
- In Lean: picking a random `X : Bool` from `P : Measure Bool` and then picking `Y` from
  `κ X : Measure Bool` is written as `P.bind κ`, but note that this describes only the distribution
  of `Y`, not `Y` itself. In Lean, `P.bind κ` equals `do_draw let x ← P; κ x`, so the latter is a
  distribution, too. This is just another notation, but the `do_draw` notation is much easier to
  read, which is why we will use it in later levels.
:::

:::de
- In Lean: Eine zufällige `X : Bool` aus `P : Measure Bool` ziehen und dann `Y` aus
  `κ X : Measure Bool` ziehen, das schreibt man `P.bind κ`; beachte aber, dass das nur die Verteilung
  von `Y` beschreibt, nicht `Y` selbst. In Lean ist `P.bind κ` gleich `do_draw let x ← P; κ x`, also
  ist auch Letzteres eine Verteilung. Das ist nur eine andere Schreibweise, aber die
  `do_draw`-Schreibweise ist viel leichter zu lesen, darum benutzen wir sie in späteren Leveln.
:::

:::en
*Level 18.* *Two ways to true.*
:::

:::de
*Level 18.* *Zwei Wege zu true.*
:::

:::en
- A two-stage experiment: first a draw from `P`, with mass $`p` at `true`. If it
  shows `true`,
  a second trial is drawn, the one at `T`; if it shows `false`, the one at `F`. What is the
  probability that the second trial shows `true`?
:::

:::de
- Ein zweistufiges Experiment: zuerst ein Zug aus `P`, mit Masse $`p` bei `true`. Zeigt er
  `true`, wird ein zweiter Versuch gezogen, der bei `T`; zeigt er `false`, der bei `F`. Wie groß ist
  die Wahrscheinlichkeit, dass der zweite Versuch `true` zeigt?
:::

:::en
*Level 19.* *Draw and give back.*
:::

:::de
*Level 19.* *Ziehen und zurückgeben.*
:::

:::en
*Level 20.* *A move is a `do_draw` block.*
:::

:::de
*Level 20.* *Ein Zug ist ein `do_draw`-Block.*
:::

:::en
- A move `P.map f` is a `do_draw` block: draw `x` from `P`, then `f x` for sure.
:::

:::de
- Ein Zug `P.map f` ist ein `do_draw`-Block: `x` aus `P` ziehen, dann sicher `f x`.
:::

:::en
*Level 21.* *The same product twice.*
:::

:::de
*Level 21.* *Zweimal dasselbe Produkt.*
:::

:::en
*Level 22.* *A sure draw.*
:::

:::de
*Level 22.* *Eine sichere Ziehung.*
:::

:::en
- `hκ : ∀ x, IsProbabilityMeasure (κ x)` says that every `κ x` is a distribution: `bool_ext` needs that.
:::

:::de
- `hκ : ∀ x, IsProbabilityMeasure (κ x)` sagt, dass jedes `κ x` eine Verteilung ist: `bool_ext` braucht das.
:::

:::en
- Drawing from the point mass `dirac b` gives `b`, for sure: the draw can be left out.
:::

:::de
- Aus der Punktmasse `dirac b` ziehen gibt sicher `b`: Die Ziehung kann weg.
:::

:::en
*Level 23.* *A move before a draw.*
:::

:::de
*Level 23.* *Ein Zug vor dem Ziehen.*
:::

:::en
*Level 24.* *A move after a draw.*
:::

:::de
*Level 24.* *Ein Zug nach dem Ziehen.*
:::

:::en
*Level 25.* *Boss: a `do_draw` block in a `do_draw` block.* A two-stage experiment and then one stage more: that is one
three-stage experiment.
:::

:::de
*Level 25.* *Endgegner: Ein `do_draw`-Block in einem `do_draw`-Block.* Ein zweistufiges Experiment und danach noch eine Stufe: Das ist
ein dreistufiges Experiment.
:::

:::en
*World \[0, 1\]*
:::

:::de
*Welt \[0, 1\]*
:::

:::en
In the mathematical literature, probabilities are numbers in $`[0, 1]`, and Lean has its own type
for them: `unitInterval`, which we abbreviate by `I` here. For `p : I` we have `σ p := 1 - p`, again
in `I`. However, this collides with the type of the values a measure takes on a set, `ℝ≥0∞`, so we have
to be able to go from `I` to `ℝ≥0∞`, and vice versa. We will have `↑p : ℝ≥0∞` in this world
(explanation below), and in the boss you will show in two parts: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` and
`1 - (↑(σ p) : ℝ≥0∞) = ↑p`. (Note that there is `1 : ℝ≥0∞` and `1 : ℝ`, which have different
types!)

*Subtypes.* `I` is a subtype of `ℝ`: a term `p : I` is a pair `⟨x, h⟩` of a real number `x` and a
proof `h` that `x` lies in $`[0, 1]`. Lean calls the two parts `p.1 : ℝ` (also written `↑p`) and
`p.2 : ↑p ∈ Set.Icc 0 1`. To build a term of `I`, one gives both, as `σ` does below.

*Casts.* In Lean every number has a type, and `p : I` is not a mass. To compute with `p` as a mass,
Lean brings it into `ℝ≥0∞`: a *cast*, written `↑p`. Rules such as
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` carry a computation through a cast, and `push_cast` moves the
arrows inward. In Lean:
:::

:::de
In der mathematischen Literatur sind Wahrscheinlichkeiten Zahlen in $`[0, 1]`, und Lean hat dafür
einen eigenen Typ: `unitInterval`, den wir hier mit `I` abkürzen. Für `p : I` ist `σ p := 1 - p`,
wieder in `I`. Das kollidiert allerdings mit dem Typ der Werte, die ein Maß auf einer Menge annimmt, `ℝ≥0∞`. Wir
müssen also von `I` nach `ℝ≥0∞` kommen können, und umgekehrt. In dieser Welt haben wir `↑p : ℝ≥0∞`
(Erklärung unten), und im Endgegner zeigst du in zwei Teilen: `(↑p + ↑(σ p) : ℝ≥0∞) = 1` und
`1 - (↑(σ p) : ℝ≥0∞) = ↑p`. (Beachte: Es gibt `1 : ℝ≥0∞` und `1 : ℝ`, und sie haben verschiedene
Typen!)

*Subtypen.* `I` ist ein Subtyp von `ℝ`: Ein Term `p : I` ist ein Paar `⟨x, h⟩` aus einer reellen
Zahl `x` und einem Beweis `h`, dass `x` in $`[0, 1]` liegt. Lean nennt die beiden Teile `p.1 : ℝ`
(auch `↑p` geschrieben) und `p.2 : ↑p ∈ Set.Icc 0 1`. Einen Term von `I` baut man aus beiden, wie
`σ` unten.

*Casts.* In Lean hat jede Zahl einen Typ, und `p : I` ist keine Masse. Um mit `p` als Masse zu
rechnen, bringt Lean es nach `ℝ≥0∞`: ein *Cast*, geschrieben `↑p`. Regeln wie
`mass_mul : (↑(p * q) : ℝ≥0∞) = ↑p * ↑q` tragen eine Rechnung durch einen Cast, und `push_cast`
schiebt die Pfeile nach innen. In Lean:
:::

```
-- the closed interval [a, b]
def Set.Icc (a b : α) : Set α := {x | a ≤ x ∧ x ≤ b}

-- the numbers from 0 to 1, a set of real numbers
abbrev unitInterval : Set ℝ := Set.Icc 0 1
-- its name in the game
notation "I" => unitInterval
-- as a type, a subtype: I = {x : ℝ // x ∈ Set.Icc 0 1}
-- p : I is a pair ⟨p.1, p.2⟩, p.1 : ℝ, p.2 : ↑p ∈ Set.Icc 0 1
-- σ p = 1 - p
def unitInterval.symm : I → I :=
  fun t => ⟨1 - t, …⟩
-- ↑p : ℝ≥0∞   p as a mass
```

:::en
*Level 1.* *Probabilities as masses.*
:::

:::de
*Level 1.* *Wahrscheinlichkeiten als Massen.*
:::

:::en
- `↑` is a coercion: a number of one type, read in another type. To see which type is meant, turn on
  `↑:` (*Types*): Lean then writes the type at every arrow, `(↑p : ℝ≥0∞)`.
:::

:::de
- `↑` ist eine Coercion: eine Zahl eines Typs, gelesen in einem anderen Typ. Welcher Typ gemeint ist,
  zeigt der Schalter `↑:` (*Typen*): Lean schreibt dann an jeden Pfeil den Typ, `(↑p : ℝ≥0∞)`.
:::

:::en
- `push_cast` turns `↑(p * q)` into `↑p * ↑q`: first each number a mass, then compute.
:::

:::de
- `push_cast` macht aus `↑(p * q)` das Produkt `↑p * ↑q`: erst jede Zahl eine Masse, dann rechnen.
:::

:::en
*Level 2.* *At most one.*
:::

:::de
*Level 2.* *Höchstens eins.*
:::

:::en
- A number of `I` is at most one, and so is its mass.
:::

:::de
- Eine Zahl aus `I` ist höchstens eins, und ihre Masse auch.
:::

:::en
*Level 3.* *A probability is finite.*
:::

:::de
*Level 3.* *Eine Wahrscheinlichkeit ist endlich.*
:::

:::en
*Level 4.* *What is left to one.*
:::

:::de
*Level 4.* *Was zu eins fehlt.*
:::

:::en
- If `a` and `p` add up to `1`, then `a` is the mass `σ p`, that is $`1 - p`.
:::

:::de
- Ergeben `a` und `p` zusammen `1`, dann ist `a` die Masse `σ p`, also $`1 - p`.
:::

:::en
*Level 5.* *Taken and divided away.*
:::

:::de
*Level 5.* *Genommen und weggeteilt.*
:::

:::en
*Level 6.* *Boss, part 1: p and its rest.*
:::

:::de
*Level 6.* *Endgegner, Teil 1: p und sein Rest.*
:::

:::en
- What this world prepared, together: $`p` and its rest $`1 - p` make
  one. The rest is `1 - ↑p`; adding back what was taken away needs `(↑p : ℝ≥0∞) ≤ 1`:
  `add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`.
:::

:::de
- Was diese Welt vorbereitet hat, zusammen: $`p` und sein Rest
  $`1 - p` ergeben eins. Der Rest ist `1 - ↑p`; das Abgezogene wieder dazuzuzählen braucht
  `(↑p : ℝ≥0∞) ≤ 1`: `add_tsub_cancel_of_le (h : a ≤ b) : a + (b - a) = b`.
:::

:::en
*Level 7.* *Boss, part 2: the rest of the rest.*
:::

:::de
*Level 7.* *Endgegner, Teil 2: der Rest vom Rest.*
:::

:::en
- One minus the rest is $`p` again. Taking away twice needs two
  conditions: `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`.
:::

:::de
- Eins minus der Rest ist wieder $`p`. Zweimal abziehen braucht
  zwei Bedingungen: `ENNReal.sub_sub_cancel (hb : b ≠ ∞) (h : a ≤ b) : b - (b - a) = a`.
:::

:::en
*World Bernoulli*
:::

:::de
*Welt Bernoulli*
:::

:::en
Every distribution on `Bool` is a Bernoulli distribution: `Ber p` has mass $`p` at `true` and
$`1 - p` at `false`. Then several of them, independent of each other, and the `true` among them counted.
:::

:::de
Jede Verteilung auf `Bool` ist eine Bernoulli-Verteilung: `Ber p` hat Masse $`p` bei `true` und
$`1 - p` bei `false`. Dann mehrere davon, unabhängig voneinander, und die `true` unter ihnen gezählt.
:::

```
-- Mathlib: mass p at x, mass 1 - p at y
def bernoulliMeasure (x y : X) (p : I) : Measure X :=
  toNNReal p • dirac x + toNNReal (σ p) • dirac y

abbrev Ber (p : I) : Measure Bool := bernoulliMeasure true false p
```

:::en
*Level 1.* *Two point masses.*
:::

:::de
*Level 1.* *Zwei Punktmassen.*
:::

:::en
- A Bernoulli trial `Ber p` gives `true` with probability $`p` and `false` with probability
  $`1 - p`. As a distribution on `Bool` it has two masses: $`p` at `true` and $`1 - p` at `false`.
:::

:::de
- Ein Bernoulli-Versuch `Ber p` ergibt `true` mit Wahrscheinlichkeit $`p` und `false` mit
  Wahrscheinlichkeit $`1 - p`. Als Verteilung auf `Bool` hat er zwei Massen: $`p` bei `true` und
  $`1 - p` bei `false`.
:::

:::en
*Level 2.* *The masses at true and at false.*
:::

:::de
*Level 2.* *Die Massen bei true und bei false.*
:::

:::en
*Level 3.* *`Ber p` is a distribution.*
:::

:::de
*Level 3.* *`Ber p` ist eine Verteilung.*
:::

:::en
*Level 4.* *Every distribution is a `Ber`.*
:::

:::de
*Level 4.* *Jede Verteilung ist ein `Ber`.*
:::

:::en
*Level 5.* *An unused `Ber p`.*
:::

:::de
*Level 5.* *Ein unbenutztes `Ber p`.*
:::

:::en
- The outcome of the trial is not used (`_`): what is left?
:::

:::de
- Das Ergebnis des Versuchs wird nicht benutzt (`_`): Was bleibt?
:::

:::en
*Level 6.* *A `Ber` that stays.*
:::

:::de
*Level 6.* *Ein `Ber`, das bleibt.*
:::

:::en
- First `Ber p`; after `true` a second trial `Ber q`, after `false` `Ber r`. When
  is the result `Ber p` again? When what flows from `false` to `true`, $`(1 - p) r`, is what flows back,
  $`p (1 - q)`: a balance.
:::

:::de
- Zuerst `Ber p`; nach `true` ein zweiter Versuch `Ber q`, nach `false` `Ber r`.
  Wann ist das Ergebnis wieder `Ber p`? Wenn das, was von `false` nach `true` fließt, $`(1 - p) r`, gleich
  dem ist, was zurückfließt, $`p (1 - q)`: ein Gleichgewicht.
:::

:::en
*Level 7.* *The majority of three.* `true` when at least two of three trials give `true`. Each trial has
to go into two functions.
:::

:::de
*Level 7.* *Die Mehrheit von dreien.* `true`, wenn mindestens zwei von drei Versuchen `true` ergeben. Jeder
Versuch muss in zwei Funktionen gehen.
:::

:::en
*Level 8.* *From sides to numbers.* Count the `true`: `Bool.toNat` turns them into numbers, $`1` for `true`
and $`0` for `false`, and added up they count.
:::

:::de
*Level 8.* *Von Seiten zu Zahlen.* Zähl die `true`: `Bool.toNat` macht Zahlen aus ihnen, $`1` für `true`
und $`0` für `false`, und addiert zählen sie.
:::

:::en
*Level 9.* *`Ber p` first.*
:::

:::de
*Level 9.* *Erst `Ber p`.*
:::

:::en
*Level 10.* *Boss: two coins, counted.* `Ber p` and `Ber q`: how often does `true` come?
:::

:::de
*Level 10.* *Endgegner: zwei Münzen, gezählt.* `Ber p` und `Ber q`: Wie oft kommt `true`?
:::

:::en
- `ring` takes the point masses `dirac k {n}` as unknowns: no cases for `n` are needed.
:::

:::de
- `ring` nimmt die Punktmassen `dirac k {n}` als Unbekannte: Fälle für `n` braucht es nicht.
:::

:::en
*World Binomial*
:::

:::de
*Welt Binomial*
:::

:::en
`binomial p n` is defined recursively: `binomial p 0 = dirac 0` (certainly no success in zero
trials), and `binomial p (n + 1)` is the distribution of the sum of `Ber p` (where `false` ↦ `0` and
`true` ↦ `1`) and `binomial p n`.

First mid-boss: the sum of independent binomials is binomial (`binomial_add`). Second mid-boss: `binomial p n` counts the
`true` in a list of $`n` trials (`binomial_eq_count`). Third mid-boss: the mass of such a list depends
only on how many `true` and `false` it has (`iidSequence_Ber_apply`). Then the boss, the binomial formula, by counting: all lists with
$`k` times `true` have the same mass, and there are $`\binom{n}{k}` of them. In Lean:
:::

:::de
`binomial p n` ist rekursiv definiert: `binomial p 0 = dirac 0` (sicher kein Erfolg in null
Versuchen), und `binomial p (n + 1)` ist die Verteilung der Summe von `Ber p` (mit `false` ↦ `0` und
`true` ↦ `1`) und `binomial p n`.

Erster Zwischenboss: Die Summe unabhängiger Binomialverteilungen ist binomial (`binomial_add`). Zweiter
Zwischenboss: `binomial p n` zählt die `true` in einer Liste von $`n` Versuchen (`binomial_eq_count`).
Dritter Zwischenboss: Die Masse einer solchen Liste hängt nur davon ab, wie viele `true` und `false` sie
hat (`iidSequence_Ber_apply`). Dann der Boss, die
Binomialformel, durch Abzählen: Alle Listen mit $`k`-mal `true` haben dieselbe Masse, und es gibt
$`\binom{n}{k}` davon. In Lean:
:::

```
def binomial (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do_draw
    let X ← Ber p
    let Y ← binomial p n
    dirac (X.toNat + Y)

def iidSequence (n : ℕ) (P : Measure α) : Measure (List α) :=
  sequence (List.replicate n P)

theorem binomial_add (p : I) (n m : ℕ) :
    (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))
      = binomial p (n + m)

theorem binomial_eq_count (p : I) (n : ℕ) :
    binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)

theorem iidSequence_Ber_apply (p : I) (l : List Bool) :
    iidSequence l.length (Ber p) {l}
      = ↑p ^ l.count true * ↑(σ p) ^ l.count false

theorem binomial_formula (p : I) (k m : ℕ) :
    binomial p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k)
```

:::en
*Level 1.* *No trial.*
:::

:::de
*Level 1.* *Kein Versuch.*
:::

:::en
- The first two levels only deal with the definition. Note that the binomial distribution is defined
  inductively!
:::

:::de
- Die ersten beiden Level befassen sich nur mit der Definition. Beachte: Die Binomialverteilung ist
  induktiv definiert!
:::

:::en
*Level 2.* *One trial more.*
:::

:::de
*Level 2.* *Ein Versuch mehr.*
:::

:::en
*Level 3.* *One trial, counted.*
:::

:::de
*Level 3.* *Ein Versuch, gezählt.*
:::

:::en
- The goal of the next levels is to show the convolution property of the binomial distribution:
  `binomial p (n + m) = (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))`.
:::

:::de
- Das Ziel der nächsten Level ist die Faltungseigenschaft der Binomialverteilung:
  `binomial p (n + m) = (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y))`.
:::

:::en
- `binomial p 1` counts the `true` of one trial: the move `toNat` from *Bernoulli*.
:::

:::de
- `binomial p 1` zählt die `true` eines Versuchs: der Zug `toNat` aus *Bernoulli*.
:::

:::en
*Level 4.* *The number of `true`.* Draw $`n` trials and count how often `true` comes up: that is the
*binomial distribution* $`B(n, p)`, with $`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`. Here $`n = 2`.
Later in this world, $`B(2, p)` comes already built.
:::

:::de
*Level 4.* *Die Anzahl `true`.* Zieh $`n` Versuche und zähle, wie oft `true` kommt: Das ist die
*Binomialverteilung* $`B(n, p)`, mit $`P(k) = \binom{n}{k} p^k (1 - p)^{n - k}`. Hier ist $`n = 2`.
Später in dieser Welt kommt $`B(2, p)` schon gebaut.
:::

:::en
*Level 5.* *Mid-boss: $`B(2, p) * B(2, p) = B(4, p)`.* Two independent binomials, both already built: add them. The sum
of independent random numbers has the *convolution* $`*` of their distributions as its distribution.
:::

:::de
*Level 5.* *Zwischenboss: $`B(2, p) * B(2, p) = B(4, p)`.* Zwei unabhängige Binomialverteilungen, beide schon gebaut: Addiere
sie. Die Summe unabhängiger Zufallszahlen hat die *Faltung* $`*` ihrer Verteilungen als Verteilung.
:::

:::en
- `induction' n with n ih` splits the goal: first for `0`, then for `n + 1`, with the hypothesis `ih` for `n`.
:::

:::de
- `induction' n with n ih` teilt das Ziel: zuerst für `0`, dann für `n + 1`, mit der Annahme `ih` für `n`.
:::

:::en
- A rule can be given its arguments: `rw [binomial_succ p n]` rewrites only `binomial p (n + 1)`. Without them, `rw [binomial_succ]` rewrites the first `binomial p (_ + 1)` it finds.
:::

:::de
- Einer Regel kann man ihre Argumente mitgeben: `rw [binomial_succ p n]` schreibt nur `binomial p (n + 1)` um. Ohne sie schreibt `rw [binomial_succ]` das erste `binomial p (_ + 1)` um, das es findet.
:::

:::en
*Level 6.* *One trial, as a list.*
:::

:::de
*Level 6.* *Ein Versuch, als Liste.*
:::

:::en
- In the next few levels, we will show that `binomial p n` arises via the number of `true` in a sequence
  of independent `Ber p` trials. The goal reads
  `binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)`, i.e. the right hand side is the
  `count` of `true` in that sequence.
:::

:::de
- In den nächsten Leveln zeigen wir, dass `binomial p n` die Anzahl der `true` in einer Folge unabhängiger
  Versuche `Ber p` ist. Das Ziel lautet
  `binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true)`: Die rechte Seite ist die Anzahl
  (`count`) der `true` in dieser Folge.
:::

:::en
A list is an inductive type: for a fixed type `α`, the empty list (`nil`, written `[]`) is a list,
and if `l : List α` is a list and `a : α`, then `cons a l`, written `a :: l`, is a list. Every list
is built this way, which allows for induction on lists! `[y]` is short for `y :: []`, and
`[a, b, c]` for `a :: b :: c :: []`.

```
inductive List (α : Type) where
  | nil : List α                        -- []
  | cons (a : α) (l : List α) : List α  -- a :: l
```
:::

:::de
Eine Liste ist ein induktiver Typ: Für einen festen Typ `α` ist die leere Liste (`nil`, geschrieben
`[]`) eine Liste, und ist `l : List α` eine Liste und `a : α`, dann ist `cons a l`, geschrieben
`a :: l`, eine Liste. Jede Liste ist so gebaut, und das erlaubt Induktion über Listen! `[y]` ist
kurz für `y :: []`, und `[a, b, c]` für `a :: b :: c :: []`.

```
inductive List (α : Type) where
  | nil : List α                        -- []
  | cons (a : α) (l : List α) : List α  -- a :: l
```
:::

:::en
- `iidSequence n P` draws $`n` times from `P`, independently, and gives the
  results as a list: a distribution on lists (iid: *independent and identically distributed*). Two rules
  say what it is: `iidSequence_zero`, no draw is the empty list `[]`; `iidSequence_succ`, one draw `y` in front, then the
  list `l` of the other $`n`, together `y :: l`.
:::

:::de
- `iidSequence n P` zieht $`n`-mal aus `P`, unabhängig, und gibt die
  Ergebnisse als Liste: eine Verteilung auf Listen (iid: *independent and identically distributed*,
  unabhängig und identisch verteilt). Zwei Regeln sagen, was das ist: `iidSequence_zero`, kein Ziehen ist die
  leere Liste `[]`; `iidSequence_succ`, ein Ziehen `y` vorne, dann die Liste `l` der anderen $`n`, zusammen
  `y :: l`.
:::

:::en
*Level 7.* *Mid-boss: binomial counts.*
:::

:::de
*Level 7.* *Zwischenboss: binomial zählt.*
:::

:::en
- `binomial p n` was defined by recursion, one trial and then the rest. It is what one thinks: draw $`n` trials and count the `true`.
:::

:::de
- `binomial p n` war durch Rekursion definiert, ein Versuch und dann der Rest. Es ist, was man denkt: Zieh $`n` Versuche und zähl die `true`.
:::

:::en
*Level 8.* *One more in front.*
:::

:::de
*Level 8.* *Einer mehr vorne.*
:::

:::en
- The next levels prove the binomial formula by counting. The mass of $`k` times `true` is the sum of
  the masses of the lists with $`k` times `true`; each of them has the mass $`p^k (1 - p)^m`, and there
  are $`\binom{k + m}{k}` of them.
:::

:::de
- Die nächsten Level beweisen die Binomialformel durch Abzählen. Die Masse von $`k`-mal `true` ist die
  Summe der Massen der Listen mit $`k`-mal `true`; jede davon hat die Masse $`p^k (1 - p)^m`, und es
  gibt $`\binom{k + m}{k}` davon.
:::

:::en
- One more trial `y` in front of the list `l`: its mass `Ber p {y}` is one factor more, $`p` or $`1 - p`.
:::

:::de
- Ein Versuch `y` mehr vor der Liste `l`: Seine Masse `Ber p {y}` ist ein Faktor mehr, $`p` oder $`1 - p`.
:::

:::en
*Level 9.* *True or false.*
:::

:::de
*Level 9.* *Wahr oder falsch.*
:::

:::en
*Level 10.* *The rest is `false`.*
:::

:::de
*Level 10.* *Der Rest ist `false`.*
:::

:::en
*Level 11.* *Mid-boss: the mass of a list.*
:::

:::de
*Level 11.* *Zwischenboss: die Masse einer Liste.*
:::

:::en
- Induction over the list: `induction' l with y l ih` splits the goal, first for the empty list `[]`, then for `y :: l`, one trial `y` in front of `l`, with the hypothesis `ih` for `l`.
:::

:::de
- Induktion über die Liste: `induction' l with y l ih` teilt das Ziel, zuerst für die leere Liste `[]`, dann für `y :: l`, einen Versuch `y` vor `l`, mit der Annahme `ih` für `l`.
:::

:::en
*Level 12.* *Which lists?*
:::

:::de
*Level 12.* *Welche Listen?*
:::

:::en
We are on the final stretch to prove the formula for the binomial distribution. However, we still need the lists of length $`n` which have exactly $`k` times `true`. We abbreviate them by `lists n k`, defined recursively as a finite set (called a `Finset` in Lean) as follows:
```
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 =>
      (lists n k).image (true :: ·) ∪
      (lists n (k + 1)).image (false :: ·)
```
Note the keyword `Finset` here, which is nothing but a finite set. We will come back to `Finset`s later, when we discuss uniform distributions.
:::

:::de
Wir sind auf der Zielgeraden zum Beweis der Formel für die Binomialverteilung. Dafür brauchen wir noch die Listen der Länge $`n`, die genau $`k`-mal `true` enthalten. Wir kürzen sie mit `lists n k` ab, rekursiv definiert als endliche Menge (in Lean `Finset` genannt), wie folgt:
```
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 =>
      (lists n k).image (true :: ·) ∪
      (lists n (k + 1)).image (false :: ·)
```
Beachte hier das Schlüsselwort `Finset`, das nichts anderes als eine endliche Menge ist. Auf `Finset`s kommen wir später zurück, bei den Gleichverteilungen.
:::

:::en
- `lists n k` are the lists of $`n` trials with $`k` times `true`. Which are the lists of
  two trials with one `true`?
:::

:::de
- `lists n k` sind die Listen von $`n` Versuchen mit $`k`-mal `true`. Welche sind die
  Listen von zwei Versuchen mit einem `true`?
:::

:::en
*Level 13.* *Counting.*
:::

:::de
*Level 13.* *Abzählen.*
:::

:::en
- When proving a statement `P n k` by `induction' n with n ih generalizing k`, this means that we are
  using induction on the statement `∀ k, P n k`, i.e. we assume that the statement holds for all `k` in
  the induction hypothesis, but also have to show it for all `k` simultaneously in the proof.
:::

:::de
- Beweist man eine Aussage `P n k` mit `induction' n with n ih generalizing k`, dann macht man Induktion
  über die Aussage `∀ k, P n k`: Man nimmt in der Induktionsannahme an, dass die Aussage für alle `k`
  gilt, muss sie im Beweis aber auch für alle `k` zugleich zeigen.
:::

:::en
- $`\binom{n}{k}` lists of $`n` trials have $`k` times `true`: choose the $`k` places of the
  `true`.
:::

:::de
- $`\binom{n}{k}` Listen von $`n` Versuchen haben $`k`-mal `true`: Wähle die $`k` Stellen
  der `true`.
:::

:::en
*Level 14.* *All the same.*
:::

:::de
*Level 14.* *Alle gleich.*
:::

:::en
*Level 15.* *Adding up.*
:::

:::de
*Level 15.* *Aufsummieren.*
:::

:::en
*Level 16.* *Boss: the binomial formula.*
:::

:::de
*Level 16.* *Endgegner: die Binomialformel.*
:::

:::en
- *The end, for now.* You have seen what `binomial p n` is: $`n` independent Bernoulli trials, and the
  number of `true` among them. And you computed its masses by counting: every list with $`k` times
  `true` has the same mass, and there are $`\binom{k + m}{k}` of them. Every step was checked by Lean.
  Thank you for playing!
:::

:::de
- *Das Ende, fürs Erste.* Du hast gesehen, was `binomial p n` ist: $`n` unabhängige Bernoulli-Versuche,
  und die Anzahl der `true` darunter. Und du hast seine Massen durch Abzählen berechnet: Jede Liste mit
  $`k`-mal `true` hat dieselbe Masse, und es gibt $`\binom{k + m}{k}` davon. Jeden Schritt hat Lean
  geprüft. Danke fürs Spielen!
:::

:::en
- $`k` times `true` and $`m` times `false` in $`k + m` trials has the mass $`p^k (1 - p)^m \binom{k + m}{k}`. (Written with $`k + m` trials, there is no $`n - k`.)
:::

:::de
- $`k`-mal `true` und $`m`-mal `false` in $`k + m` Versuchen hat die Masse $`p^k (1 - p)^m \binom{k + m}{k}`. (Mit $`k + m` Versuchen geschrieben, gibt es kein $`n - k`.)
:::

:::en
*World Uniform*
:::

:::de
*Welt Gleichverteilung*
:::

:::en
Each point of a finite set with the same chance: the *uniform distribution*. Mathlib has it for any set
`S : Set α`, as `uniformOn S`:
:::

:::de
Jeder Punkt einer endlichen Menge mit derselben Chance: die *Gleichverteilung*. Mathlib hat sie für jede
Menge `S : Set α`, als `uniformOn S`:
:::

```
def uniformOn (S : Set α) : Measure α := (count S)⁻¹ • count.restrict S
def count : Measure α := sum dirac      -- one for each point
```

:::en
So `uniformOn S` should be $`\frac{1}{\#S} \sum_{a \in S} \delta_a`: the counting measure (a `dirac` at
each point), restricted to `S` and divided by the number of points of `S`. That is the first level.
The goal of this world is to show that the probability of a set is a fraction of the number of
favourable cases to the number of all cases:
:::

:::de
Also sollte `uniformOn S` gleich $`\frac{1}{\#S} \sum_{a \in S} \delta_a` sein: das Zählmaß (ein `dirac`
in jedem Punkt), eingeschränkt auf `S` und geteilt durch die Anzahl der Punkte von `S`. Das ist das erste
Level. Das Ziel dieser Welt ist zu zeigen, dass die Wahrscheinlichkeit einer Menge der Bruch aus der
Anzahl der günstigen Fälle und der Anzahl aller Fälle ist:
:::

```
theorem uniformOn_apply_finset (S T : Finset α) :
    uniformOn S (T : Set α) = #(S ∩ T) / #S
```

:::en
`#S` is the number of points of `S`. Note that Lean distinguishes between sets (`Set`) and finite sets
(`Finset`). Every `Finset` can be changed to a `Set` (as every `x : ℝ≥0` can be changed to `x : ℝ`).
However, `#` (i.e. the cardinality) only works for `Finset`s, but not for `Set`s.
:::

:::de
`#S` ist die Anzahl der Punkte von `S`. Beachte, dass Lean zwischen Mengen (`Set`) und endlichen Mengen
(`Finset`) unterscheidet. Jedes `Finset` kann man in ein `Set` umwandeln (so wie man jedes `x : ℝ≥0` in
`x : ℝ` umwandeln kann). `#` (die Mächtigkeit) gibt es allerdings nur für `Finset`s, nicht für `Set`s.
:::

:::en
*Level 1.* *A sum of diracs.*
:::

:::de
*Level 1.* *Eine Summe von Diracs.*
:::

:::en
- The uniform distribution on `S : Finset α`: a `dirac` at each point of `S`, each with the
  weight $`1 / \#S`.
:::

:::de
- Die Gleichverteilung auf `S : Finset α`: ein `dirac` in jedem Punkt von `S`, jeder mit
  dem Gewicht $`1 / \#S`.
:::

:::en
*Level 2.* *A dirac at a set.*
:::

:::de
*Level 2.* *Ein Dirac bei einer Menge.*
:::

:::en
- For `a : α`, `dirac a` gives a set `T : Finset α` the mass one if `a` lies in `T`, else zero.
:::

:::de
- Für `a : α` gibt `dirac a` einer Menge `T : Finset α` die Masse eins, wenn `a` in `T` liegt, sonst null.
:::

:::en
*Level 3.* *Diracs count.*
:::

:::de
*Level 3.* *Diracs zählen.*
:::

:::en
- The sum of the diracs of `S : Finset α`, at `T : Finset α`: one for each point of `S` in `T`.
:::

:::de
- Die Summe der Diracs von `S : Finset α`, bei `T : Finset α`: eins für jeden Punkt von `S` in `T`.
:::

:::en
*Level 4.* *The share of `S` in `T`.*
:::

:::de
*Level 4.* *Der Anteil von `S` in `T`.*
:::

:::en
- Mathlib's rule for the uniform distribution on a finite set `S : Finset α`,
  now proved by you: the number of points of `S` in `T : Finset α`, divided by the number of points of `S`.
:::

:::de
- Die Regel von Mathlib für die Gleichverteilung auf einer endlichen Menge
  `S : Finset α`, jetzt von dir bewiesen: die Anzahl der Punkte von `S` in `T : Finset α`, geteilt durch die Anzahl der Punkte von
  `S`.
:::

:::en
*Level 5.*
:::

:::de
*Level 5.*
:::

:::en
*Level 6.* *With a property.*
:::

:::de
*Level 6.* *Mit einer Eigenschaft.*
:::

:::en
- `{a ∈ S | p a}` are the points of `S` with the property `p : α → Prop`. Those of
  them that lie in `S`: all of them.
:::

:::de
- `{a ∈ S | p a}` sind die Punkte von `S` mit der Eigenschaft `p : α → Prop`.
  Die davon, die in `S` liegen: alle.
:::

:::en
*Level 7.* *Where the points go.*
:::

:::de
*Level 7.* *Wohin die Punkte gehen.*
:::

:::en
- The map `g` sends to `b` the mass of the points it sends to `b`, the preimage `g ⁻¹' {b}`. The uniform
  distribution on `S` sees only the part of it in `S`, and that is `{a ∈ S | g a = b}`.
:::

:::de
- Die Abbildung `g` schickt nach `b` die Masse der Punkte, die sie nach `b` schickt, das Urbild
  `g ⁻¹' {b}`. Die Gleichverteilung auf `S` sieht davon nur den Teil in `S`, und das ist `{a ∈ S | g a = b}`.
:::

:::en
*Level 8.* *Boss: Laplace for a map.*
:::

:::de
*Level 8.* *Endgegner: Laplace für eine Abbildung.*
:::

:::en
- Draw a point `a` of `S : Finset α` uniformly and look at `g a`, for `g : α → β`. To `b` come the
  points of `S` that `g` sends to `b`, `{a ∈ S | g a = b}` (`map_uniformOn_apply_singleton`). So the
  chance of `b` is their number, divided by the number of points of `S`.
:::

:::de
- Zieh einen Punkt `a` von `S : Finset α` gleichverteilt und schau auf
  `g a`, für `g : α → β`. Zu `b` kommen die Punkte von `S`,
  die `g` nach `b` schickt, `{a ∈ S | g a = b}` (`map_uniformOn_apply_singleton`). Also ist die Chance
  von `b` ihre Anzahl, geteilt durch die Anzahl der Punkte von `S`.
:::

:::en
*World Hypergeometric*
:::

:::de
*Welt Hypergeometrisch*
:::

:::en
An urn with $`t` `true` and $`f` `false` balls. Here, `Fin t ⊕ Fin f` is the direct sum of `Fin t` and
`Fin f`, where `Fin n` contains $`0, \dots, n-1`. (Specialized note: `urn t f` is not `Fin t ⊕ Fin f`,
but defined as a finite set in `Fin t ⊕ Fin f` which contains all elements (called `univ`). In other
words, `urn t f` is a set rather than a type.)
:::

:::de
Eine Urne mit $`t` `true`- und $`f` `false`-Kugeln. Dabei ist `Fin t ⊕ Fin f` die direkte Summe von
`Fin t` und `Fin f`, wobei `Fin n` die Zahlen $`0, \dots, n-1` enthält. (Für Spezialisten: `urn t f` ist
nicht `Fin t ⊕ Fin f`, sondern als endliche Menge in `Fin t ⊕ Fin f` definiert, die alle Elemente enthält
(genannt `univ`). Mit anderen Worten: `urn t f` ist eine Menge, kein Typ.)
:::

```
def urn (t f : ℕ) : Finset (Fin t ⊕ Fin f) := univ

/-- The colour of a ball `a ∈ urn t f`. -/
def Sum.isLeft : α ⊕ β → Bool
  | inl _ => true
  | inr _ => false

/-- `nodupLists S n` is the (finite, recursively defined) set of lists
on `S` with no duplicates. -/
def nodupLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => ⋃ a ∈ S, (a :: ·) '' nodupLists (S.erase a) n
-- (f '' s is the image of the set s under the map f)

/-- Choose a list in `nodupLists (urn t f) n` uniformly at random;
this gives the distribution of the number of `true` balls. -/
def hypergeometric (t f n : ℕ) : Measure ℕ := do_draw
  let l ← uniformOn (nodupLists (urn t f) n)
  return (l.map isLeft).count true

theorem hypergeometric_formula (t f k m : ℕ) :
    hypergeometric t f (k + m) {k}
      = t.choose k * f.choose m / (t + f).choose (k + m)
```

:::en
*Level 1.*
:::

:::de
*Level 1.*
:::

:::en
*Level 2.* *Every ball is in the urn.*
:::

:::de
*Level 2.* *Jede Kugel ist in der Urne.*
:::

:::en
*Level 3.* *The first factor.*
:::

:::de
*Level 3.* *Der erste Faktor.*
:::

:::en
- We introduce the descending factorial, $`[n]_k := n \cdots (n - k + 1)` (with $`[n]_0 := 1`). In Lean,
  its results appear under `descFactorial`.
:::

:::de
- Wir führen die fallende Fakultät ein, $`[n]_k := n \cdots (n - k + 1)` (mit $`[n]_0 := 1`). In Lean
  stehen ihre Ergebnisse unter `descFactorial`.
:::

:::en
- `[n]_(k + 1)`: the first factor $`n`, then `[n - 1]_k`.
:::

:::de
- `[n]_(k + 1)`: der erste Faktor $`n`, dann `[n - 1]_k`.
:::

:::en
*Level 4.*
:::

:::de
*Level 4.*
:::

:::en
- An assumption `hl : ∃ x ∈ s, P x`: `obtain ⟨x, hx, h⟩ := hl` takes it apart, a point `x`, `hx : x ∈ s`
  and `h : P x`. With `rfl` in place of `h`, an equation `e = l` puts `e` for `l` everywhere.
:::

:::de
- Eine Annahme `hl : ∃ x ∈ s, P x`: `obtain ⟨x, hx, h⟩ := hl` nimmt sie auseinander, ein Punkt `x`,
  `hx : x ∈ s` und `h : P x`. Mit `rfl` statt `h` setzt eine Gleichung `e = l` überall `e` für `l` ein.
:::

:::en
- An assumption `h : A ∧ B`: `obtain ⟨h1, h2⟩ := h` takes it apart, `h1 : A` and `h2 : B`.
:::

:::de
- Eine Annahme `h : A ∧ B`: `obtain ⟨h1, h2⟩ := h` nimmt sie auseinander, `h1 : A` und `h2 : B`.
:::

:::en
- The goal is `False`, and you have `h1 : a ≠ b` and `h2 : a = b`: `a ≠ b` is the same as `a = b → False`.
  So `apply h1` leaves the goal `a = b`, and `exact h2` closes it (with `h2 : b = a`: `rw [h2]`).
:::

:::de
- Das Ziel ist `False`, und du hast `h1 : a ≠ b` und `h2 : a = b`: `a ≠ b` ist dasselbe wie
  `a = b → False`. Also lässt `apply h1` das Ziel `a = b` übrig, und `exact h2` schließt es (mit
  `h2 : b = a`: `rw [h2]`).
:::

:::en
*Level 5.*
:::

:::de
*Level 5.*
:::

:::en
*Level 6.*
:::

:::de
*Level 6.*
:::

:::en
- `simp at h` simplifies the hypothesis `h` instead of the goal; `simp [x] at h` takes your rule `x` as
  well.
:::

:::de
- `simp at h` vereinfacht die Annahme `h` statt des Ziels; `simp [x] at h` nimmt deine Regel `x`
  dazu.
:::

:::en
New in your inventory, for this level and the next two: rules about being in a finite set or a
list, and about lists without repetition (`Nodup`).
```
Finset.mem_singleton     : a ∈ {b} ↔ a = b
Finset.mem_biUnion       : b ∈ (⋃ a ∈ s, t a) ↔ ∃ a ∈ s, b ∈ t a
Finset.mem_of_mem_erase  : b ∈ s.erase a → b ∈ s
Finset.notMem_erase      : a ∉ s.erase a
List.mem_cons            : a ∈ b :: l ↔ a = b ∨ a ∈ l
List.not_mem_nil         : a ∉ []
List.nodup_nil           : [].Nodup
List.nodup_cons          : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup
Nat.add_right_cancel_iff : m + n = k + n ↔ m = k
```
:::

:::de
Neu in deinem Inventar, für dieses Level und die nächsten beiden: Regeln dazu, in einer endlichen
Menge oder einer Liste zu liegen, und über Listen ohne Wiederholung (`Nodup`).
```
Finset.mem_singleton     : a ∈ {b} ↔ a = b
Finset.mem_biUnion       : b ∈ (⋃ a ∈ s, t a) ↔ ∃ a ∈ s, b ∈ t a
Finset.mem_of_mem_erase  : b ∈ s.erase a → b ∈ s
Finset.notMem_erase      : a ∉ s.erase a
List.mem_cons            : a ∈ b :: l ↔ a = b ∨ a ∈ l
List.not_mem_nil         : a ∉ []
List.nodup_nil           : [].Nodup
List.nodup_cons          : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup
Nat.add_right_cancel_iff : m + n = k + n ↔ m = k
```
:::

:::en
*Level 7.*
:::

:::de
*Level 7.*
:::

:::en
*Level 8.*
:::

:::de
*Level 8.*
:::

:::en
*Level 9.* *Mid-boss: counting.*
:::

:::de
*Level 9.* *Zwischenboss: Zählen.*
:::

:::en
- All lists alike: the mass of $`k` is the number of lists with $`k` times `true`, divided
  by the number of all lists.
:::

:::de
- Alle Listen gleich wahrscheinlich: Die Masse von $`k` ist die Anzahl der Listen mit $`k`-mal
  `true`, geteilt durch die Anzahl aller Listen.
:::

:::en
*Level 10.*
:::

:::de
*Level 10.*
:::

:::en
- The plan: first we count, for given colours `c : List Bool`, the lists with these colours,
  `{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Then we sum over all `c` with
  `c.count true = k`: that is the number in `hypergeometric_apply`.
:::

:::de
- Der Plan: Zuerst zählen wir für gegebene Farben `c : List Bool` die Listen mit diesen Farben,
  `{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}`. Dann summieren wir über alle `c` mit
  `c.count true = k`: Das ist die Anzahl in `hypergeometric_apply`.
:::

:::en
*Level 11.*
:::

:::de
*Level 11.*
:::

:::en
*Level 12.* *The balls of a colour not in a list.*
:::

:::de
*Level 12.* *Die Kugeln einer Farbe, die nicht in einer Liste sind.*
:::

:::en
*Level 13.* *The balls left of a colour.*
:::

:::de
*Level 13.* *Die übrigen Kugeln einer Farbe.*
:::

:::en
- After a list `l` with the colours `c`, the balls of colour `b` not in
  `l`: all of that colour, but as many as `b` in `c`.
:::

:::de
- Nach einer Liste `l` mit den Farben `c` die Kugeln der Farbe
  `b`, die nicht in `l` sind: alle dieser Farbe, bis auf so viele wie `b` in `c`.
:::

:::en
*Level 14.* *One colour more in front, counted.*
:::

:::de
*Level 14.* *Eine Farbe mehr vorne, gezählt.*
:::

:::en
- A list with the colours `b :: c`: a list `l` with the colours
  `c`, and in front a ball of `{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, of colour `b` and not yet in `l`.
  As in *One draw more, counted*.
:::

:::de
- Eine Liste mit den Farben `b :: c`: eine Liste `l` mit den Farben
  `c`, und vorne eine Kugel aus `{a ∈ urn t f | a.isLeft = b ∧ a ∉ l}`, der Farbe `b` und noch nicht in
  `l`. Wie in *Ein Zug mehr, gezählt*.
:::

:::en
*Level 15.* *One ball more.*
:::

:::de
*Level 15.* *Eine Kugel mehr.*
:::

:::en
- For each list with the colours `c`, the same number of balls of colour `b` left.
:::

:::de
- Für jede Liste mit den Farben `c` dieselbe Anzahl übriger Kugeln der Farbe `b`.
:::

:::en
*Level 16.* *Mid-boss: count the numbered lists.*
:::

:::de
*Level 16.* *Zwischenboss: die nummerierten Listen zählen.*
:::

:::en
- With the colours `c`, $`k` times `true` and $`m` times `false`:
  $`t (t - 1) \cdots` for the `true` balls, $`k` factors, times $`f (f - 1) \cdots`, $`m` factors.
:::

:::de
- Mit den Farben `c`, $`k`-mal `true` und $`m`-mal
  `false`: $`t (t - 1) \cdots` für die `true`-Kugeln, $`k` Faktoren, mal $`f (f - 1) \cdots`, $`m`
  Faktoren.
:::

:::en
*Level 17.* *By colours.*
:::

:::de
*Level 17.* *Nach Farben.*
:::

:::en
- The lists with $`k` times `true`, by their colours `c`: a list has only one list of
  colours, so no list is counted twice.
:::

:::de
- Die Listen mit $`k`-mal `true`, nach ihren Farben `c`: Eine Liste hat nur eine Liste von
  Farben, also wird keine Liste doppelt gezählt.
:::

:::en
*Level 18.* *A sum of equal terms.*
:::

:::de
*Level 18.* *Eine Summe gleicher Summanden.*
:::

:::en
- As `sum_lists` in *Binomial*, for numbers: over the lists with $`k` times
  `true` of $`n`, all terms are `x`.
:::

:::de
- Wie `sum_lists` in *Binomial*, für Zahlen: Über die Listen mit
  $`k`-mal `true` von $`n` sind alle Summanden `x`.
:::

:::en
*Level 19.* *$`k` times `true`.*
:::

:::de
*Level 19.* *$`k`-mal `true`.*
:::

:::en
- The lists with $`k` times `true`, by their colours `c`: for each `c` with $`k`
  times `true` of $`k + m`, `[t]_k * [f]_m` lists; and `(k + m).choose k` such `c`, as in *Binomial*.
:::

:::de
- Die Listen mit $`k`-mal `true`, nach ihren Farben `c`: für jedes `c` mit $`k`-mal
  `true` von $`k + m` sind es `[t]_k * [f]_m` Listen; und es gibt `(k + m).choose k` solche `c`, wie in
  *Binomial*.
:::

:::en
*Level 20.* *As in Binomial.*
:::

:::de
*Level 20.* *Wie in Binomial.*
:::

:::en
- Counting, and the lists with $`k` times `true`.
:::

:::de
- Zählen, und die Listen mit $`k`-mal `true`.
:::

:::en
*Level 21.* *Factorials.*
:::

:::de
*Level 21.* *Fakultäten.*
:::

:::en
- $`\binom{k + m}{k} k! \, m! = (k + m)!`.
:::

:::de
- $`\binom{k + m}{k} k! \, m! = (k + m)!`.
:::

:::en
*Level 22.* *Boss: the hypergeometric formula.*
:::

:::de
*Level 22.* *Endgegner: die hypergeometrische Formel.*
:::

:::en
- $`k` `true` and $`m` `false` balls among $`k + m` drawn: the chance
  is $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::

:::de
- $`k` `true`- und $`m` `false`-Kugeln unter $`k + m`
  gezogenen: Die Chance ist $`\binom{t}{k} \binom{f}{m} / \binom{t + f}{k + m}`.
:::
