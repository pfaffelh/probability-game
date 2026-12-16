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
- `do_draw let x ← P; f x`: draw `x` from `P`, then go on with `f x`; `x` is the name of one draw.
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
- `do_draw let x ← P; f x`: Ziehe `x` aus `P`, dann geht es mit `f x` weiter; `x` ist der Name
  einer Ziehung.
:::

::::lexicon
::::
