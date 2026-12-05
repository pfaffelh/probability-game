import VersoManual
import ProbGame.Level
import ProbGame.Worlds.«01-Bool»
import ProbGame.Worlds.«02-ENNReal»
import ProbGame.Worlds.«03-Discrete»
import ProbGame.Worlds.«04-UnitInterval»
import ProbGame.Worlds.«05-Bernoulli»
import ProbGame.Worlds.«05b-SeveralTrials»
import ProbGame.Worlds.«06-MultiStage»
import ProbGame.Worlds.«07-Counting»
import ProbGame.Worlds.«08-Binomial»
import ProbGame.Worlds.«09-Hypergeometric»
import ProbGame.Lexicon

open Verso.Genre Manual
open ProbGame

/-! The game: its worlds and its front page. -/

#doc (Manual) "The Probability Game" =>

%%%
authors := ["Peter Pfaffelhuber"]
%%%

:::en
*Goal.* Here you learn some basics of probability theory, but the main part is their
implementation in the interactive theorem prover Lean.
:::

:::de
*Ziel.* Hier lernst du einige Grundlagen der Wahrscheinlichkeitstheorie, aber der Hauptteil ist
ihre Umsetzung im interaktiven Beweisassistenten Lean.
:::

:::en
*How to play.* Each world is a row of short levels. In many levels you first build a small circuit
on a board; then you prove in Lean what the board shows, line by line, by tapping tactics and
theorems of your inventory or by typing them. Lean checks every line, and what you have proved goes
into your inventory for the levels to come.
:::

:::de
*So spielst du.* Jede Welt ist eine Reihe kurzer Level. In vielen Leveln baust du zuerst auf einem
Spielfeld eine kleine Schaltung; dann beweist du in Lean, was das Spielfeld zeigt, Zeile für Zeile:
du tippst Taktiken und Sätze aus deinem Inventar an oder schreibst sie. Lean prüft jede Zeile, und
was du bewiesen hast, kommt in dein Inventar für die nächsten Level.
:::

:::en
*Prerequisites.* Having taken a course in probability theory, as well as a first contact with Lean, is helpful, but not required.
:::

:::de
*Voraussetzungen.* Eine Vorlesung über Wahrscheinlichkeitstheorie und ein erster Kontakt mit Lean
sind hilfreich, aber nicht nötig.
:::

:::en
*Probability keywords.* Coin toss, distribution, image measure, independence, two-stage experiment, counting, binomial distribution.
:::

:::de
*Stichworte Wahrscheinlichkeit.* Münzwurf, Verteilung, Bildmaß, Unabhängigkeit, zweistufiges
Experiment, Zählen, Binomialverteilung.
:::

:::en
*Lean keywords.* Goal, tactic, type theory, `rfl`, `rw`, `exact`, `apply`, `cases`, `decide`, induction, `simp`, `ring`, `congr`, `funext`, `Bool`, `ℕ`, `ℝ≥0∞`, `do` notation, Mathlib.
:::

:::de
*Stichworte Lean.* Ziel, Taktik, Typentheorie, `rfl`, `rw`, `exact`, `apply`, `cases`, `decide`,
Induktion, `simp`, `ring`, `congr`, `funext`, `Bool`, `ℕ`, `ℝ≥0∞`, `do`-Notation, Mathlib.
:::

:::en
*Statistics.* To see which levels are hard, the game tells our server what you do in a level: when
you open and solve it, how long you play it, which lines Lean does not take, when you ask for tips.
It sends no name and no address, only a random number made anew with each page and kept nowhere;
your progress stays in your browser.
:::

:::de
*Statistik.* Damit wir sehen, welche Level schwer sind, meldet das Spiel unserem Server, was du in
einem Level tust: wann du es öffnest und löst, wie lange du spielst, welche Zeilen Lean nicht
annimmt, wann du Tipps aufrufst. Es schickt keinen Namen und keine Adresse, nur eine Zufallszahl,
die mit jeder Seite neu entsteht und nirgends gespeichert wird; dein Spielstand bleibt in deinem Browser.
:::

{include 1 ProbGame.Worlds.«01-Bool»}

{include 1 ProbGame.Worlds.«02-ENNReal»}

{include 1 ProbGame.Worlds.«03-Discrete»}

{include 1 ProbGame.Worlds.«04-UnitInterval»}

{include 1 ProbGame.Worlds.«05-Bernoulli»}

{include 1 ProbGame.Worlds.«05b-SeveralTrials»}

{include 1 ProbGame.Worlds.«06-MultiStage»}

{include 1 ProbGame.Worlds.«07-Counting»}

{include 1 ProbGame.Worlds.«08-Binomial»}

{include 1 ProbGame.Worlds.«09-Hypergeometric»}

{include 1 ProbGame.Lexicon}
