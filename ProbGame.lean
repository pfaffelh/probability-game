import VersoManual
import ProbGame.Level
import ProbGame.Worlds.«01-Bool»
import ProbGame.Worlds.«02-ENNReal»
import ProbGame.Worlds.«03-Discrete»
import ProbGame.Worlds.«04-UnitInterval»
import ProbGame.Worlds.«05-Bernoulli»
import ProbGame.Worlds.«08-Binomial»
import ProbGame.Worlds.«09-Uniform»
import ProbGame.Worlds.«10-Hypergeometric»
import ProbGame.Lexicon

open Verso.Genre Manual
open ProbGame

/-! The game: its worlds and its front page. -/

#doc (Manual) "The Probability Game" =>

%%%
authors := []
%%%

:::en
*Goal.* Here you learn some basics of probability theory, but the main part is their
implementation in the interactive theorem prover Lean.

Mathematically, the main goal is to show two things:

1. The binomial distribution (defined recursively) equals a convolution of Bernoullis, and the
   corresponding formula for its distribution holds.
2. The hypergeometric distribution arises as the count of balls of correct color, when drawing from
   an urn without replacement.
:::

:::de
*Ziel.* Hier lernst du einige Grundlagen der Wahrscheinlichkeitstheorie, aber der Hauptteil ist
ihre Umsetzung im interaktiven Beweisassistenten Lean.

Mathematisch ist das Hauptziel, zwei Dinge zu zeigen:

1. Die (rekursiv definierte) Binomialverteilung ist eine Faltung von Bernoulli-Verteilungen, und
   die zugehörige Formel für ihre Verteilung gilt.
2. Die hypergeometrische Verteilung entsteht als Anzahl der Kugeln der richtigen Farbe, wenn man
   ohne Zurücklegen aus einer Urne zieht.
:::

:::en
*Prerequisites.* Having taken a course in probability theory, as well as a first contact with Lean, is helpful, but not required.
:::

:::de
*Voraussetzungen.* Eine Vorlesung über Wahrscheinlichkeitstheorie und ein erster Kontakt mit Lean
sind hilfreich, aber nicht nötig.
:::

:::en
*Difficulty.* Mathematics ●○○ entry, Lean ●●● demanding.
:::

:::de
*Schwierigkeit.* Mathematik ●○○ Einstieg, Lean ●●● anspruchsvoll.
:::

:::en
*Probability keywords.* Coin toss, distribution, image measure, independence, two-stage experiment, counting, binomial distribution.
:::

:::de
*Stichworte Wahrscheinlichkeit.* Münzwurf, Verteilung, Bildmaß, Unabhängigkeit, zweistufiges
Experiment, Zählen, Binomialverteilung.
:::

:::en
*Lean keywords.* Goal, tactic, `rfl`, `rw`, `exact`, `apply`, `cases`, `decide`, induction, `simp`, `ring`, `Bool`, `ℕ`, `ℝ≥0∞`, Mathlib.
:::

:::de
*Stichworte Lean.* Ziel, Taktik, `rfl`, `rw`, `exact`, `apply`, `cases`, `decide`,
Induktion, `simp`, `ring`, `Bool`, `ℕ`, `ℝ≥0∞`, Mathlib.
:::

:::en
*Statistics.* The game tells our server what you do in a level: when
you open and solve it, how long you play it, which lines Lean does not take, when you ask for tips,
and the first language set in your browser.
It sends neither your name nor your IP address, only a random identifier of your browser;
your progress stays in your browser.
:::

:::de
*Statistik.* Das Spiel meldet unserem Server, was du in einem Level tust: wann du es öffnest und
löst, wie lange du spielst, welche Zeilen Lean nicht annimmt, wann du Tipps aufrufst, und die erste
in deinem Browser eingestellte Sprache. Es schickt
weder deinen Namen noch deine IP-Adresse, nur eine zufällige Kennung deines Browsers;
dein Spielstand bleibt in deinem Browser.
:::

{include 1 ProbGame.Worlds.«01-Bool»}

{include 1 ProbGame.Worlds.«02-ENNReal»}

{include 1 ProbGame.Worlds.«03-Discrete»}

{include 1 ProbGame.Worlds.«04-UnitInterval»}

{include 1 ProbGame.Worlds.«05-Bernoulli»}

{include 1 ProbGame.Worlds.«08-Binomial»}

{include 1 ProbGame.Worlds.«09-Uniform»}

{include 1 ProbGame.Worlds.«10-Hypergeometric»}

{include 1 ProbGame.Lexicon}
