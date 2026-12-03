import VersoManual
import ProbGame.Level
import ProbGame.Worlds.«01-Bool»
import ProbGame.Worlds.«02-ENNReal»
import ProbGame.Worlds.«03-DiscreteMeasure»
import ProbGame.Worlds.«04-UnitInterval»
import ProbGame.Worlds.«05-Coins»
import ProbGame.Worlds.«06-MultiStage»
import ProbGame.Worlds.«07-Counting»
import ProbGame.Worlds.«08-Conditioning»
import ProbGame.Worlds.«09-Sequences»
import ProbGame.Worlds.«10-Binomial»
import ProbGame.Worlds.«11-Geometric»
import ProbGame.Worlds.«12-Thinning»
import ProbGame.Worlds.«13-RealNumbers»
import ProbGame.Worlds.«14-Hypergeometric»
import ProbGame.Worlds.«15-Uniform»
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
*Prerequisites.* Having taken a course in probability theory, as well as a first contact with Lean, is helpful, but not required.
:::

:::de
*Voraussetzungen.* Eine Vorlesung über Wahrscheinlichkeitstheorie und ein erster Kontakt mit Lean
sind hilfreich, aber nicht nötig.
:::

:::en
*Probability keywords.* Coin toss, distribution, image measure, independence, two-stage experiment, counting, binomial distribution, geometric distribution, thinning, hypergeometric distribution, uniform distribution.
:::

:::de
*Stichworte Wahrscheinlichkeit.* Münzwurf, Verteilung, Bildmaß, Unabhängigkeit, zweistufiges
Experiment, Zählen, Binomialverteilung, geometrische Verteilung, Ausdünnen, hypergeometrische
Verteilung, Gleichverteilung.
:::

:::en
*Lean keywords.* Goal, tactic, type theory, `rfl`, `rw`, `exact`, `apply`, `cases`, `decide`, induction, `simp`, `ring`, `field_simp`, `congr`, `funext`, `Bool`, `ℕ`, `ℝ`, `ℝ≥0∞`, `do` notation, Mathlib.
:::

:::de
*Stichworte Lean.* Ziel, Taktik, Typentheorie, `rfl`, `rw`, `exact`, `apply`, `cases`, `decide`,
Induktion, `simp`, `ring`, `field_simp`, `congr`, `funext`, `Bool`, `ℕ`, `ℝ`, `ℝ≥0∞`,
`do`-Notation, Mathlib.
:::

{include 1 ProbGame.Worlds.«01-Bool»}

{include 1 ProbGame.Worlds.«02-ENNReal»}

{include 1 ProbGame.Worlds.«03-DiscreteMeasure»}

{include 1 ProbGame.Worlds.«04-UnitInterval»}

{include 1 ProbGame.Worlds.«05-Coins»}

{include 1 ProbGame.Worlds.«06-MultiStage»}

{include 1 ProbGame.Worlds.«07-Counting»}

{include 1 ProbGame.Worlds.«08-Conditioning»}

{include 1 ProbGame.Worlds.«09-Sequences»}

{include 1 ProbGame.Worlds.«10-Binomial»}

{include 1 ProbGame.Worlds.«11-Geometric»}

{include 1 ProbGame.Worlds.«12-Thinning»}

{include 1 ProbGame.Worlds.«13-RealNumbers»}

{include 1 ProbGame.Worlds.«14-Hypergeometric»}

{include 1 ProbGame.Worlds.«15-Uniform»}

{include 1 ProbGame.Lexicon}
