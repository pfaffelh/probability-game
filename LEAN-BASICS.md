# What a Lean beginner needs to know

A list of the basic notions of Lean that the game uses, what the game says about each of them
today, and where each could be taught. As everywhere in the game: a new notion in the level where
it first comes up (as a short tip anchored at it, `:::hint (anchor := …)`), not in a general text.
Collected 2026-12-05; nothing of it is built yet.

| # | Notion | Today | Where to teach it |
|---|---|---|---|
| 1 | `a : b`: `a` is a term of type `b`, e.g. `p : ℝ`, `x : Bool`, `P : Measure Bool` | used, never said | Bool 1, Lean part: a tip at `x : Bool` |
| 2 | The shape of a statement: `example (x : Bool) : x = x`; before the last `:` the variables and assumptions, after it the claim. `theorem name …` names it, so that it can be used later (the inventory) | not said | Bool 1, Lean part: a tip at `example … :` |
| 3 | The proof state: the assumptions above, the goal below `⊢`; a proof changes the goal until none is left | `⊢` only with `revert`, in passing | Bool 1, Lean part: a tip at `⊢` |
| 4 | Proofs are terms too: `h : P {true} = p` is a proof of `P {true} = p`, named `h` | not said | Bool 3, where the first assumption `h` comes up |
| 5 | A tactic is one step, one per line; Lean checks each line | only in the status line | Bool 1, together with 3 |
| 6 | Applying a function needs no brackets: `f x`, `Ber p`, `P {true}`; `f true {true}` is `(f true) {true}`; brackets only group: `Ber (σ p)` | not said | Discrete, the first `P {true}`; again at the first `Ber p` (Bernoulli 1) |
| 7 | Three kinds of brackets: `( )` arguments one gives, `{ }` arguments Lean finds itself, `[ ]` assumptions Lean looks up (`[IsProbabilityMeasure P]`). The trap: `{true}` in `P {true}` is a set, not such a bracket | not said | Discrete, the first `[IsProbabilityMeasure P]` and the first `P {true}` |
| 8 | `→` for functions (`Bool → Bool`) and for "then" (`P → Q`): the same sign, which is why `apply` works | only in the lexicon at `apply` | Bool, the first `Bool → Bool`; again with the first `apply` |
| 9 | `fun x => e` is a function; `x` in it is a bound name: `P.map (fun x => !x)` | used, not said | Discrete, the first `fun` (a move) |
| 10 | Dot notation: `P.map f` is `Measure.map f P` | not said | Discrete 11, where `P.map f` is explained |
| 11 | `=` and `==`: `=` is a statement, `==` computes a `Bool`; likewise `Bool` and `Prop`, `bif` and `if` | `==` in Bool 11, `bif` in Bool 5 | as it is; one sentence on `Bool` and `Prop` at Bool 11 |
| 12 | `rfl`: both sides are the same, also after computing | Bool 1, briefly | as it is |
| 13 | `rw [h]` rewrites from left to right, `←` the other way; a rule with arguments (`mass_total P`) is applied to something definite; `?b` is a place holder | well: Bool 3, ℝ≥0∞ 4, ℝ≥0∞ 9 | as it is |
| 14 | Number types and casts: `p : I` is a number in [0, 1], `↑p` the same `p` in `ℝ≥0∞`; `1` is another object in each type | in the world [0, 1] | as it is |
| 15 | Names in the goal: `inst✝` is an assumption without a name; `Bool.not_not` is a name in the namespace `Bool` | not said; `inst✝` visibly confuses | Discrete, the first `[IsProbabilityMeasure P]` (with 7) |
| 16 | Reading error messages: "unsolved goals", "did not find pattern", … | partly, through the game's sentences at errors | as it is; perhaps one tip at the first red line |
| 17 | `∀ ∃ ∧ ∨ ↔` and their tactics (`constructor`, `cases`, `⟨_, _⟩`) | partly | where each first comes up |
| 18 | `do_rand let x ← P; f x`: `x` is the name of one draw, not a random variable | Several Trials 1, Multi-Stage Experiments 2 | as it is |

The most urgent are 1–7 and 15: they are needed from the first level on and are said nowhere.

## Proposal, in the order of the game

- **Bool 1, Lean part:** three short tips, anchored at `x : Bool`, at `⊢` and at `example … :`
  (1, 2, 3, 5).
- **Bool 3**, where the first assumption `h` comes up: 4.
- **Bool, the first `Bool → Bool`:** 8.
- **Discrete, the first `P {true}` and `[IsProbabilityMeasure P]`:** 6, 7 (with the trap of
  `{true}`), 15 (`inst✝`).
- **Discrete, the first `fun` and the first `.map`:** 9, 10.
- **The lexicon:** a section "Basic notions" with all of these, in one place.
