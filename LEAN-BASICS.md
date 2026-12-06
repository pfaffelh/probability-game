# What a Lean beginner needs to know

A list of the basic notions of Lean that the game uses, what the game says about each of them
today, and where each could be taught. As everywhere in the game: a new notion in the level where
it first comes up (as a short tip anchored at it, `:::hint (anchor := …)`), not in a general text.
Collected 2026-12-05, built 2026-12-06: the column *Taught* says where.

| # | Notion | Before | Taught (since 2026-12-06) |
|---|---|---|---|
| 1 | `a : b`: `a` is a term of type `b`, e.g. `p : ℝ`, `x : Bool`, `P : Measure Bool` | used, never said | Bool 1, Lean part: tip at `x : Bool` |
| 2 | The shape of a statement: `example (x : Bool) : x = x`; before the last `:` the variables and assumptions, after it the claim. `theorem name …` names it, so that it can be used later (the inventory) | not said | Bool 1, Lean part: tip at the statement |
| 3 | The proof state: the assumptions above, the goal below `⊢`; a proof changes the goal until none is left | `⊢` only with `revert`, in passing | Bool 1, Lean part: tip at the goal (`⊢`; new anchor `goal`) |
| 4 | Proofs are terms too: `h : P {true} = p` is a proof of `P {true} = p`, named `h` | not said | ℝ≥0∞ 8 (*Taking back*), the first assumption `h`: tip at `h : a ≠ ∞` |
| 5 | A tactic is one step, one per line; Lean checks each line | only in the status line | Bool 1, with 3 |
| 6 | Applying a function needs no brackets: `f x`, `Ber p`, `P {true}`; `f true {true}` is `(f true) {true}`; brackets only group: `Ber (σ p)` | not said | Bool 13 (`f : Bool → Bool`), Discrete 1 (tip at `P {true}`), Bernoulli 1 (`(Ber p) {true}`) |
| 7 | Three kinds of brackets: `( )` arguments one gives, `{ }` arguments Lean finds itself, `[ ]` assumptions Lean looks up (`[IsProbabilityMeasure P]`). The trap: `{true}` in `P {true}` is a set, not such a bracket | not said | Discrete 1 (`{true}` is a set), Discrete 2 (`[ ]` and `( )`, at `h : IsProbabilityMeasure P`) |
| 8 | `→` for functions (`Bool → Bool`) and for "then" (`P → Q`): the same sign, which is why `apply` works | only in the lexicon at `apply` | Bool 13: tip at `f : Bool → Bool`; ℝ≥0∞ 10: the tip after `apply` (`A → B`) |
| 9 | `fun x => e` is a function; `x` in it is a bound name: `P.map (fun x => !x)` | used, not said | Discrete 13 (*Doing nothing*): tip at `fun x => x` |
| 10 | Dot notation: `P.map f` is `Measure.map f P` | not said | Discrete 11 (*Where the mass goes*): in its text |
| 11 | `=` and `==`: `=` is a statement, `==` computes a `Bool`; likewise `Bool` and `Prop`, `bif` and `if` | `==` in Bool 11, `bif` in Bool 5 | Bool 11: the tip at `b == b` (`Bool` and `Prop`) |
| 12 | `rfl`: both sides are the same, also after computing | Bool 1, briefly | as it was (Bool 1) |
| 13 | `rw [h]` rewrites from left to right, `←` the other way; a rule with arguments (`mass_total P`) is applied to something definite; `?b` is a place holder | well: Bool 3, ℝ≥0∞ 4, ℝ≥0∞ 9 | as it was |
| 14 | Number types and casts: `p : I` is a number in [0, 1], `↑p` the same `p` in `ℝ≥0∞`; `1` is another object in each type | in the world [0, 1] | as it was |
| 15 | Names in the goal: `inst✝` is an assumption without a name; `Bool.not_not` is a name in the namespace `Bool` | not said; `inst✝` visibly confuses | Discrete 2 (`inst✝`) |
| 16 | Reading error messages: "unsolved goals", "did not find pattern", … | partly, through the game's sentences at errors | the first line Lean does not take, in the whole game: one tip at its message (game.js, `firstRed`) |
| 17 | `∀ ∃ ∧ ∨ ↔` and their tactics (`constructor`, `cases`, `⟨_, _⟩`) | partly | `∧` in the tip after `constructor` (Bool 2); `↔` Discrete 1; `∀` at `revert` (Bool 13); `∃`, `∨` do not come up |
| 18 | `do_rand let x ← P; f x`: `x` is the name of one draw, not a random variable | Several Trials 1, Multi-Stage Experiments 2 | as it was |

All of it is also in the lexicon, as a section *Basic notions of Lean* above the inventory
(ProbGame/Lexicon.lean).
