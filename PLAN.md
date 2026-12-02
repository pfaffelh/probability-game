# What is open (state of 2026-12-02)

What each world is for and how its levels go: [WORLDS.md](WORLDS.md). The plan of 2026-11-14 (worlds
1–4 and the diary of their building) is in the history of this file.

## New worlds, when wanted

- **Pólya's urn** (after Hypergeometric and Uniform): `polya w b n`, defined like `binom`, a draw by
  `coin (frac w (w + b))` and a ball of the drawn colour added. Boss: with one white and one black
  ball the number of white after `n` draws is uniform (a bridge to *Uniform*).
- **Ehrenfest's urn** (after Binomial): `N` balls in two urns, a ball chosen at random changes urn.
  Boss: `B(N, 1/2)` is invariant under one step (with `k/N · C(N, k) = C(N − 1, k − 1)`).

## Levels, when wanted

- **Bool, in Lean only:** `x = true ∨ x = false` (`left`, `right`); boss: every `f : Bool → Bool` is
  one of the four maps (`cases h : f true`, `assumption`); `decide` has to be refused there.
- **Circuits as tables:** a statement with the table as hypotheses, `(h₁ : f true true = …) …`, proof
  `funext x y; cases x <;> cases y <;> assumption`.
- **More Lean-only statements:** `μ true = 1 → μ = pure true`; `∃ p, coin p = coin (σ p)`;
  `p * (1 − p) ≤ 1/4`.
- **ℝ≥0∞:** `add_tsub_cancel_of_le` and `ENNReal.sub_sub_cancel` only where [0, 1] needs them, not in
  the level *taking away*.

## Open in the worlds (from WORLDS.md)

- Bool: the boss has the same proof line as De Morgan before it.
- Multi-Stage Experiments: long; its two halves (laws, stages) meet only through the laws.
- Sequences: `n.choose k` is said in a text, not proved.
- Binomial: tool levels before the question is posed.
- Geometric, Hypergeometric: no board; the general hypergeometric mass is missing.
- Uniform: a board; a die (`unif 5`, shifted by one).
- The table of tactics in WORLDS.md: counted on 2026-11-22, to be counted again
  (`python3 tests/tactics.py`).

## Code

- `::::level`, `::::build`, `::::walk` (boards of the old editions `show` and `monad`) are not used
  any more; they and their code in `game.js` (`Level`, `Builder`, `Grid`) can go.
