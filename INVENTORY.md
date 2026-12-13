# The inventory: what a level shows

Since 2026-12-07 (the user): the inventory of a level also holds statements that sound right but are
not needed, so that the player has to pick what fits. That makes the levels less obvious and may give
new ways to solve them. The rules below say what a level shows; `tests/uses.py` writes them into the
`uses` attribute of each level, and `ProbGame/game.js` (`available`) shows and allows exactly that.

## Tactics: stable per world

Unchanged (rule of 2026-11-27):

- A world shows the tactics that its levels use (all solutions of all its levels, and its quizzes),
  each from the level where the player has earned it on. Within a world the tactics thus only grow,
  when a new one is introduced, and then stay.
- `rfl`, `exact`, `apply`, `rw`, `cases`, `ring` stay in every world once earned.
- A level may take a tactic away (`-rfl` in `uses`), so that the player rewrites. These few
  exceptions are on purpose (Bool 4, 11, …).

So in each level there are already tactics that it does not need: those of the other levels of the
world.

## Theorems: what the level needs, and a few more

A level shows (only what the player has earned there, i.e. proved or been given before, in its group
of worlds):

1. **What a solution uses**: the theorems of all its `:::solution` blocks.
2. **Their natural partners** (`PAIRS` in `uses.py`): `Ber_true` with `Ber_false`, `dirac_true` with
   `dirac_false`, `bind_dirac` with `dirac_bind`, `zero_add` with `add_zero`, the two cancel rules of
   ℝ≥0∞, … (The list was out of date since the port to `Measure`: 15 names did not exist any more; now
   it has the current names.)
3. **Up to 4 more** (`EXTRA`), chosen in this order:
   1. shown in the level before (in this world) and of a family that the solutions use: so the
      inventory does not jump from level to level;
   2. proved in the two levels before (in this world): what was just proved sounds right;
   3. of a family that the solutions use, the latest earned first. The families (`FAMILIES`): the
      game's own names by their first word (`dirac_…`, `map_…`, `bind_…`, `mass_…`, `Ber_…`,
      `binomial_…`, `hypergeometric_…`, …), and `Bool.cond_…`, `Bool.not_…`, the rules of `and`/`or`, of `==`,
      of `+`, of `*`, of `-` (`tsub`, `sub_cancel`), of `∞`, of `^`, `Nat.…`, the lists;
   4. shown in the level before (in this world).
4. **By hand**: `+name` in `uses` shows `name` as well (kept by `uses.py`, like `-name`). For levels
   where the families give nothing that sounds right.

The training worlds keep their rule: ℝ≥0∞ shows exactly its packages and the lemmas proved in it,
[0, 1] everything the world brought so far (`TRAINING_WORLDS` in game.js), and Discrete and
Bernoulli always show `bool_ext`, Binomial the monad laws (`dirac_bind`, `bind_dirac`, `bind_bind`,
`map_dirac`, `bind_dirac_eq_map`, `map_bind`, `bind_map`; since 2026-12-09) (`WORLD_ALWAYS`).

The inventory is sorted by name, so a new entry does not move the others.

## The game's simp

`simp` uses the simp rules of the whole earned inventory, also those a level does not show or takes
away with `-x`. A world can keep a rule out of simp with `SIMP_WITHOUT` in game.js; the rule stays in
the inventory for `rw`. Multi-Stage Experiments keeps `Ber_bind_apply` out: since it is in the main
group (2026-12-07), plain `simp` would solve nearly every level there without the split by the first
trial (`bind_true`) that the world teaches.

## Checks

`tests/alt.py` checks a proof as the game does (simp as `simp only` with the rules and
`Nat.reduceAdd`, `Nat.reduceBEq`; `constructor` as `apply And.intro`; `push_cast` closing `x = x`;
`SIMP_WITHOUT`; the normalisation after each line in Multi-Stage Experiments) and reports after
`missing:` what the level has not earned, or `(not shown)` what it does not show.

- **One step**: for every extra theorem of a level, `exact e`, `rw [e]` and `simp [e]` are tried with
  Lean (`tests/alt.py`). If one of them solves the level while `simp` alone does not, the extra gives
  the level away; it is then taken away with `-e`, or the way is taken as a new solution.
- **Play through all worlds** with the larger inventory (next step): new ways that turn up become
  further `:::solution` blocks; extras that only confuse get `-e`, missing ones `+e`.

## Run

    python3 tests/uses.py -v      (writes the uses of all levels; -v: per level what it uses and the extras)
