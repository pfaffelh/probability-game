/-!
# The rules of the proof game

The context in which the levels are proved (base: the unbundled discrete measures of the journal,
`import Journal.Notes.RandDoUnbundled`: a distribution is a plain `Measure`, as in Mathlib). The
player sees `Ber p`, `binom p n`, `dirac`, `do_rand` blocks and `P.map f`, and the mass of `P` at a
point `b` as the measure of the set `{b}`, `P {b}`. The rules below are stated in these forms, with
Mathlib's names for the laws of `dirac`, `bind` and `map` (`dirac_bind`, `bind_dirac`, `bind_bind`,
`map_dirac`, `bind_map`, `map_bind`, `map_map`, `bind_dirac_eq_map`), here without the side
conditions of measurability, which on `Bool`, `ℕ` and lists of them always hold.

Rules that are given (the axioms of the game, as Peano's in the Natural Number Game) and lemmas
the player proves in a level are both here, proved from the journal; the game unlocks the lemmas
one after another.
-/

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure (dirac binom iidSequence)
open unitInterval
open scoped ENNReal NNReal DiscreteFallback

open Lean Elab Term Meta in
/-- `do_rand` as the game writes it: a `Measure` also where nothing else says so (`(do_rand …) {b}`),
and its last line as it stands, not drawn once more (`let r ← Q; dirac r` is `Q`). -/
@[term_elab doRand] def ProbGame.elabDoRand : TermElab := fun stx et? => do
  let measure := do elabType (← `(MeasureTheory.Measure _))
  let et ← match et? with
    | some et => do
      let et ← instantiateMVars et
      if et.getAppFn.isMVar then measure else pure et
    | none => measure
  let e ← instantiateMVars (← _root_.elabDoRand stx (some et))
  return e.replace fun t =>
    if t.isAppOfArity ``MeasureTheory.Measure.bind 6 then
      match t.appArg! with
      -- (the draw the elaborator adds itself, and `let y ← m; dirac y` at the end: as Lean does with
      -- `return y`, the game reads it as `m`; `bind_dirac` is stated with `bind`, not here)
      | .lam _ _ b _ =>
        if b.isAppOfArity ``MeasureTheory.Measure.dirac 3 && b.appArg! == .bvar 0 then
          some t.appFn!.appArg!
        else none
      | _ => none
    else none

/-- A move is printed as the game writes it: `P.map f`, not `Measure.map f P`. -/
@[app_unexpander MeasureTheory.Measure.map]
def ProbGame.unexpandMap : Lean.PrettyPrinter.Unexpander
  | `($_ $f $P:ident) => `($(Lean.mkIdent (P.getId ++ `map)) $f)
  | `($_ $f $P) => `(($P).$(Lean.mkIdent `map):ident $f)
  | _ => throw ()

/-- The names in a piece of syntax (for `unexpandBind`). -/
partial def ProbGame.namesIn : Lean.Syntax → List Lean.Name
  | .ident _ _ n _ => [n]
  | .node _ _ args => args.toList.flatMap ProbGame.namesIn
  | _ => []

open Lean in
/-- A bind is printed as the game writes it, as a `do_rand` block (not Mathlib's `f ∘ₘ P`):
`let x ← P`, then what follows; a `do_rand` block there is spliced in (`dirac e` at its end stays
`dirac e`: the game writes `dirac`, not `return`). Where the function after it is not written out (`P.bind f`, or a hole `?f` in a message
of Lean), it stays `P.bind f`, as Mathlib writes it: so `(do_rand let x ← P; f x) = P.bind f` shows
both ways of writing. -/
@[app_unexpander MeasureTheory.Measure.bind]
def ProbGame.unexpandBind : PrettyPrinter.Unexpander
  | `($_ $m $f) => do
    -- (a function not written out, `P.bind f` or a hole `?f`: as it is, `P.bind f`)
    let lam := match f with
      | `(fun $_:ident => $_) => true
      | `(fun _ => $_) => true
      | _ => false
    if !lam then
      match m with
      | `($P:ident) => return ← `($(mkIdent (P.getId ++ `bind)) $f)
      | _ => return ← `(($m).$(mkIdent `bind):ident $f)
    let (x, body) ← match f with
      | `(fun $x:ident => $body) => pure (x, body)
      | `(fun _ => $body) => pure (mkIdent `_, body)
      | _ => throw ()
    let first ← `(Parser.Term.doSeqItem| let $x:ident ← $m:term)
    let rest : Array (TSyntax ``Parser.Term.doSeqItem) ← match body with
      | `(do_rand $[$items]*) => pure items
      | _ => pure #[← `(Parser.Term.doSeqItem| $body:term)]
    `(do_rand $first $rest*)
  | _ => throw ()


/-! The goals with what hovering over their parts shows (for the game's goal display: the bridge,
`server/bridge.py`, asks for them after a proof with the tactic `game_hovers`). As in the Lean Game
Server (`GameServer/CheckProof/Hovers.lean`) and VS Code's infoview: each part of a goal with its
type, its form with the implicit arguments, and the docstring of its constant. -/

namespace ProbGame.Hovers
open Lean Elab Tactic Meta Widget

/-- Constants written with notation (`+`, `=`, a numeral, …): for them the popup has no explicit form. -/
def notations : List Name :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg, ``Inv.inv, ``OfNat.ofNat,
   ``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Iff, ``And, ``Or, ``Not, ``Membership.mem]

/-- What hovering over a part shows: its type, its form with the implicit arguments, the first
paragraph of the docstring of its constant, and the constant. -/
def popup (ti : TermInfo) : MetaM (Option Json) :=
  withLCtx ti.lctx {} do
    try
      let e ← instantiateMVars ti.expr
      let ty ← try pure (some (toString (← ppExpr (← inferType e)))) catch _ => pure none
      let c := e.getAppFn.constName?
      -- (the explicit form with `_` for instances; not for numbers and the operations with notation,
      -- whose explicit form only lists the types: `@HAdd.hAdd ℝ ℝ ℝ _ a b`)
      let plain := c.any fun n => notations.contains n || e.isRawNatLit
      let ex ← if plain then pure none else
        some <$> toString <$> withOptions (fun o => (pp.explicit.set o true).setBool `pp.instances false) (ppExpr e)
      let doc ← match c with
        | some n => pure ((← findDocString? (← getEnv) n).map fun d => (d.splitOn "\n\n").head!)
        | none => pure none
      return some (Json.mkObj [("type", toJson ty), ("expr", toJson ex), ("doc", toJson doc),
        ("name", toJson (c.map toString))])
    catch _ => return none

/-- The text of `c` as JSON (`{text}`, `{append}`, `{tag: [i, …]}`), each tag an index into the hovers. -/
partial def encode (c : CodeWithInfos) : StateT (Array Json × Std.HashMap String Nat) MetaM Json := do
  match c with
  | .text t => return Json.mkObj [("text", t)]
  | .append cs => return Json.mkObj [("append", Json.arr (← cs.mapM encode))]
  | .tag i sub =>
    let inner ← encode sub
    let some (ti : TermInfo) := (match i.info.val.info with
      | .ofTermInfo ti => some ti | .ofDelabTermInfo d => some d.toTermInfo | _ => none) | return inner
    let hover ← liftM (popup ti)
    let some h := hover | return inner
    let key := h.compress
    let (hs, keys) ← get
    let idx ← match keys[key]? with
      | some k => pure k
      | none => do set (hs.push h, keys.insert key hs.size); pure hs.size
    return Json.mkObj [("tag", Json.arr #[toJson idx, inner])]

/-- The name of a hypothesis as the goal shows it (`x✝` for an inaccessible one). -/
def shown (n : Name) : String :=
  if n.hasMacroScopes then toString n.eraseMacroScopes ++ "✝" else toString n

/-- For each goal: its case, its hypotheses (names of the same type together, as Lean prints a goal)
and its target; and the hovers. As JSON in an info message. -/
elab "game_hovers" : tactic => do
  let mut goals : Array Json := #[]
  let mut st : Array Json × Std.HashMap String Nat := (#[], {})
  for g in ← getGoals do
    let (j, st') ← g.withContext do
      let mut hyps : Array (Array String × Expr × Option Expr) := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        let v ← d.value?.mapM instantiateMVars
        match hyps.back? with
        | some (ns, t, none) =>
          if v.isNone && t == ty then hyps := hyps.pop.push (ns.push (shown d.userName), t, none)
          else hyps := hyps.push (#[shown d.userName], ty, v)
        | _ => hyps := hyps.push (#[shown d.userName], ty, v)
      let run : StateT (Array Json × Std.HashMap String Nat) MetaM Json := do
        let mut hs : Array Json := #[]
        for (ns, t, v) in hyps do
          let tj ← encode (← liftM (ppExprTagged t))
          let vj ← v.mapM fun v => do encode (← liftM (ppExprTagged v))
          hs := hs.push (Json.mkObj [("names", toJson ns), ("type", tj), ("value", toJson vj)])
        let target ← encode (← liftM (ppExprTagged (← instantiateMVars (← g.getType))))
        let case := (← g.getTag).eraseMacroScopes
        return Json.mkObj [("case", toJson (if case.isAnonymous then none else some (toString case))),
          ("hyps", Json.arr hs), ("type", target)]
      run.run st
    goals := goals.push j
    st := st'
  logInfo m!"{(Json.mkObj [("goals", Json.arr goals), ("hovers", Json.arr st.1)]).compress}"

end ProbGame.Hovers

namespace ProbGame

/-! World 1: what a distribution on `Bool` is, and where the mass of a move goes. -/

/-- A number of `I` as a mass, written `↑p`. -/
@[coe] noncomputable def mass (p : I) : ENNReal := ENNReal.ofReal p
noncomputable instance : CoeTC I ENNReal := ⟨mass⟩

/-- The Bernoulli distribution on `Bool`: `true` with probability `p`, `false` with probability
`1 - p` (Mathlib's `bernoulliMeasure true false p`). -/
noncomputable abbrev Ber (p : I) : Measure Bool := bernoulliMeasure true false p

/-- The discrete measure with the masses `w`: mass `w a` at each point `a`, that is
`∑ a, w a • dirac a` (`discreteMeasure w id` of Mathlib's PR #34138; the game uses it only with `id`).
-/
noncomputable abbrev Discrete {α : Type} [MeasurableSpace α] (w : α → ℝ≥0∞) : Measure α :=
  Measure.discreteMeasure w id

/-- Given, from Mathlib: the mass of `Ber p` at `true`. -/
theorem Ber_apply_true (p : I) : Ber p {true} = ENNReal.ofReal p := Measure.coin_apply_true p

/-- Given, from Mathlib: the mass of `Ber p` at `false`. -/
theorem Ber_apply_false (p : I) : Ber p {false} = ENNReal.ofReal (σ p) := Measure.coin_apply_false p

instance {α : Type} [MeasurableSpace α] (c : Bool) (P Q : Measure α) [h : IsProbabilityMeasure P]
    [h' : IsProbabilityMeasure Q] : IsProbabilityMeasure (bif c then P else Q) := by
  cases c
  · exact h'
  · exact h

/-- The mass of a Ber at `true`. -/
theorem Ber_true (p : I) : Ber p {true} = p := Measure.coin_apply_true p

/-- The mass of a Ber at `false`. -/
theorem Ber_false (p : I) : Ber p {false} = σ p := Measure.coin_apply_false p

/-- The masses of a measure on `Bool`, at its two points, add up to its total mass. -/
theorem mass_univ (P : Measure Bool) : P {true} + P {false} = P Set.univ := by
  rw [← measure_union (by simp) (measurableSet_singleton _)]
  congr 1; ext c; cases c <;> simp

/-- The total mass of a Ber is one. -/
theorem Ber_total (p : I) : Ber p {true} + Ber p {false} = 1 := by
  rw [mass_univ, measure_univ]

/-- The definition of a point mass, as the game writes it: mass one at its point, zero elsewhere. -/
theorem dirac_apply {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
    (a b : α) : dirac a {b} = bif a == b then 1 else 0 := by
  rw [Measure.dirac_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Set.indicator, Ne.symm h]

/-- The mass of a point mass at `true`: one if it sits there, else zero. -/
theorem dirac_true (b : Bool) : dirac b {true} = bif b then 1 else 0 := by
  rw [dirac_apply]; cases b <;> rfl

/-- The mass of a point mass at `false`: zero if it sits at `true`, else one. -/
theorem dirac_false (b : Bool) : dirac b {false} = bif b then 0 else 1 := by
  rw [dirac_apply]; cases b <;> rfl

/-- What `IsProbabilityMeasure P` says on a finite space: the masses of `P`, summed over all
points, give one. -/
theorem prob_iff {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : Measure α) : IsProbabilityMeasure P ↔ ∑ a, P {a} = 1 := by
  rw [isProbabilityMeasure_iff, ← Finset.coe_univ, ← sum_measure_singleton]

/-- On `Bool` (proved by the player in *Discrete*): `P` is a probability measure when its two
masses add up to one. -/
theorem prob_bool (P : Measure Bool) : IsProbabilityMeasure P ↔ P {true} + P {false} = 1 := by
  rw [prob_iff, Fintype.sum_bool]

/-- A point mass is a probability measure (proved by the player in *Discrete*). -/
theorem prob_dirac (b : Bool) : IsProbabilityMeasure (dirac b) := by
  rw [prob_bool, dirac_true, dirac_false]
  cases b
  · rw [Bool.cond_false, Bool.cond_false, zero_add]
  · rw [Bool.cond_true, Bool.cond_true, add_zero]

/-- A Ber is a probability measure (proved by the player in *Coins*). -/
theorem prob_Ber (p : I) : IsProbabilityMeasure (Ber p) := by
  rw [prob_bool]
  exact Ber_total p

/-- The total mass of a probability measure on `Bool` is one. -/
theorem mass_total (P : Measure Bool) [IsProbabilityMeasure P] : P {true} + P {false} = 1 := by
  rw [mass_univ, measure_univ]

/-- A mass of a probability measure on `Bool` is at most one. -/
theorem mass_le_one (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} ≤ 1 := by
  rw [← mass_total P]
  cases b
  · exact le_add_self
  · exact le_self_add

/-- A mass of a probability measure is finite (at most one). -/
theorem mass_ne_top {P : Measure Bool} [IsProbabilityMeasure P] {b : Bool} : P {b} ≠ ⊤ :=
  measure_ne_top P _

/-- One Coin, *The rest of the mass*: what is not at `b` lies at `!b`. -/
theorem mass_not (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P {b} = 1 - P {!b} := by
  cases b
  · rw [Bool.not_false, ← mass_total P, ENNReal.add_sub_cancel_left mass_ne_top]
  · rw [Bool.not_true, ← mass_total P, add_comm, ENNReal.add_sub_cancel_left mass_ne_top]

/-- Two measures on a countable space are the same when they have the same mass at each point: what
`ext x` does in the game (Lean's own `ext` for measures goes over all measurable sets). -/
@[ext high] theorem ext_points {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    {P Q : Measure α} (h : ∀ a, P {a} = Q {a}) : P = Q :=
  Measure.ext_iff_singleton.mpr h

/-- A Ber is two point masses, `p` at `true` and `σ p` at `false` (proved by the player in *Bernoulli*). -/
theorem Ber_def (p : I) : Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false := by
  ext b
  cases b
  · rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dirac_false, dirac_false, Bool.cond_true,
      Bool.cond_false, mul_zero, mul_one, zero_add]
    exact Ber_apply_false p
  · rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, dirac_true, dirac_true, Bool.cond_true,
      Bool.cond_false, mul_one, mul_zero, add_zero]
    exact Ber_apply_true p

/-- One Coin, *One bar is enough*: two probability measures on `Bool` are the same when they have
the same mass at `true`. -/
theorem bool_ext (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P {true} = Q {true}) : P = Q := by
  rw [Measure.ext_iff_singleton]
  intro x
  cases x
  · rw [mass_not P false, mass_not Q false, Bool.not_false, h]
  · exact h

-- The masses of coins and point masses are computing, not rules of the game: `norm_num` (in the
-- inventory from *Building with Coins* on) knows them.
attribute [simp] Ber_true Ber_false dirac_true dirac_false

/-- $`p + (1 - p) = 1`, as masses: computing for `norm_num`. -/
@[simp] theorem add_symm_eq_one (p : I) : (↑p : ENNReal) + ↑(σ p) = 1 := by
  rw [← Ber_true, ← Ber_false, Ber_total]

/-- The definition of a move, as the game writes it (from a finite type, such as `Bool`): the mass of
`P.map f` at `b` is the sum of the masses `P {a}` of the points `a` that `f` sends to `b` (the image
measure, `P ∘ f⁻¹`). -/
theorem map_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (f : α → β) (P : Measure α) (b : β) :
    (P.map f) {b} = ∑ a with f a = b, P {a} := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b), sum_measure_singleton]
  congr 1; ext a; simp

/-- A sum over the points with `f a = b`, as a sum over all points with a test. -/
theorem sum_with {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (b : β) (g : α → ℝ≥0∞) :
    (∑ a with f a = b, g a) = ∑ a, (bif f a == b then g a else 0) := by
  rw [Finset.sum_filter]
  congr 1
  funext a
  by_cases h : f a = b <;> simp [h]

/-- A move on `Bool`, written out (proved by the player in *Masses*): to `b` comes the mass at
`true` when `f true` is `b`, and the mass at `false` when `f false` is `b`. -/
theorem map_bool (f : Bool → Bool) (P : Measure Bool) (b : Bool) :
    (P.map f) {b} = (bif f true == b then P {true} else 0) + (bif f false == b then P {false} else 0) := by
  rw [map_apply, sum_with, Fintype.sum_bool]

/-- Where the mass of a move goes: the mass of `P.map f` at `true` is the mass of `P` at the points
that `f` sends to `true` (`bif c then a else b` is `a` when `c` is `true`, else `b`). -/
theorem map_true (f : Bool → Bool) (P : Measure Bool) :
    (P.map f) {true} = (bif f true then P {true} else 0) + (bif f false then P {false} else 0) := by
  rw [map_bool]
  cases f true <;> cases f false <;> rfl

/-- A move keeps a probability measure one (proved by the player in *Discrete*). -/
theorem prob_map (f : Bool → Bool) (P : Measure Bool) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map f) := inferInstance

/-- The boss of *Discrete*: `not` brings the mass at `false` to `true`. -/
theorem map_not_true (P : Measure Bool) : (P.map not) {true} = P {false} := by
  rw [map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]

/-- The definition of a bind, as the game writes it for a finite first step: the mass of
`do_rand let a ← P; f a` at `b` is the sum over the first steps `a` of the mass `P {a}` times the
mass of `f a` at `b`. -/
theorem bind_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (f : α → Measure β) (b : β) :
    (do_rand let a ← P; f a) {b} = ∑ a, P {a} * f a {b} := by
  rw [Measure.bind_apply_singleton, tsum_fintype]

/-- The mass of a bind at `true`: through `true` and through `false` (Building with coins). -/
theorem bind_true (P : Measure Bool) (f : Bool → Measure Bool) :
    (do_rand let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true} := by
  rw [bind_apply, Fintype.sum_bool]

/-- The mass of a bind at `false`: through `true` and through `false`. -/
theorem bind_false (P : Measure Bool) (f : Bool → Measure Bool) :
    (do_rand let x ← P; f x) {false} = P {true} * f true {false} + P {false} * f false {false} := by
  rw [bind_apply, Fintype.sum_bool]

/-- Two draws in a row give a probability measure (proved by the player in *Coins*). -/
theorem prob_bind (P : Measure Bool) (f : Bool → Measure Bool) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (f true)] [IsProbabilityMeasure (f false)] :
    IsProbabilityMeasure (do_rand let x ← P; f x) := by
  rw [prob_bool, bind_true, bind_false, add_add_add_comm, ← mul_add, ← mul_add,
    mass_total (f true), mass_total (f false), mul_one, mul_one, mass_total P]

/-- A draw whose outcome is not used changes nothing. -/
theorem prob_unused {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    [IsProbabilityMeasure P] (Q : Measure β) : (do_rand let _ ← P; Q) = Q :=
  Measure.bind_const' P Q

/-- A Ber whose result is not used changes nothing. -/
theorem Ber_unused {β : Type} [MeasurableSpace β] (p : I) (Q : Measure β) :
    (do_rand let _ ← Ber p; Q) = Q :=
  prob_unused (Ber p) Q

/-! The laws of `dirac`, `bind` and `map`, with Mathlib's names; on a discrete space without the
conditions of measurability. -/

section laws

variable {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- A draw from a point mass is no draw. -/
theorem dirac_bind (a : α) (f : α → Measure β) : (do_rand let x ← dirac a; f x) = f a :=
  Measure.dirac_bind' a f

/-- Drawing and returning what was drawn changes nothing. (Written with `bind`: `do_rand` itself
already makes `let x ← P; dirac x` into `P`.) -/
theorem bind_dirac (P : Measure α) : P.bind (fun x => dirac x) = P :=
  Measure.bind_dirac

/-- A `do_rand` block in a `do_rand` block is one `do_rand` block. -/
theorem bind_bind [DiscreteMeasurableSpace β] (P : Measure α) (f : α → Measure β) (g : β → Measure γ) :
    (do_rand let y ← (do_rand let x ← P; f x); g y) = (do_rand let x ← P; let y ← f x; g y) :=
  Measure.bind_bind' P f g

/-- A move is a draw and then a point mass. -/
theorem bind_dirac_eq_map (P : Measure α) (f : α → β) : (do_rand let x ← P; dirac (f x)) = P.map f :=
  Measure.bind_dirac' P f

/-- A move that does nothing: the measure stays. -/
theorem map_id (P : Measure α) : P.map (fun x => x) = P := Measure.map_id'

/-- Two moves are one move. -/
theorem map_map [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (fun x => g (f x)) :=
  Measure.map_map .of_discrete .of_discrete

/-- A move on a point mass moves the point. -/
theorem map_dirac (a : α) (f : α → β) : (dirac a).map f = dirac (f a) :=
  Measure.map_dirac'' a f

/-- A move of a sum is the sum of the moves (given, from Mathlib). -/
theorem map_add (P Q : Measure α) (f : α → β) : (P + Q).map f = P.map f + Q.map f :=
  Measure.map_add P Q .of_discrete

/-- A move of a multiple is the multiple of the move (given, from Mathlib). -/
theorem map_smul (c : ℝ≥0∞) (P : Measure α) (f : α → β) : (c • P).map f = c • P.map f :=
  Measure.map_smul c (Measurable.of_discrete.aemeasurable)

/-- A move after a draw goes into it. -/
theorem map_bind [DiscreteMeasurableSpace β] (P : Measure α) (g : α → Measure β) (f : β → γ) :
    (do_rand let x ← P; g x).map f = (do_rand let x ← P; (g x).map f) :=
  Measure.map_bind' P g f

/-- A move on a draw goes into what follows. -/
theorem bind_map [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (g : β → Measure γ) :
    (do_rand let x ← P.map f; g x) = (do_rand let x ← P; g (f x)) :=
  Measure.bind_map' P f g

/-- Independence: the order of two independent draws does not matter. -/
theorem bind_comm [Countable α] [Countable β] [MeasurableSingletonClass β] [Countable γ] [MeasurableSingletonClass γ]
    (P : Measure α) (Q : Measure β) (f : α → β → Measure γ) :
    (do_rand let x ← P; let y ← Q; f x y) = (do_rand let y ← Q; let x ← P; f x y) :=
  Measure.bind_comm' P Q f

end laws

/-- Independence: two coins, both `true`, is a Ber `p * q`. -/
theorem Ber_and (p q : I) :
    (do_rand let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q) :=
  Measure.twoCoins_and_eq_coin p q

/-- De Morgan. -/
theorem or_eq (x y : Bool) : (x || y) = !(!x && !y) := by cases x <;> cases y <;> rfl

/-- The binomial distribution, by its definition: no throw. -/
theorem binom_zero (p : I) : binom p 0 = dirac 0 := rfl

/-- The binomial distribution, by its definition: one throw more. -/
theorem binom_succ (p : I) (n : ℕ) :
    binom p (n + 1) = (do_rand let X ← Ber p; let Y ← binom p n; dirac (X.toNat + Y)) := rfl

/-! The lemmas the player proves; the game unlocks each after its level. -/

/-- One trial, counted: `binom p 1` is the move `toNat` of `Ber p` (proved by the player in *Binomial*). -/
theorem binom_one (p : I) : binom p 1 = (Ber p).map Bool.toNat := by
  rw [binom_succ, binom_zero]
  simp_rw [dirac_bind, add_zero]
  rw [bind_dirac_eq_map]

/-- One Coin, *Where does the mass go?*: flipped, the Ber has the mass `1 - p` at `true`. -/
theorem Ber_not_true (p : I) : ((Ber p).map not) {true} = σ p := by
  rw [map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add, Ber_false]

/-- Discrete, *Always the same*: a constant move sends all the mass of a distribution to one point
(Mathlib's `Measure.map_const`, there with the total mass `μ univ` in front). -/
theorem map_const (P : Measure Bool) [IsProbabilityMeasure P] (b : Bool) : P.map (fun _ => b) = dirac b := by
  apply bool_ext
  rw [map_true, dirac_true]
  cases b
  · rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, zero_add]
  · rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, mass_total]

/-- One Coin, *Every distribution is a Ber*: with the mass `p` at `true`, it is the Ber `p` (as
Mathlib's `eq_bernoulliMeasure`: the parameter given, not computed from `P`). -/
theorem eq_Ber (P : Measure Bool) [IsProbabilityMeasure P] (p : I) (h : P {true} = p) :
    P = Ber p := by
  apply bool_ext
  rw [Ber_true, h]

/-- World 1, the boss: flipping a Ber swaps the masses `p` and `1 - p`. -/
theorem Ber_not (p : I) : (Ber p).map not = Ber (σ p) := by
  apply bool_ext
  rw [Ber_not_true, Ber_true]

/-- Building with Coins, *A new building block*: one throw more, at the end. -/
theorem binom_succ' (p : I) (n : ℕ) :
    (do_rand let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1) := by
  induction n with
  | zero =>
    rw [binom_zero, binom_succ, binom_zero]
    simp only [dirac_bind, zero_add, add_zero]
  | succ n ih =>
    rw [binom_succ p n, binom_succ p (n + 1), ← ih]
    simp only [bind_bind, dirac_bind, add_assoc]

/-- Building with Coins, *B(2, p) * B(2, p) = B(4, p)*: the sum of independent binomials. -/
theorem binom_add (p : I) (n m : ℕ) :
    (do_rand let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m) := by
  induction m with
  | zero =>
    rw [binom_zero]
    simp only [dirac_bind, add_zero, bind_dirac]
  | succ m ih =>
    rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
    simp only [bind_bind, dirac_bind, add_assoc]

/-- A product of numbers in `[0, 1]`, as a mass. -/
theorem mass_mul (p q : I) : ((p * q : I) : ENNReal) = (p : ENNReal) * (q : ENNReal) := by
  show ENNReal.ofReal ((p : ℝ) * q) = ENNReal.ofReal p * ENNReal.ofReal q
  exact ENNReal.ofReal_mul p.2.1

/-- The mass of a draw that starts with a Ber, at any point: through `true` and through `false`. -/
theorem Ber_bind_apply {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] (p : I)
    (f : Bool → Measure β) (x : β) :
    (do_rand let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x} := by
  rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false]

/-- A point mass at its point. -/
theorem dirac_self {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    dirac a {a} = 1 := by simp

/-- The point mass at `0`, elsewhere. -/
theorem dirac_zero_succ (k : ℕ) : dirac 0 {k + 1} = 0 := by
  rw [dirac_apply]; rfl

/-- One more: the mass at `k + 1` is the old mass at `k`. -/
theorem shift_succ (P : Measure ℕ) (k : ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {k + 1} = P {k} := by
  rw [Measure.bind_apply_singleton, tsum_eq_single k]
  · rw [add_comm 1 k, dirac_self, mul_one]
  · intro b hb
    rw [dirac_apply]; simp; omega

/-- One more is never `0`. -/
theorem shift_zero (P : Measure ℕ) : (do_rand let Y ← P; dirac (1 + Y)) {0} = 0 := by
  rw [Measure.bind_apply_singleton]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  rw [dirac_apply]; simp

/-- Thinning, *Keeping with probability q*: a Ber `p`, and on `true` a Ber `q`. -/
theorem Ber_thin (p q : I) :
    (do_rand let x ← Ber p; bif x then Ber q else dirac false) = Ber (p * q) := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false, dirac_true, Bool.cond_false, mul_zero, add_zero,
    Ber_true, Ber_true, Ber_true, mass_mul]

/-- Binomial: a Ber `p`, then as many coins `q` as it shows. -/
theorem Ber_bind_binom (p q : I) :
    (do_rand let C ← Ber p; binom q C.toNat) = (do_rand let B ← Ber (p * q); dirac B.toNat) := by
  rw [← Ber_thin]
  simp only [bind_bind]
  congr 1
  funext x
  cases x
  · rw [Bool.toNat_false, binom_zero, Bool.cond_false, dirac_bind, Bool.toNat_false]
  · rw [Bool.toNat_true, Bool.cond_true, binom_succ, binom_zero]
    simp only [dirac_bind, add_zero]

/-- The same, with something after it. -/
theorem Ber_bind_binom' {β : Type} [MeasurableSpace β] (p q : I) (f : ℕ → Measure β) :
    (do_rand let C ← Ber p; let U ← binom q C.toNat; f U) = (do_rand let B ← Ber (p * q); f B.toNat) := by
  rw [← bind_bind, Ber_bind_binom, bind_bind]
  exact congrArg _ (funext fun x => dirac_bind _ _)

theorem binom_succ_zero (p : I) (n : ℕ) : binom p (n + 1) {0} = ↑(σ p) * binom p n {0} := by
  rw [binom_succ, Ber_bind_apply]
  simp only [Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac]
  rw [shift_zero, mul_zero, zero_add]

theorem binom_succ_succ (p : I) (n k : ℕ) :
    binom p (n + 1) {k + 1} = ↑p * binom p n {k} + ↑(σ p) * binom p n {k + 1} := by
  rw [binom_succ, Ber_bind_apply]
  simp only [Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac]
  rw [shift_succ]

theorem binom_all_false (p : I) (n : ℕ) : binom p n {0} = ↑(σ p) ^ n := by
  induction n with
  | zero => rw [binom_zero, dirac_self, pow_zero]
  | succ n ih => rw [binom_succ_zero, ih, pow_succ, mul_comm]

theorem binom_above (p : I) (n k : ℕ) : binom p n {n + k + 1} = 0 := by
  induction n generalizing k with
  | zero => rw [zero_add, binom_zero, dirac_zero_succ]
  | succ n ih =>
    rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]

theorem binom_diag (p : I) (n : ℕ) : binom p n {n} = ↑p ^ n := by
  induction n with
  | zero => rw [binom_zero, dirac_self, pow_zero]
  | succ n ih => rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ, mul_comm]

/-- Binomial, the boss: `k` times `true` and `m` times `false`. -/
theorem binom_formula (p : I) (k m : ℕ) :
    binom p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ENNReal) := by
  induction m generalizing k with
  | zero => rw [add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
  | succ m ih =>
    induction k with
    | zero =>
      rw [zero_add, binom_all_false, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    | succ k ih2 =>
      rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2,
        Nat.choose_succ_succ', Nat.cast_add]
      ring

/-- Binomial, thinning: of `binom p n` successes each is kept with probability `q`. -/
theorem binom_thin (p q : I) (n : ℕ) : (do_rand let X ← binom p n; binom q X) = binom (p * q) n := by
  simpa only [Measure.bind_dirac] using Measure.binom_thin p q n

/-! Sequences: `iidSequence n P` draws `n` times from `P`, independently, as a list. -/

theorem seq_zero {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P = dirac [] := rfl

theorem seq_succ {α : Type} [MeasurableSpace α] (P : Measure α) (n : ℕ) :
    iidSequence (n + 1) P = (do_rand let y ← P; let l ← iidSequence n P; dirac (y :: l)) := rfl

theorem seq_succ_apply {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (P : Measure α) (n : ℕ) (a : α) (l : List α) :
    iidSequence (n + 1) P {a :: l} = P {a} * iidSequence n P {l} := by
  rw [Measure.iidSequence, List.replicate_succ, Measure.sequence_cons_apply_cons]
  rfl

theorem seq_zero_nil {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P {[]} = 1 := by
  rw [seq_zero]; exact dirac_self _

theorem count_true_cons (y : Bool) (l : List Bool) : (y :: l).count true = y.toNat + l.count true := by
  cases y <;> simp [add_comm]

/-- Sequences, the boss: `binom p n` counts the `true` in `n` independent coins. -/
theorem binom_eq_count (p : I) (n : ℕ) :
    binom p n = (iidSequence n (Ber p)).map (fun l => l.count true) := by
  induction n with
  | zero => rw [seq_zero, map_dirac, binom_zero]; rfl
  | succ n ih =>
    rw [binom_succ, seq_succ, ih]
    simp only [map_bind, map_dirac, bind_map, count_true_cons]

theorem symm_twice (p : I) : σ (σ p) = p := unitInterval.symm_symm p

/-- Binomial, encore: `true` and `false` swapped. -/
theorem binom_symm (p : I) (k m : ℕ) : binom (σ p) (k + m) {m} = binom p (k + m) {k} := by
  rw [add_comm k m, binom_formula, add_comm m k, binom_formula, symm_twice, Nat.choose_symm_add]
  ring

/-- `1 - (1 - p) = p`, as masses. -/
theorem one_sub_symm (p : I) : 1 - (↑(σ p) : ENNReal) = ↑p := by
  rw [← add_symm_eq_one p, ENNReal.add_sub_cancel_right]
  exact ENNReal.ofReal_ne_top

/-- A number `p ≠ 0` is a mass `≠ 0`. -/
theorem mass_ne_zero {p : I} (h : p ≠ 0) : (↑p : ENNReal) ≠ 0 := by
  show ENNReal.ofReal p ≠ 0
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact lt_of_le_of_ne p.2.1 (fun e => h (Subtype.ext e.symm))

/-- Proved by the player in ℝ≥0∞: what is at most one is finite. -/
theorem ne_top_of_le_one (a : ℝ≥0∞) (h : a ≤ 1) : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h

/-- A number in `[0, 1]` is a finite mass. -/
theorem mass_finite (p : I) : (↑p : ENNReal) ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The rest of `p` to one, as a mass. -/
theorem mass_symm (p : I) : (↑(σ p) : ENNReal) = 1 - ↑p := by
  rw [← add_symm_eq_one p, ENNReal.add_sub_cancel_left (mass_finite p)]

/-- The mass of `1` is `1` (a rule of the game, in *One Coin*). -/
theorem mass_one : ((1 : I) : ENNReal) = 1 := by
  show ENNReal.ofReal 1 = 1
  simp

/-- The mass of `0` is `0`. -/
theorem mass_zero : ((0 : I) : ENNReal) = 0 := by
  show ENNReal.ofReal 0 = 0
  simp

/-- `a + p = 1` says that `a` is the mass `σ p`. -/
theorem eq_symm_of_add (a : ENNReal) (p : I) (h : a + ↑p = 1) : a = ↑(σ p) := by
  rw [← add_symm_eq_one p, add_comm (↑p : ENNReal)] at h
  exact (ENNReal.add_left_inj (mass_finite p)).mp h

theorem Ber_zero : Ber 0 = dirac false := by
  apply bool_ext; rw [Ber_true, dirac_true, Bool.cond_false]
  show ENNReal.ofReal 0 = 0
  simp

theorem Ber_one : Ber 1 = dirac true := by
  apply bool_ext; rw [Ber_true, dirac_true, Bool.cond_true]
  show ENNReal.ofReal 1 = 1
  simp

theorem mass_eq_ofReal (p : I) : (↑p : ENNReal) = ENNReal.ofReal (p : ℝ) := rfl

/-- The order of `I`: a number of `I` is at most one. -/
theorem le_one_I (p : I) : p ≤ 1 := p.2.2

/-- As masses, numbers of `I` keep their order. -/
theorem mass_le_mass {p q : I} (h : p ≤ q) : (↑p : ENNReal) ≤ ↑q := ENNReal.ofReal_le_ofReal h

/-- A number of `I` is at most one as a mass. -/
theorem mass_I_le_one (p : I) : (↑p : ENNReal) ≤ 1 := by
  rw [mass_eq_ofReal, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal p.2.2

/-- Multi-Stage Experiments: a Ber that stays, from the balance of what flows (as masses). -/
theorem Ber_stays (p q r : I) (h : (↑(σ p) * ↑r : ENNReal) = ↑p * ↑(σ q)) :
    (do_rand let x ← Ber p; bif x then Ber q else Ber r) = Ber p := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false]
  rw [Ber_true, Ber_true, Ber_true, Ber_false]
  rw [h, ← mul_add, add_symm_eq_one, mul_one]

/-- Multi-Stage Experiments: a step that is sure, from `true` to `false` and back, is a point mass. -/
theorem not_dirac (x : Bool) : (bif x then dirac false else dirac true) = dirac (!x) := by
  cases x <;> rfl

/-- Multi-Stage Experiments: a Markov chain on `Bool`, started with `P`, each step drawn by `K` from
where the chain is. -/
noncomputable def chain (P : Measure Bool) (K : Bool → Measure Bool) : ℕ → Measure Bool
  | 0 => P
  | n + 1 => do_rand let x ← chain P K n; K x

/-- Multi-Stage Experiments: the chain at the start. -/
theorem chain_zero (P : Measure Bool) (K : Bool → Measure Bool) : chain P K 0 = P := rfl

/-- Multi-Stage Experiments: the chain one step further. -/
theorem chain_succ (P : Measure Bool) (K : Bool → Measure Bool) (n : ℕ) :
    chain P K (n + 1) = (do_rand let x ← chain P K n; K x) := rfl

/-- Multi-Stage Experiments: a distribution that one step keeps is kept for ever. -/
theorem chain_stays (P : Measure Bool) (K : Bool → Measure Bool) (h : (do_rand let x ← P; K x) = P)
    (n : ℕ) : chain P K n = P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain_succ, ih, h]

/-- Counting: the majority of three, counted, is the majority with `&&` and `||`. -/
theorem majority_count (x y z : Bool) :
    decide (2 ≤ x.toNat + (y.toNat + z.toNat)) = (x && y || x && z || y && z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem count_false_cons (y : Bool) (l : List Bool) :
    (y :: l).count false = (!y).toNat + l.count false := by
  cases y <;> simp [add_comm]

/-- Sequences: one more entry in front, one more factor. -/
theorem mass_cons (p : I) (y : Bool) (l : List Bool) :
    Ber p {y} * ((↑p : ENNReal) ^ l.count true * (↑(σ p) : ENNReal) ^ l.count false) =
      (↑p : ENNReal) ^ (y :: l).count true * (↑(σ p) : ENNReal) ^ (y :: l).count false := by
  rw [count_true_cons, count_false_cons]
  cases y
  · rw [Ber_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
    ring
  · rw [Ber_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
    ring

/-- Sequences: the mass of a list depends only on its numbers of `true` and `false`. -/
theorem seq_mass (p : I) (l : List Bool) :
    iidSequence l.length (Ber p) {l} =
      (↑p : ENNReal) ^ l.count true * (↑(σ p) : ENNReal) ^ l.count false := by
  induction l with
  | nil =>
    rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
    ring
  | cons y l ih => rw [List.length_cons, seq_succ_apply, ih, mass_cons]

/-! Counting (since 2026-12-09, the user: the binomial formula by counting the lists). -/

/-- The lists of `n` trials with `k` times `true`. -/
def lists : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | n + 1, 0 => (lists n 0).image (false :: ·)
  | n + 1, k + 1 => (lists n k).image (true :: ·) ∪ (lists n (k + 1)).image (false :: ·)

/-- A list of `lists n k` has `n` entries, `k` of them `true`. -/
theorem mem_lists {n k : ℕ} {l : List Bool} (h : l ∈ lists n k) : l.length = n ∧ l.count true = k := by
  induction n generalizing k l with
  | zero =>
    cases k with
    | zero => simp [lists] at h; simp [h]
    | succ k => simp [lists] at h
  | succ n ih =>
    cases k with
    | zero =>
      simp only [lists, Finset.mem_image] at h
      obtain ⟨l', h', rfl⟩ := h
      have := ih h'; simp [this.1, this.2]
    | succ k =>
      simp only [lists, Finset.mem_union, Finset.mem_image] at h
      rcases h with ⟨l', h', rfl⟩ | ⟨l', h', rfl⟩
      · have := ih h'; simp [this.1, this.2]
      · have := ih h'; simp [this.1, this.2]

theorem lists_disjoint (n k : ℕ) :
    Disjoint ((lists n k).image (true :: ·)) ((lists n (k + 1)).image (false :: ·)) := by
  rw [Finset.disjoint_left]
  intro l h1 h2
  simp only [Finset.mem_image] at h1 h2
  obtain ⟨a, -, rfl⟩ := h1; obtain ⟨b, -, hb⟩ := h2
  simp at hb

/-- No trial: one list, the empty one. -/
theorem card_lists_zero_zero : (lists 0 0).card = 1 := rfl

/-- No trial: no list with a `true`. -/
theorem card_lists_zero_succ (k : ℕ) : (lists 0 (k + 1)).card = 0 := rfl

/-- One trial more, no `true`: `false` in front. -/
theorem card_lists_succ_zero (n : ℕ) : (lists (n + 1) 0).card = (lists n 0).card := by
  rw [lists, Finset.card_image_of_injective _ List.cons_injective]

/-- One trial more: `true` in front, or `false` in front. -/
theorem card_lists_succ_succ (n k : ℕ) :
    (lists (n + 1) (k + 1)).card = (lists n k).card + (lists n (k + 1)).card := by
  rw [lists, Finset.card_union_of_disjoint (lists_disjoint n k), Finset.card_image_of_injective _ List.cons_injective,
    Finset.card_image_of_injective _ List.cons_injective]

/-- Counting (proved by the player in *Binomial*): `n choose k` lists of `n` trials have `k` times `true`. -/
theorem card_lists (n k : ℕ) : (lists n k).card = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [card_lists_zero_zero, Nat.choose_zero_right]
    | succ k => rw [card_lists_zero_succ, Nat.choose_zero_succ]
  | succ n ih =>
    cases k with
    | zero => rw [card_lists_succ_zero, ih, Nat.choose_zero_right, Nat.choose_zero_right]
    | succ k => rw [card_lists_succ_succ, ih, ih, Nat.choose_succ_succ']

/-- Each trial is `true` or `false` (proved by the player in *Binomial*). -/
theorem count_add (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [count_true_cons, count_false_cons, List.length_cons, ← ih]
    cases y
    · rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true]; ring
    · rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false]; ring

/-- The `false` are the rest (proved by the player in *Binomial*). -/
theorem count_false_eq (l : List Bool) : l.count false = l.length - l.count true := by
  rw [← count_add l, Nat.add_sub_cancel_left]

/-- All lists with `k` times `true` in `k + m` trials have the same mass (proved by the player). -/
theorem mass_of_count (p : I) (k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) :
    iidSequence (k + m) (Ber p) {l} = ↑p ^ k * ↑(σ p) ^ m := by
  rw [← h1, seq_mass, count_false_eq, h2, h1, Nat.add_sub_cancel_left]

/-- The mass of `k` times `true`: the sum of the masses of the lists with `k` times `true`. -/
theorem seq_count_apply (p : I) (n k : ℕ) :
    (iidSequence n (Ber p)).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, iidSequence n (Ber p) {l} := by
  rw [← binom_eq_count]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [lists, binom_zero, seq_zero_nil]
    | succ k => simp [lists, binom_zero, dirac_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom_succ_zero, ih, lists, Finset.sum_image (fun a _ b _ h => List.cons_injective h), Finset.mul_sum]
      simp only [seq_succ_apply, Ber_false]
    | succ k =>
      rw [binom_succ_succ, ih, ih, lists, Finset.sum_union (lists_disjoint n k),
        Finset.sum_image (fun a _ b _ h => List.cons_injective h),
        Finset.sum_image (fun a _ b _ h => List.cons_injective h), Finset.mul_sum, Finset.mul_sum]
      simp only [seq_succ_apply, Ber_true, Ber_false]

/-- A sum over the lists with `k` times `true` in `n` trials, of terms all equal to `c`. -/
theorem sum_lists {n k : ℕ} {f : List Bool → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ l : List Bool, l.length = n → l.count true = k → f l = c) :
    ∑ l ∈ lists n k, f l = (lists n k).card * c := by
  rw [Finset.sum_congr rfl (fun l hl => h l (mem_lists hl).1 (mem_lists hl).2), Finset.sum_const, nsmul_eq_mul]

theorem mass_mul_div (p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a := by
  rw [mul_comm]; exact ENNReal.mul_div_cancel_right (mass_ne_zero h) (mass_finite p)

/-- The mass of a power. -/
theorem mass_pow (p : I) (n : ℕ) : (↑(p ^ n) : ℝ≥0∞) = ↑p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mass_one]
  | succ n ih => rw [pow_succ, pow_succ, mass_mul, ih]

-- (`push_cast` moves the arrows of masses inward, and knows `σ (σ p) = p`)
attribute [push_cast] mass_mul mass_zero mass_one symm_twice mass_pow

/-! Hypergeometric, drawn ball by ball (back on 2026-12-05, after Multi-Stage Experiments). -/

/-- The chance to draw a white ball from an urn with `w` white and `b` black balls (`0` for an empty urn). -/
noncomputable def frac (w b : ℕ) : I :=
  ⟨(w : ℝ) / (w + b), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]) (by positivity)⟩

/-- The hypergeometric distribution, drawn ball by ball: the number of white balls in `n` draws
without replacement from an urn with `w` white and `b` black balls. -/
noncomputable def hyper : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | w, b, n + 1 => do_rand let X ← Ber (frac w b); bif X then (do_rand let Y ← hyper (w - 1) b n; dirac (1 + Y)) else hyper w (b - 1) n

theorem hyper_zero (w b : ℕ) : hyper w b 0 = dirac 0 := rfl

theorem hyper_succ (w b n : ℕ) : hyper w b (n + 1) =
    (do_rand let X ← Ber (frac w b); bif X then (do_rand let Y ← hyper (w - 1) b n; dirac (1 + Y)) else hyper w (b - 1) n) := rfl

theorem frac_zero (b : ℕ) : frac 0 b = 0 := by
  apply Subtype.ext; simp [frac]

theorem frac_white (w : ℕ) : frac (w + 1) 0 = 1 := by
  apply Subtype.ext
  show ((↑(w + 1) : ℝ) / (↑(w + 1) + ↑(0 : ℕ))) = 1
  rw [Nat.cast_zero, add_zero]
  exact div_self (by positivity)

/-- Surely `1`: no mass at `0`. -/
theorem dirac_one_zero : (dirac 1 : Measure ℕ) {0} = 0 := by
  rw [dirac_apply]; rfl

theorem hyper_one_one (w b : ℕ) : hyper w b 1 {1} = ↑(frac w b) := by
  rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_zero, hyper_zero,
    dirac_self, dirac_zero_succ, mul_one, mul_zero, add_zero]

theorem hyper_one_zero (w b : ℕ) : hyper w b 1 {0} = ↑(σ (frac w b)) := by
  rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_zero, hyper_zero, dirac_self,
    mul_zero, zero_add, mul_one]

theorem hyper_black (b n : ℕ) : hyper 0 b n = dirac 0 := by
  induction' n with n ih generalizing b
  rw [hyper_zero]
  rw [hyper_succ, frac_zero, Ber_zero, dirac_bind, Bool.cond_false, ih]

theorem hyper_white (w : ℕ) : hyper w 0 w = dirac w := by
  induction' w with w ih
  rw [hyper_zero]
  rw [hyper_succ, frac_white, Ber_one, dirac_bind, Bool.cond_true, Nat.add_sub_cancel, ih, dirac_bind,
    add_comm]

/-- Hypergeometric: drawing all the balls, one has all the white ones. -/
theorem hyper_all (w b : ℕ) : hyper w b (w + b) = dirac w := by
  induction' w with w ih generalizing b
  rw [zero_add, hyper_black]
  induction' b with b ih2
  rw [add_zero, hyper_white]
  rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc,
    ih, dirac_bind, add_comm 1 w]
  simp_rw [Bool.cond_self]
  rw [Ber_unused]

theorem mass_mul_real (p q : I) : (↑p : ENNReal) * ↑q = ENNReal.ofReal ((p : ℝ) * q) :=
  (ENNReal.ofReal_mul p.2.1).symm

theorem symm_real (p : I) : ((σ p : I) : ℝ) = 1 - p := unitInterval.coe_symm_eq p

theorem frac_real (w b : ℕ) : ((frac w b : I) : ℝ) = (w : ℝ) / ((w : ℝ) + b) := rfl

/-- Hypergeometric: a balance in `ℝ` is a balance of the masses. -/
theorem balance_of_real (p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) :
    (↑(σ p) * ↑r : ENNReal) = ↑p * ↑(σ q) := by
  rw [mass_mul_real, mass_mul_real, symm_real, symm_real, h]

/-- Hypergeometric, the boss: the second ball is white as often as the first. -/
theorem second_ball (w b : ℕ) :
    (do_rand let X ← Ber (frac (w + 1) (b + 1)); bif X then Ber (frac w (b + 1)) else Ber (frac (w + 1) b)) =
      Ber (frac (w + 1) (b + 1)) := by
  apply Ber_stays
  apply balance_of_real
  rw [frac_real, frac_real, frac_real]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Given (Hypergeometric): a mass plus a product of masses, as the mass of the same in `ℝ`. -/
theorem mass_add_mul_real (p q r : I) :
    (↑p : ENNReal) + ↑q * ↑r = ENNReal.ofReal ((p : ℝ) + q * r) := by
  rw [mass_mul_real, mass_eq_ofReal p, ← ENNReal.ofReal_add p.2.1 (mul_nonneg q.2.1 r.2.1)]

/-- Hypergeometric: a mixture computed in `ℝ` is one of the masses. -/
theorem mix_of_real (p q r : I) (h : (p : ℝ) + (1 - p) * q = r) :
    (↑p : ENNReal) + ↑(σ p) * ↑q = ↑r := by
  rw [mass_add_mul_real, symm_real, h]
  rfl

/-- Hypergeometric, the boss: one white ball among `m + n + 1`; it is among the first `n + 1` draws
with chance `(n + 1) / (m + n + 1)`, so its place is uniform. -/
theorem white_ball_place (m n : ℕ) : hyper 1 (m + n) (n + 1) {1} = ↑(frac (n + 1) m) := by
  induction' n with n ih
  · rw [add_zero, zero_add, hyper_one_one]
  · rw [← add_assoc, hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, tsub_self,
      hyper_black, dirac_self, Nat.add_sub_cancel, ih, mul_one]
    apply mix_of_real
    rw [frac_real, frac_real, frac_real]
    push_cast
    field_simp
    ring

/-! The hypergeometric probabilities: what `hyper`, drawn ball by ball, gives (not a level yet). -/

/-- Hypergeometric: never more white balls than draws. -/
theorem hyper_above (w b n k : ℕ) (h : n < k) : hyper w b n {k} = 0 := by
  induction n generalizing w b k with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hyper_zero, dirac_zero_succ]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, ih _ _ _ (by omega),
      ih _ _ _ (by omega), mul_zero, mul_zero, add_zero]

/-- A mass times a number of `ℝ≥0∞` from `ℝ`. -/
theorem mass_mul_ofReal (p : I) (x : ℝ) : (↑p : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal (p * x) := by
  rw [mass_eq_ofReal, ← ENNReal.ofReal_mul p.2.1]

/-- The first ball white: its part of the mass at `k`. -/
theorem hyper_part_white (w b k m n : ℕ) (hkm : k + m = n + 1) (hn : n + 1 ≤ w + b) :
    (w : ℝ) / (w + b) * (if k = 0 then 0 else ((w - 1).choose (k - 1) * b.choose m : ℝ) / (w - 1 + b).choose n) =
      k / (n + 1) * ((w.choose k * b.choose m : ℝ) / (w + b).choose (n + 1)) := by
  rcases k with _ | k
  · simp
  rcases w with _ | w
  · simp
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq w k
  have h2 := Nat.add_one_mul_choose_eq (w + b) n
  have c1 : ((w + b).choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have c2 : ((w + b + 1).choose (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h1' : ((w : ℝ) + 1) * w.choose k = (w + 1).choose (k + 1) * (k + 1) := by exact_mod_cast h1
  have h2' : ((w : ℝ) + b + 1) * (w + b).choose n = (w + b + 1).choose (n + 1) * (n + 1) := by exact_mod_cast h2
  rw [show w + 1 + b = w + b + 1 by omega]
  push_cast
  field_simp
  linear_combination (b.choose m * (n + 1) * (w + b + 1).choose (n + 1) : ℝ) * h1' -
    ((k + 1) * (w + 1).choose (k + 1) * b.choose m : ℝ) * h2'

/-- The first ball black: its part of the mass at `k`. -/
theorem hyper_part_black (w b k m n : ℕ) (hkm : k + m = n + 1) (hn : n + 1 ≤ w + b) :
    (b : ℝ) / (w + b) * (if m = 0 then 0 else (w.choose k * (b - 1).choose (m - 1) : ℝ) / (w + (b - 1)).choose n) =
      m / (n + 1) * ((w.choose k * b.choose m : ℝ) / (w + b).choose (n + 1)) := by
  rcases m with _ | m
  · simp
  rcases b with _ | b
  · simp
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq b m
  have h2 := Nat.add_one_mul_choose_eq (w + b) n
  have c1 : ((w + b).choose n : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have c2 : ((w + b + 1).choose (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have h1' : ((b : ℝ) + 1) * b.choose m = (b + 1).choose (m + 1) * (m + 1) := by exact_mod_cast h1
  have h2' : ((w : ℝ) + b + 1) * (w + b).choose n = (w + b + 1).choose (n + 1) * (n + 1) := by exact_mod_cast h2
  rw [show w + (b + 1) = w + b + 1 by omega]
  push_cast
  field_simp
  linear_combination (w.choose k * (n + 1) * (w + b + 1).choose (n + 1) : ℝ) * h1' -
    ((m + 1) * (b + 1).choose (m + 1) * w.choose k : ℝ) * h2'

/-- `hyper_apply`, by induction on the number of draws. -/
theorem hyper_apply_aux (n : ℕ) : ∀ w b k m, k + m = n → n ≤ w + b →
    hyper w b n {k} = ENNReal.ofReal ((w.choose k * b.choose m : ℝ) / (w + b).choose n) := by
  induction n with
  | zero =>
    intro w b k m hkm _
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
    simp [hyper_zero]
  | succ n ih =>
    intro w b k m hkm hn
    rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false]
    -- the first ball: white with `frac w b`, then `k - 1` white among `n`; black, then `k` white
    have T1 : (↑(frac w b) : ENNReal) * (do_rand let Y ← hyper (w - 1) b n; dirac (1 + Y)) {k} =
        ENNReal.ofReal (frac w b * (if k = 0 then 0 else
          ((w - 1).choose (k - 1) * b.choose m : ℝ) / (w - 1 + b).choose n)) := by
      rcases k with _ | k
      · simp only [shift_zero, mul_zero, ↓reduceIte, ENNReal.ofReal_zero]
      rcases w with _ | w
      · rw [frac_zero, mass_zero, zero_mul]; simp
      simp only [shift_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih w b k m (by omega) (by omega), mass_mul_ofReal]
    have T2 : (↑(σ (frac w b)) : ENNReal) * hyper w (b - 1) n {k} =
        ENNReal.ofReal (σ (frac w b) * (if m = 0 then 0 else
          (w.choose k * (b - 1).choose (m - 1) : ℝ) / (w + (b - 1)).choose n)) := by
      rcases m with _ | m
      · rw [hyper_above _ _ _ _ (by omega)]; simp only [mul_zero, ↓reduceIte, ENNReal.ofReal_zero]
      rcases b with _ | b
      · obtain ⟨w, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
        rw [frac_white, symm_one, mass_zero, zero_mul]; simp
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih w b k m (by omega) (by omega), mass_mul_ofReal]
    rw [T1, T2, ← ENNReal.ofReal_add (mul_nonneg (frac w b).2.1 (by split_ifs <;> positivity))
      (mul_nonneg (σ (frac w b)).2.1 (by split_ifs <;> positivity))]
    congr 1
    have hN : (w : ℝ) + b ≠ 0 := by exact_mod_cast (show w + b ≠ 0 by omega)
    rw [symm_real, frac_real, show (1 : ℝ) - w / (w + b) = b / (w + b) by field_simp; ring,
      hyper_part_white w b k m n hkm hn, hyper_part_black w b k m n hkm hn, ← add_mul, ← add_div]
    rw [show (k : ℝ) + m = n + 1 by exact_mod_cast hkm, div_self (by positivity), one_mul]

/-- The hypergeometric distribution: drawing `k + m` balls one by one without putting them back,
from `w` white and `b` black, gives `k` white (and `m` black) with the probability
`(w choose k) (b choose m) / ((w + b) choose (k + m))`, as for `k + m` balls taken at once. -/
theorem hyper_apply (w b k m : ℕ) (h : k + m ≤ w + b) :
    hyper w b (k + m) {k} = ENNReal.ofReal ((w.choose k * b.choose m : ℝ) / (w + b).choose (k + m)) :=
  hyper_apply_aux _ w b k m rfl h


/-! Drawing as a list (since 2026-12-10, the user): the hypergeometric formula by counting. -/

/-- The draws without replacement from `w` white and `b` black balls, as a list (`true` is white):
after a white ball the urn has one white ball less, after a black one one black ball less. -/
noncomputable def urnSeq : ℕ → ℕ → ℕ → Measure (List Bool)
  | _, _, 0 => dirac []
  | w, b, n + 1 => do_rand let X ← Ber (frac w b); let l ← (bif X then urnSeq (w - 1) b n else urnSeq w (b - 1) n); dirac (X :: l)

theorem urn_zero (w b : ℕ) : urnSeq w b 0 = dirac [] := rfl

theorem urn_succ (w b n : ℕ) : urnSeq w b (n + 1) =
    (do_rand let X ← Ber (frac w b); let l ← (bif X then urnSeq (w - 1) b n else urnSeq w (b - 1) n); dirac (X :: l)) := rfl

theorem urn_zero_nil (w b : ℕ) : urnSeq w b 0 {[]} = 1 := by
  rw [urn_zero]; exact dirac_self _

theorem urn_succ_apply (w b n : ℕ) (y : Bool) (l : List Bool) :
    urnSeq w b (n + 1) {y :: l} = Ber (frac w b) {y} * (bif y then urnSeq (w - 1) b n else urnSeq w (b - 1) n) {l} := by
  rw [urn_succ, Measure.bind_apply_singleton, tsum_eq_single y]
  · rw [Measure.bind_apply_singleton, tsum_eq_single l]
    · simp
    · intro l' hl'; simp [hl']
  · intro a' ha'
    simp [Measure.bind_apply_singleton, ha']

/-- Two `do_rand` blocks after a trial agree when they agree after `true` and after `false`. -/
theorem bind_bool_congr {β : Type} [MeasurableSpace β] (P : Measure Bool) {f g : Bool → Measure β}
    (ht : f true = g true) (hf : f false = g false) : P.bind f = P.bind g := by
  congr 1; funext X; cases X
  · exact hf
  · exact ht

theorem hyper_succ_succ (w b n k : ℕ) :
    hyper w b (n + 1) {k + 1} = ↑(frac w b) * hyper (w - 1) b n {k} + ↑(σ (frac w b)) * hyper w (b - 1) n {k + 1} := by
  rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ]

theorem hyper_succ_zero (w b n : ℕ) : hyper w b (n + 1) {0} = ↑(σ (frac w b)) * hyper w (b - 1) n {0} := by
  rw [hyper_succ, Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_zero, mul_zero, zero_add]

/-- `hyper` counts the white balls in the draws (proved by the player in *Hypergeometric*). -/
theorem hyper_eq_count (w b n : ℕ) : hyper w b n = (urnSeq w b n).map (fun l => l.count true) := by
  induction n generalizing w b with
  | zero => rw [urn_zero, map_dirac, hyper_zero]; rfl
  | succ n ih =>
    rw [hyper_succ, urn_succ, map_bind]
    apply bind_bool_congr
    · simp only [Bool.cond_true, ih, map_bind, map_dirac, bind_map, count_true_cons, Bool.toNat_true]
    · simp only [Bool.cond_false, ih, map_bind, map_dirac, count_true_cons, Bool.toNat_false, zero_add]
      rw [bind_dirac_eq_map]

theorem frac_mul (w b : ℕ) : (↑(frac (w + 1) b) : ℝ≥0∞) * ((w + 1 + b : ℕ) : ℝ≥0∞) = ((w + 1 : ℕ) : ℝ≥0∞) := by
  show ENNReal.ofReal ((↑(w + 1) : ℝ) / (↑(w + 1) + ↑b)) * _ = _
  rw [← ENNReal.ofReal_natCast (w + 1 + b), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast (w + 1)]
  congr 1
  push_cast
  field_simp

theorem symm_frac_mul (w b : ℕ) : (↑(σ (frac w (b + 1))) : ℝ≥0∞) * ((w + (b + 1) : ℕ) : ℝ≥0∞) = ((b + 1 : ℕ) : ℝ≥0∞) := by
  show ENNReal.ofReal (1 - (↑w : ℝ) / (↑w + ↑(b + 1))) * _ = _
  rw [← ENNReal.ofReal_natCast (w + (b + 1)), ← ENNReal.ofReal_mul (by
      rw [sub_nonneg]; exact div_le_one_of_le₀ (by push_cast; linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]) (by positivity)),
    ← ENNReal.ofReal_natCast (b + 1)]
  congr 1
  push_cast
  field_simp
  ring

/-- A white ball first, out of `w + 1` white and `b` black: one factor `w + 1` more. -/
theorem urn_white (w b : ℕ) (l : List Bool) :
    urnSeq (w + 1) b (l.length + 1) {true :: l} * ((w + 1 + b).descFactorial (l.length + 1) : ℝ≥0∞) =
      (w + 1 : ℝ≥0∞) * (urnSeq w b l.length {l} * ((w + b).descFactorial l.length : ℝ≥0∞)) := by
  rw [urn_succ_apply, Ber_true, Bool.cond_true, Nat.add_sub_cancel, show w + 1 + b = (w + b) + 1 by ring,
    Nat.succ_descFactorial_succ]
  have h := frac_mul w b
  push_cast at h ⊢
  calc (↑(frac (w + 1) b) : ℝ≥0∞) * urnSeq w b l.length {l} * ((↑w + ↑b + 1) * ↑((w + b).descFactorial l.length))
      = ((↑(frac (w + 1) b) : ℝ≥0∞) * (↑w + 1 + ↑b)) * (urnSeq w b l.length {l} * ↑((w + b).descFactorial l.length)) := by ring
    _ = _ := by rw [h]

/-- A black ball first, out of `w` white and `b + 1` black: one factor `b + 1` more. -/
theorem urn_black (w b : ℕ) (l : List Bool) :
    urnSeq w (b + 1) (l.length + 1) {false :: l} * ((w + (b + 1)).descFactorial (l.length + 1) : ℝ≥0∞) =
      (b + 1 : ℝ≥0∞) * (urnSeq w b l.length {l} * ((w + b).descFactorial l.length : ℝ≥0∞)) := by
  rw [urn_succ_apply, Ber_false, Bool.cond_false, Nat.add_sub_cancel, show w + (b + 1) = (w + b) + 1 by ring,
    Nat.succ_descFactorial_succ]
  have h := symm_frac_mul w b
  push_cast at h ⊢
  calc (↑(σ (frac w (b + 1))) : ℝ≥0∞) * urnSeq w b l.length {l} * ((↑w + ↑b + 1) * ↑((w + b).descFactorial l.length))
      = ((↑(σ (frac w (b + 1))) : ℝ≥0∞) * (↑w + (↑b + 1))) * (urnSeq w b l.length {l} * ↑((w + b).descFactorial l.length)) := by ring
    _ = _ := by rw [h]

/-- No white ball in the urn: none is drawn. -/
theorem urn_white_none (b : ℕ) (l : List Bool) : urnSeq 0 b (l.length + 1) {true :: l} = 0 := by
  rw [urn_succ_apply, frac_zero, Ber_zero, dirac_true, Bool.cond_false, zero_mul]

/-- No black ball in the urn: none is drawn (or the urn is empty). -/
theorem urn_black_none (w : ℕ) (l : List Bool) :
    urnSeq w 0 (l.length + 1) {false :: l} * (w.descFactorial (l.length + 1) : ℝ≥0∞) = 0 := by
  cases w with
  | zero => rw [Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
  | succ w => rw [urn_succ_apply, frac_white, Ber_one, dirac_false, Bool.cond_true, zero_mul, zero_mul]

/-- The mass of a list of draws, times the ways to draw so many balls in order (proved by the player). -/
theorem urn_mass (l : List Bool) (w b : ℕ) :
    urnSeq w b l.length {l} * ((w + b).descFactorial l.length : ℝ≥0∞) =
      (w.descFactorial (l.count true) : ℝ≥0∞) * (b.descFactorial (l.count false) : ℝ≥0∞) := by
  induction l generalizing w b with
  | nil => simp [urn_zero_nil]
  | cons y l ih =>
    rw [List.length_cons, count_true_cons, count_false_cons]
    cases y
    · rw [Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1]
      cases b with
      | zero => rw [add_zero, urn_black_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
      | succ b => rw [urn_black, ih, Nat.succ_descFactorial_succ]; push_cast; ring
    · rw [Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1]
      cases w with
      | zero => rw [urn_white_none, zero_mul, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul]
      | succ w => rw [urn_white, ih, Nat.succ_descFactorial_succ]; push_cast; ring

/-- The mass of `k` white: the sum over the lists with `k` times `true`. -/
theorem urn_count_apply (w b n k : ℕ) :
    (urnSeq w b n).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, urnSeq w b n {l} := by
  rw [← hyper_eq_count]
  induction n generalizing w b k with
  | zero =>
    cases k with
    | zero => simp [lists, hyper_zero, urn_zero_nil]
    | succ k => simp [lists, hyper_zero, dirac_zero_succ]
  | succ n ih =>
    cases k with
    | zero =>
      rw [hyper_succ_zero, ih, lists, Finset.sum_image (fun a _ b _ h => List.cons_injective h), Finset.mul_sum]
      simp only [urn_succ_apply, Ber_false, Bool.cond_false]
    | succ k =>
      rw [hyper_succ_succ, ih, ih, lists, Finset.sum_union (lists_disjoint n k),
        Finset.sum_image (fun a _ b _ h => List.cons_injective h),
        Finset.sum_image (fun a _ b _ h => List.cons_injective h), Finset.mul_sum, Finset.mul_sum]
      simp only [urn_succ_apply, Ber_true, Ber_false, Bool.cond_true, Bool.cond_false]

/-- All lists with `k` white and `m` black have the same mass (proved by the player). -/
theorem urn_mass_of_count (w b k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) :
    urnSeq w b (k + m) {l} * ((w + b).descFactorial (k + m) : ℝ≥0∞) =
      (w.descFactorial k : ℝ≥0∞) * (b.descFactorial m : ℝ≥0∞) := by
  rw [← h1, urn_mass, count_false_eq, h2, h1, Nat.add_sub_cancel_left]

/-- From ordered draws to choices: the numbers of ways in order are `k!`, `m!` and `(k + m)!` times the
numbers of choices. -/
theorem hyper_choose (w b k m : ℕ)
    (h : hyper w b (k + m) {k} * ((w + b).descFactorial (k + m) : ℝ≥0∞) =
      ((k + m).choose k : ℝ≥0∞) * ((w.descFactorial k : ℝ≥0∞) * (b.descFactorial m : ℝ≥0∞))) :
    hyper w b (k + m) {k} * ((w + b).choose (k + m) : ℝ≥0∞) = (w.choose k : ℝ≥0∞) * (b.choose m : ℝ≥0∞) := by
  have hf : ((k + m).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have ht : ((k + m).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_left_inj hf ht]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at h
  have hfac : ((k + m).factorial : ℝ≥0∞) = ((k + m).choose k : ℝ≥0∞) * k.factorial * m.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  push_cast at h
  rw [hfac] at h ⊢
  calc hyper w b (k + m) {k} * ↑((w + b).choose (k + m)) * (↑((k + m).choose k) * ↑k.factorial * ↑m.factorial)
      = hyper w b (k + m) {k} * (↑((k + m).choose k) * ↑k.factorial * ↑m.factorial * ↑((w + b).choose (k + m))) := by ring
    _ = _ := by rw [h]; ring

/-- Hypergeometric, the boss: the formula, by counting (proved by the player). -/
theorem hyper_formula (w b k m : ℕ) :
    hyper w b (k + m) {k} * ((w + b).choose (k + m) : ℝ≥0∞) = (w.choose k : ℝ≥0∞) * (b.choose m : ℝ≥0∞) := by
  apply hyper_choose
  rw [hyper_eq_count, urn_count_apply, Finset.sum_mul, sum_lists (urn_mass_of_count w b k m), card_lists]

end ProbGame

open ProbGame

-- (the game's simp is simp only with a fixed list of rules: some of them are unused in a goal)
set_option linter.unusedSimpArgs false

-- (`map_bind` and `bind_map` are also laws of Lean's core for every monad: in the game they are the
-- laws of measures, so that `simp [map_bind]` and `rw [bind_map]` are not ambiguous)
macro "map_bind" : term => `(ProbGame.map_bind)
macro "bind_map" : term => `(ProbGame.bind_map)
-- (and `map_add`, `map_smul`: in Mathlib also the laws of additive and linear maps)
macro "map_add" : term => `(ProbGame.map_add)
macro "map_smul" : term => `(ProbGame.map_smul)
