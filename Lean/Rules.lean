/-!
# The rules of the proof game

The context in which the levels are proved (base: the unbundled discrete measures of the journal,
`import Journal.Notes.RandDoUnbundled`: a distribution is a plain `Measure`, as in Mathlib). The
player sees `Ber p`, `binom p n`, `dirac`, `draw` blocks and `P.map f`, and the mass of `P` at a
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
open scoped ENNReal NNReal DiscreteFallback Finset

/-- `draw`: the game's name for the journal's `do_rand`, do-notation for `Measure` (`let x ← P` is
`P.bind`, a last line `dirac e` returns `e`). -/
syntax (name := ProbGame.drawBlock) "draw " doSeq : term
macro_rules (kind := ProbGame.drawBlock)
  | `(draw $s) => `(do_rand $s)

open Lean Elab Term Meta in
/-- `draw` as the game writes it: a `Measure` also where nothing else says so (`(draw …) {b}`),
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
/-- A bind is printed as the game writes it, as a `draw` block (not Mathlib's `f ∘ₘ P`):
`let x ← P`, then what follows; a `draw` block there is spliced in (`dirac e` at its end stays
`dirac e`: the game writes `dirac`, not `return`). Where the function after it is not written out (`P.bind f`, or a hole `?f` in a message
of Lean), it stays `P.bind f`, as Mathlib writes it: so `(draw let x ← P; f x) = P.bind f` shows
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
      | `(draw $[$items]*) => pure items
      | _ => pure #[← `(Parser.Term.doSeqItem| $body:term)]
    `(draw $first $rest*)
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
`draw let a ← P; f a` at `b` is the sum over the first steps `a` of the mass `P {a}` times the
mass of `f a` at `b`. -/
theorem bind_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (f : α → Measure β) (b : β) :
    (draw let a ← P; f a) {b} = ∑ a, P {a} * f a {b} := by
  rw [Measure.bind_apply_singleton, tsum_fintype]

/-- The mass of a bind at `true`: through `true` and through `false` (Building with coins). -/
theorem bind_true (P : Measure Bool) (f : Bool → Measure Bool) :
    (draw let x ← P; f x) {true} = P {true} * f true {true} + P {false} * f false {true} := by
  rw [bind_apply, Fintype.sum_bool]

/-- The mass of a bind at `false`: through `true` and through `false`. -/
theorem bind_false (P : Measure Bool) (f : Bool → Measure Bool) :
    (draw let x ← P; f x) {false} = P {true} * f true {false} + P {false} * f false {false} := by
  rw [bind_apply, Fintype.sum_bool]

/-- Two draws in a row give a probability measure (proved by the player in *Coins*). -/
theorem prob_bind (P : Measure Bool) (f : Bool → Measure Bool) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (f true)] [IsProbabilityMeasure (f false)] :
    IsProbabilityMeasure (draw let x ← P; f x) := by
  rw [prob_bool, bind_true, bind_false, add_add_add_comm, ← mul_add, ← mul_add,
    mass_total (f true), mass_total (f false), mul_one, mul_one, mass_total P]

/-- A draw whose outcome is not used changes nothing. -/
theorem prob_unused {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    [IsProbabilityMeasure P] (Q : Measure β) : (draw let _ ← P; Q) = Q :=
  Measure.bind_const' P Q

/-- A Ber whose result is not used changes nothing. -/
theorem Ber_unused {β : Type} [MeasurableSpace β] (p : I) (Q : Measure β) :
    (draw let _ ← Ber p; Q) = Q :=
  prob_unused (Ber p) Q

/-! The laws of `dirac`, `bind` and `map`, with Mathlib's names; on a discrete space without the
conditions of measurability. -/

section laws

variable {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- A draw from a point mass is no draw. -/
theorem dirac_bind (a : α) (f : α → Measure β) : (draw let x ← dirac a; f x) = f a :=
  Measure.dirac_bind' a f

/-- Drawing and returning what was drawn changes nothing. (Written with `bind`: `draw` itself
already makes `let x ← P; dirac x` into `P`.) -/
theorem bind_dirac (P : Measure α) : P.bind (fun x => dirac x) = P :=
  Measure.bind_dirac

/-- A `draw` block in a `draw` block is one `draw` block. -/
theorem bind_bind [DiscreteMeasurableSpace β] (P : Measure α) (f : α → Measure β) (g : β → Measure γ) :
    (draw let y ← (draw let x ← P; f x); g y) = (draw let x ← P; let y ← f x; g y) :=
  Measure.bind_bind' P f g

/-- A move is a draw and then a point mass. -/
theorem bind_dirac_eq_map (P : Measure α) (f : α → β) : (draw let x ← P; dirac (f x)) = P.map f :=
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
    (draw let x ← P; g x).map f = (draw let x ← P; (g x).map f) :=
  Measure.map_bind' P g f

/-- A move on a draw goes into what follows. -/
theorem bind_map [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (g : β → Measure γ) :
    (draw let x ← P.map f; g x) = (draw let x ← P; g (f x)) :=
  Measure.bind_map' P f g

/-- Independence: the order of two independent draws does not matter. -/
theorem bind_comm [Countable α] [Countable β] [MeasurableSingletonClass β] [Countable γ] [MeasurableSingletonClass γ]
    (P : Measure α) (Q : Measure β) (f : α → β → Measure γ) :
    (draw let x ← P; let y ← Q; f x y) = (draw let y ← Q; let x ← P; f x y) :=
  Measure.bind_comm' P Q f

end laws

/-- Independence: two coins, both `true`, is a Ber `p * q`. -/
theorem Ber_and (p q : I) :
    (draw let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q) :=
  Measure.twoCoins_and_eq_coin p q

/-- De Morgan. -/
theorem or_eq (x y : Bool) : (x || y) = !(!x && !y) := by cases x <;> cases y <;> rfl

/-- The binomial distribution, by its definition: no throw. -/
theorem binom_zero (p : I) : binom p 0 = dirac 0 := rfl

/-- The binomial distribution, by its definition: one throw more. -/
theorem binom_succ (p : I) (n : ℕ) :
    binom p (n + 1) = (draw let X ← Ber p; let Y ← binom p n; dirac (X.toNat + Y)) := rfl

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
    (draw let X ← binom p n; let Y ← Ber p; dirac (X + Y.toNat)) = binom p (n + 1) := by
  induction n with
  | zero =>
    rw [binom_zero, binom_succ, binom_zero]
    simp only [dirac_bind, zero_add, add_zero]
  | succ n ih =>
    rw [binom_succ p n, binom_succ p (n + 1), ← ih]
    simp only [bind_bind, dirac_bind, add_assoc]

/-- Building with Coins, *B(2, p) * B(2, p) = B(4, p)*: the sum of independent binomials. -/
theorem binom_add (p : I) (n m : ℕ) :
    (draw let X ← binom p n; let Y ← binom p m; dirac (X + Y)) = binom p (n + m) := by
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
    (draw let b ← Ber p; f b) {x} = ↑p * f true {x} + ↑(σ p) * f false {x} := by
  rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false]

/-- A point mass at its point. -/
theorem dirac_self {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    dirac a {a} = 1 := by simp

/-- The point mass at `0`, elsewhere. -/
theorem dirac_zero_succ (k : ℕ) : dirac 0 {k + 1} = 0 := by
  rw [dirac_apply]; rfl

/-- One more: the mass at `k + 1` is the old mass at `k`. -/
theorem shift_succ (P : Measure ℕ) (k : ℕ) : (draw let Y ← P; dirac (1 + Y)) {k + 1} = P {k} := by
  rw [Measure.bind_apply_singleton, tsum_eq_single k]
  · rw [add_comm 1 k, dirac_self, mul_one]
  · intro b hb
    rw [dirac_apply]; simp; omega

/-- One more is never `0`. -/
theorem shift_zero (P : Measure ℕ) : (draw let Y ← P; dirac (1 + Y)) {0} = 0 := by
  rw [Measure.bind_apply_singleton]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  rw [dirac_apply]; simp

/-- Thinning, *Keeping with probability q*: a Ber `p`, and on `true` a Ber `q`. -/
theorem Ber_thin (p q : I) :
    (draw let x ← Ber p; bif x then Ber q else dirac false) = Ber (p * q) := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false, dirac_true, Bool.cond_false, mul_zero, add_zero,
    Ber_true, Ber_true, Ber_true, mass_mul]

/-- Binomial: a Ber `p`, then as many coins `q` as it shows. -/
theorem Ber_bind_binom (p q : I) :
    (draw let C ← Ber p; binom q C.toNat) = (draw let B ← Ber (p * q); dirac B.toNat) := by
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
    (draw let C ← Ber p; let U ← binom q C.toNat; f U) = (draw let B ← Ber (p * q); f B.toNat) := by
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
theorem binom_thin (p q : I) (n : ℕ) : (draw let X ← binom p n; binom q X) = binom (p * q) n := by
  simpa only [Measure.bind_dirac] using Measure.binom_thin p q n

/-! Sequences: `iidSequence n P` draws `n` times from `P`, independently, as a list. -/

theorem seq_zero {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P = dirac [] := rfl

theorem seq_succ {α : Type} [MeasurableSpace α] (P : Measure α) (n : ℕ) :
    iidSequence (n + 1) P = (draw let y ← P; let l ← iidSequence n P; dirac (y :: l)) := rfl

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

/-- Bernoulli: a Ber that stays, from the balance of what flows (as masses). -/
theorem Ber_stays (p q r : I) (h : (↑(σ p) * ↑r : ENNReal) = ↑p * ↑(σ q)) :
    (draw let x ← Ber p; bif x then Ber q else Ber r) = Ber p := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false]
  rw [Ber_true, Ber_true, Ber_true, Ber_false]
  rw [h, ← mul_add, add_symm_eq_one, mul_one]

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

/-! Hypergeometric: drawing without putting back, as a list, straight to the formula (rebuilt
2026-12-10, the user). -/

/-- The chance to draw a `true` ball from an urn with `t` `true` and `f` `false` balls (`0` for an empty urn). -/
noncomputable def frac (t f : ℕ) : I :=
  ⟨(t : ℝ) / (t + f), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg f : (0:ℝ) ≤ f)]) (by positivity)⟩

theorem frac_zero (f : ℕ) : frac 0 f = 0 := by
  apply Subtype.ext; simp [frac]

theorem frac_true (t : ℕ) : frac (t + 1) 0 = 1 := by
  apply Subtype.ext
  show ((↑(t + 1) : ℝ) / (↑(t + 1) + ↑(0 : ℕ))) = 1
  rw [Nat.cast_zero, add_zero]
  exact div_self (by positivity)

/-- The hypergeometric distribution, drawn ball by ball: the number of `true` balls in `n` draws
without putting back from an urn with `t` `true` and `f` `false` balls. -/
noncomputable def hyperSeq : ℕ → ℕ → ℕ → Measure ℕ
  | _, _, 0 => dirac 0
  | t, f, n + 1 => draw let X ← Ber (frac t f); bif X then (draw let Y ← hyperSeq (t - 1) f n; dirac (1 + Y)) else hyperSeq t (f - 1) n

theorem hyperSeq_zero (t f : ℕ) : hyperSeq t f 0 = dirac 0 := rfl

theorem hyperSeq_succ (t f n : ℕ) : hyperSeq t f (n + 1) =
    (draw let X ← Ber (frac t f); bif X then (draw let Y ← hyperSeq (t - 1) f n; dirac (1 + Y)) else hyperSeq t (f - 1) n) := rfl

/-- The draws without putting back from `t` `true` and `f` `false` balls, as a list: after a `true`
ball the urn has one `true` ball less, after a `false` one one `false` ball less. -/
noncomputable def urnSeq : ℕ → ℕ → ℕ → Measure (List Bool)
  | _, _, 0 => dirac []
  | t, f, n + 1 => draw let X ← Ber (frac t f); let l ← (bif X then urnSeq (t - 1) f n else urnSeq t (f - 1) n); dirac (X :: l)

theorem urn_zero (t f : ℕ) : urnSeq t f 0 = dirac [] := rfl

theorem urn_succ (t f n : ℕ) : urnSeq t f (n + 1) =
    (draw let X ← Ber (frac t f); let l ← (bif X then urnSeq (t - 1) f n else urnSeq t (f - 1) n); dirac (X :: l)) := rfl

theorem urn_zero_nil (t f : ℕ) : urnSeq t f 0 {[]} = 1 := by
  rw [urn_zero]; exact dirac_self _

theorem urn_succ_apply (t f n : ℕ) (y : Bool) (l : List Bool) :
    urnSeq t f (n + 1) {y :: l} = Ber (frac t f) {y} * (bif y then urnSeq (t - 1) f n else urnSeq t (f - 1) n) {l} := by
  rw [urn_succ, Measure.bind_apply_singleton, tsum_eq_single y]
  · rw [Measure.bind_apply_singleton, tsum_eq_single l]
    · simp
    · intro l' hl'; simp [hl']
  · intro a' ha'
    simp [Measure.bind_apply_singleton, ha']

/-- Hypergeometric 4: the first ball, and the rest. -/
theorem urn_cons_true (t f n : ℕ) (l : List Bool) :
    urnSeq t f (n + 1) {true :: l} = ↑(frac t f) * urnSeq (t - 1) f n {l} := by
  rw [urn_succ_apply, Ber_true, Bool.cond_true]

theorem urn_cons_false (t f n : ℕ) (l : List Bool) :
    urnSeq t f (n + 1) {false :: l} = ↑(σ (frac t f)) * urnSeq t (f - 1) n {l} := by
  rw [urn_succ_apply, Ber_false, Bool.cond_false]

/-- The ways to draw the list `l` in order, the balls numbered: its mass times the number of all
ordered draws of so many balls, `(t + f) (t + f - 1) ⋯`. -/
noncomputable def ways (t f : ℕ) (l : List Bool) : ℝ≥0∞ :=
  urnSeq t f l.length {l} * ((t + f).descFactorial l.length : ℝ≥0∞)

theorem ways_def (t f : ℕ) (l : List Bool) :
    ways t f l = urnSeq t f l.length {l} * ((t + f).descFactorial l.length : ℝ≥0∞) := rfl

theorem ways_nil (t f : ℕ) : ways t f [] = 1 := by
  rw [ways_def, List.length_nil, urn_zero, dirac_self, Nat.descFactorial_zero, Nat.cast_one, mul_one]

theorem ways_true_none (f : ℕ) (l : List Bool) : ways 0 f (true :: l) = 0 := by
  rw [ways_def, List.length_cons, urn_cons_true, frac_zero, mass_zero, zero_mul, zero_mul]

theorem ways_false_none (t : ℕ) (l : List Bool) : ways t 0 (false :: l) = 0 := by
  cases t
  · rw [ways_def, add_zero, List.length_cons, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
  · rw [ways_def, List.length_cons, urn_cons_false, frac_true, symm_one, mass_zero, zero_mul, zero_mul]

theorem frac_mul (t f : ℕ) : (↑(frac (t + 1) f) : ℝ≥0∞) * ((t + f + 1 : ℕ) : ℝ≥0∞) = ((t + 1 : ℕ) : ℝ≥0∞) := by
  show ENNReal.ofReal ((↑(t + 1) : ℝ) / (↑(t + 1) + ↑f)) * _ = _
  rw [← ENNReal.ofReal_natCast (t + f + 1), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast (t + 1)]
  congr 1
  push_cast
  field_simp
  ring

theorem symm_frac_mul (t f : ℕ) : (↑(σ (frac t (f + 1))) : ℝ≥0∞) * ((t + f + 1 : ℕ) : ℝ≥0∞) = ((f + 1 : ℕ) : ℝ≥0∞) := by
  show ENNReal.ofReal (1 - (↑t : ℝ) / (↑t + ↑(f + 1))) * _ = _
  rw [← ENNReal.ofReal_natCast (t + f + 1), ← ENNReal.ofReal_mul (by
      rw [sub_nonneg]; exact div_le_one_of_le₀ (by push_cast; linarith [(Nat.cast_nonneg f : (0:ℝ) ≤ f)]) (by positivity)),
    ← ENNReal.ofReal_natCast (f + 1)]
  congr 1
  push_cast
  field_simp
  ring

/-- A `true` ball first: one factor `t + 1` more. -/
theorem ways_true (t f : ℕ) (l : List Bool) : ways (t + 1) f (true :: l) = ((t + 1 : ℕ) : ℝ≥0∞) * ways t f l := by
  rw [ways_def, ways_def, List.length_cons, urn_cons_true, Nat.add_sub_cancel, add_right_comm,
    Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, frac_mul]

/-- A `false` ball first: one factor `f + 1` more. -/
theorem ways_false (t f : ℕ) (l : List Bool) : ways t (f + 1) (false :: l) = ((f + 1 : ℕ) : ℝ≥0∞) * ways t f l := by
  rw [ways_def, ways_def, List.length_cons, urn_cons_false, Nat.add_sub_cancel, ← add_assoc,
    Nat.succ_descFactorial_succ, Nat.cast_mul, mul_mul_mul_comm, symm_frac_mul]

theorem ways_cons_true (l : List Bool)
    (ih : ∀ t f : ℕ, ways t f l = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞))
    (t f : ℕ) :
    ways t f (true :: l) = (t.descFactorial (l.count true + 1) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞) := by
  cases t
  · rw [ways_true_none, Nat.zero_descFactorial_succ, Nat.cast_zero, zero_mul]
  · rw [ways_true, ih, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_assoc]

theorem ways_cons_false (l : List Bool)
    (ih : ∀ t f : ℕ, ways t f l = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞))
    (t f : ℕ) :
    ways t f (false :: l) = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false + 1) : ℝ≥0∞) := by
  cases f
  · rw [ways_false_none, Nat.zero_descFactorial_succ, Nat.cast_zero, mul_zero]
  · rw [ways_false, ih, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_left_comm]

/-- The order does not matter (proved by the player). -/
theorem ways_count (l : List Bool) (t f : ℕ) :
    ways t f l = (t.descFactorial (l.count true) : ℝ≥0∞) * (f.descFactorial (l.count false) : ℝ≥0∞) := by
  induction l generalizing t f with
  | nil => rw [ways_nil, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
  | cons y l ih =>
    cases y
    · rw [count_true_cons, count_false_cons, Bool.toNat_false, Bool.not_false, Bool.toNat_true, zero_add, add_comm 1]
      exact ways_cons_false l ih t f
    · rw [count_true_cons, count_false_cons, Bool.toNat_true, Bool.not_true, Bool.toNat_false, zero_add, add_comm 1]
      exact ways_cons_true l ih t f

/-- All lists with `k` `true` and `m` `false` have the same mass (proved by the player). -/
theorem ways_of_count (t f k m : ℕ) (l : List Bool) (h1 : l.length = k + m) (h2 : l.count true = k) :
    urnSeq t f (k + m) {l} * ((t + f).descFactorial (k + m) : ℝ≥0∞) =
      (t.descFactorial k : ℝ≥0∞) * (f.descFactorial m : ℝ≥0∞) := by
  rw [← h1, ← ways_def, ways_count, count_false_eq, h2, h1, Nat.add_sub_cancel_left]

/-- Two `draw` blocks after a trial agree when they agree after `true` and after `false`. -/
theorem bind_bool_congr {β : Type} [MeasurableSpace β] (P : Measure Bool) {f g : Bool → Measure β}
    (ht : f true = g true) (hf : f false = g false) : P.bind f = P.bind g := by
  congr 1; funext X; cases X
  · exact hf
  · exact ht

theorem hyperSeq_succ_succ (t f n k : ℕ) :
    hyperSeq t f (n + 1) {k + 1} = ↑(frac t f) * hyperSeq (t - 1) f n {k} + ↑(σ (frac t f)) * hyperSeq t (f - 1) n {k + 1} := by
  show (draw let X ← Ber (frac t f); bif X then (draw let Y ← hyperSeq (t - 1) f n; dirac (1 + Y)) else hyperSeq t (f - 1) n) {k + 1} = _
  rw [Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ]

theorem hyperSeq_succ_zero (t f n : ℕ) : hyperSeq t f (n + 1) {0} = ↑(σ (frac t f)) * hyperSeq t (f - 1) n {0} := by
  show (draw let X ← Ber (frac t f); bif X then (draw let Y ← hyperSeq (t - 1) f n; dirac (1 + Y)) else hyperSeq t (f - 1) n) {0} = _
  rw [Ber_bind_apply, Bool.cond_true, Bool.cond_false, shift_zero, mul_zero, zero_add]

/-- A `false` in front is not counted. -/
theorem count_cons_false (P : Measure (List Bool)) :
    (draw let l ← P; dirac (false :: l)).map (fun l => l.count true) = P.map (fun l => l.count true) := by
  rw [map_bind]
  simp_rw [map_dirac, count_true_cons, Bool.toNat_false, zero_add]
  rw [bind_dirac_eq_map]

/-- A `true` in front is counted: one more. -/
theorem count_cons_true (P : Measure (List Bool)) :
    (draw let l ← P; dirac (true :: l)).map (fun l => l.count true) =
      (draw let Y ← P.map (fun l => l.count true); dirac (1 + Y)) := by
  rw [map_bind, bind_map]
  simp_rw [map_dirac, count_true_cons, Bool.toNat_true]

/-- `hyper` counts the `true` balls in the draws (proved by the player). -/
theorem hyperSeq_eq_count (t f n : ℕ) : hyperSeq t f n = (urnSeq t f n).map (fun l => l.count true) := by
  induction n generalizing t f with
  | zero => rw [hyperSeq_zero, urn_zero, map_dirac, List.count_nil]
  | succ n ih =>
    rw [hyperSeq_succ, urn_succ, map_bind]
    apply bind_bool_congr
    · rw [Bool.cond_true, Bool.cond_true, ih, count_cons_true]
    · rw [Bool.cond_false, Bool.cond_false, ih, count_cons_false]

/-- The mass of `k` `true`: the sum over the lists with `k` times `true`. -/
theorem urn_count_apply (t f n k : ℕ) :
    (urnSeq t f n).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, urnSeq t f n {l} := by
  rw [← hyperSeq_eq_count]
  induction n generalizing t f k with
  | zero =>
    cases k with
    | zero => simp [lists, hyperSeq, urn_zero_nil]
    | succ k => simp [lists, hyperSeq]
  | succ n ih =>
    cases k with
    | zero =>
      rw [hyperSeq_succ_zero, ih, lists, Finset.sum_image (fun a _ f _ h => List.cons_injective h), Finset.mul_sum]
      simp only [urn_succ_apply, Ber_false, Bool.cond_false]
    | succ k =>
      rw [hyperSeq_succ_succ, ih, ih, lists, Finset.sum_union (lists_disjoint n k),
        Finset.sum_image (fun a _ f _ h => List.cons_injective h),
        Finset.sum_image (fun a _ f _ h => List.cons_injective h), Finset.mul_sum, Finset.mul_sum]
      simp only [urn_succ_apply, Ber_true, Ber_false, Bool.cond_true, Bool.cond_false]

/-- From ordered draws to choices: the numbers of ways in order are `k!`, `m!` and `(k + m)!` times the
numbers of choices. -/
theorem hyperSeq_choose (t f k m : ℕ)
    (h : hyperSeq t f (k + m) {k} * ((t + f).descFactorial (k + m) : ℝ≥0∞) =
      ((k + m).choose k : ℝ≥0∞) * ((t.descFactorial k : ℝ≥0∞) * (f.descFactorial m : ℝ≥0∞))) :
    hyperSeq t f (k + m) {k} * ((t + f).choose (k + m) : ℝ≥0∞) = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) := by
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
  calc hyperSeq t f (k + m) {k} * ↑((t + f).choose (k + m)) * (↑((k + m).choose k) * ↑k.factorial * ↑m.factorial)
      = hyperSeq t f (k + m) {k} * (↑((k + m).choose k) * ↑k.factorial * ↑m.factorial * ↑((t + f).choose (k + m))) := by ring
    _ = _ := by rw [h]; ring

/-- Hypergeometric, the boss: the formula, by counting (proved by the player). -/
theorem hyperSeq_formula (t f k m : ℕ) :
    hyperSeq t f (k + m) {k} * ((t + f).choose (k + m) : ℝ≥0∞) = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) := by
  apply hyperSeq_choose
  rw [hyperSeq_eq_count, urn_count_apply, Finset.sum_mul, sum_lists (ways_of_count t f k m), card_lists]

/-- Drawing one by one, the boss of its first part (proved by the player): the formula for the count of
the draws, as `hyperSeq_formula`. -/
theorem urn_choose (t f k m : ℕ)
    (h : (urnSeq t f (k + m)).map (fun l => l.count true) {k} * ((t + f).descFactorial (k + m) : ℝ≥0∞) =
      ((k + m).choose k : ℝ≥0∞) * ((t.descFactorial k : ℝ≥0∞) * (f.descFactorial m : ℝ≥0∞))) :
    (urnSeq t f (k + m)).map (fun l => l.count true) {k} * ((t + f).choose (k + m) : ℝ≥0∞) =
      (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) := by
  rw [← hyperSeq_eq_count] at h ⊢
  exact hyperSeq_choose t f k m h

theorem urn_formula (t f k m : ℕ) :
    (urnSeq t f (k + m)).map (fun l => l.count true) {k} * ((t + f).choose (k + m) : ℝ≥0∞) =
      (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) := by
  apply urn_choose
  rw [urn_count_apply, Finset.sum_mul, sum_lists (ways_of_count t f k m), card_lists]

/-! Uniform and Hypergeometric over it (branch uniform_hyper, 2026-12-11, the user: closer to Mathlib,
`hyper` defined over `uniformOn`). Mathlib has `uniformOn s`, the counting measure on `s` made a
probability measure, and `uniformOn_apply_finset : uniformOn ↑s ↑t = #(s ∩ t) / #s`. -/

/-- Finite sets of balls are the outcomes of a choice: every set of them can be measured. -/
instance {α : Type} : MeasurableSpace (Finset α) := ⊤
instance {α : Type} : DiscreteMeasurableSpace (Finset α) := ⟨fun _ => trivial⟩

/-- Given: where a map sends the mass, on a finite space, as a `Finset`: the points that `g` sends to `b`. -/
theorem map_apply_filter {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (P : Measure α) (g : α → β) (b : β) :
    P.map g {b} = P ↑(Finset.univ.filter (fun a => g a = b)) := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b)]
  congr 1; ext a; simp

/-- Given: the uniform distribution on a finite type is discrete, a sum of weighted diracs
(`IsDiscreteMeasure.exists_eq : ∃ p, μ = discreteMeasure p id`, from the journal). -/
instance isDiscreteMeasure_uniformOn {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : Set α) : Measure.IsDiscreteMeasure (uniformOn S) := inferInstance

/-- Given, from Mathlib: the definition of `uniformOn`, `count[|s]`, unfolded. -/
theorem uniformOn_def {α : Type} [MeasurableSpace α] (s : Set α) :
    uniformOn s = (Measure.count s)⁻¹ • Measure.count.restrict s := rfl

/-- Given: the counting measure on a finite set is a sum of diracs. -/
theorem count_restrict_finset {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    (S : Finset α) : Measure.count.restrict (S : Set α) = ∑ a ∈ S, dirac a := by
  classical
  ext t ht
  have h : t ∩ (S : Set α) = ((S.filter (· ∈ t) : Finset α) : Set α) := by ext x; simp [and_comm]
  rw [Measure.restrict_apply ht, h, Measure.count_apply_finset, sum_apply]
  simp [Measure.dirac_apply, Set.indicator_apply, Finset.sum_boole]

/-- Uniform 1: a sum of diracs (proved by the player). -/
theorem uniformOn_eq_sum {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    (S : Finset α) : uniformOn (S : Set α) = (#S : ℝ≥0∞)⁻¹ • ∑ a ∈ S, dirac a := by
  rw [uniformOn_def, Measure.count_apply_finset, count_restrict_finset]

/-- Uniform 2: a dirac at a finite set (proved by the player). -/
theorem dirac_apply_finset {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    (a : α) (T : Finset α) : dirac a (T : Set α) = if a ∈ T then 1 else 0 := by
  rw [Measure.dirac_apply, Set.indicator_apply]
  simp_rw [Finset.mem_coe, Pi.one_apply]

/-- Uniform 3: diracs count (proved by the player). -/
theorem sum_dirac_apply {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    (S T : Finset α) : (∑ a ∈ S, dirac a) (T : Set α) = #(S ∩ T) := by
  rw [sum_apply]
  simp_rw [dirac_apply_finset]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Uniform 4 is Mathlib's `uniformOn_apply_finset` (proved by the player). -/
example {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α] (S T : Finset α) :
    uniformOn (S : Set α) (T : Set α) = #(S ∩ T) / #S := by
  rw [uniformOn_eq_sum, smul_apply, sum_dirac_apply, smul_eq_mul, ENNReal.div_eq_inv_mul]

/-- Uniform 5: one point of `S` (proved by the player). -/
theorem uniformOn_apply_singleton {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    (S : Finset α) (b : α) (hb : b ∈ S) : uniformOn (S : Set α) {b} = 1 / #S := by
  rw [← Finset.coe_singleton, uniformOn_apply_finset, Finset.inter_singleton_of_mem hb, Finset.card_singleton, Nat.cast_one]

/-- Uniform 6: the points of `S` with a property (proved by the player). -/
theorem inter_filter_univ {α : Type} [Fintype α] [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] :
    S ∩ Finset.univ.filter p = S.filter p := by
  rw [Finset.inter_filter, Finset.inter_univ]

/-- Uniform, the boss: Laplace for a map (proved by the player). -/
theorem uniform_map {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (S : Finset α) (g : α → β) (b : β) :
    (draw let a ← uniformOn (S : Set α); return g a) {b} = (#{a ∈ S | g a = b} : ℝ≥0∞) / #S := by
  rw [bind_dirac_eq_map, map_apply_filter, uniformOn_apply_finset, inter_filter_univ]

/-- The balls of an urn with `t` `true` balls (`Fin t`) and `f` `false` balls (`Fin f`). -/
abbrev Urn (t f : ℕ) : Type := Fin t ⊕ Fin f

instance {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] : DiscreteMeasurableSpace (α ⊕ β) :=
  ⟨fun _ => measurableSet_sum_iff.2 ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

/-- Given: a number that is neither `0` nor `∞`, divided by itself times `b`. -/
theorem self_div_mul {a b : ℝ≥0∞} (h0 : a ≠ 0) (hi : a ≠ ⊤) : a / (a * b) = 1 / b := by
  rw [← ENNReal.mul_div_mul_left 1 b h0 hi, mul_one]

/-- Given: one over a number, times one over a number. -/
theorem one_div_mul_one_div_nat (a b : ℕ) : 1 / (a : ℝ≥0∞) * (1 / (b : ℝ≥0∞)) = 1 / ((a * b : ℕ) : ℝ≥0∞) := by
  rw [Nat.cast_mul, one_div, one_div, one_div, ENNReal.mul_inv (by simp) (by simp)]

/-- Hypergeometric: a ball in `l` and a ball not in `l` are not the same (proved by the player; for
lists, so that `apply` knows where `x` lies, unlike Mathlib's `ne_of_mem_of_not_mem` for any `∈`). -/
theorem _root_.List.ne_of_mem_of_not_mem {α : Type} {x a : α} {l : List α} (hx : x ∈ l) (ha : a ∉ l) : x ≠ a := by
  intro h
  rw [h] at hx
  exact ha hx

section noRepLists
variable {α : Type} [DecidableEq α]

/-- The lists of `n` balls drawn from the urn `S`, one after the other, without putting back: a ball
`a` of `S` in front, then a list of `n` balls from the urn without it, `S.erase a`. -/
def noRepLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => S.biUnion (fun a => (noRepLists (S.erase a) n).image (a :: ·))

/-- Given: no draw, one list, the empty one. -/
theorem noRepLists_zero (S : Finset α) : noRepLists S 0 = {[]} := rfl

/-- Given: one draw more: for each ball `a` of the urn in front, the lists from the urn without it. -/
theorem card_noRepLists_succ (S : Finset α) (n : ℕ) :
    #(noRepLists S (n + 1)) = ∑ a ∈ S, #(noRepLists (S.erase a) n) := by
  rw [noRepLists, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.card_image_of_injective _ List.cons_injective]
  · intro a _ a' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_image] at hl hl'
    obtain ⟨x, -, rfl⟩ := hl; obtain ⟨y, -, h⟩ := hl'
    exact hne (List.cons.inj h).1.symm

/-- Given: what the lists of `noRepLists S n` are: no ball twice, all from `S`, `n` of them. -/
theorem mem_noRepLists (S : Finset α) (n : ℕ) (l : List α) :
    l ∈ noRepLists S n ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n := by
  induction n generalizing S l with
  | zero => cases l <;> simp [noRepLists]
  | succ n ih =>
    cases l with
    | nil => simp [noRepLists]
    | cons a l =>
      simp only [noRepLists, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq, ih, Finset.mem_erase,
        List.nodup_cons, List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a', ha', l', ⟨hn, hS, hlen⟩, rfl, rfl⟩
        exact ⟨⟨fun h => (hS a' h).1 rfl, hn⟩, ⟨ha', fun x hx => (hS x hx).2⟩, hlen⟩
      · rintro ⟨⟨ha, hn⟩, ⟨haS, hS⟩, hlen⟩
        exact ⟨a, haS, l, ⟨hn, fun x hx => ⟨fun h => ha (h ▸ hx), hS x hx⟩, hlen⟩, rfl, rfl⟩

/-- Given: `[n]_(k + 1) = n * [n - 1]_k`, the first factor of the falling factorial. -/
theorem first_factor (n k : ℕ) : n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]

/-- Hypergeometric 1: the number of lists (proved by the player). -/
theorem card_noRepLists (S : Finset α) (n : ℕ) : #(noRepLists S n) = (#S).descFactorial n := by
  induction' n with n ih generalizing S
  · rw [noRepLists_zero, Finset.card_singleton, Nat.descFactorial_zero]
  · rw [card_noRepLists_succ, first_factor]
    apply Finset.sum_const_nat
    intro a ha
    rw [ih, Finset.card_erase_of_mem ha]

/-- Given: as `uniform_map` in Uniform, for any type: the mass of a map of a uniform distribution at
`b`, the number of points that `g` sends to `b`, divided by the number of all. -/
theorem map_uniformOn_apply {β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (S : Finset α) (g : α → β) (b : β) :
    (uniformOn (S : Set α)).map g {b} = #{a ∈ S | g a = b} / #S := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b), ← ProbabilityTheory.uniformOn_inter_self S.finite_toSet]
  have h : (S : Set α) ∩ g ⁻¹' {b} = ((({a ∈ S | g a = b}) : Finset α) : Set α) := by ext a; simp
  rw [h, uniformOn_apply_finset, Finset.inter_filter, Finset.inter_self]

end noRepLists

theorem mem_lists_of {n k : ℕ} {l : List Bool} (h1 : l.length = n) (h2 : l.count true = k) : l ∈ lists n k := by
  induction l generalizing n k with
  | nil => subst h1; subst h2; simp [lists]
  | cons b l ih =>
    subst h1
    cases b with
    | true =>
      rw [List.count_cons_self] at h2
      subst h2
      cases hk : l.count true with
      | zero => simp only [lists, List.length_cons, Finset.mem_union, Finset.mem_image]; left; exact ⟨l, ih rfl hk, rfl⟩
      | succ j => simp only [lists, List.length_cons, Finset.mem_union, Finset.mem_image]; left; exact ⟨l, ih rfl hk, rfl⟩
    | false =>
      rw [List.count_cons, if_neg (by simp)] at h2
      subst h2
      cases hk : l.count true with
      | zero => simp only [lists, List.length_cons, Finset.mem_image]; exact ⟨l, ih rfl hk, rfl⟩
      | succ j => simp only [lists, List.length_cons, Finset.mem_union, Finset.mem_image]; right; exact ⟨l, ih rfl hk, rfl⟩

/-- Given, as `sum_lists` in Binomial, for numbers: a sum over the lists with `k` times `true` of
`n`, of terms all equal to `x`. -/
theorem sum_lists_nat {n k : ℕ} {g : List Bool → ℕ} {x : ℕ}
    (h : ∀ l : List Bool, l.length = n → l.count true = k → g l = x) :
    ∑ l ∈ lists n k, g l = #(lists n k) * x := by
  rw [Finset.sum_congr rfl (fun l hl => h l (mem_lists hl).1 (mem_lists hl).2), Finset.sum_const, smul_eq_mul]

/-- The balls of the urn: all, `t` of colour `true` and `f` of colour `false`. -/
def balls (t f : ℕ) : Finset (Urn t f) := Finset.univ

/-- Given: the urn has `t + f` balls. -/
theorem card_balls (t f : ℕ) : #(balls t f) = t + f := by
  rw [balls, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Given: each ball is in the urn. -/
theorem mem_balls {t f : ℕ} (a : Urn t f) : a ∈ balls t f := Finset.mem_univ a

/-- The hypergeometric distribution: from an urn with `t` `true` balls (`Fin t`) and `f` `false`
balls (`Fin f`), `n` balls drawn without putting back, all lists alike; the number of `true` balls
among them. -/
noncomputable def hyper (t f n : ℕ) : Measure ℕ :=
  (uniformOn (noRepLists (balls t f) n : Set (List (Urn t f)))).map
    (fun l => (l.map Sum.isLeft).count true)

/-- Given: the definition of `hyper`, unfolded. -/
theorem hyper_def (t f n : ℕ) : hyper t f n =
    (uniformOn (noRepLists (balls t f) n : Set (List (Urn t f)))).map (fun l => (l.map Sum.isLeft).count true) := rfl

/-- Hypergeometric 2: counting (proved by the player). -/
theorem hyper_count (t f n k : ℕ) :
    hyper t f n {k} = #{l ∈ noRepLists (balls t f) n | (l.map Sum.isLeft).count true = k} /
      (t + f).descFactorial n := by
  rw [hyper_def, map_uniformOn_apply, card_noRepLists, card_balls]

/-- The lists of balls with the colours `c`, without a ball twice: those of `noRepLists` whose colours
are `c`. -/
def withColours (t f : ℕ) (c : List Bool) : Finset (List (Urn t f)) :=
  {l ∈ noRepLists (balls t f) c.length | l.map Sum.isLeft = c}

/-- Given: the definition of `withColours`, unfolded. -/
theorem withColours_def (t f : ℕ) (c : List Bool) :
    withColours t f c = {l ∈ noRepLists (balls t f) c.length | l.map Sum.isLeft = c} := rfl

/-- Hypergeometric 3 (proved by the player). -/
theorem mem_withColours {t f : ℕ} (c : List Bool) (l : List (Urn t f)) :
    l ∈ withColours t f c ↔ l.Nodup ∧ l.map Sum.isLeft = c := by
  rw [withColours_def, Finset.mem_filter, mem_noRepLists]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · intro h
    refine ⟨⟨h.1, fun x _ => mem_balls x, ?_⟩, h.2⟩
    rw [← h.2, List.length_map]

/-- Given: no colours, one list, the empty one. -/
theorem withColours_nil (t f : ℕ) : withColours t f [] = {[]} := by
  ext l; rw [mem_withColours, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩; exact List.map_eq_nil_iff.1 h
  · rintro rfl; simp

/-- Given: one colour more in front: a ball of that colour, not yet in the list. -/
theorem card_withColours_cons {t f : ℕ} (b : Bool) (c : List Bool) :
    #(withColours t f (b :: c)) = ∑ l ∈ withColours t f c, #{a : Urn t f | a.isLeft = b ∧ a ∉ l} := by
  have e : withColours t f (b :: c) =
      (withColours t f c).biUnion (fun l => ({a | a.isLeft = b ∧ a ∉ l} : Finset (Urn t f)).image (· :: l)) := by
    ext l
    rw [Finset.mem_biUnion]
    cases l with
    | nil => simp [mem_withColours]
    | cons a l =>
      simp only [mem_withColours, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        List.nodup_cons, List.map_cons, List.cons.injEq]
      constructor
      · rintro ⟨⟨ha, hn⟩, hb, hc⟩
        exact ⟨l, ⟨hn, hc⟩, a, ⟨hb, ha⟩, rfl, rfl⟩
      · rintro ⟨l', ⟨hn, hc⟩, a', ⟨hb, ha⟩, rfl, rfl⟩
        exact ⟨⟨ha, hn⟩, hb, hc⟩
  rw [e, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro l _
    rw [Finset.card_image_of_injective _ (fun x y h => (List.cons.inj h).1)]
  · intro l _ l' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx; obtain ⟨a', -, h⟩ := hx'
    exact hne (List.cons.inj h).2.symm

/-- Given: the lists with `k` times `true`, by their colours `c`. -/
theorem card_count_colours (t f n k : ℕ) :
    #{l ∈ noRepLists (balls t f) n | (l.map Sum.isLeft).count true = k} =
      ∑ c ∈ lists n k, #(withColours t f c) := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_withColours, mem_noRepLists]
    constructor
    · rintro ⟨⟨hn, -, hlen⟩, hk⟩
      exact ⟨l.map Sum.isLeft, mem_lists_of (by rw [List.length_map, hlen]) hk, hn, rfl⟩
    · rintro ⟨c, hc, hn, rfl⟩
      exact ⟨⟨hn, fun x _ => mem_balls x, by rw [← (mem_lists hc).1, List.length_map]⟩, (mem_lists hc).2⟩
  · intro c _ c' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h h'
    rw [mem_withColours] at h h'
    exact hne (h.2.symm.trans h'.2)

/-- Given: `t` balls are `true`. -/
theorem card_isLeft_true (t f : ℕ) : #{a : Urn t f | a.isLeft = true} = t := by
  have : ({a | a.isLeft = true} : Finset (Urn t f)) = (Finset.univ : Finset (Fin t)).map Function.Embedding.inl := by
    ext a; cases a <;> simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Given: `f` balls are `false`. -/
theorem card_isLeft_false (t f : ℕ) : #{a : Urn t f | a.isLeft = false} = f := by
  have : ({a | a.isLeft = false} : Finset (Urn t f)) = (Finset.univ : Finset (Fin f)).map Function.Embedding.inr := by
    ext a; cases a <;> simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Given: the balls of colour `b` in a list with the colours `c`: as many as `b` in `c`. -/
theorem card_isLeft_mem {t f : ℕ} {c : List Bool} {l : List (Urn t f)} (hl : l ∈ withColours t f c) (b : Bool) :
    #{a : Urn t f | a.isLeft = b ∧ a ∈ l} = c.count b := by
  have e : ({a | a.isLeft = b ∧ a ∈ l} : Finset (Urn t f)) = l.toFinset ∩ ({a | a.isLeft = b} : Finset (Urn t f)) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, List.mem_toFinset]; tauto
  rw [e]; clear e
  rw [mem_withColours] at hl
  obtain ⟨hn, rfl⟩ := hl
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hn
    rw [List.toFinset_cons]
    by_cases ha : a.isLeft = b
    · rw [Finset.insert_inter_of_mem (by simp [ha]), Finset.card_insert_of_notMem (by simp [hn.1]), ih hn.2]
      simp [List.count_cons, ha]
    · rw [Finset.insert_inter_of_notMem (by simp [ha]), ih hn.2]
      simp [List.count_cons, ha]

/-- Given: the balls of colour `b` not in `l`: those of colour `b`, but those in `l`. -/
theorem card_isLeft_notMem {t f : ℕ} (l : List (Urn t f)) (b : Bool) :
    #{a : Urn t f | a.isLeft = b ∧ a ∉ l} = #{a : Urn t f | a.isLeft = b} - #{a : Urn t f | a.isLeft = b ∧ a ∈ l} := by
  rw [← Finset.card_sdiff_of_subset (fun a ha => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha.1)]
  congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; tauto

/-- Hypergeometric 3: the balls of colour `b` left (proved by the player). -/
theorem card_free {t f : ℕ} {c : List Bool} {l : List (Urn t f)} (hl : l ∈ withColours t f c) (b : Bool) :
    #{a : Urn t f | a.isLeft = b ∧ a ∉ l} = #{a : Urn t f | a.isLeft = b} - c.count b := by
  rw [card_isLeft_notMem, card_isLeft_mem hl b]

/-- Hypergeometric 4: one colour more (proved by the player). -/
theorem card_withColours_succ {t f : ℕ} (b : Bool) (c : List Bool) :
    #(withColours t f (b :: c)) = (#{a : Urn t f | a.isLeft = b} - c.count b) * #(withColours t f c) := by
  rw [card_withColours_cons, Finset.sum_congr rfl (fun l hl => card_free hl b), Finset.sum_const, smul_eq_mul, mul_comm]

/-- Hypergeometric 5: the numbered lists with the colours `c` (proved by the player). -/
theorem card_withColours (t f : ℕ) (c : List Bool) :
    #(withColours t f c) = t.descFactorial (c.count true) * f.descFactorial (c.count false) := by
  induction' c with b c ih
  · rw [withColours_nil, Finset.card_singleton, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero]
  · cases b
    · rw [card_withColours_succ, ih, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false,
        Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
    · rw [card_withColours_succ, ih, card_isLeft_true, count_true_cons, count_false_cons, Bool.not_true,
        Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]

/-- Hypergeometric 7: the lists with `k` times `true` (proved by the player). -/
theorem card_count (t f k m : ℕ) :
    #{l ∈ noRepLists (balls t f) (k + m) | (l.map Sum.isLeft).count true = k} =
      (k + m).choose k * (t.descFactorial k * f.descFactorial m) := by
  rw [card_count_colours, ← card_lists]
  apply sum_lists_nat
  intro c h1 h2
  rw [card_withColours, count_false_eq, h1, h2, Nat.add_sub_cancel_left]

/-- Hypergeometric 7: the formula with descFactorial (proved by the player). -/
theorem hyper_desc (t f k m : ℕ) :
    hyper t f (k + m) {k} =
      ((k + m).choose k : ℝ≥0∞) * ((t.descFactorial k * f.descFactorial m : ℕ) / ((t + f).descFactorial (k + m) : ℕ)) := by
  rw [hyper_count, card_count, Nat.cast_mul, mul_div_assoc]

/-- Hypergeometric 8 (proved by the player). -/
theorem factorials (k m a b : ℕ) :
    (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b) := by
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m), Nat.add_sub_cancel_left]
  ring

/-- Hypergeometric, the boss (proved by the player). -/
theorem hyper_formula (t f k m : ℕ) :
    hyper t f (k + m) {k} = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) / ((t + f).choose (k + m) : ℝ≥0∞) := by
  rw [hyper_desc, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, ← mul_div_assoc, ← Nat.cast_mul, factorials]
  push_cast
  rw [ENNReal.mul_div_mul_left]
  · rw [Nat.cast_ne_zero]
    exact Nat.factorial_ne_zero _
  · exact ENNReal.natCast_ne_top _


end ProbGame

open ProbGame
-- (Uniform, Hypergeometric: `univ` and `powersetCard` of Finset without its namespace, as Mathlib writes them under `open Finset`)
open Finset (univ powersetCard)
-- (`#α`: the number of points of a finite type `α`, as `#s` for a finite set `s`; `[n]_k`: the
-- falling factorial `n (n - 1) ⋯ (n - k + 1)`, Mathlib's `n.descFactorial k`)
namespace ProbGame
syntax:max (name := typeCard) "#" term:max : term

open Lean Elab Term Meta in
/-- `#α` for a type `α` is `Fintype.card α`; for anything else (a `Finset`) Mathlib's `#s`. -/
@[term_elab typeCard] def elabTypeCard : TermElab := fun stx _ => do
  let x ← elabTerm stx[1] none
  unless (← whnf (← inferType x)).isSort do throwError "not a type"
  let a : Term := ⟨stx[1]⟩
  elabTerm (← `(Fintype.card $a)) none

open Lean in
@[app_unexpander Fintype.card] def unexpandTypeCard : PrettyPrinter.Unexpander
  | `($_ $a) => pure (TSyntax.mk (ks := `term) (Syntax.node .none ``typeCard #[Syntax.atom .none "#", a]))
  | _ => throw ()

syntax:max (name := fallingFac) "[" term "]_" term:max : term
macro_rules (kind := fallingFac)
  | `([$n]_$k) => `(Nat.descFactorial $n $k)

@[app_unexpander Nat.descFactorial] def unexpandDesc : Lean.PrettyPrinter.Unexpander
  | `($_ $n $k) => `([$n]_$k)
  | _ => throw ()

-- (the colour of a ball as in the texts, a.isLeft, not Sum.isLeft a; and c.count b, not List.count b c)
open Lean in
/-- `e.f` as syntax (`e` in parentheses unless it is a name). -/
def dotSyntax (e : Term) (f : Name) : PrettyPrinter.UnexpandM Term := do
  let e : Term ← if e.raw.isIdent then pure e else `(($e))
  pure ⟨Syntax.node .none ``Lean.Parser.Term.proj #[e, Syntax.atom .none ".", mkIdent f]⟩

@[app_unexpander Sum.isLeft] def unexpandIsLeft : Lean.PrettyPrinter.Unexpander
  | `($_ $a) => dotSyntax a `isLeft
  | _ => throw ()

@[app_unexpander List.map] def unexpandListMap : Lean.PrettyPrinter.Unexpander
  | `($_ $g $l) => do let f ← dotSyntax l `map; `($f $g)
  | _ => throw ()

@[app_unexpander List.count] def unexpandCount : Lean.PrettyPrinter.Unexpander
  | `($_ $b $c) => do let f ← dotSyntax c `count; `($f $b)
  | _ => throw ()

-- (Hypergeometric: `⋃ a ∈ S, T` and `f '' s` also for finite sets, as for sets: a Finset gives
-- `Finset.biUnion` and `Finset.image`, anything else Mathlib's `⋃` and `''` of sets; shown so in goals)
syntax:60 (name := finBUnion) (priority := high) "⋃ " ident " ∈ " term ", " term:60 : term
syntax:80 (name := finImage) (priority := high) term:81 " '' " term:81 : term

open Lean Elab Term Meta in
/-- `⋃ a ∈ S, T`: `Finset.biUnion` when `S` is a `Finset`, else the union of sets. -/
@[term_elab finBUnion] def elabFinBUnion : TermElab := fun stx ety => do
  let a : Ident := ⟨stx[1]⟩; let S : Term := ⟨stx[3]⟩; let T : Term := ⟨stx[5]⟩
  let s ← elabTerm S none
  if (← whnfR (← instantiateMVars (← inferType s))).isAppOf ``Finset then
    elabTerm (← `(Finset.biUnion $S (fun $a => $T))) ety
  else elabTerm (← `(Set.iUnion fun $a => Set.iUnion fun (_ : $a ∈ $S) => $T)) ety

open Lean Elab Term Meta in
/-- `f '' s`: `Finset.image` when `s` is a `Finset`, else the image of a set. -/
@[term_elab finImage] def elabFinImage : TermElab := fun stx ety => do
  let f : Term := ⟨stx[0]⟩; let s' : Term := ⟨stx[2]⟩
  let s ← elabTerm s' none
  if (← whnfR (← instantiateMVars (← inferType s))).isAppOf ``Finset then
    elabTerm (← `(Finset.image $f $s')) ety
  else elabTerm (← `(Set.image $f $s')) ety

open Lean in
@[app_unexpander Finset.biUnion] def unexpandBUnion : PrettyPrinter.Unexpander
  | `($_ $S fun $a:ident => $T) => pure (TSyntax.mk (ks := `term) (Syntax.node .none ``finBUnion
      #[Syntax.atom .none "⋃ ", a, Syntax.atom .none " ∈ ", S, Syntax.atom .none ", ", T]))
  | _ => throw ()

open Lean in
@[app_unexpander Finset.image] def unexpandFinImage : PrettyPrinter.Unexpander
  | `($_ $f $s) => pure (TSyntax.mk (ks := `term) (Syntax.node .none ``finImage #[f, Syntax.atom .none " '' ", s]))
  | _ => throw ()

end ProbGame

-- (the game's simp is simp only with a fixed list of rules: some of them are unused in a goal)
set_option linter.unusedSimpArgs false

-- (`map_bind` and `bind_map` are also laws of Lean's core for every monad: in the game they are the
-- laws of measures, so that `simp [map_bind]` and `rw [bind_map]` are not ambiguous)
macro "map_bind" : term => `(ProbGame.map_bind)
macro "bind_map" : term => `(ProbGame.bind_map)
-- (and `map_add`, `map_smul`: in Mathlib also the laws of additive and linear maps)
macro "map_add" : term => `(ProbGame.map_add)
macro "map_smul" : term => `(ProbGame.map_smul)
