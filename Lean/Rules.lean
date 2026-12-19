/-!
# The rules of the proof game

The context in which the levels are proved (base: the unbundled discrete measures of the journal,
`import Journal.Notes.RandDoUnbundled`: a distribution is a plain `Measure`, as in Mathlib). The
player sees `Ber p`, `binomial p n`, `dirac`, `do_draw` blocks and `P.map f`, and the mass of `P` at a
point `b` as the measure of the set `{b}`, `P {b}`. The rules below are stated in these forms, with
Mathlib's names for the laws of `dirac`, `bind` and `map` (`dirac_bind`, `bind_dirac`, `bind_bind`,
`map_dirac`, `bind_map`, `map_bind`, `map_map`, `bind_dirac_eq_map`), here without the side
conditions of measurability, which on `Bool`, `ℕ` and lists of them always hold.

Rules that are given (the axioms of the game, as Peano's in the Natural Number Game) and lemmas
the player proves in a level are both here, proved from the journal; the game unlocks the lemmas
one after another.
-/

-- (the game's own `binomial` and `iidSequence` live in `ProbGame`, not Mathlib's `ProbabilityTheory.binomial`)
open MeasureTheory
open ProbabilityTheory (uniformOn uniformOn_apply_finset bernoulliMeasure)
open MeasureTheory.Measure (dirac)
open unitInterval
open scoped ENNReal NNReal DiscreteFallback Finset
-- (the colour of a ball, `isLeft`, and `inl`, `inr` without `Sum.`: the goals read `l.map isLeft`)
open Sum (isLeft inl inr)

/-- `do_draw`: the game's name for the journal's `do_rand`, do-notation for `Measure` (`let x ← P` is
`P.bind`, a last line `dirac e` returns `e`). -/
syntax (name := ProbGame.drawBlock) "do_draw " doSeq : term
macro_rules (kind := ProbGame.drawBlock)
  | `(do_draw $s) => `(do_rand $s)

open Lean Elab Term Meta in
/-- `do_draw` as the game writes it: a `Measure` also where nothing else says so (`(do_draw …) {b}`),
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
/-- A bind is printed as the game writes it, as a `do_draw` block (not Mathlib's `f ∘ₘ P`):
`let x ← P`, then what follows; a `do_draw` block there is spliced in (`dirac e` at its end stays
`dirac e`: the game writes `dirac`, not `return`). Where the function after it is not written out (`P.bind f`, or a hole `?f` in a message
of Lean), it stays `P.bind f`, as Mathlib writes it: so `(do_draw let x ← P; f x) = P.bind f` shows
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
      | `(do_draw $[$items]*) => pure items
      | _ => pure #[← `(Parser.Term.doSeqItem| $body:term)]
    `(do_draw $first $rest*)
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
`1 - p`, as two point masses (so that *Bernoulli 1*, `Ber_def`, is `rfl`; Mathlib's
`bernoulliMeasure true false p` is the same measure, `Ber_eq_bernoulliMeasure`). -/
noncomputable def Ber (p : I) : Measure Bool := (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false

/-- `Ber p` is Mathlib's `bernoulliMeasure true false p`. -/
theorem Ber_eq_bernoulliMeasure (p : I) : Ber p = bernoulliMeasure true false p := by
  rw [Measure.ext_iff_singleton]
  intro b
  cases b
  · rw [show bernoulliMeasure true false p = Measure.coin p from rfl, Measure.coin_apply_false]
    simp [Ber, mass]
  · rw [show bernoulliMeasure true false p = Measure.coin p from rfl, Measure.coin_apply_true]
    simp [Ber, mass]

instance (p : I) : IsProbabilityMeasure (Ber p) := by
  rw [Ber_eq_bernoulliMeasure]; infer_instance

/-- The discrete measure with the masses `w`: `w : α → ℝ≥0∞` gives each point `a` its mass
`w a` (a number in `ℝ≥0∞`, not in `ℝ`), and `Discrete w = ∑' a, w a • dirac a`
(`discreteMeasure w id` of Mathlib's PR #34138; the game uses it only with `id`). -/
noncomputable abbrev Discrete {α : Type} [MeasurableSpace α] (w : α → ℝ≥0∞) : Measure α :=
  Measure.discreteMeasure w id

/-- Given, from Mathlib: the mass of `Ber p` at `true`. -/
theorem Ber_apply_true (p : I) : Ber p {true} = ENNReal.ofReal p := by
  rw [Ber_eq_bernoulliMeasure]; exact Measure.coin_apply_true p

/-- Given, from Mathlib: the mass of `Ber p` at `false`. -/
theorem Ber_apply_false (p : I) : Ber p {false} = ENNReal.ofReal (σ p) := by
  rw [Ber_eq_bernoulliMeasure]; exact Measure.coin_apply_false p

instance {α : Type} [MeasurableSpace α] (c : Bool) (P Q : Measure α) [h : IsProbabilityMeasure P]
    [h' : IsProbabilityMeasure Q] : IsProbabilityMeasure (bif c then P else Q) := by
  cases c
  · exact h'
  · exact h

/-- The mass of a Ber at `true`. -/
theorem Ber_true (p : I) : Ber p {true} = p := Ber_apply_true p

/-- The mass of a Ber at `false`. -/
theorem Ber_false (p : I) : Ber p {false} = σ p := Ber_apply_false p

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
theorem Ber_def (p : I) : Ber p = (↑p : ℝ≥0∞) • dirac true + (↑(σ p) : ℝ≥0∞) • dirac false := rfl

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
`do_draw let a ← P; κ a` at `b` is the sum over the first steps `a` of the mass `P {a}` times the
mass of `κ a` at `b`. -/
theorem bind_apply {α β : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (κ : α → Measure β) (b : β) :
    (do_draw let a ← P; κ a) {b} = ∑ a, P {a} * κ a {b} := by
  rw [Measure.bind_apply_singleton, tsum_fintype]

/-- The mass of a bind at `true`: through `true` and through `false` (Building with coins). -/
theorem bind_true (P : Measure Bool) (κ : Bool → Measure Bool) :
    (do_draw let x ← P; κ x) {true} = P {true} * κ true {true} + P {false} * κ false {true} := by
  rw [bind_apply, Fintype.sum_bool]

/-- The mass of a bind at `false`: through `true` and through `false`. -/
theorem bind_false (P : Measure Bool) (κ : Bool → Measure Bool) :
    (do_draw let x ← P; κ x) {false} = P {true} * κ true {false} + P {false} * κ false {false} := by
  rw [bind_apply, Fintype.sum_bool]

/-- Two draws in a row give a probability measure (proved by the player in *Coins*). -/
theorem prob_bind (P : Measure Bool) (κ : Bool → Measure Bool) [IsProbabilityMeasure P]
    [IsProbabilityMeasure (κ true)] [IsProbabilityMeasure (κ false)] :
    IsProbabilityMeasure (do_draw let x ← P; κ x) := by
  rw [prob_bool, bind_true, bind_false, add_add_add_comm, ← mul_add, ← mul_add,
    mass_total (κ true), mass_total (κ false), mul_one, mul_one, mass_total P]

/-- A draw whose outcome is not used changes nothing. -/
theorem prob_unused {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    [IsProbabilityMeasure P] (Q : Measure β) : (do_draw let _ ← P; Q) = Q :=
  Measure.bind_const' P Q

/-- A Ber whose result is not used changes nothing. -/
theorem Ber_unused {β : Type} [MeasurableSpace β] (p : I) (Q : Measure β) :
    (do_draw let _ ← Ber p; Q) = Q :=
  prob_unused (Ber p) Q

/-! The laws of `dirac`, `bind` and `map`, with Mathlib's names; on a discrete space without the
conditions of measurability. -/

section laws

variable {α β γ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- A draw from a point mass is no draw. -/
theorem dirac_bind (a : α) (κ : α → Measure β) : (do_draw let x ← dirac a; κ x) = κ a :=
  Measure.dirac_bind' a κ

/-- Drawing and returning what was drawn changes nothing. (Written with `bind`: `do_draw` itself
already makes `let x ← P; dirac x` into `P`.) -/
theorem bind_dirac (P : Measure α) : P.bind (fun x => dirac x) = P :=
  Measure.bind_dirac

/-- A `do_draw` block in a `do_draw` block is one `do_draw` block. -/
theorem bind_bind [DiscreteMeasurableSpace β] (P : Measure α) (κ : α → Measure β) (η : β → Measure γ) :
    (do_draw let y ← (do_draw let x ← P; κ x); η y) = (do_draw let x ← P; let y ← κ x; η y) :=
  Measure.bind_bind' P κ η

/-- A move is a draw and then a point mass. -/
theorem bind_dirac_eq_map (P : Measure α) (f : α → β) : (do_draw let x ← P; dirac (f x)) = P.map f :=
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
theorem map_bind [DiscreteMeasurableSpace β] (P : Measure α) (κ : α → Measure β) (f : β → γ) :
    (do_draw let x ← P; κ x).map f = (do_draw let x ← P; (κ x).map f) :=
  Measure.map_bind' P κ f

/-- A move on a draw goes into what follows. -/
theorem bind_map [DiscreteMeasurableSpace β] (P : Measure α) (f : α → β) (κ : β → Measure γ) :
    (do_draw let x ← P.map f; κ x) = (do_draw let x ← P; κ (f x)) :=
  Measure.bind_map' P f κ

/-- Independence: the order of two independent draws does not matter. -/
theorem bind_comm [Countable α] [Countable β] [MeasurableSingletonClass β] [Countable γ] [MeasurableSingletonClass γ]
    (P : Measure α) (Q : Measure β) (κ : α → β → Measure γ) :
    (do_draw let x ← P; let y ← Q; κ x y) = (do_draw let y ← Q; let x ← P; κ x y) :=
  Measure.bind_comm' P Q κ

end laws

/-- Independence: two coins, both `true`, is a Ber `p * q`. -/
theorem Ber_and (p q : I) :
    (do_draw let x ← Ber p; let y ← Ber q; dirac (x && y)) = Ber (p * q) := by
  simp only [Ber_eq_bernoulliMeasure]; exact Measure.twoCoins_and_eq_coin p q

/-- De Morgan. -/
theorem or_eq (x y : Bool) : (x || y) = !(!x && !y) := by cases x <;> cases y <;> rfl

/-- The binomial distribution: the number of successes in `n` independent trials `Ber p`, one
trial in front of the others. -/
noncomputable def binomial (p : I) : ℕ → Measure ℕ
  | 0 => dirac 0
  | n + 1 => do_draw
    let X ← Ber p
    let Y ← binomial p n
    dirac (X.toNat + Y)

/-- The binomial distribution, by its definition: no throw. -/
theorem binomial_zero (p : I) : binomial p 0 = dirac 0 := rfl

/-- The binomial distribution, by its definition: one throw more. -/
theorem binomial_succ (p : I) (n : ℕ) :
    binomial p (n + 1) = (do_draw let X ← Ber p; let Y ← binomial p n; dirac (X.toNat + Y)) := rfl

/-! The lemmas the player proves; the game unlocks each after its level. -/

/-- One trial, counted: `binomial p 1` is the move `toNat` of `Ber p` (proved by the player in *Binomial*). -/
theorem binomial_one (p : I) : binomial p 1 = (Ber p).map Bool.toNat := by
  rw [binomial_succ, binomial_zero]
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
theorem binomial_succ' (p : I) (n : ℕ) :
    (do_draw let X ← binomial p n; let Y ← Ber p; dirac (X + Y.toNat)) = binomial p (n + 1) := by
  induction n with
  | zero =>
    rw [binomial_zero, binomial_succ, binomial_zero]
    simp only [dirac_bind, zero_add, add_zero]
  | succ n ih =>
    rw [binomial_succ p n, binomial_succ p (n + 1), ← ih]
    simp only [bind_bind, dirac_bind, add_assoc]

/-- Building with Coins, *B(2, p) * B(2, p) = B(4, p)*: the sum of independent binomials. -/
theorem binomial_add (p : I) (n m : ℕ) :
    (do_draw let X ← binomial p n; let Y ← binomial p m; dirac (X + Y)) = binomial p (n + m) := by
  induction m with
  | zero =>
    rw [binomial_zero]
    simp only [dirac_bind, add_zero, bind_dirac]
  | succ m ih =>
    rw [← binomial_succ' p m, ← add_assoc, ← binomial_succ' p (n + m), ← ih]
    simp only [bind_bind, dirac_bind, add_assoc]

/-- A product of numbers in `[0, 1]`, as a mass. -/
theorem mass_mul (p q : I) : ((p * q : I) : ENNReal) = (p : ENNReal) * (q : ENNReal) := by
  show ENNReal.ofReal ((p : ℝ) * q) = ENNReal.ofReal p * ENNReal.ofReal q
  exact ENNReal.ofReal_mul p.2.1

/-- The mass of a draw that starts with a Ber, at any point: through `true` and through `false`. -/
theorem Ber_bind_apply {β : Type} [MeasurableSpace β] [MeasurableSingletonClass β] (p : I)
    (κ : Bool → Measure β) (x : β) :
    (do_draw let b ← Ber p; κ b) {x} = ↑p * κ true {x} + ↑(σ p) * κ false {x} := by
  rw [bind_apply, Fintype.sum_bool, Ber_true, Ber_false]

/-- A point mass at its point. -/
theorem dirac_self {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    dirac a {a} = 1 := by simp

/-- The point mass at `0`, elsewhere. -/
theorem dirac_zero_succ (k : ℕ) : dirac 0 {k + 1} = 0 := by
  rw [dirac_apply]; rfl

/-- One more: the mass at `k + 1` is the old mass at `k`. -/
theorem shift_succ (P : Measure ℕ) (k : ℕ) : (do_draw let Y ← P; dirac (1 + Y)) {k + 1} = P {k} := by
  rw [Measure.bind_apply_singleton, tsum_eq_single k]
  · rw [add_comm 1 k, dirac_self, mul_one]
  · intro b hb
    rw [dirac_apply]; simp; omega

/-- One more is never `0`. -/
theorem shift_zero (P : Measure ℕ) : (do_draw let Y ← P; dirac (1 + Y)) {0} = 0 := by
  rw [Measure.bind_apply_singleton]
  apply ENNReal.tsum_eq_zero.mpr
  intro b
  rw [dirac_apply]; simp

/-- Given in *Binomial*: one more, as a move: the mass at `k + 1` is the old mass at `k`. -/
theorem map_one_add_apply_succ {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α)
    (f : α → ℕ) (k : ℕ) : P.map (fun x => 1 + f x) {k + 1} = P.map f {k} := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _),
    Measure.map_apply .of_discrete (measurableSet_singleton _)]
  congr 1; ext x; simp; omega

/-- Given in *Binomial*: one more is never `0`, as a move. -/
theorem map_one_add_apply_zero {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure α)
    (f : α → ℕ) : P.map (fun x => 1 + f x) {0} = 0 := by
  rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
  convert measure_empty (μ := P); ext x; simp

/-- Thinning, *Keeping with probability q*: a Ber `p`, and on `true` a Ber `q`. -/
theorem Ber_thin (p q : I) :
    (do_draw let x ← Ber p; bif x then Ber q else dirac false) = Ber (p * q) := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false, dirac_true, Bool.cond_false, mul_zero, add_zero,
    Ber_true, Ber_true, Ber_true, mass_mul]

/-- Binomial: a Ber `p`, then as many coins `q` as it shows. -/
theorem Ber_bind_binomial (p q : I) :
    (do_draw let C ← Ber p; binomial q C.toNat) = (do_draw let B ← Ber (p * q); dirac B.toNat) := by
  rw [← Ber_thin]
  simp only [bind_bind]
  congr 1
  funext x
  cases x
  · rw [Bool.toNat_false, binomial_zero, Bool.cond_false, dirac_bind, Bool.toNat_false]
  · rw [Bool.toNat_true, Bool.cond_true, binomial_succ, binomial_zero]
    simp only [dirac_bind, add_zero]

/-- The same, with something after it. -/
theorem Ber_bind_binomial' {β : Type} [MeasurableSpace β] (p q : I) (κ : ℕ → Measure β) :
    (do_draw let C ← Ber p; let U ← binomial q C.toNat; κ U) = (do_draw let B ← Ber (p * q); κ B.toNat) := by
  rw [← bind_bind, Ber_bind_binomial, bind_bind]
  exact congrArg _ (funext fun x => dirac_bind _ _)

theorem binomial_succ_zero (p : I) (n : ℕ) : binomial p (n + 1) {0} = ↑(σ p) * binomial p n {0} := by
  rw [binomial_succ, Ber_bind_apply]
  simp only [Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac]
  rw [shift_zero, mul_zero, zero_add]

theorem binomial_succ_succ (p : I) (n k : ℕ) :
    binomial p (n + 1) {k + 1} = ↑p * binomial p n {k} + ↑(σ p) * binomial p n {k + 1} := by
  rw [binomial_succ, Ber_bind_apply]
  simp only [Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac]
  rw [shift_succ]

theorem binomial_all_false (p : I) (n : ℕ) : binomial p n {0} = ↑(σ p) ^ n := by
  induction n with
  | zero => rw [binomial_zero, dirac_self, pow_zero]
  | succ n ih => rw [binomial_succ_zero, ih, pow_succ, mul_comm]

theorem binomial_above (p : I) (n k : ℕ) : binomial p n {n + k + 1} = 0 := by
  induction n generalizing k with
  | zero => rw [zero_add, binomial_zero, dirac_zero_succ]
  | succ n ih =>
    rw [binomial_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]

theorem binomial_diag (p : I) (n : ℕ) : binomial p n {n} = ↑p ^ n := by
  induction n with
  | zero => rw [binomial_zero, dirac_self, pow_zero]
  | succ n ih => rw [binomial_succ_succ, ih, binomial_above p n 0, mul_zero, add_zero, pow_succ, mul_comm]

/-- Binomial, the boss: `k` times `true` and `m` times `false`. -/
theorem binomial_formula (p : I) (k m : ℕ) :
    binomial p (k + m) {k} = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ENNReal) := by
  induction m generalizing k with
  | zero => rw [add_zero, binomial_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
  | succ m ih =>
    induction k with
    | zero =>
      rw [zero_add, binomial_all_false, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    | succ k ih2 =>
      rw [← add_assoc, binomial_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2,
        Nat.choose_succ_succ', Nat.cast_add]
      ring

/-- (the game's `binomial` is the journal's `binom`, step by step) -/
theorem binomial_eq_binom (p : I) : ∀ n, binomial p n = Measure.binom p n
  | 0 => rfl
  | n + 1 => by rw [binomial_succ, binomial_eq_binom p n, Ber_eq_bernoulliMeasure]; rfl

/-- Binomial, thinning: of `binomial p n` successes each is kept with probability `q`. -/
theorem binomial_thin (p q : I) (n : ℕ) : (do_draw let X ← binomial p n; binomial q X) = binomial (p * q) n := by
  simp only [binomial_eq_binom]
  simpa only [Measure.bind_dirac] using Measure.binom_thin p q n

/-! Sequences: `iidSequence n P` draws `n` times from `P`, independently, as a list. -/

/-- `n` independent draws from `P`, as a list: one draw in front of the others. -/
noncomputable def iidSequence {α : Type} [MeasurableSpace α] : ℕ → Measure α → Measure (List α)
  | 0, _ => dirac []
  | n + 1, P => do_draw
    let y ← P
    let l ← iidSequence n P
    dirac (y :: l)

theorem iidSequence_zero {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P = dirac [] := rfl

theorem iidSequence_succ {α : Type} [MeasurableSpace α] (P : Measure α) (n : ℕ) :
    iidSequence (n + 1) P = (do_draw let y ← P; let l ← iidSequence n P; dirac (y :: l)) := rfl

/-- (the game's `iidSequence` is the journal's, step by step) -/
theorem iidSequence_eq {α : Type} [MeasurableSpace α] (P : Measure α) : ∀ n, iidSequence n P = Measure.iidSequence n P
  | 0 => rfl
  | n + 1 => by rw [iidSequence_succ, iidSequence_eq P n, Measure.iidSequence_succ]

theorem iidSequence_succ_apply_cons {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (P : Measure α) (n : ℕ) (a : α) (l : List α) :
    iidSequence (n + 1) P {a :: l} = P {a} * iidSequence n P {l} := by
  rw [iidSequence_eq, iidSequence_eq, Measure.iidSequence, List.replicate_succ, Measure.sequence_cons_apply_cons]
  rfl

theorem iidSequence_zero_apply_nil {α : Type} [MeasurableSpace α] (P : Measure α) : iidSequence 0 P {[]} = 1 := by
  rw [iidSequence_zero]; exact dirac_self _

theorem count_true_cons (y : Bool) (l : List Bool) : (y :: l).count true = y.toNat + l.count true := by
  cases y <;> simp [add_comm]

/-- Sequences, the boss: `binomial p n` counts the `true` in `n` independent coins. -/
theorem binomial_eq_count (p : I) (n : ℕ) :
    binomial p n = (iidSequence n (Ber p)).map (fun l => l.count true) := by
  induction n with
  | zero => rw [iidSequence_zero, map_dirac, binomial_zero]; rfl
  | succ n ih =>
    rw [binomial_succ, iidSequence_succ, ih]
    simp only [map_bind, map_dirac, bind_map, count_true_cons]

theorem symm_twice (p : I) : σ (σ p) = p := unitInterval.symm_symm p

/-- Binomial, encore: `true` and `false` swapped. -/
theorem binomial_symm (p : I) (k m : ℕ) : binomial (σ p) (k + m) {m} = binomial p (k + m) {k} := by
  rw [add_comm k m, binomial_formula, add_comm m k, binomial_formula, symm_twice, Nat.choose_symm_add]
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
    (do_draw let x ← Ber p; bif x then Ber q else Ber r) = Ber p := by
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
theorem iidSequence_Ber_apply (p : I) (l : List Bool) :
    iidSequence l.length (Ber p) {l} =
      (↑p : ENNReal) ^ l.count true * (↑(σ p) : ENNReal) ^ l.count false := by
  induction l with
  | nil =>
    rw [List.length_nil, iidSequence_zero_apply_nil, List.count_nil, List.count_nil]
    ring
  | cons y l ih => rw [List.length_cons, iidSequence_succ_apply_cons, ih, mass_cons]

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
  rw [← h1, iidSequence_Ber_apply, count_false_eq, h2, h1, Nat.add_sub_cancel_left]

/-- Given: the sum over the lists of no trial with no `true`: only the empty list. -/
theorem sum_lists_zero_zero (f : List Bool → ℝ≥0∞) : ∑ l ∈ lists 0 0, f l = f [] := by
  rw [lists, Finset.sum_singleton]

/-- Given: no list of no trial has `k + 1` times `true`: the sum is empty. -/
theorem sum_lists_zero_succ (f : List Bool → ℝ≥0∞) (k : ℕ) : ∑ l ∈ lists 0 (k + 1), f l = 0 := by
  rw [lists, Finset.sum_empty]

/-- Given: one trial more, no `true`: `false` in front. -/
theorem sum_lists_succ_zero (f : List Bool → ℝ≥0∞) (n : ℕ) :
    ∑ l ∈ lists (n + 1) 0, f l = ∑ l ∈ lists n 0, f (false :: l) := by
  rw [lists, Finset.sum_image (fun a _ b _ h => List.cons_injective h)]

/-- Given: one trial more: `true` in front, or `false` in front. -/
theorem sum_lists_succ_succ (f : List Bool → ℝ≥0∞) (n k : ℕ) :
    ∑ l ∈ lists (n + 1) (k + 1), f l = ∑ l ∈ lists n k, f (true :: l) + ∑ l ∈ lists n (k + 1), f (false :: l) := by
  rw [lists, Finset.sum_union (lists_disjoint n k), Finset.sum_image (fun a _ b _ h => List.cons_injective h),
    Finset.sum_image (fun a _ b _ h => List.cons_injective h)]

/-- Given in *Binomial*: one trial more, no `true`: the first is `false`. -/
theorem iidSequence_map_count_succ_zero (p : I) (n : ℕ) :
    (iidSequence (n + 1) (Ber p)).map (fun l => l.count true) {0} =
      ↑(σ p) * (iidSequence n (Ber p)).map (fun l => l.count true) {0} := by
  rw [iidSequence_succ, map_bind, Ber_bind_apply]
  simp_rw [map_bind, map_dirac, count_true_cons, Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac_eq_map]
  rw [map_one_add_apply_zero, mul_zero, zero_add]

/-- One trial more: the first `true` or `false` (proved by the player in *Binomial*). -/
theorem iidSequence_map_count_succ_succ (p : I) (n k : ℕ) :
    (iidSequence (n + 1) (Ber p)).map (fun l => l.count true) {k + 1} =
      ↑p * (iidSequence n (Ber p)).map (fun l => l.count true) {k} +
        ↑(σ p) * (iidSequence n (Ber p)).map (fun l => l.count true) {k + 1} := by
  rw [iidSequence_succ, map_bind, Ber_bind_apply]
  simp_rw [map_bind, map_dirac, count_true_cons, Bool.toNat_true, Bool.toNat_false, zero_add, bind_dirac_eq_map]
  rw [map_one_add_apply_succ]

/-- The mass of `k` times `true`: the sum of the masses of the lists with `k` times `true` (proved by the
player in *Binomial*). -/
theorem iidSequence_map_count_apply (p : I) (n k : ℕ) :
    (iidSequence n (Ber p)).map (fun l => l.count true) {k} = ∑ l ∈ lists n k, iidSequence n (Ber p) {l} := by
  rw [← binomial_eq_count]
  induction' n with n ih generalizing k
  induction' k with k ih2
  rw [binomial_zero, dirac_self, sum_lists_zero_zero, iidSequence_zero_apply_nil]
  rw [binomial_zero, dirac_zero_succ, sum_lists_zero_succ]
  induction' k with k ih2
  rw [binomial_succ_zero, ih, sum_lists_succ_zero, Finset.mul_sum]
  simp_rw [iidSequence_succ_apply_cons, Ber_false]
  rw [binomial_succ_succ, ih, ih, sum_lists_succ_succ, Finset.mul_sum, Finset.mul_sum]
  simp_rw [iidSequence_succ_apply_cons, Ber_true, Ber_false]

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

/-! Uniform and Hypergeometric over it (branch uniform_hyper, 2026-12-11, the user: closer to Mathlib,
`hypergeometric` defined over `uniformOn`). Mathlib has `uniformOn s`, the counting measure on `s` made a
probability measure, and `uniformOn_apply_finset : uniformOn ↑s ↑t = #(s ∩ t) / #s`. -/

/-- Finite sets of balls are the outcomes of a choice: every set of them can be measured. -/
instance {α : Type} : MeasurableSpace (Finset α) := ⊤
instance {α : Type} : DiscreteMeasurableSpace (Finset α) := ⟨fun _ => trivial⟩

/-- Given: a map sends to `b` the mass of the points that it sends to `b`, the preimage `g ⁻¹' {b}`. -/
theorem map_apply_preimage {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : Measure α) (g : α → β) (b : β) :
    P.map g {b} = P (g ⁻¹' {b}) :=
  Measure.map_apply .of_discrete (measurableSet_singleton b)

/-- Given: the uniform distribution on `S` sees only the part of a set in `S`. -/
theorem uniformOn_inter_finset {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (S : Finset α)
    (T : Set α) : uniformOn (S : Set α) (S ∩ T) = uniformOn (S : Set α) T :=
  ProbabilityTheory.uniformOn_inter_self S.finite_toSet

/-- Where a map of the uniform distribution on `S` sends the mass: to `b` the points of `S` that `g`
sends to `b` (proved by the player in *Uniform*). -/
theorem map_uniformOn_apply_singleton {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β] (S : Finset α) (g : α → β) (b : β) :
    (uniformOn (S : Set α)).map g {b} = uniformOn (S : Set α) ↑{a ∈ S | g a = b} := by
  rw [map_apply_preimage, ← uniformOn_inter_finset, Finset.coe_filter]
  rfl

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
theorem inter_filter_self {α : Type} [DecidableEq α] (S : Finset α) (p : α → Prop) [DecidablePred p] :
    S ∩ {a ∈ S | p a} = {a ∈ S | p a} := by
  rw [Finset.inter_filter, Finset.inter_self]

/-- Uniform, the boss: Laplace for a map (proved by the player); for any type, so Hypergeometric uses it
for lists. -/
theorem uniformOn_bind_dirac_apply {α β : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] [DecidableEq α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [DecidableEq β]
    (S : Finset α) (g : α → β) (b : β) :
    (do_draw let a ← uniformOn (S : Set α); dirac (g a)) {b} = (#{a ∈ S | g a = b} : ℝ≥0∞) / #S := by
  rw [bind_dirac_eq_map, map_uniformOn_apply_singleton, uniformOn_apply_finset, inter_filter_self]


instance {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] : DiscreteMeasurableSpace (α ⊕ β) :=
  ⟨fun _ => measurableSet_sum_iff.2 ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩⟩

/-- Given: a number that is neither `0` nor `∞`, divided by itself times `b`. -/
theorem self_div_mul {a b : ℝ≥0∞} (h0 : a ≠ 0) (hi : a ≠ ⊤) : a / (a * b) = 1 / b := by
  rw [← ENNReal.mul_div_mul_left 1 b h0 hi, mul_one]

/-- Given: one over a number, times one over a number. -/
theorem one_div_mul_one_div_nat (a b : ℕ) : 1 / (a : ℝ≥0∞) * (1 / (b : ℝ≥0∞)) = 1 / ((a * b : ℕ) : ℝ≥0∞) := by
  rw [Nat.cast_mul, one_div, one_div, one_div, ENNReal.mul_inv (by simp) (by simp)]

/-- The urn: all its balls, `t` of colour `true` (`Fin t`) and `f` of colour `false` (`Fin f`). -/
def urn (t f : ℕ) : Finset (Fin t ⊕ Fin f) := Finset.univ

/-- Given: the definition of `urn`, unfolded. -/
theorem urn_def (t f : ℕ) : urn t f = Finset.univ := rfl

/-- Hypergeometric 1: the urn has `t + f` balls (proved by the player). -/
theorem card_urn (t f : ℕ) : #(urn t f) = t + f := by
  rw [urn_def, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Hypergeometric 2: each ball is in the urn (proved by the player). -/
theorem mem_urn {t f : ℕ} (a : Fin t ⊕ Fin f) : a ∈ urn t f := by
  rw [urn_def]
  exact Finset.mem_univ a

section nodupLists
variable {α : Type} [DecidableEq α]

/-- The lists of `n` balls drawn from the urn `S`, one after the other, without putting back: a ball
`a` of `S` in front, then a list of `n` balls from the urn without it, `S.erase a`. -/
def nodupLists (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => S.biUnion (fun a => (nodupLists (S.erase a) n).image (a :: ·))

/-- Given: no draw, one list, the empty one. -/
theorem nodupLists_zero (S : Finset α) : nodupLists S 0 = {[]} := rfl

/-- Given: one draw more, the definition: a ball `a` of the urn in front, then the lists from the
urn without it. -/
theorem nodupLists_succ (S : Finset α) (n : ℕ) :
    nodupLists S (n + 1) = S.biUnion (fun a => (nodupLists (S.erase a) n).image (a :: ·)) := rfl

/-- Hypergeometric 3: `[n]_(k + 1) = n * [n - 1]_k`, the first factor of the falling factorial
(proved by the player). -/
theorem descFactorial_succ_eq_mul (n k : ℕ) : n.descFactorial (k + 1) = n * (n - 1).descFactorial k := by
  cases n
  · rw [Nat.zero_descFactorial_succ, zero_mul]
  · rw [Nat.succ_descFactorial_succ, Nat.add_sub_cancel]

/-- Hypergeometric, before 4: lists with different first entries are different (proved by the player). -/
theorem disjoint_image_cons {s t : Finset (List α)} {a b : α} (hab : a ≠ b) :
    Disjoint (s.image (a :: ·)) (t.image (b :: ·)) := by
  rw [Finset.disjoint_left]
  intro l hl hl'
  rw [Finset.mem_image] at hl hl'
  obtain ⟨x, hx, rfl⟩ := hl
  obtain ⟨y, hy, h⟩ := hl'
  rw [List.cons.injEq] at h
  exact hab h.1.symm

/-- Hypergeometric, before 16: lists with different rests are different (proved by the player). -/
theorem disjoint_image_cons' {s t : Finset α} {l l' : List α} (hll : l ≠ l') :
    Disjoint (s.image (· :: l)) (t.image (· :: l')) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_image] at hx hx'
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, h⟩ := hx'
  rw [List.cons.injEq] at h
  exact hll h.2.symm

/-- Given: the points where `g` is `c` and those where it is `c'` are apart, for `c ≠ c'`. -/
theorem disjoint_filter_eq {β γ : Type} [DecidableEq γ] {s t : Finset β} {g : β → γ} {c c' : γ} (h : c ≠ c') :
    Disjoint {x ∈ s | g x = c} {x ∈ t | g x = c'} := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_filter] at hx hx'
  exact h (hx.2.symm.trans hx'.2)

/-- Hypergeometric 4: one draw more, counted (proved by the player). -/
theorem card_nodupLists_succ (S : Finset α) (n : ℕ) :
    #(nodupLists S (n + 1)) = ∑ a ∈ S, #(nodupLists (S.erase a) n) := by
  rw [nodupLists_succ, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.card_image_of_injective
    exact List.cons_injective
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    rw [Finset.mem_image] at hl hl'
    obtain ⟨x, hx, rfl⟩ := hl
    obtain ⟨y, hy, h⟩ := hl'
    rw [List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply hab
    rw [h1]

/-- Hypergeometric 5: the number of lists (proved by the player). -/
theorem card_nodupLists (S : Finset α) (n : ℕ) : #(nodupLists S n) = (#S).descFactorial n := by
  induction' n with n ih generalizing S
  · rw [nodupLists_zero, Finset.card_singleton, Nat.descFactorial_zero]
  · rw [card_nodupLists_succ, descFactorial_succ_eq_mul]
    apply Finset.sum_const_nat
    intro a ha
    rw [ih, Finset.card_erase_of_mem ha]

/-- Hypergeometric 6: a list of `nodupLists S n` has `n` balls (proved by the player). -/
theorem length_of_mem_nodupLists {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) :
    l.length = n := by
  induction' n with n ih generalizing S l
  · rw [nodupLists_zero, Finset.mem_singleton] at h
    rw [h, List.length_nil]
  · rw [nodupLists_succ, Finset.mem_biUnion] at h
    obtain ⟨a, ha, h⟩ := h
    rw [Finset.mem_image] at h
    obtain ⟨l', hl', rfl⟩ := h
    rw [List.length_cons, ih hl']

/-- Hypergeometric 7: the balls of a list of `nodupLists S n` are in `S` (proved by the player). -/
theorem mem_of_mem_nodupLists {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) {x : α}
    (hx : x ∈ l) : x ∈ S := by
  induction' n with n ih generalizing S l
  · rw [nodupLists_zero, Finset.mem_singleton] at h
    rw [h] at hx
    cases hx
  · rw [nodupLists_succ, Finset.mem_biUnion] at h
    obtain ⟨a, ha, h⟩ := h
    rw [Finset.mem_image] at h
    obtain ⟨l', hl', rfl⟩ := h
    rw [List.mem_cons] at hx
    obtain rfl | hx := hx
    · exact ha
    · exact Finset.mem_of_mem_erase (ih hl' hx)

/-- Hypergeometric 8: a list of `nodupLists S n` has no ball twice (proved by the player). -/
theorem nodup_of_mem_nodupLists {S : Finset α} {n : ℕ} {l : List α} (h : l ∈ nodupLists S n) : l.Nodup := by
  induction' n with n ih generalizing S l
  · rw [nodupLists_zero, Finset.mem_singleton] at h
    rw [h]
    exact List.nodup_nil
  · rw [nodupLists_succ, Finset.mem_biUnion] at h
    obtain ⟨a, ha, h⟩ := h
    rw [Finset.mem_image] at h
    obtain ⟨l', hl', rfl⟩ := h
    rw [List.nodup_cons]
    constructor
    · intro h
      exact Finset.notMem_erase a S (mem_of_mem_nodupLists hl' h)
    · exact ih hl'

/-- Given: what the lists of `nodupLists S n` are: no ball twice, all from `S`, `n` of them. -/
theorem mem_nodupLists (S : Finset α) (n : ℕ) (l : List α) :
    l ∈ nodupLists S n ↔ l.Nodup ∧ (∀ x ∈ l, x ∈ S) ∧ l.length = n := by
  induction n generalizing S l with
  | zero => cases l <;> simp [nodupLists]
  | succ n ih =>
    cases l with
    | nil => simp [nodupLists]
    | cons a l =>
      simp only [nodupLists, Finset.mem_biUnion, Finset.mem_image, List.cons.injEq, ih, Finset.mem_erase,
        List.nodup_cons, List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a', ha', l', ⟨hn, hS, hlen⟩, rfl, rfl⟩
        exact ⟨⟨fun h => (hS a' h).1 rfl, hn⟩, ⟨ha', fun x hx => (hS x hx).2⟩, hlen⟩
      · rintro ⟨⟨ha, hn⟩, ⟨haS, hS⟩, hlen⟩
        exact ⟨a, haS, l, ⟨hn, fun x hx => ⟨fun h => ha (h ▸ hx), hS x hx⟩, hlen⟩, rfl, rfl⟩

end nodupLists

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

/-- Given: the lists of `lists n k`: of length `n`, with `k` times `true`. -/
theorem mem_lists_iff {n k : ℕ} {l : List Bool} : l ∈ lists n k ↔ l.length = n ∧ l.count true = k :=
  ⟨mem_lists, fun h => mem_lists_of h.1 h.2⟩

/-- Hypergeometric 16: as `sum_lists` in Binomial, for numbers: a sum over the lists with `k` times
`true` of `n`, of terms all equal to `x` (proved by the player). -/
theorem sum_lists_nat {n k : ℕ} {g : List Bool → ℕ} {x : ℕ}
    (h : ∀ l : List Bool, l.length = n → l.count true = k → g l = x) :
    ∑ l ∈ lists n k, g l = #(lists n k) * x := by
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro l hl
  rw [mem_lists_iff] at hl
  obtain ⟨h1, h2⟩ := hl
  apply h
  exact h1
  exact h2

/-- The hypergeometric distribution: from an urn with `t` `true` balls (`Fin t`) and `f` `false`
balls (`Fin f`), `n` balls drawn without putting back, all lists alike; the number of `true` balls
among them. -/
noncomputable def hypergeometric (t f n : ℕ) : Measure ℕ := do_draw
  let l ← uniformOn (nodupLists (urn t f) n : Set (List (Fin t ⊕ Fin f)))
  dirac ((l.map isLeft).count true)

/-- Given: the definition of `hypergeometric`, unfolded. -/
theorem hypergeometric_def (t f n : ℕ) : hypergeometric t f n = (do_draw
    let l ← uniformOn (nodupLists (urn t f) n : Set (List (Fin t ⊕ Fin f)))
    dirac ((l.map isLeft).count true)) := rfl

/-- Hypergeometric 6: counting (proved by the player). -/
theorem hypergeometric_apply (t f n k : ℕ) :
    hypergeometric t f n {k} = #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} /
      (t + f).descFactorial n := by
  rw [hypergeometric_def, uniformOn_bind_dirac_apply, card_nodupLists, card_urn]

/-- Hypergeometric 7: no colours, one list, the empty one (proved by the player). -/
theorem map_isLeft_eq_nil (t f : ℕ) : {l ∈ nodupLists (urn t f) 0 | l.map isLeft = []} = {[]} := by
  rw [nodupLists_zero, Finset.filter_singleton, List.map_nil, ite_eq_left rfl]

/-- Given (used by the given statements below): the lists with the colours `c`. -/
theorem mem_map_isLeft_eq {t f : ℕ} (c : List Bool) (l : List (Fin t ⊕ Fin f)) :
    l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} ↔ l.Nodup ∧ l.map isLeft = c := by
  rw [Finset.mem_filter, mem_nodupLists]
  constructor
  · intro h
    exact ⟨h.1.1, h.2⟩
  · intro h
    refine ⟨⟨h.1, fun x _ => mem_urn x, ?_⟩, h.2⟩
    rw [← h.2, List.length_map]

/-- Given: the balls of colour `b` in `x :: l`, with `x` not in `l`: those in `l`, and `x` if it has
Bool `b`. -/
theorem card_isLeft_mem_cons {t f : ℕ} {x : Fin t ⊕ Fin f} {l : List (Fin t ⊕ Fin f)} (hx : x ∉ l) (b : Bool) :
    #{a ∈ urn t f | a.isLeft = b ∧ a ∈ x :: l} = #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} + if x.isLeft = b then 1 else 0 := by
  by_cases h : x.isLeft = b
  · rw [if_pos h]
    have e : {a ∈ urn t f | a.isLeft = b ∧ a ∈ x :: l} = insert x {a ∈ urn t f | a.isLeft = b ∧ a ∈ l} := by
      ext a; simp only [Finset.mem_filter, urn, Finset.mem_univ, true_and, Finset.mem_insert, List.mem_cons]
      constructor
      · rintro ⟨hb, rfl | ha⟩
        · left; rfl
        · right; exact ⟨hb, ha⟩
      · rintro (rfl | ⟨hb, ha⟩)
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨hb, Or.inr ha⟩
    rw [e, Finset.card_insert_of_notMem (by simp [hx])]
  · rw [if_neg h, add_zero]
    congr 1; ext a; simp only [Finset.mem_filter, urn, Finset.mem_univ, true_and, List.mem_cons]
    constructor
    · rintro ⟨hb, rfl | ha⟩
      · exact absurd hb h
      · exact ⟨hb, ha⟩
    · rintro ⟨hb, ha⟩; exact ⟨hb, Or.inr ha⟩

/-- Hypergeometric 9: the balls of colour `b` in a list with the colours `c`: as many as `b` in `c`
(proved by the player). -/
theorem card_isLeft_mem {t f : ℕ} {l : List (Fin t ⊕ Fin f)} (hn : l.Nodup) (b : Bool) :
    #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} = (l.map isLeft).count b := by
  induction' l with x l ih
  · simp_rw [List.not_mem_nil, and_false]
    rw [Finset.filter_false, Finset.card_empty, List.map_nil, List.count_nil]
  · rw [List.nodup_cons] at hn
    obtain ⟨hx, hn⟩ := hn
    rw [card_isLeft_mem_cons hx, ih hn, List.map_cons, List.count_cons]
    simp_rw [beq_iff_eq]

/-- Hypergeometric 10: the balls of colour `b` not in `l`: those of colour `b`, but those in `l`
(proved by the player). -/
theorem card_isLeft_notMem {t f : ℕ} (l : List (Fin t ⊕ Fin f)) (b : Bool) :
    #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - #{a ∈ urn t f | a.isLeft = b ∧ a ∈ l} := by
  rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.filter_not, Finset.card_sdiff_of_subset]
  apply Finset.filter_subset

/-- Hypergeometric 11: the balls of colour `b` left (proved by the player). -/
theorem card_isLeft_notMem_eq_sub_count {t f : ℕ} {c : List Bool} {l : List (Fin t ⊕ Fin f)} (hl : l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) (b : Bool) :
    #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} = #{a ∈ urn t f | a.isLeft = b} - c.count b := by
  rw [Finset.mem_filter, mem_nodupLists] at hl
  obtain ⟨⟨hn, -, -⟩, rfl⟩ := hl
  rw [card_isLeft_notMem, card_isLeft_mem hn b]

/-- Given: the lists with the colours `b :: c`: in front of each list `l` with the colours `c` a ball
with Bool `b`, not yet in `l`. -/
theorem map_isLeft_eq_cons {t f : ℕ} (b : Bool) (c : List Bool) :
    {l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} =
      ({l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}).biUnion (fun l => {a ∈ urn t f | a.isLeft = b ∧ a ∉ l}.image (· :: l)) := by
  ext l
  rw [Finset.mem_biUnion]
  cases l with
  | nil => simp [mem_map_isLeft_eq]
  | cons a l =>
    simp only [mem_map_isLeft_eq]
    simp only [Finset.mem_image, Finset.mem_filter, urn, Finset.mem_univ, true_and,
      List.nodup_cons, List.map_cons, List.cons.injEq]
    constructor
    · rintro ⟨⟨ha, hn⟩, hb, hc⟩
      exact ⟨l, ⟨hn, hc⟩, a, ⟨hb, ha⟩, rfl, rfl⟩
    · rintro ⟨l', ⟨hn, hc⟩, a', ⟨hb, ha⟩, rfl, rfl⟩
      exact ⟨⟨ha, hn⟩, hb, hc⟩

/-- Hypergeometric 12: one colour more in front, counted (proved by the player). -/
theorem card_map_isLeft_eq_cons_eq_sum {t f : ℕ} (b : Bool) (c : List Bool) :
    #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = ∑ l ∈ {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}, #{a ∈ urn t f | a.isLeft = b ∧ a ∉ l} := by
  rw [map_isLeft_eq_cons, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro l hl
    apply Finset.card_image_of_injective
    intro x y h
    rw [List.cons.injEq] at h
    exact h.1
  · intro l hl l' hl' hll
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_image] at hx hx'
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨a', ha', h⟩ := hx'
    rw [List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply hll
    rw [h2]

/-- Hypergeometric 13: one colour more (proved by the player). -/
theorem card_map_isLeft_eq_cons {t f : ℕ} (b : Bool) (c : List Bool) :
    #{l ∈ nodupLists (urn t f) (b :: c).length | l.map isLeft = b :: c} = (#{a ∈ urn t f | a.isLeft = b} - c.count b) * #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} := by
  rw [card_map_isLeft_eq_cons_eq_sum, Finset.sum_congr rfl (fun l hl => card_isLeft_notMem_eq_sub_count hl b), Finset.sum_const, smul_eq_mul, mul_comm]

/-- Given: `t` balls are `true`. -/
theorem card_isLeft_true (t f : ℕ) : #{a ∈ urn t f | a.isLeft = true} = t := by
  have : {a ∈ urn t f | a.isLeft = true} = (Finset.univ : Finset (Fin t)).map Function.Embedding.inl := by
    ext a; cases a <;> simp [urn]
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Given: `f` balls are `false`. -/
theorem card_isLeft_false (t f : ℕ) : #{a ∈ urn t f | a.isLeft = false} = f := by
  have : {a ∈ urn t f | a.isLeft = false} = (Finset.univ : Finset (Fin f)).map Function.Embedding.inr := by
    ext a; cases a <;> simp [urn]
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Hypergeometric 14: the numbered lists with the colours `c` (proved by the player). -/
theorem card_map_isLeft_eq (t f : ℕ) (c : List Bool) :
    #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} = t.descFactorial (c.count true) * f.descFactorial (c.count false) := by
  induction' c with b c ih
  · rw [List.length_nil, map_isLeft_eq_nil, Finset.card_singleton, List.count_nil, List.count_nil, Nat.descFactorial_zero, Nat.descFactorial_zero]
  · cases b
    · rw [card_map_isLeft_eq_cons, ih, card_isLeft_false, count_true_cons, count_false_cons, Bool.not_false,
        Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_left_comm]
    · rw [card_map_isLeft_eq_cons, ih, card_isLeft_true, count_true_cons, count_false_cons, Bool.not_true,
        Bool.toNat_false, Bool.toNat_true, zero_add, add_comm 1, Nat.descFactorial_succ, mul_assoc]

/-- Given: the lists with `k` times `true`, by their colours `c`. -/
theorem filter_count_eq_biUnion (t f n k : ℕ) :
    {l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} =
      (lists n k).biUnion (fun c => {l ∈ nodupLists (urn t f) c.length | l.map isLeft = c}) := by
  ext l
  rw [Finset.mem_filter, Finset.mem_biUnion]
  simp only [mem_map_isLeft_eq, mem_nodupLists]
  constructor
  · rintro ⟨⟨hn, -, hlen⟩, hk⟩
    exact ⟨l.map isLeft, mem_lists_of (by rw [List.length_map, hlen]) hk, hn, rfl⟩
  · rintro ⟨c, hc, hn, rfl⟩
    exact ⟨⟨hn, fun x _ => mem_urn x, by rw [← (mem_lists hc).1, List.length_map]⟩, (mem_lists hc).2⟩

/-- Hypergeometric 15: the lists with `k` times `true`, counted by their colours (proved by the player). -/
theorem card_count_eq_sum_card_map_isLeft_eq (t f n k : ℕ) :
    #{l ∈ nodupLists (urn t f) n | (l.map isLeft).count true = k} =
      ∑ c ∈ lists n k, #{l ∈ nodupLists (urn t f) c.length | l.map isLeft = c} := by
  rw [filter_count_eq_biUnion, Finset.card_biUnion]
  intro c hc c' hc' hcc
  rw [Function.onFun, Finset.disjoint_left]
  intro l h h'
  rw [mem_map_isLeft_eq] at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  apply hcc
  rw [← h2, ← h2']

/-- Hypergeometric 17: the lists with `k` times `true` (proved by the player). -/
theorem card_count_eq_choose_mul (t f k m : ℕ) :
    #{l ∈ nodupLists (urn t f) (k + m) | (l.map isLeft).count true = k} =
      (k + m).choose k * (t.descFactorial k * f.descFactorial m) := by
  rw [card_count_eq_sum_card_map_isLeft_eq, ← card_lists]
  apply sum_lists_nat
  intro c h1 h2
  rw [card_map_isLeft_eq, count_false_eq, h1, h2, Nat.add_sub_cancel_left]

/-- Hypergeometric 18: the formula with descFactorial (proved by the player). -/
theorem hypergeometric_apply_eq_descFactorial (t f k m : ℕ) :
    hypergeometric t f (k + m) {k} =
      ((k + m).choose k * (t.descFactorial k * f.descFactorial m) : ℕ) / ((t + f).descFactorial (k + m) : ℕ) := by
  rw [hypergeometric_apply, card_count_eq_choose_mul]

/-- Hypergeometric 19 (proved by the player). -/
theorem add_choose_mul_factorials (k m a b : ℕ) :
    (k + m).choose k * (k.factorial * a * (m.factorial * b)) = (k + m).factorial * (a * b) := by
  rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k m), Nat.add_sub_cancel_left]
  ring

/-- Hypergeometric, before the boss: cancel a factor `a ≠ 0` (proved by the player). -/
theorem cast_mul_div_cast_mul {a : ℕ} (ha : a ≠ 0) (b c : ℕ) :
    ((a * b : ℕ) : ℝ≥0∞) / (a * c : ℕ) = b / c := by
  push_cast
  rw [ENNReal.mul_div_mul_left]
  · rw [Nat.cast_ne_zero]
    exact ha
  · exact ENNReal.natCast_ne_top _

/-- Hypergeometric, the boss (proved by the player). -/
theorem hypergeometric_formula (t f k m : ℕ) :
    hypergeometric t f (k + m) {k} = (t.choose k : ℝ≥0∞) * (f.choose m : ℝ≥0∞) / ((t + f).choose (k + m) : ℝ≥0∞) := by
  rw [hypergeometric_apply_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, add_choose_mul_factorials, cast_mul_div_cast_mul (Nat.factorial_ne_zero _),
    Nat.cast_mul]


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

open Lean in
/-- `{x ∈ s | x ∈ l}` for `Finset.filter (Membership.mem l) s`, which `← Finset.filter_filter` leaves
(Mathlib shows the set builder only for a `fun`). -/
@[app_unexpander Finset.filter] def unexpandFilterMem : PrettyPrinter.Unexpander
  | `($_ $p $s) => match p with
    | `(Membership.mem $l) => let x := mkIdent `x; `({$x:ident ∈ $s | $x ∈ $l})
    | _ => throw ()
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
