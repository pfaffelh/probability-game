/-!
# The rules of the proof game

The context in which the levels are proved (base: `DiscreteMeasure` of the journal,
`import Journal.Notes.DiscreteMeasure.Thinning`). The player sees `coin p`, `binom p n`, `pure`,
`do` blocks and `P.map f`; the rules below are stated in these forms, with the monad laws of Lean's
core (`pure_bind`, `bind_pure`, `bind_assoc`) and those of a move, stated here with `P.map f`
(`map_pure`, `bind_map_left`, `map_bind`, `map_map`).

Rules that are given (the axioms of the game, as Peano's in the Natural Number Game) and lemmas
the player proves in a level are both here, proved from the journal; the game unlocks the lemmas
one after another.
-/

open MeasureTheory (DiscreteMeasure)
open MeasureTheory.DiscreteMeasure (coin binom iidSequence)
open unitInterval
open scoped ENNReal NNReal

/-- A move is printed as the game writes it: `P.map f`, not `DiscreteMeasure.map f P`. -/
@[app_unexpander MeasureTheory.DiscreteMeasure.map]
def ProbGame.unexpandMap : Lean.PrettyPrinter.Unexpander
  | `($_ $f $P:ident) => `($(Lean.mkIdent (P.getId ++ `map)) $f)
  | `($_ $f $P) => `(($P).$(Lean.mkIdent `map):ident $f)
  | _ => throw ()

/-- The names in a piece of syntax (for `unexpandBind`). -/
partial def ProbGame.namesIn : Lean.Syntax → List Lean.Name
  | .ident _ _ n _ => [n]
  | .node _ _ args => args.toList.flatMap ProbGame.namesIn
  | _ => []

/-- A bind is printed as the game writes it, as a `do` block, also where the function after it is not
written out: `P >>= f`, `P >>= pure`, or a hole `?f` in a message of Lean (a `fun` Lean prints as a
`do` block itself). The draw gets a name that `P` and `f` do not use. -/
@[app_unexpander Bind.bind]
def ProbGame.unexpandBind : Lean.PrettyPrinter.Unexpander
  | `($_ $m $f) => do
    if f.raw.isOfKind ``Lean.Parser.Term.fun then throw ()
    let names := ProbGame.namesIn m.raw ++ ProbGame.namesIn f.raw
    let x := Lean.mkIdent <| ([`x, `y, `z, `a, `b, `c].find? (!names.contains ·)).getD `x
    let body ← `($f $x)
    `(do
        let $x:ident ← $m:term
        $body:term)
  | _ => throw ()

/-- A functor map is printed as the game writes a move: `P.map f`, not `f <$> P`. -/
@[app_unexpander Functor.map]
def ProbGame.unexpandFunctorMap : Lean.PrettyPrinter.Unexpander
  | `($_ $f $P:ident) => `($(Lean.mkIdent (P.getId ++ `map)) $f)
  | `($_ $f $P) => `(($P).$(Lean.mkIdent `map):ident $f)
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

/-- `P` is a distribution: its total mass is one. -/
class Prob {α : Type} (P : DiscreteMeasure α) : Prop where
  hasSum : HasSum P.weight 1

instance (p : I) : Prob (coin p) := ⟨MeasureTheory.DiscreteMeasure.hasSum_coin p⟩
instance {α β : Type} (P : DiscreteMeasure α) [h : Prob P] (f : α → β) : Prob (P.map f) :=
  ⟨MeasureTheory.DiscreteMeasure.hasSum_map h.hasSum f⟩
instance {α : Type} (a : α) : Prob (pure a : DiscreteMeasure α) := ⟨MeasureTheory.DiscreteMeasure.hasSum_pure a⟩
instance {α β : Type} (P : DiscreteMeasure α) [h : Prob P] (f : α → DiscreteMeasure β) [hf : ∀ a, Prob (f a)] :
    Prob (P >>= f) :=
  ⟨MeasureTheory.DiscreteMeasure.hasSum_bind h.hasSum (fun a _ => (hf a).hasSum)⟩
instance {α : Type} (c : Bool) (P Q : DiscreteMeasure α) [h : Prob P] [h' : Prob Q] :
    Prob (bif c then P else Q) := by
  cases c
  · exact h'
  · exact h

/-- The mass of a coin at `true`. -/
theorem coin_true (p : I) : coin p true = p := MeasureTheory.DiscreteMeasure.coin_apply_true p

/-- The mass of a coin at `false`. -/
theorem coin_false (p : I) : coin p false = σ p := MeasureTheory.DiscreteMeasure.coin_apply_false p

/-- The total mass of a coin is one. -/
theorem coin_total (p : I) : coin p true + coin p false = 1 := by
  have := (MeasureTheory.DiscreteMeasure.hasSum_coin p).tsum_eq
  rw [tsum_fintype, Fintype.sum_bool] at this; exact this

/-- The definition of a point mass, as the game writes it: mass one at its point, zero elsewhere. -/
theorem pure_apply {α : Type} [DecidableEq α] (a b : α) :
    (pure a : DiscreteMeasure α) b = bif a == b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp; exact MeasureTheory.DiscreteMeasure.pure_apply_self
  · simp [h]; exact MeasureTheory.DiscreteMeasure.pure_apply_nonself (Ne.symm h)

/-- The mass of a point mass at `true`: one if it sits there, else zero. -/
theorem pure_true (b : Bool) : (pure b : DiscreteMeasure Bool) true = bif b then 1 else 0 := by
  cases b
  · exact MeasureTheory.DiscreteMeasure.pure_apply_nonself (by decide)
  · exact MeasureTheory.DiscreteMeasure.pure_apply_self

/-- The mass of a point mass at `false`: zero if it sits at `true`, else one. -/
theorem pure_false (b : Bool) : (pure b : DiscreteMeasure Bool) false = bif b then 0 else 1 := by
  rw [pure_apply]; cases b <;> rfl

/-- What `Prob P` says, as a sum that may be infinite (`∑'`); not in the game. -/
theorem Prob.tsum_eq {α : Type} (P : DiscreteMeasure α) [h : Prob P] : ∑' a, P a = 1 :=
  h.hasSum.tsum_eq

/-- What `Prob P` says on a finite space: the masses of `P`, summed over all points, give one. -/
theorem prob_iff {α : Type} [Fintype α] (P : DiscreteMeasure α) : Prob P ↔ ∑ a, P a = 1 := by
  constructor
  · intro h
    have h' := h.hasSum.tsum_eq
    rw [tsum_fintype] at h'
    simpa only [MeasureTheory.DiscreteMeasure.weight_eq] using h'
  · intro h
    refine ⟨?_⟩
    have h' := hasSum_fintype P.weight
    simp only [MeasureTheory.DiscreteMeasure.weight_eq] at h'
    rw [h] at h'
    exact h'

/-- On `Bool` (proved by the player in *DiscreteMeasure*): `P` is a distribution when its two masses
add up to one. -/
theorem prob_bool (P : DiscreteMeasure Bool) : Prob P ↔ P true + P false = 1 := by
  rw [prob_iff, Fintype.sum_bool]

/-- A point mass is a distribution (proved by the player in *DiscreteMeasure*). -/
theorem prob_pure (b : Bool) : Prob (pure b : DiscreteMeasure Bool) := by
  rw [prob_bool, pure_true, pure_false]
  cases b
  · rw [Bool.cond_false, Bool.cond_false, zero_add]
  · rw [Bool.cond_true, Bool.cond_true, add_zero]

/-- A coin is a distribution (proved by the player in *Coins*). -/
theorem prob_coin (p : I) : Prob (coin p) := by
  rw [prob_bool]
  exact coin_total p

/-- The total mass of a distribution on `Bool` is one. -/
theorem mass_total (P : DiscreteMeasure Bool) [hP : Prob P] : P true + P false = 1 := by
  have a := hP.hasSum.tsum_eq
  rw [tsum_fintype, Fintype.sum_bool] at a
  simpa only [MeasureTheory.DiscreteMeasure.weight_eq] using a

/-- A mass of a distribution on `Bool` is at most one. -/
theorem mass_le_one (P : DiscreteMeasure Bool) [Prob P] (b : Bool) : P b ≤ 1 := by
  rw [← mass_total P]
  cases b
  · exact le_add_self
  · exact le_self_add

/-- A mass of a distribution is finite (at most one). -/
theorem mass_ne_top {P : DiscreteMeasure Bool} [Prob P] {b : Bool} : P b ≠ ⊤ := by
  cases b
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((mass_total P) ▸ le_add_self)
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top ((mass_total P) ▸ le_self_add)

/-- One Coin, *The rest of the mass*: what is not at `b` lies at `!b`. -/
theorem mass_not (P : DiscreteMeasure Bool) [Prob P] (b : Bool) : P b = 1 - P (!b) := by
  cases b
  · rw [Bool.not_false, ← mass_total P, ENNReal.add_sub_cancel_left mass_ne_top]
  · rw [Bool.not_true, ← mass_total P, add_comm, ENNReal.add_sub_cancel_left mass_ne_top]

/-- One Coin, *One bar is enough*: two distributions on `Bool` are the same when they have the
same mass at `true`. -/
theorem bool_ext (P Q : DiscreteMeasure Bool) [Prob P] [Prob Q] (h : P true = Q true) : P = Q := by
  ext x
  cases x
  · rw [mass_not P false, mass_not Q false, Bool.not_false, h]
  · exact h

-- The masses of coins and point masses are computing, not rules of the game: `norm_num` (in the
-- inventory from *Building with Coins* on) knows them.
attribute [simp] coin_true coin_false pure_true pure_false

/-- $`p + (1 - p) = 1`, as masses: computing for `norm_num`. -/
@[simp] theorem add_symm_eq_one (p : I) : (↑p : ENNReal) + ↑(σ p) = 1 := by
  rw [← coin_true, ← coin_false, coin_total]

/-- The definition of a move on `Bool`, as the game writes it: the mass of `P.map f` at `b` is the
sum of the masses `P a` of the points `a` that `f` sends to `b` (the image measure, `P ∘ f⁻¹`). -/
theorem map_apply (f : Bool → Bool) (P : DiscreteMeasure Bool) (b : Bool) :
    (P.map f) b = ∑ a with f a = b, P a := by
  rw [MeasureTheory.DiscreteMeasure.map_apply_eq_tsum_mul, tsum_fintype, Finset.sum_filter]
  congr 1
  funext a
  by_cases h : f a = b <;> simp [Set.indicator, h]

/-- A sum over the points with `f a = b`, as a sum over all points with a test. -/
theorem sum_with {α : Type} [Fintype α] (f : α → Bool) (b : Bool) (g : α → ℝ≥0∞) :
    (∑ a with f a = b, g a) = ∑ a, (bif f a == b then g a else 0) := by
  rw [Finset.sum_filter]
  congr 1
  funext a
  cases h : f a <;> cases b <;> simp

/-- A move on `Bool`, written out (proved by the player in *Masses*): to `b` comes the mass at
`true` when `f true` is `b`, and the mass at `false` when `f false` is `b`. -/
theorem map_bool (f : Bool → Bool) (P : DiscreteMeasure Bool) (b : Bool) :
    (P.map f) b = (bif f true == b then P true else 0) + (bif f false == b then P false else 0) := by
  rw [map_apply, sum_with, Fintype.sum_bool]

/-- Where the mass of a move goes: the mass of `P.map f` at `true` is the mass of `P` at the points
that `f` sends to `true` (`bif c then a else b` is `a` when `c` is `true`, else `b`). -/
theorem map_true (f : Bool → Bool) (P : DiscreteMeasure Bool) :
    (P.map f) true = (bif f true then P true else 0) + (bif f false then P false else 0) := by
  rw [MeasureTheory.DiscreteMeasure.map_apply_eq_tsum_mul,
    tsum_fintype, Fintype.sum_bool]
  cases f true <;> cases f false <;> simp [Set.indicator]

/-- A move keeps a distribution a distribution (proved by the player in *DiscreteMeasure*). -/
theorem prob_map (f : Bool → Bool) (P : DiscreteMeasure Bool) [Prob P] : Prob (P.map f) := by
  rw [prob_bool, map_bool, map_bool]
  cases f true <;> cases f false <;> simp only [Bool.true_beq, Bool.false_beq, Bool.not_true,
    Bool.not_false, Bool.cond_true, Bool.cond_false, add_zero, zero_add]
  · exact mass_total P
  · rw [add_comm]; exact mass_total P
  · exact mass_total P
  · exact mass_total P

/-- The boss of *DiscreteMeasure*: `not` brings the mass at `false` to `true`. -/
theorem map_not_true (P : DiscreteMeasure Bool) : (P.map not) true = P false := by
  rw [map_true, Bool.not_true, Bool.not_false, Bool.cond_false, Bool.cond_true, zero_add]

/-- The definition of a bind, as the game writes it for a finite first step: the mass of `do let a ← P; f a` at
`b` is the sum over the first steps `a` of the mass `P a` times the mass of `f a` at `b`. -/
theorem bind_apply {α β : Type} [Fintype α] (P : DiscreteMeasure α) (f : α → DiscreteMeasure β) (b : β) :
    (do let a ← P; f a) b = ∑ a, P a * f a b := by
  rw [← MeasureTheory.DiscreteMeasure.bind_eq_bind, MeasureTheory.DiscreteMeasure.bind_apply, tsum_fintype]

/-- The mass of a bind at `true`: through `true` and through `false` (Building with coins). -/
theorem bind_true (P : DiscreteMeasure Bool) (f : Bool → DiscreteMeasure Bool) :
    (do let x ← P; f x) true = P true * f true true + P false * f false true := by
  rw [← MeasureTheory.DiscreteMeasure.bind_eq_bind, MeasureTheory.DiscreteMeasure.bind_apply, tsum_fintype, Fintype.sum_bool]

/-- Two draws in a row give a distribution (proved by the player in *Coins*). -/
theorem prob_bind (P : DiscreteMeasure Bool) (f : Bool → DiscreteMeasure Bool) [Prob P] [Prob (f true)]
    [Prob (f false)] : Prob (do let x ← P; f x) := by
  rw [prob_bool, bind_true, bind_apply, Fintype.sum_bool, add_add_add_comm, ← mul_add, ← mul_add,
    mass_total (f true), mass_total (f false), mul_one, mul_one, mass_total P]

/-- A coin whose result is not used changes nothing. -/
theorem coin_unused {β : Type} (p : I) (Q : DiscreteMeasure β) : (do let _ ← coin p; Q) = Q :=
  MeasureTheory.DiscreteMeasure.bind_const_of_hasSum (MeasureTheory.DiscreteMeasure.hasSum_coin p) Q

/-- Two numbers behind one test are one number behind it (Bool, proved there on `ℕ`; for masses too). -/
theorem cond_add_cond {α : Type} [AddZeroClass α] (c : Bool) (x y : α) :
    (bif c then x else 0) + (bif c then y else 0) = bif c then x + y else 0 := by
  cases c
  · simp only [Bool.cond_false, add_zero]
  · rfl

/-- A move that does nothing: the distribution stays. -/
theorem map_id {α : Type} (P : DiscreteMeasure α) : P.map (fun x => x) = P :=
  MeasureTheory.DiscreteMeasure.id_map P

/-- Two moves are one move. -/
theorem map_map {α β γ : Type} (P : DiscreteMeasure α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (fun x => g (f x)) := (comp_map f g P).symm

/-- A move on a point mass moves the point. -/
theorem map_pure {α β : Type} (a : α) (f : α → β) : (pure a : DiscreteMeasure α).map f = pure (f a) :=
  LawfulApplicative.map_pure f a

/-- A move after a draw goes into it. -/
theorem map_bind {α β γ : Type} (P : DiscreteMeasure α) (g : α → DiscreteMeasure β) (f : β → γ) :
    (do let x ← P; g x).map f = (do let x ← P; (g x).map f) := _root_.map_bind f P g

/-- A move on a draw goes into what follows. -/
theorem bind_map_left {α β γ : Type} (P : DiscreteMeasure α) (f : α → β) (g : β → DiscreteMeasure γ) :
    (do let x ← P.map f; g x) = (do let x ← P; g (f x)) := _root_.bind_map_left f P g

/-- A move is a draw and then a point mass. -/
theorem map_eq_pure_bind {α β : Type} (P : DiscreteMeasure α) (f : α → β) :
    P.map f = (do let x ← P; pure (f x)) := _root_.map_eq_pure_bind f P

/-- Independence: two coins, both `true`, is a coin `p * q`. -/
theorem coin_and (p q : I) : (do let x ← coin p; let y ← coin q; pure (x && y)) = coin (p * q) := by
  rw [← MeasureTheory.DiscreteMeasure.twoCoins_and_eq_coin]
  simp only [_root_.map_eq_pure_bind, seq_eq_bind_map, bind_assoc, pure_bind]

/-- Independence: the order of two independent draws does not matter. -/
theorem bind_comm {α β γ : Type} (P : DiscreteMeasure α) (Q : DiscreteMeasure β) (f : α → β → DiscreteMeasure γ) :
    (do let x ← P; let y ← Q; f x y) = (do let y ← Q; let x ← P; f x y) :=
  MeasureTheory.DiscreteMeasure.bind_comm P Q f

/-- De Morgan. -/
theorem or_eq (x y : Bool) : (x || y) = !(!x && !y) := by cases x <;> cases y <;> rfl

/-- The binomial distribution, by its definition: no throw. -/
theorem binom_zero (p : I) : binom p 0 = pure 0 := rfl

/-- The binomial distribution, by its definition: one throw more. -/
theorem binom_succ (p : I) (n : ℕ) :
    binom p (n + 1) = (do let X ← coin p; let Y ← binom p n; pure (X.toNat + Y)) := rfl

/-! The lemmas the player proves; the game unlocks each after its level. -/

/-- One Coin, *Where does the mass go?*: flipped, the coin has the mass `1 - p` at `true`. -/
theorem coin_not_true (p : I) : ((coin p).map not) true = σ p := by
  rw [map_true]
  rw [Bool.not_true, Bool.not_false]
  rw [Bool.cond_false, Bool.cond_true, zero_add]
  rw [coin_false]

/-- One Coin, *Always true*: a constant move sends all the mass to one point. -/
theorem coin_const (p : I) (b : Bool) : (coin p).map (fun _ => b) = pure b := by
  apply bool_ext
  rw [map_true, pure_true]
  cases b
  rw [Bool.cond_false, Bool.cond_false, Bool.cond_false, zero_add]
  rw [Bool.cond_true, Bool.cond_true, Bool.cond_true, coin_total]

/-- One Coin, *Every distribution is a coin*: with the mass `p` at `true`, it is the coin `p` (as
Mathlib's `eq_bernoulliMeasure`: the parameter given, not computed from `P`). -/
theorem eq_coin (P : DiscreteMeasure Bool) [Prob P] (p : I) (h : P true = p) : P = coin p := by
  apply bool_ext
  rw [coin_true, h]

/-- World 1, the boss: flipping a coin swaps the masses `p` and `1 - p`. -/
theorem coin_not (p : I) : (coin p).map not = coin (σ p) := by
  apply bool_ext
  rw [coin_not_true, coin_true]

/-- `B(1, p)` is a coin as a number. -/
theorem binom_one (p : I) : (coin p).map Bool.toNat = binom p 1 := by
  rw [binom_succ, binom_zero]
  simp only [pure_bind, add_zero]
  rw [map_eq_pure_bind]

/-- Building with Coins, *A new building block*: one throw more, at the end. -/
theorem binom_succ' (p : I) (n : ℕ) :
    (do let X ← binom p n; let Y ← coin p; pure (X + Y.toNat)) = binom p (n + 1) := by
  induction' n with n ih
  · rw [binom_zero, binom_succ, binom_zero]
    simp only [pure_bind, zero_add, add_zero]
  · rw [binom_succ p n, binom_succ p (n + 1), ← ih]
    simp only [bind_assoc, pure_bind, add_assoc]

/-- Building with Coins, *B(2, p) * B(2, p) = B(4, p)*: the sum of independent binomials. -/
theorem binom_add (p : I) (n m : ℕ) :
    (do let X ← binom p n; let Y ← binom p m; pure (X + Y)) = binom p (n + m) := by
  induction' m with m ih
  · rw [binom_zero]
    simp only [pure_bind, add_zero, bind_pure]
  · rw [← binom_succ' p m, ← add_assoc, ← binom_succ' p (n + m), ← ih]
    simp only [bind_assoc, pure_bind, add_assoc]

/-! Thinning, Binomial, Geometric (2026-11-15). -/

/-- A product of numbers in `[0, 1]`, as a mass. -/
theorem mass_mul (p q : I) : ((p * q : I) : ENNReal) = (p : ENNReal) * (q : ENNReal) := by
  show ENNReal.ofReal ((p : ℝ) * q) = ENNReal.ofReal p * ENNReal.ofReal q
  exact ENNReal.ofReal_mul p.2.1

/-- The mass of a draw that starts with a coin, at any point: through `true` and through `false`. -/
theorem coin_bind_apply {β : Type} (p : I) (f : Bool → DiscreteMeasure β) (x : β) :
    (do let b ← coin p; f b) x = ↑p * f true x + ↑(σ p) * f false x := by
  rw [← MeasureTheory.DiscreteMeasure.bind_eq_bind, MeasureTheory.DiscreteMeasure.bind_apply,
    tsum_fintype, Fintype.sum_bool, coin_true, coin_false]

/-- A point mass at its point. -/
theorem pure_self {α : Type} [DecidableEq α] (a : α) : (pure a : DiscreteMeasure α) a = 1 :=
  MeasureTheory.DiscreteMeasure.pure_apply_self

/-- The point mass at `0`, elsewhere. -/
theorem pure_zero_succ (k : ℕ) : (pure 0 : DiscreteMeasure ℕ) (k + 1) = 0 :=
  MeasureTheory.DiscreteMeasure.pure_apply_nonself (Nat.succ_ne_zero k)

/-- One more: the mass at `k + 1` is the old mass at `k`. -/
theorem shift_succ (P : DiscreteMeasure ℕ) (k : ℕ) : (do let Y ← P; pure (1 + Y)) (k + 1) = P k := by
  rw [← MeasureTheory.DiscreteMeasure.bind_eq_bind, MeasureTheory.DiscreteMeasure.bind_apply,
    tsum_eq_single k]
  · rw [add_comm 1 k]; erw [MeasureTheory.DiscreteMeasure.pure_apply_self, mul_one]
  · intro b hb
    erw [MeasureTheory.DiscreteMeasure.pure_apply_nonself (by omega), mul_zero]

/-- One more is never `0`. -/
theorem shift_zero (P : DiscreteMeasure ℕ) : (do let Y ← P; pure (1 + Y)) 0 = 0 := by
  rw [← MeasureTheory.DiscreteMeasure.bind_eq_bind, MeasureTheory.DiscreteMeasure.bind_apply]
  apply tsum_eq_zero_iff.mpr
  intro b
  erw [MeasureTheory.DiscreteMeasure.pure_apply_nonself (by omega), mul_zero]

/-- Thinning, *Keeping with probability q*: a coin `p`, and on `true` a coin `q`. -/
theorem coin_thin (p q : I) : (do let x ← coin p; bif x then coin q else pure false) = coin (p * q) := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false, pure_true, Bool.cond_false, mul_zero, add_zero,
    coin_true, coin_true, coin_true, mass_mul]

/-- Binomial: a coin `p`, then as many coins `q` as it shows. -/
theorem coin_bind_binom (p q : I) :
    (do let C ← coin p; binom q C.toNat) = (do let B ← coin (p * q); pure B.toNat) := by
  rw [← coin_thin]
  simp only [bind_assoc]
  congr 1
  funext x
  cases x
  rw [Bool.toNat_false, binom_zero, Bool.cond_false, pure_bind, Bool.toNat_false]
  rw [Bool.toNat_true, Bool.cond_true, binom_succ, binom_zero]
  simp only [pure_bind, add_zero]

/-- The same, with something after it. -/
theorem coin_bind_binom' {β : Type} (p q : I) (f : ℕ → DiscreteMeasure β) :
    (do let C ← coin p; let U ← binom q C.toNat; f U) = (do let B ← coin (p * q); f B.toNat) := by
  rw [← bind_assoc, coin_bind_binom, bind_assoc]
  simp only [pure_bind]

theorem binom_succ_zero (p : I) (n : ℕ) : binom p (n + 1) 0 = ↑(σ p) * binom p n 0 := by
  rw [binom_succ, coin_bind_apply]
  simp only [Bool.toNat_true, Bool.toNat_false, zero_add, bind_pure]
  rw [shift_zero, mul_zero, zero_add]

theorem binom_succ_succ (p : I) (n k : ℕ) :
    binom p (n + 1) (k + 1) = ↑p * binom p n k + ↑(σ p) * binom p n (k + 1) := by
  rw [binom_succ, coin_bind_apply]
  simp only [Bool.toNat_true, Bool.toNat_false, zero_add, bind_pure]
  rw [shift_succ]

theorem binom_all_false (p : I) (n : ℕ) : binom p n 0 = ↑(σ p) ^ n := by
  induction' n with n ih
  rw [binom_zero, pure_self, pow_zero]
  rw [binom_succ_zero, ih, pow_succ, mul_comm]

theorem binom_above (p : I) (n k : ℕ) : binom p n (n + k + 1) = 0 := by
  induction' n with n ih generalizing k
  rw [zero_add, binom_zero, pure_zero_succ]
  rw [binom_succ_succ, add_right_comm n 1 k, ih, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]

theorem binom_diag (p : I) (n : ℕ) : binom p n n = ↑p ^ n := by
  induction' n with n ih
  rw [binom_zero, pure_self, pow_zero]
  rw [binom_succ_succ, ih, binom_above p n 0, mul_zero, add_zero, pow_succ, mul_comm]

/-- Binomial, the boss: `k` times `true` and `m` times `false`. -/
theorem binom_formula (p : I) (k m : ℕ) :
    binom p (k + m) k = ↑p ^ k * ↑(σ p) ^ m * ((k + m).choose k : ENNReal) := by
  induction' m with m ih generalizing k
  rw [add_zero, binom_diag, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one]
  induction' k with k ih2
  rw [zero_add, binom_all_false, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [← add_assoc, binom_succ_succ, ih (k + 1), add_right_comm k 1 m, add_assoc k m 1, ih2,
    Nat.choose_succ_succ', Nat.cast_add]
  ring

/-- Binomial, thinning: of `binom p n` successes each is kept with probability `q`. -/
theorem binom_thin (p q : I) (n : ℕ) : (do let X ← binom p n; binom q X) = binom (p * q) n := by
  induction' n with n ih
  rw [binom_zero, binom_zero, pure_bind, binom_zero]
  rw [binom_succ, binom_succ (p * q), ← ih]
  simp only [bind_assoc, pure_bind]
  simp only [← binom_add]
  simp only [bind_comm (binom p n) (binom q _)]
  rw [coin_bind_binom']

/-- The geometric distribution, by its masses: `p` at `0`, and one step further always `1 - p`
times as much (the number of `false` before the first `true`). -/
noncomputable def geomMass (p : I) : ℕ → ENNReal
  | 0 => ↑p
  | k + 1 => ↑(σ p) * geomMass p k

noncomputable def geom (p : I) : DiscreteMeasure ℕ := ⟨geomMass p⟩

theorem geom_zero (p : I) : geom p 0 = ↑p := rfl

theorem geom_succ (p : I) (k : ℕ) : geom p (k + 1) = ↑(σ p) * geom p k := rfl

theorem geom_formula (p : I) (k : ℕ) : geom p k = ↑(σ p) ^ k * ↑p := by
  induction' k with k ih
  rw [geom_zero, pow_zero, one_mul]
  rw [geom_succ, ih, ← mul_assoc, ← pow_succ']

theorem geom_memoryless (p : I) (k m : ℕ) : geom p (k + m) = ↑(σ p) ^ k * geom p m := by
  induction' k with k ih
  rw [zero_add, pow_zero, one_mul]
  rw [add_right_comm, geom_succ, ih, ← mul_assoc, ← pow_succ']

theorem geom_first (p : I) :
    geom p = (do let x ← coin p; bif x then pure 0 else (do let Y ← geom p; pure (1 + Y))) := by
  ext k
  cases k
  rw [coin_bind_apply, Bool.cond_true, Bool.cond_false, pure_self, shift_zero, mul_zero, add_zero,
    mul_one, geom_zero]
  rw [coin_bind_apply, Bool.cond_true, Bool.cond_false, pure_zero_succ, shift_succ, mul_zero,
    zero_add, geom_succ]

/-! Sequences (2026-11-15): `iidSequence n P` draws `n` times from `P`, independently, as a list. -/

theorem seq_zero {α : Type} (P : DiscreteMeasure α) : iidSequence 0 P = pure [] :=
  MeasureTheory.DiscreteMeasure.iidSequence_zero P

theorem seq_succ {α : Type} (P : DiscreteMeasure α) (n : ℕ) :
    iidSequence (n + 1) P = (do let y ← P; let l ← iidSequence n P; pure (y :: l)) :=
  (MeasureTheory.DiscreteMeasure.iidSequence_cons P).symm

theorem seq_succ_apply {α : Type} [DecidableEq α] (P : DiscreteMeasure α) (n : ℕ) (a : α) (l : List α) :
    iidSequence (n + 1) P (a :: l) = P a * iidSequence n P l := by
  rw [MeasureTheory.DiscreteMeasure.iidSequence, List.replicate_succ,
    MeasureTheory.DiscreteMeasure.sequence_cons_apply_cons]
  rfl

theorem seq_zero_nil {α : Type} (P : DiscreteMeasure α) : iidSequence 0 P [] = 1 := by
  rw [seq_zero]; exact MeasureTheory.DiscreteMeasure.pure_apply_self

theorem count_true_cons (y : Bool) (l : List Bool) : (y :: l).count true = y.toNat + l.count true := by
  cases y <;> simp [add_comm]

/-- Sequences, the boss: `binom p n` counts the `true` in `n` independent coins. -/
theorem binom_eq_count (p : I) (n : ℕ) :
    binom p n = (iidSequence n (coin p)).map (fun l => l.count true) := by
  induction' n with n ih
  rw [seq_zero, map_pure, binom_zero]
  rfl
  rw [binom_succ, seq_succ, ih]
  simp only [map_bind, map_pure, bind_map_left, count_true_cons]

/-! Binomial symmetry, geometric total mass (2026-11-15). -/

theorem symm_twice (p : I) : σ (σ p) = p := unitInterval.symm_symm p

/-- Binomial, encore: `true` and `false` swapped. -/
theorem binom_symm (p : I) (k m : ℕ) : binom (σ p) (k + m) m = binom p (k + m) k := by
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

/-- Geometric: the total mass is one (when `p ≠ 0`). -/
theorem geom_total (p : I) (h : p ≠ 0) : ∑' k, geom p k = 1 := by
  simp only [geom_formula]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_sub_symm,
    ENNReal.inv_mul_cancel (mass_ne_zero h) (mass_finite p)]

/-! Hypergeometric, drawn ball by ball (2026-11-15). -/

/-- The chance to draw a white ball from an urn with `w` white and `b` black balls (`0` for an empty urn). -/
noncomputable def frac (w b : ℕ) : I :=
  ⟨(w : ℝ) / (w + b), div_nonneg (Nat.cast_nonneg _) (by positivity),
    div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]) (by positivity)⟩

/-- The hypergeometric distribution, drawn ball by ball: the number of white balls in `n` draws
without replacement from an urn with `w` white and `b` black balls. -/
noncomputable def hyper : ℕ → ℕ → ℕ → DiscreteMeasure ℕ
  | _, _, 0 => pure 0
  | w, b, n + 1 => do
      let X ← coin (frac w b)
      bif X then (do let Y ← hyper (w - 1) b n; pure (1 + Y)) else hyper w (b - 1) n

theorem hyper_zero (w b : ℕ) : hyper w b 0 = pure 0 := rfl

theorem hyper_succ (w b n : ℕ) : hyper w b (n + 1) = (do
    let X ← coin (frac w b)
    bif X then (do let Y ← hyper (w - 1) b n; pure (1 + Y)) else hyper w (b - 1) n) := rfl

theorem frac_zero (b : ℕ) : frac 0 b = 0 := by
  apply Subtype.ext; simp [frac]

theorem frac_white (w : ℕ) : frac (w + 1) 0 = 1 := by
  apply Subtype.ext
  show ((↑(w + 1) : ℝ) / (↑(w + 1) + ↑(0 : ℕ))) = 1
  rw [Nat.cast_zero, add_zero]
  exact div_self (by positivity)

theorem coin_zero : coin 0 = pure false := by
  apply bool_ext; rw [coin_true, pure_true, Bool.cond_false]
  show ENNReal.ofReal 0 = 0
  simp

theorem coin_one : coin 1 = pure true := by
  apply bool_ext; rw [coin_true, pure_true, Bool.cond_true]
  show ENNReal.ofReal 1 = 1
  simp

theorem cond_same {α : Type} (c : Bool) (a : α) : (bif c then a else a) = a := by cases c <;> rfl

theorem hyper_black (b n : ℕ) : hyper 0 b n = pure 0 := by
  induction' n with n ih generalizing b
  rw [hyper_zero]
  rw [hyper_succ, frac_zero, coin_zero, pure_bind, Bool.cond_false, ih]

theorem hyper_white (w : ℕ) : hyper w 0 w = pure w := by
  induction' w with w ih
  rw [hyper_zero]
  rw [hyper_succ, frac_white, coin_one, pure_bind, Bool.cond_true, Nat.add_sub_cancel, ih, pure_bind,
    add_comm]

/-- Hypergeometric, the boss: drawing all the balls, one has all the white ones. -/
theorem hyper_all (w b : ℕ) : hyper w b (w + b) = pure w := by
  induction' w with w ih generalizing b
  rw [zero_add, hyper_black]
  induction' b with b ih2
  rw [add_zero, hyper_white]
  rw [← add_assoc, hyper_succ, Nat.add_sub_cancel, Nat.add_sub_cancel, ih2, add_right_comm, add_assoc,
    ih, pure_bind, add_comm 1 w]
  simp only [cond_same]
  rw [coin_unused]

/-! Markov chains on `Bool` (Coins that Wait, 2026-11-15). -/

/-- The mass of a bind at `false`: through `true` and through `false`. -/
theorem bind_false (P : DiscreteMeasure Bool) (f : Bool → DiscreteMeasure Bool) :
    (do let x ← P; f x) false = P true * f true false + P false * f false false := by
  rw [← MeasureTheory.DiscreteMeasure.bind_eq_bind, MeasureTheory.DiscreteMeasure.bind_apply,
    tsum_fintype, Fintype.sum_bool]

/-- A draw whose outcome is not used changes nothing. -/
theorem prob_unused {β : Type} (P : DiscreteMeasure Bool) [h : Prob P] (Q : DiscreteMeasure β) :
    (do let _ ← P; Q) = Q :=
  MeasureTheory.DiscreteMeasure.bind_const_of_hasSum h.hasSum Q

/-! Real numbers: from masses to `ℝ` (2026-11-15). -/

theorem mass_eq_ofReal (p : I) : (↑p : ENNReal) = ENNReal.ofReal (p : ℝ) := rfl

/-- [0, 1]: back from a real number to a mass. -/
theorem ofReal_eq_mass {x : ℝ} {p : I} (h : x = p) : ENNReal.ofReal x = ↑p := by
  subst h; rfl

theorem mass_mul_real (p q : I) : (↑p : ENNReal) * ↑q = ENNReal.ofReal ((p : ℝ) * q) :=
  (ENNReal.ofReal_mul p.2.1).symm

theorem real_mul_nonneg (p q : I) : 0 ≤ (p : ℝ) * q := mul_nonneg p.2.1 q.2.1

theorem symm_real (p : I) : ((σ p : I) : ℝ) = 1 - p := unitInterval.coe_symm_eq p

/-- Balance: a number of `I` is `≥ 0` (as a real number). -/
theorem real_nonneg (p : I) : 0 ≤ (p : ℝ) := p.2.1

/-- A number of `I` is `≤ 1` (as a real number). -/
theorem real_le_one (p : I) : (p : ℝ) ≤ 1 := p.2.2

/-- The order of `I`: a number of `I` lies between `0` and `1`. -/
theorem nonneg_I (p : I) : 0 ≤ p := p.2.1
theorem le_one_I (p : I) : p ≤ 1 := p.2.2

/-- As masses, numbers of `I` keep their order. -/
theorem mass_le_mass {p q : I} (h : p ≤ q) : (↑p : ENNReal) ≤ ↑q := ENNReal.ofReal_le_ofReal h

/-- A number of `I` is at most one as a mass. -/
theorem mass_I_le_one (p : I) : (↑p : ENNReal) ≤ 1 := by
  rw [mass_eq_ofReal, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal p.2.2

/-- Balance, *1 − p, really*: `p + (1 - p) = 1` in `ℝ`. -/
theorem add_symm_real (p : I) : (p : ℝ) + (σ p : I) = 1 := by
  rw [symm_real]; ring

/-- Multi-Stage Experiments: a coin that stays, from the balance of what flows (as masses). -/
theorem coin_stays (p q r : I) (h : (↑(σ p) * ↑r : ENNReal) = ↑p * ↑(σ q)) :
    (do let x ← coin p; bif x then coin q else coin r) = coin p := by
  apply bool_ext
  rw [bind_true, Bool.cond_true, Bool.cond_false]
  rw [coin_true, coin_true, coin_true, coin_false]
  rw [h, ← mul_add, add_symm_eq_one, mul_one]

/-- Hypergeometric: a balance in `ℝ` is a balance of the masses. -/
theorem balance_of_real (p q r : I) (h : (1 - (p : ℝ)) * r = p * (1 - q)) :
    (↑(σ p) * ↑r : ENNReal) = ↑p * ↑(σ q) := by
  rw [mass_mul_real, mass_mul_real, symm_real, symm_real, h]

/-- Counting: the majority of three, counted, is the majority with `&&` and `||`. -/
theorem majority_count (x y z : Bool) :
    decide (2 ≤ x.toNat + (y.toNat + z.toNat)) = (x && y || x && z || y && z) := by
  cases x <;> cases y <;> cases z <;> rfl

/-! Rules of 2026-11-22: a first induction, the mass of a list, one draw from the urn. -/

/-- Counting: a coin that never shows `true` is never counted. -/
theorem binom_never (n : ℕ) : binom 0 n = pure 0 := by
  induction' n with n ih
  rw [binom_zero]
  rw [binom_succ, coin_zero, pure_bind, ih, pure_bind]
  rfl

theorem count_false_cons (y : Bool) (l : List Bool) : (y :: l).count false = (!y).toNat + l.count false := by
  cases y <;> simp [add_comm]

/-- Sequences: one more entry in front, one more factor. -/
theorem mass_cons (p : I) (y : Bool) (l : List Bool) :
    coin p y * ((↑p : ENNReal) ^ l.count true * (↑(σ p) : ENNReal) ^ l.count false) =
      (↑p : ENNReal) ^ (y :: l).count true * (↑(σ p) : ENNReal) ^ (y :: l).count false := by
  rw [count_true_cons, count_false_cons]
  cases y
  rw [coin_false, Bool.toNat_false, Bool.not_false, Bool.toNat_true]
  ring
  rw [coin_true, Bool.toNat_true, Bool.not_true, Bool.toNat_false]
  ring

/-- Sequences: the mass of a list depends only on its numbers of `true` and `false`. -/
theorem seq_mass (p : I) (l : List Bool) :
    iidSequence l.length (coin p) l = (↑p : ENNReal) ^ l.count true * (↑(σ p) : ENNReal) ^ l.count false := by
  induction' l with y l ih
  rw [List.length_nil, seq_zero_nil, List.count_nil, List.count_nil]
  ring
  rw [List.length_cons, seq_succ_apply, ih, mass_cons]

theorem frac_real (w b : ℕ) : ((frac w b : I) : ℝ) = (w : ℝ) / ((w : ℝ) + b) := rfl

theorem pure_one_zero : (pure 1 : DiscreteMeasure ℕ) 0 = 0 :=
  MeasureTheory.DiscreteMeasure.pure_apply_nonself Nat.zero_ne_one

theorem hyper_one_one (w b : ℕ) : hyper w b 1 1 = ↑(frac w b) := by
  rw [hyper_succ, coin_bind_apply, Bool.cond_true, Bool.cond_false, shift_succ, hyper_zero, hyper_zero,
    pure_self, pure_zero_succ, mul_one, mul_zero, add_zero]

theorem hyper_one_zero (w b : ℕ) : hyper w b 1 0 = ↑(σ (frac w b)) := by
  rw [hyper_succ, coin_bind_apply, Bool.cond_true, Bool.cond_false, shift_zero, hyper_zero, pure_self,
    mul_zero, zero_add, mul_one]

/-- Hypergeometric, the boss: the second ball is white as often as the first. -/
theorem second_ball (w b : ℕ) :
    (do let X ← coin (frac (w + 1) (b + 1)); bif X then coin (frac w (b + 1)) else coin (frac (w + 1) b)) =
      coin (frac (w + 1) (b + 1)) := by
  apply coin_stays
  apply balance_of_real
  rw [frac_real, frac_real, frac_real]
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  ring


/-! ## Conditioning (a draft world) -/

open Classical in
/-- The mass of an event `A`, a set of outcomes: the sum of the masses of its points. -/
noncomputable def _root_.MeasureTheory.DiscreteMeasure.prob {α : Type} (P : DiscreteMeasure α) (A : Set α) : ℝ≥0∞ :=
  ∑' a, if a ∈ A then P a else 0

open Classical in
/-- The mass of an event, by definition. -/
theorem prob_def {α : Type} (P : DiscreteMeasure α) (A : Set α) :
    P.prob A = ∑' a, if a ∈ A then P a else 0 := rfl

open Classical in
/-- On a finite space the mass of an event is a finite sum. -/
theorem prob_fintype {α : Type} [Fintype α] (P : DiscreteMeasure α) (A : Set α) :
    P.prob A = ∑ a, if a ∈ A then P a else 0 := tsum_fintype _

/-- The whole space has the whole mass. -/
theorem prob_univ {α : Type} (P : DiscreteMeasure α) [Prob P] : P.prob Set.univ = 1 := by
  rw [prob_def]; simp only [Set.mem_univ, ite_true]; exact Prob.tsum_eq P

open Classical in
/-- `P` conditioned on the event `A`: the mass on `A`, divided by the mass of `A`. -/
noncomputable def cond {α : Type} (P : DiscreteMeasure α) (A : Set α) : DiscreteMeasure α :=
  ⟨fun a => (if a ∈ A then P a else 0) / P.prob A⟩

open Classical in
/-- Conditioning, by definition. -/
theorem cond_apply {α : Type} (P : DiscreteMeasure α) (A : Set α) (a : α) :
    cond P A a = (if a ∈ A then P a else 0) / P.prob A := rfl

/-- The two-stage tree: first `coin p`, then `coin q` after `true`, `coin r` after `false`. -/
noncomputable def tree (p q r : I) : DiscreteMeasure (Bool × Bool) :=
  do let x ← coin p; let y ← (bif x then coin q else coin r); pure (x, y)

/-- The tree, written out. -/
theorem tree_def (p q r : I) :
    tree p q r = (do let x ← coin p; let y ← (bif x then coin q else coin r); pure (x, y)) := rfl

theorem tree_tt (p q r : I) : tree p q r (true, true) = (↑p * ↑q : ℝ≥0∞) := by
  unfold tree
  rw [bind_apply, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, coin_true, coin_false]
  rw [bind_apply, bind_apply, Fintype.sum_bool, Fintype.sum_bool]
  simp [pure_apply, coin_true, coin_false]

theorem tree_tf (p q r : I) : tree p q r (true, false) = (↑p * ↑(σ q) : ℝ≥0∞) := by
  unfold tree
  rw [bind_apply, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, coin_true, coin_false]
  rw [bind_apply, bind_apply, Fintype.sum_bool, Fintype.sum_bool]
  simp [pure_apply, coin_true, coin_false]

theorem tree_ft (p q r : I) : tree p q r (false, true) = (↑(σ p) * ↑r : ℝ≥0∞) := by
  unfold tree
  rw [bind_apply, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, coin_true, coin_false]
  rw [bind_apply, bind_apply, Fintype.sum_bool, Fintype.sum_bool]
  simp [pure_apply, coin_true, coin_false]

/-- The second stage shows true: the two ways. -/
theorem tree_snd (p q r : I) :
    (tree p q r).prob {z | z.2 = true} = (↑p * ↑q + ↑(σ p) * ↑r : ℝ≥0∞) := by
  rw [prob_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Set.mem_ofPred_eq, ↓reduceIte, Bool.false_eq_true, tree_tt, tree_ft, add_zero]


/-! ## Uniform (a draft world) -/

/-- The uniform distribution on `0, 1, …, n`, drawn as the tickets come in: the newest ticket `n + 1`
with chance `1 / (n + 2)`, else one of the old ones, uniformly. -/
noncomputable def unif : ℕ → DiscreteMeasure ℕ
  | 0 => pure 0
  | n + 1 => do let X ← coin (frac 1 (n + 1)); bif X then pure (n + 1) else unif n

theorem unif_zero : unif 0 = pure 0 := rfl

theorem unif_succ (n : ℕ) :
    unif (n + 1) = (do let X ← coin (frac 1 (n + 1)); bif X then pure (n + 1) else unif n) := rfl

/-- A point mass, above its point. -/
theorem pure_above (n k : ℕ) : (pure n : DiscreteMeasure ℕ) (n + k + 1) = 0 :=
  MeasureTheory.DiscreteMeasure.pure_apply_nonself (by omega)

/-- A point mass, below its point. -/
theorem pure_below (k m : ℕ) : (pure (k + m + 1) : DiscreteMeasure ℕ) k = 0 :=
  MeasureTheory.DiscreteMeasure.pure_apply_nonself (by omega)

theorem unif_succ_apply (n k : ℕ) :
    unif (n + 1) k = ↑(frac 1 (n + 1)) * (pure (n + 1) : DiscreteMeasure ℕ) k + ↑(σ (frac 1 (n + 1))) * unif n k := by
  rw [unif_succ, coin_bind_apply, Bool.cond_true, Bool.cond_false]

theorem unif_above (n k : ℕ) : unif n (n + k + 1) = 0 := by
  induction' n with n ih generalizing k
  rw [zero_add, unif_zero, pure_zero_succ]
  rw [unif_succ_apply, pure_above, add_right_comm n 1 k, add_assoc n k 1, ih, mul_zero, mul_zero, add_zero]

theorem unif_top (n : ℕ) : unif n n = ↑(frac 1 n) := by
  cases n
  rw [unif_zero, pure_self, frac_white, mass_one]
  rw [unif_succ_apply, pure_self, unif_above _ 0, mul_one, mul_zero, add_zero]

theorem frac_step (n : ℕ) : ↑(σ (frac 1 (n + 1))) * ↑(frac 1 n) = (↑(frac 1 (n + 1)) : ℝ≥0∞) := by
  rw [mass_mul_real, mass_eq_ofReal]
  congr 1
  rw [symm_real, frac_real, frac_real, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem unif_apply (k m : ℕ) : unif (k + m) k = ↑(frac 1 (k + m)) := by
  induction' m with m ih
  rw [add_zero, unif_top]
  rw [← add_assoc, unif_succ_apply, pure_below, ih, mul_zero, zero_add, frac_step]


/-! ## Conditioning in the distributions -/

/-- `n + k` is at least `n`. -/
theorem mem_ge (n k : ℕ) : n + k ∈ {j : ℕ | n ≤ j} := Nat.le_add_right n k

/-- `k` is at most `k + m`. -/
theorem mem_le (k m : ℕ) : k ∈ {i : ℕ | i ≤ k + m} := Nat.le_add_right k m

/-- A mass, taken and divided away again. -/
theorem mass_mul_div (p : I) (h : p ≠ 0) (a : ℝ≥0∞) : ↑p * a / ↑p = a :=
  by rw [mul_comm]; exact ENNReal.mul_div_cancel_right (mass_ne_zero h) (mass_finite p)

/-- The mass of a power. -/
theorem mass_pow (p : I) (n : ℕ) : (↑(p ^ n) : ℝ≥0∞) = ↑p ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mass_one]
  | succ n ih => rw [pow_succ, pow_succ, mass_mul, ih]

theorem geom_tail_map (p : I) (h : p ≠ 0) (n : ℕ) :
    ((geom p).map (fun j => decide (n ≤ j))) true = ↑(σ p) ^ n := by
  rw [MeasureTheory.DiscreteMeasure.map_apply_eq_tsum_mul]
  have e : ∀ a, geom p a * ({true} : Set Bool).indicator 1 (decide (n ≤ a)) = if n ≤ a then geom p a else 0 := by
    intro a; by_cases ha : n ≤ a <;> simp [ha, Set.indicator]
  simp_rw [e]
  rw [← Summable.sum_add_tsum_nat_add' (f := fun a => if n ≤ a then geom p a else 0) (k := n) CompleteLattice.summable]
  rw [Finset.sum_eq_zero (fun i hi => by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)])]
  simp only [zero_add, Nat.le_add_left, ite_true]
  simp_rw [add_comm _ n, geom_memoryless]
  rw [ENNReal.tsum_mul_left, geom_total p h, mul_one]

/-- Uniform: every ticket is at most `n` (and so at most `n + j`). -/
theorem unif_le (n j : ℕ) : (unif n).map (fun i => decide (i ≤ n + j)) = pure true := by
  induction n generalizing j with
  | zero => rw [unif_zero, map_pure]; simp
  | succ n ih =>
    rw [unif_succ, map_bind]
    have e : (fun X : Bool => (bif X then (pure (n + 1) : DiscreteMeasure ℕ) else unif n).map (fun i => decide (i ≤ n + 1 + j)))
        = fun _ => pure true := by
      funext X; cases X
      · simp only [Bool.cond_false]; rw [show n + 1 + j = n + (j + 1) by omega, ih]
      · simp only [Bool.cond_true]; rw [map_pure]; simp
    rw [e, coin_unused]

/-- The mass of an event is the mass at `true` after the test of it. -/
theorem prob_eq_map {α : Type} (P : DiscreteMeasure α) (A : Set α) [DecidablePred (· ∈ A)] :
    P.prob A = (P.map (fun a => decide (a ∈ A))) true := by
  rw [prob_def, MeasureTheory.DiscreteMeasure.map_apply_eq_tsum_mul]
  congr 1; funext a
  by_cases h : a ∈ A <;> simp [h, Set.indicator]

/-- Geometric: the first `true` comes at `n` or later, when the first `n` throws are `false`. -/
theorem geom_tail (p : I) (h : p ≠ 0) (n : ℕ) : (geom p).prob {j | n ≤ j} = ↑(σ p) ^ n := by
  rw [prob_eq_map]
  exact geom_tail_map p h n

/-- Uniform: the tickets up to `n`, when ticket `n + 1` is there too. -/
theorem unif_tail (n : ℕ) : (unif (n + 1)).prob {i | i ≤ n} = ↑(σ (frac 1 (n + 1))) := by
  have e := unif_le n 0
  rw [add_zero] at e
  rw [prob_eq_map]
  simp only [Set.mem_ofPred_eq]
  rw [unif_succ, map_bind, coin_bind_apply, Bool.cond_true, Bool.cond_false, map_pure, e]
  simp [pure_apply]

/-- The new ticket is not taken for sure. -/
theorem symm_frac_ne_zero (n : ℕ) : σ (frac 1 (n + 1)) ≠ 0 := by
  intro h
  have := congrArg (fun x : I => (x : ℝ)) h
  simp only [symm_real, frac_real, Set.Icc.coe_zero] at this
  push_cast at this
  field_simp at this
  linarith

-- (`push_cast` moves the arrows of masses inward, and knows `σ (σ p) = p`)
attribute [push_cast] mass_mul mass_zero mass_one symm_twice mass_pow

end ProbGame

open ProbGame
-- (an event is a set: `if a ∈ A` in its statements is decided classically, as in `cond`)
open scoped Classical

-- (the game's simp is simp only with a fixed list of rules: some of them are unused in a goal)
set_option linter.unusedSimpArgs false
