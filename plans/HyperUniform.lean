-- hyper over the uniform distribution: check of 2026-12-11 (plain Mathlib, not part of the game build). See PLAN.md.
import Mathlib
open MeasureTheory ProbabilityTheory ENNReal Finset

instance {α : Type} : MeasurableSpace (Finset α) := ⊤
instance {α : Type} : DiscreteMeasurableSpace (Finset α) := ⟨fun _ => trivial⟩

theorem fav (t f k m : ℕ) : ((univ : Finset (Fin t ⊕ Fin f)).powersetCard (k + m) |>.filter (fun s => s.toLeft.card = k)).card
    = t.choose k * f.choose m := by
  have : t.choose k * f.choose m = ((univ : Finset (Fin t)).powersetCard k ×ˢ (univ : Finset (Fin f)).powersetCard m).card := by
    simp [card_powersetCard]
  rw [this]
  apply card_nbij' (fun s => (s.toLeft, s.toRight)) (fun p => p.1.disjSum p.2)
  · intro s hs
    simp only [coe_filter, mem_powersetCard, subset_univ, true_and] at hs
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard, subset_univ, true_and]
    have := card_toLeft_add_card_toRight (u := s)
    simp at hs
    omega
  · intro p hp
    simp_all [card_disjSum]
  · intro s hs; exact toLeft_disjSum_toRight
  · intro p hp; simp

noncomputable def hyperU (t f n : ℕ) : Measure ℕ :=
  (uniformOn {s : Finset (Fin t ⊕ Fin f) | s.card = n}).map (fun s => s.toLeft.card)

theorem formula (t f k m : ℕ) : hyperU t f (k + m) {k} * ((t + f).choose (k + m) : ℝ≥0∞) = (t.choose k * f.choose m : ℕ) := by
  have hS : ({s : Finset (Fin t ⊕ Fin f) | s.card = k + m} : Set _) = ↑((univ : Finset (Fin t ⊕ Fin f)).powersetCard (k + m)) := by
    ext s; simp
  rw [hyperU, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), hS]
  have hP : ((fun s : Finset (Fin t ⊕ Fin f) => s.toLeft.card) ⁻¹' {k}) = ↑((univ : Finset (Finset (Fin t ⊕ Fin f))).filter (fun s => s.toLeft.card = k)) := by
    ext s; simp
  rw [hP, uniformOn_apply_finset, ← fav, card_powersetCard]
  have hI : powersetCard (k + m) (univ : Finset (Fin t ⊕ Fin f)) ∩ ({s ∈ (univ : Finset (Finset (Fin t ⊕ Fin f))) | #s.toLeft = k})
      = {s ∈ powersetCard (k + m) (univ : Finset (Fin t ⊕ Fin f)) | #s.toLeft = k} := by ext s; simp
  rw [hI, fav]
  rcases Nat.eq_zero_or_pos ((t + f).choose (k + m)) with h | h
  · rw [h]; simp
    rw [Nat.choose_eq_zero_iff] at h
    rcases Nat.lt_or_ge t k with h1 | h1
    · left; exact Nat.choose_eq_zero_of_lt h1
    · right; exact Nat.choose_eq_zero_of_lt (by omega)
  · rw [card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact ENNReal.div_mul_cancel (by simp; omega) (by simp)
