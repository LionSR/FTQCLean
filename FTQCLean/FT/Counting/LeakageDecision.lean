/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageIndependent
import FTQCLean.FT.Counting.LeakagePartial
import FTQCLean.FT.Noise.FaultWeightMarginal

/-!
# Worst labels and information monotonicity for leakage

For a fixed decoder, the worst possible failure probability is the
mass of mechanism sets on which *some* allowed label defeats it.
This permits conditioning on reports without assuming any independence
of labels and without interchanging a supremum and an expectation.
-/

open Finset IsLocalStochastic

namespace Toric.Extraction.Leakage

variable {X : Type} [Fintype X] [DecidableEq X] {L T ℓ : ℕ}
  {p ε : ℝ} {hL : 2 ≤ L}

/-- Some compatible history defeats this correction rule. -/
def Defeated (hL : 2 ≤ L) (ℓ : ℕ) (D : Idle.Decoder L) (S : Finset (Mech L T)) : Prop :=
  ∃ A, Mechanism.Explains (footprint ℓ) A S ∧ RecordFailure hL A D

theorem Defeated.mono {S U : Finset (Mech L T)} {D : Idle.Decoder L}
    (bad : Defeated hL ℓ D S) (h : S ⊆ U) : Defeated hL ℓ D U := by
  obtain ⟨A,he,hf⟩ := bad
  exact ⟨A, fun _ hi => by
    obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp (he hi)
    exact mem_biUnion.mpr ⟨x, h hx, hi'⟩, hf⟩

open Classical in
/-- **A deterministic adversary suffices.** `C` specifies the active
mechanisms and `D` is allowed to depend on the reported information.
This equivalence holds for any nonnegative law, including zero-weight sets. -/
theorem worst_iff (hL : 2 ≤ L) (ℓ : ℕ) (W : Finset X → ℝ) (hw : ∀ S, 0 ≤ W S)
    (C : Finset X → Finset (Mech L T)) (D : Finset X → Idle.Decoder L) :
    (∀ (Ω : Type) [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset X)
      (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) →
      (∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (C (M ω))) →
      Mechanism.mechanismLaw M w = W →
      ∑ ω with RecordFailure hL (A ω) (D (M ω)), w ω ≤ ε) ↔
    ∑ S with Defeated hL ℓ (D S) (C S), W S ≤ ε := by
  constructor
  · intro h
    have hex (S : Finset X) : ∃ A : FaultAssignment L T,
        Mechanism.Explains (footprint ℓ) A (C S) ∧
        (Defeated hL ℓ (D S) (C S) → RecordFailure hL A (D S)) := by
      by_cases hs : Defeated hL ℓ (D S) (C S)
      · obtain ⟨A,he,hf⟩ := hs
        exact ⟨A, he, fun _ => hf⟩
      · exact ⟨emptyAssignment L T, by simp [Mechanism.Explains, occupiedSites,
          emptyAssignment], fun h' => (hs h').elim⟩
    choose A he hf using hex
    have hd : Mechanism.mechanismLaw id W = W := by
      funext S
      simp [Mechanism.mechanismLaw, sum_filter]
    refine le_trans ?_ (h _ A id W hw he hd)
    exact sum_le_sum_of_subset_of_nonneg (fun S hS => mem_filter.mpr
      ⟨mem_univ S, hf S (mem_filter.mp hS).2⟩) (fun S _ _ => hw S)
  · intro h Ω _ A M w hw' he hd
    have : mapLaw w M = W := hd
    rw [← this, sum_mapLaw] at h
    refine le_trans ?_ h
    exact sum_le_sum_of_subset_of_nonneg (fun ω hω => mem_filter.mpr
      ⟨mem_univ ω, A ω, he ω, (mem_filter.mp hω).2⟩) (fun ω _ _ => hw' ω)

open Classical in
theorem guarantees_iff (hL : 2 ≤ L) (ℓ : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (D : Finset (Mech L T) → Idle.Decoder L) :
    Guarantees hL ℓ p ε D ↔ ∑ S with Defeated hL ℓ (D S) S, faultWeight (rate 0 p) S ≤ ε :=
  worst_iff hL ℓ _ (pure_nonneg hp hp') id D

namespace Partial

variable {v h : ℝ}

/-- Separate the reported and hidden coordinates of a marked set. -/
def separate : Finset (Bool × X) ≃ Finset X × Finset X where
  toFun S := (erasureSet S, pauliSet S)
  invFun P := univ.filter fun x => if x.1 then x.2 ∈ P.2 else x.2 ∈ P.1
  left_inv S := by
    ext ⟨b,x⟩
    cases b <;> simp
  right_inv P := by ext <;> simp

theorem weight (v h : ℝ) (S : Finset (Bool × Mech L T)) :
    faultWeight (rates 0 v h) S =
      faultWeight (rate 0 v) (erasureSet S) * faultWeight (rate 0 h) (pauliSet S) := by
  simp only [faultWeight_eq_prod, Fintype.prod_prod_type, Fintype.prod_bool,
    mem_erasureSet, mem_pauliSet]
  exact mul_comm _ _

theorem separate_sum (v h : ℝ) (P : Finset (Mech L T) → Finset (Mech L T) → Prop)
    [∀ V, DecidablePred (P V)] :
    ∑ S with P (erasureSet S) (pauliSet S), faultWeight (rates 0 v h) S =
      ∑ V, faultWeight (rate 0 v) V *
        ∑ H with P V H, faultWeight (rate 0 h) H := by
  calc
    _ = ∑ x : Finset (Mech L T) × Finset (Mech L T),
        if P x.1 x.2 then faultWeight (rate 0 v) x.1 * faultWeight (rate 0 h) x.2 else 0 := by
      rw [sum_filter]
      exact Fintype.sum_equiv separate _ _ fun S => by rw [weight]; rfl
    _ = _ := by simp [Fintype.sum_prod_type, sum_filter, mul_sum, mul_ite]

theorem product (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 1) :
    IsLocalStochastic (faultWeight (rates (L := L) (T := T) p v h)) (rates p v h) := by
  apply isLocalStochastic_faultWeight
  · rintro ⟨b, x⟩
    cases b <;> cases x <;> simp [rates, rate, hp, hv, hh]
  · rintro ⟨b, x⟩
    cases b <;> cases x <;> simp [rates, rate, hp', hv', hh']

end Partial
end Toric.Extraction.Leakage
