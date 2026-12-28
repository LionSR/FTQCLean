/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.GilbertVarshamov

/-!
# Quantum Gilbert–Varshamov counting by lines

Strengthening of the averaging argument for qudits (Gottesman,
Section 7.1, after eq. (7.2)). A linear subspace meets either all
or none of the nonzero vectors of a line. For any collection of
errors invariant under nonzero scalars, we may count just one
representative per line, saving a factor of `q - 1`.
-/

open Module Finset

namespace Symp

variable {K : Type*} [Field K] [Fintype K] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem representatives (E : Finset (Symp ι K))
    (hE : ∀ v ∈ E, v ≠ 0) (hs : ∀ v ∈ E, ∀ c : K, c ≠ 0 → c • v ∈ E) :
    ∃ R : Finset (Symp ι K), R ⊆ E ∧ #R * (Fintype.card K - 1) ≤ #E ∧
      ∀ v ∈ E, ∃ w ∈ R, (K ∙ w) = (K ∙ v) := by
  classical
  let f := fun v : Symp ι K => (K ∙ v)
  obtain ⟨R,hR,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := f) (↑E) (E.image f)
    (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨R,hR,?_,?_⟩
  · have hx : #R * (Fintype.card K - 1) = #(R ×ˢ (univ.erase (0 : K))) := by simp
    rw [hx]
    refine card_le_card_of_injOn (fun p => p.2 • p.1) ?_ ?_
    · rintro ⟨v,c⟩ hp
      obtain ⟨hv,hc⟩ := mem_product.mp hp
      exact hs v (hR hv) c (mem_erase.mp hc).1
    · rintro ⟨v,c⟩ hp ⟨w,b⟩ hq h
      obtain ⟨hv,hc⟩ := mem_product.mp hp
      obtain ⟨hw,hb⟩ := mem_product.mp hq
      change c • v = b • w at h
      have hvw : v = w := hi hv hw (by
        unfold f
        rw [← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (mem_erase.mp hc).1) v,
          h,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (mem_erase.mp hb).1)])
      change (v,c) = (w,b)
      subst w
      exact Prod.ext rfl (smul_left_injective K (hE v (hR hv)) h)
  · intro v hv
    have : f v ∈ R.image f := by rw [he]; exact mem_image_of_mem _ hv
    exact mem_image.mp this

/-- **Projective symplectic averaging.** The exact exclusion test
for a scalar-invariant set of nonzero errors pays for each line once. -/
theorem exists_isIsotropic_avoiding_lines {k : ℕ} (hk : k ≤ Fintype.card ι)
    (E : Finset (Symp ι K)) (hE : ∀ v ∈ E, v ≠ 0)
    (hs : ∀ v ∈ E, ∀ c : K, c ≠ 0 → c • v ∈ E)
    (hcard : #E * (Fintype.card K ^ (Fintype.card ι + k) - Fintype.card K ^ (Fintype.card ι - k))
      < (Fintype.card K - 1) * (Fintype.card K ^ (2 * Fintype.card ι) - 1)) :
    ∃ V : Submodule K (Symp ι K), IsIsotropic V ∧ finrank K V = Fintype.card ι - k ∧
      ∀ v ∈ E, v ∈ dual V → v ∈ V := by
  classical
  obtain ⟨R,hR,hc,hr⟩ := representatives E hE hs
  obtain ⟨V,hV,hd,ha⟩ := exists_isIsotropic_avoiding hk R (fun v hv => hE v (hR hv)) (by
    apply Nat.lt_of_mul_lt_mul_left (a := Fintype.card K - 1)
    rw [← mul_assoc,mul_comm _ (#R)]
    exact (Nat.mul_le_mul_right _ hc).trans_lt hcard)
  refine ⟨V,hV,hd,?_⟩
  intro v hv hvd
  obtain ⟨w,hw,he⟩ := hr v hv
  rw [← Submodule.span_singleton_le_iff_mem,← he,Submodule.span_singleton_le_iff_mem] at hvd ⊢
  exact ha w hw hvd

variable [DecidableEq K]

/-- **Projective quantum Gilbert–Varshamov bound.** The condition
uses the number of nonzero errors of weight at most `t`. -/
theorem exists_isIsotropic_of_projective {k t : ℕ} (hk : k ≤ Fintype.card ι)
    (h : ((∑ j ∈ range (t + 1), (Fintype.card ι).choose j * (Fintype.card K ^ 2 - 1) ^ j) - 1) *
        (Fintype.card K ^ (Fintype.card ι + k) - Fintype.card K ^ (Fintype.card ι - k)) <
      (Fintype.card K - 1) * (Fintype.card K ^ (2 * Fintype.card ι) - 1)) :
    ∃ V : Submodule K (Symp ι K), IsIsotropic V ∧ finrank K V = Fintype.card ι - k ∧
      ∀ v ∈ dual V, Symp.weight v < t + 1 → v ∈ V := by
  classical
  let E := (univ.filter fun v : Symp ι K => Symp.weight v < t + 1).erase 0
  have hE : ∀ v ∈ E, v ≠ 0 := fun _ hv => (mem_erase.mp hv).1
  have hs : ∀ v ∈ E, ∀ c : K, c ≠ 0 → c • v ∈ E := by
    intro v hv c hc
    exact mem_erase.mpr ⟨smul_ne_zero hc (hE v hv),mem_filter.mpr
      ⟨mem_univ _,by rw [weight_smul hc]; exact (mem_filter.mp (mem_erase.mp hv).2).2⟩⟩
  obtain ⟨V,hV,hd,ha⟩ := exists_isIsotropic_avoiding_lines hk E hE hs (by
    unfold E
    rw [card_erase_of_mem (by simp),card_weight_lt_of_field]
    exact h)
  refine ⟨V,hV,hd,?_⟩
  intro v hv hw
  by_cases h0 : v = 0
  · rw [h0]; exact V.zero_mem
  · exact ha v (mem_erase.mpr ⟨h0,mem_filter.mpr ⟨mem_univ _,hw⟩⟩) hv

end Symp
