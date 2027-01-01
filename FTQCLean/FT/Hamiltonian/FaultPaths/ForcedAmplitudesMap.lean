/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.ForcedAmplitudes

/-!
# Amplitudes with forced faults: other names for the locations and the outcomes

The operations on `PeriodAmplitudes.Amplitudes` that the circuits of the memory use
(`Amplitudes.map`, `Amplitudes.reindex`, `amplitudes_const`), for `ForcedAmplitudes`.

* `faultSpan_map`: errors on `Ψ` are errors on the image of `Ψ` under an injective renaming.
* `ForcedAmplitudes.map`, `ForcedAmplitudes.reindex`, `forcedAmplitudes_const`.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies
open scoped Kronecker

namespace PeriodAmplitudes

variable {S X E : Type} [Fintype S] [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E]
  [DecidableEq E] {n m : Type} [Fintype n] [Fintype m]

omit [Fintype S] [DecidableEq S] [DecidableEq E] [Fintype E] [Fintype n] [Fintype m] in
/-- **Errors after renaming the locations.** -/
theorem faultSpan_map {S' : Type} [DecidableEq S'] {i : S → S'} (hi : Function.Injective i)
    {f : (S → X → ℂ) → Matrix n m ℂ} {Ψ : Finset S} {M : Matrix (n × E) (m × E) ℂ}
    (hM : M ∈ faultSpan E f Ψ) :
    M ∈ faultSpan E (fun v : S' → X → ℂ => f fun s => v (i s)) (Ψ.image i) := by
  classical
  refine Submodule.span_le.2 ?_ hM
  rintro _ ⟨ω, B, hω, rfl⟩
  let ω' : S' → X := fun s' => if hs : ∃ s, i s = s' then ω hs.choose else 0
  have h1 : ∀ s, ω' (i s) = ω s := fun s => by
    have hs : ∃ t, i t = i s := ⟨s, rfl⟩
    change (if hs : ∃ t, i t = i s then ω hs.choose else 0) = _
    rw [dite_eq_left hs, hi hs.choose_spec]
  have h2 : (fun s => basis ω' (i s)) = basis ω := by
    funext s; unfold basis; rw [h1]
  rw [← h2]
  refine mem_faultSpan (f := fun v => f fun s => v (i s)) (ω := ω') (fun s' hs' => ?_) B
  by_cases hs : ∃ s, i s = s'
  · obtain ⟨s, rfl⟩ := hs
    rw [h1]
    exact hω s fun h3 => hs' (mem_image_of_mem i h3)
  · exact dite_eq_right hs

variable {R R' : Type} [Fintype R] [Fintype R']

omit [DecidableEq E] in
/-- **Other names for the locations.** -/
theorem ForcedAmplitudes.map {S' : Type} [DecidableEq S'] {i : S → S'}
    (hi : Function.Injective i) {A F : Finset S} {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f : R → (S → X → ℂ) → Matrix n m ℂ}
    (h : ForcedAmplitudes A F p K W f) : ForcedAmplitudes (A.image i) (F.image i) p
      (fun Φ r => K (univ.filter fun s => i s ∈ Φ) r) W fun r v => f r fun s => v (i s) := by
  classical
  have hpre : ∀ Φ : Finset S, (univ.filter fun s => i s ∈ Φ.image i) = Φ := fun Φ => by
    ext s; simp [hi.eq_iff]
  have hsum : ∀ Q ⊆ A.image i, ∀ r, ∑ Φ ∈ (A.image i).powerset with Q ⊆ Φ,
      K (univ.filter fun s => i s ∈ Φ) r =
        ∑ Φ ∈ A.powerset with (univ.filter fun s => i s ∈ Q) ⊆ Φ, K Φ r := by
    intro Q hQ r
    refine sum_nbij' (fun Φ => univ.filter fun s => i s ∈ Φ) (fun Φ => Φ.image i) ?_ ?_ ?_ ?_
      fun _ _ => rfl
    · intro Φ hΦ
      obtain ⟨h1, h2⟩ := mem_filter.1 hΦ
      refine mem_filter.2 ⟨mem_powerset.2 fun s hs => ?_, fun s hs => ?_⟩
      · obtain ⟨t, ht, e⟩ := mem_image.1 (mem_powerset.1 h1 (mem_filter.1 hs).2)
        exact hi e ▸ ht
      · exact mem_filter.2 ⟨mem_univ _, h2 (mem_filter.1 hs).2⟩
    · intro Φ hΦ
      obtain ⟨h1, h2⟩ := mem_filter.1 hΦ
      refine mem_filter.2 ⟨mem_powerset.2 (image_subset_image (mem_powerset.1 h1)), fun s hs => ?_⟩
      obtain ⟨t, -, rfl⟩ := mem_image.1 (hQ hs)
      exact mem_image_of_mem i (h2 (mem_filter.2 ⟨mem_univ _, hs⟩))
    · intro Φ hΦ
      have h1 := mem_powerset.1 (mem_filter.1 hΦ).1
      ext s
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hs
        obtain ⟨t, -, rfl⟩ := mem_image.1 (h1 hs)
        exact ⟨t, hs, rfl⟩
    · exact fun Φ _ => hpre Φ
  refine ⟨fun r v v' hv => h.depends r _ _ fun s hs => hv _ ?_, fun Φ => ?_,
    fun Φ r => ?_, fun Q hQ => ?_, fun r => ?_, h.preserves⟩
  · rw [← image_union]; exact mem_image_of_mem i hs
  · have e : (univ.filter fun s => i s ∈ Φ ∩ A.image i) = (univ.filter fun s => i s ∈ Φ) ∩ A := by
      ext s; simp [hi.eq_iff]
    rw [e, h.inter]
  · have h1 := faultSpan_map (E := E) hi (h.mem (univ.filter fun s => i s ∈ Φ) r)
    refine faultSpan_mono (fun s' hs' => ?_) h1
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hs'
    rcases mem_union.1 hs with hs | hs
    · obtain ⟨h2, h3⟩ := mem_inter.1 hs
      exact mem_union_left _ (mem_inter.2 ⟨(mem_filter.1 h2).2, mem_image_of_mem i h3⟩)
    · exact mem_union_right _ (mem_image_of_mem i hs)
  · simp only [hsum Q hQ]
    have hcard : #Q = #(univ.filter fun s => i s ∈ Q) := by
      rw [← card_image_of_injective _ hi]
      congr 1
      ext s'
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · intro hs
        obtain ⟨t, -, rfl⟩ := mem_image.1 (hQ hs)
        exact ⟨t, hs, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hcard]
    refine h.bounded _ fun s hs => ?_
    obtain ⟨t, ht, e⟩ := mem_image.1 (hQ (mem_filter.1 hs).2)
    exact hi e ▸ ht
  · have h2 := hsum ∅ (empty_subset _) r
    simp only [empty_subset, filter_true, notMem_empty, filter_false] at h2
    rw [h2, h.total]

omit [Fintype S] [DecidableEq E] in
/-- **Other names for the outcomes.** -/
theorem ForcedAmplitudes.reindex {A F : Finset S} {p : ℝ}
    {K : Finset S → R → Matrix (n × E) (m × E) ℂ} {W : R → Matrix (n × E) (m × E) ℂ}
    {f : R → (S → X → ℂ) → Matrix n m ℂ} (h : ForcedAmplitudes A F p K W f) (e : R' ≃ R) :
    ForcedAmplitudes A F p (fun Φ r => K Φ (e r)) (fun r => W (e r)) fun r => f (e r) where
  depends r := h.depends _
  inter Φ := by funext r; rw [h.inter]
  mem Φ r := h.mem Φ _
  bounded Q hQ := (h.bounded Q hQ).reindex e
  total r := h.total _
  preserves := h.preserves.reindex e

end PeriodAmplitudes
