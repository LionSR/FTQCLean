/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Extracting indexed vectors modulo a subspace

One lemma handles two different selections. Applied to the error directions it
removes stabilizer dependencies. Applied to the checks it keeps only enough rows
to identify a syndrome on a specified subspace.
-/

open Finset Module Submodule

namespace CheckWeight

variable {R V E : Type*} [Field R] [AddCommGroup V] [Module R V]

theorem image_span_rank {A : Finset E} {f : E → V} (h : LinearIndepOn R f (A : Set E)) :
    finrank R (span R (f '' (A : Set E))) = A.card := by
  have he : Set.range (fun i : A => f i) = f '' (A : Set E) :=
    (Set.range_comp f ((↑) : A → E)).trans (by rw [Subtype.range_coe])
  have h' : LinearIndependent R (fun i : A => f i) := h.linearIndependent
  rw [← he, finrank_span_eq_card h', Fintype.card_coe]

/-- Choose a basis of the image in a quotient from the original indexed list. -/
theorem basis_mod [FiniteDimensional R V] (K : Submodule R V) (f : E → V) (A : Finset E) :
    ∃ B ⊆ A,
      Disjoint (span R (f '' (B : Set E))) K ∧
      span R (f '' (A : Set E)) ≤ span R (f '' (B : Set E)) ⊔ K ∧
      B.card + finrank R (span R (f '' (A : Set E)) ⊓ K : Submodule R V) =
        finrank R (span R (f '' (A : Set E))) := by
  classical
  obtain ⟨T, ht, _, hs, hi⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty R (K.mkQ ∘ f)) (Set.empty_subset (A : Set E))
  obtain ⟨B, rfl⟩ : ∃ B : Finset E, (B : Set E) = T :=
    ⟨_, (A.finite_toSet.subset ht).coe_toFinset⟩
  have hle : span R (f '' (A : Set E)) ≤ span R (f '' (B : Set E)) ⊔ K := by
    rw [← ker_mkQ K, ← comap_map_eq, map_span]
    rw [Set.image_comp, Set.image_comp] at hs
    exact span_le.2 fun _ hx => hs (Set.mem_image_of_mem K.mkQ hx)
  have hd : Disjoint (span R (f '' (B : Set E))) K := by
    have he : Set.range (fun i : B => f i) = f '' (B : Set E) :=
      (Set.range_comp f ((↑) : B → E)).trans (by rw [Subtype.range_coe])
    rw [← he]
    refine Submodule.disjoint_def.2 fun v hv hk => ?_
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun R).1 hv
    have hi' : LinearIndependent R (fun i : B => K.mkQ (f i)) := hi.linearIndependent
    have hz : ∑ i : B, c i • K.mkQ (f i) = 0 := by
      have hh : K.mkQ v = 0 := by simpa using hk
      rw [← hc, map_sum] at hh
      simpa only [map_smul] using hh
    have hzero := Fintype.linearIndependent_iff.1 hi' c hz
    rw [← hc]
    simp [hzero]
  have he : span R (f '' (A : Set E)) ⊔ K = span R (f '' (B : Set E)) ⊔ K :=
    le_antisymm (sup_le hle le_sup_right) (sup_le_sup (span_mono (Set.image_mono ht)) le_rfl)
  refine ⟨B, ht, hd, hle, ?_⟩
  have ha := finrank_sup_add_finrank_inf_eq (span R (f '' (A : Set E))) K
  have hb := finrank_sup_add_finrank_inf_eq (span R (f '' (B : Set E))) K
  rw [he] at ha
  rw [hd.eq_bot, finrank_bot, image_span_rank (hi.of_comp K.mkQ)] at hb
  omega

end CheckWeight
