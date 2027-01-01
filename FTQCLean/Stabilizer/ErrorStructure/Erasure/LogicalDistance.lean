/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Barriers.ErrorLoops
import FTQCLean.Stabilizer.ErrorStructure.Barriers.LogicalBarrier

/-!
# Logical pairs remaining after all short logical errors

Instead of a single distance, count the noncommuting pairs of logical
Paulis that commute with every normalizer element of a given weight.
A pair is lost at the usual distance. Other pairs can survive longer.
A walk of low height can implement a short logical by approaching the
middle of its support from both ends.
-/

open Pauli Symp Finset

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {G : κ → Pauli ι}
    {A : Finset (κ → F2)} {m q r b δ : ℕ}

theorem shortNormalizer_anti {T : StabCode ι} (h : T.hat ≤ S.hat) (m : ℕ) :
    S.shortNormalizer m ≤ T.shortNormalizer m := by
  apply Submodule.span_mono
  rintro _ ⟨P, hp, hw, rfl⟩
  exact ⟨P, mem_normalizer_iff_toSymp.2
    (dual_le_dual h (mem_normalizer_iff_toSymp.1 hp)), hw, rfl⟩

theorem mem_shortNormalizer {u : Symp ι F2} (hu : u ∈ dual S.hat) (hw : weight u ≤ m) :
    u ∈ S.shortNormalizer m := by
  obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) u
  exact Submodule.subset_span ⟨P, mem_normalizer_iff_toSymp.2 hu, hw, rfl⟩

theorem shortNormalizer_le_dual (S : StabCode ι) (m : ℕ) :
    S.shortNormalizer m ≤ dual S.hat := by
  rw [shortNormalizer, Submodule.span_le]
  rintro _ ⟨_, he, _, rfl⟩
  exact mem_normalizer_iff_toSymp.1 he

/-- The binary normalizer classes commuting with every logical Pauli
of weight at most `m`. -/
def protectedPaulis (S : StabCode ι) (m : ℕ) : Submodule F2 (Symp ι F2) :=
  dual (S.hat ⊔ S.shortNormalizer m)

theorem mem_protectedPaulis {v : Symp ι F2} :
    v ∈ S.protectedPaulis m ↔
      v ∈ dual S.hat ∧ ∀ u ∈ dual S.hat, weight u ≤ m → form u v = 0 := by
  have he : S.protectedPaulis m = dual S.hat ⊓ dual (S.shortNormalizer m) :=
    LinearMap.BilinForm.orthogonal_sup
  rw [he, Submodule.mem_inf, shortNormalizer, mem_dual_span]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h u hu hw
    obtain ⟨P, rfl⟩ := GenPauli.toSymp_surjective (φ := F2.toPhase) u
    exact h _ ⟨P, mem_normalizer_iff_toSymp.2 hu, hw, rfl⟩
  · rintro h _ ⟨P, hp, hw, rfl⟩
    exact h _ (mem_normalizer_iff_toSymp.1 hp) hw

/-- Logical pairs centralizing the entire weight-at-most-`m` normalizer span. -/
noncomputable def distanceQubits (S : StabCode ι) (m : ℕ) : ℕ :=
  ebitNum (dual (S.hat ⊔ S.shortNormalizer m))

theorem distanceQubits_antitone (S : StabCode ι) : Antitone S.distanceQubits := by
  intro m n hm
  apply ebitNum_mono
  apply dual_le_dual
  refine sup_le_sup_left ?_ _
  apply Submodule.span_mono
  exact fun _ ⟨P, hp, hw, he⟩ => ⟨P, hp, hw.trans hm, he⟩

/-- The full number survives exactly below the ordinary code distance. -/
theorem distanceQubits_eq_iff :
    S.distanceQubits m = S.numLogical ↔ S.DistGE (m + 1) := by
  rw [distanceQubits, ebitNum_dual_eq_numLogical_iff le_sup_left
    (sup_le S.hat_le_dual (S.shortNormalizer_le_dual m)), sup_le_iff, and_iff_right le_rfl]
  exact ⟨fun h E he hw => h (Submodule.subset_span ⟨E, he, Nat.le_of_lt_succ hw, rfl⟩),
    fun h => h.shortNormalizer_le_hat (Nat.lt_succ_self _)⟩

variable [Fintype κ] [DecidableEq κ]

/-- The height profile cannot exceed the corresponding distance profile.
The central single-site step gives the odd cutoff `2*r+1`. -/
theorem IsGeneratedBy.barrierQubits_le_distanceQubits [DecidableEq ι]
    (hG : S.IsGeneratedBy G) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hr : δ * r ≤ b) :
    S.barrierQubits G b ≤ S.distanceQubits (2 * r + 1) :=
  ebitNum_mono (dual_le_dual (sup_le_sup_left
    (hG.shortNormalizer_le_loopSpace Nat.one_pos
      (containsBall_energyWindow hδ (by simpa using hr))) _))

end StabCode
