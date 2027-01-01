/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Counting
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Clifford.Maximal
import FTQCLean.FT.Synthesis.Compiling.Embedded

/-!
# Gates of the Clifford hierarchy placed on a larger register

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 13.1 and Theorems
13.2 and 13.3 (§13.2, §13.3): a gate on some of the logical qubits of a block is used as the gate
on all of them that acts as the identity on the others. This file proves that the level of the
gate in the Clifford hierarchy does not change.

## Main statements

* `Clifford.embU_mem_clifford_iff`: a gate `U` on the qubits `κ`, placed on the qubits `e κ` of a
  register, is a Clifford gate if and only if `U` is.
* `Clifford.embU_mem_hierarchy_three`: a gate of the third level of the Clifford hierarchy, placed
  on a register, is of the third level.
* `Clifford.finiteModPhases_clifford`: the Clifford group is finite modulo phases.
-/

open Matrix CompilingEmbedded UniversalityInfinite CliffordDense ClosedSubgroupTangent

namespace Clifford

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

/-! ### The Clifford group is finite modulo phases -/

/-- **The Clifford group is finite modulo phases** (Gottesman, Section 6.1.4): a Clifford unitary
is determined up to a phase by its action on the Pauli group. -/
theorem finiteModPhases_clifford (ι : Type*) [Fintype ι] [DecidableEq ι] :
    FiniteModPhases (Clifford ι : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  classical
  have := Fintype.ofFinite (PauliAut ι)
  let f : PauliAut ι → Matrix.unitaryGroup (ι → F2) ℂ := fun φ =>
    ((conjAut_surjective φ).choose : Clifford ι)
  refine ⟨Finset.univ.image f, fun g hg => ⟨f (conjAut ⟨g, hg⟩),
    Finset.mem_image_of_mem f (Finset.mem_univ _), ?_⟩⟩
  have h : conjAut (conjAut_surjective (conjAut ⟨g, hg⟩)).choose = conjAut ⟨g, hg⟩ :=
    (conjAut_surjective (conjAut ⟨g, hg⟩)).choose_spec
  obtain ⟨c, -, hc⟩ := exists_smul_eq_of_forall_conj_eq g.property
    (f (conjAut ⟨g, hg⟩)).property fun P => by
      have h1 := toMatrix_conjAut ⟨g, hg⟩ P
      rw [← h, toMatrix_conjAut] at h1
      exact h1.symm
  exact ⟨c, hc⟩

/-! ### The placed gate -/

section Embed

variable [DecidableEq κ]

/-- Placing gates on a register is multiplicative. -/
theorem embU_mul {e : κ → ι} (he : Function.Injective e)
    (U V : Matrix.unitaryGroup (κ → F2) ℂ) : embU he (U * V) = embU he U * embU he V :=
  Subtype.ext (embMat_mul he U V)

/-- Placing gates on a register commutes with inverses. -/
theorem embU_inv {e : κ → ι} (he : Function.Injective e) (U : Matrix.unitaryGroup (κ → F2) ℂ) :
    embU he U⁻¹ = (embU he U)⁻¹ :=
  Subtype.ext (embMat_conjTranspose e (U : Matrix (κ → F2) (κ → F2) ℂ)).symm

end Embed

/-- A placed gate is block diagonal along the injection: it leaves the other qubits alone. -/
theorem isBlockDiag_embMat (e : κ → ι) (M : Matrix (κ → F2) (κ → F2) ℂ) :
    IsBlockDiag e (embMat e M) := fun s t h i hi => by
  by_contra hne
  exact h ((embMat_apply e M s t).trans (ite_eq_right fun h' => hne (h' i hi)))

/-- Every block of a placed gate is the gate. -/
theorem blockAt_embMat {e : κ → ι} (he : Function.Injective e) (s : ι → F2)
    (M : Matrix (κ → F2) (κ → F2) ℂ) : blockAt e s (embMat e M) = M := by
  ext x y
  rw [blockAt_apply, embMat_apply, ite_eq_left fun i hi => by
    rw [glue_apply_of_forall_ne s x hi, glue_apply_of_forall_ne s y hi]]
  exact congrArg₂ M (funext fun k => glue_apply he s x k) (funext fun k => glue_apply he s y k)

/-- A block diagonal matrix all of whose blocks are `M` is the gate `M` placed on the register. -/
theorem eq_embMat_of_blockAt {e : κ → ι} (he : Function.Injective e)
    {A : Matrix (ι → F2) (ι → F2) ℂ} {M : Matrix (κ → F2) (κ → F2) ℂ} (hA : IsBlockDiag e A)
    (h : ∀ s, blockAt e s A = M) : A = embMat e M := by
  ext s t
  rw [embMat_apply]
  split_ifs with hst
  · have h1 := congrFun (congrFun (h s) (s ∘ e)) (t ∘ e)
    rw [blockAt_apply, glue_comp_self he, glue_comp_of_forall_ne he fun i hi => (hst i hi).symm]
      at h1
    exact h1
  · by_contra hne
    exact hst (hA s t hne)

variable [DecidableEq κ]

/-- **A Clifford gate placed on a register is a Clifford gate** (Section 13.2.3). -/
theorem embU_mem_clifford {e : κ → ι} (he : Function.Injective e)
    {C : Matrix.unitaryGroup (κ → F2) ℂ} (hC : C ∈ Clifford κ) : embU he C ∈ Clifford ι := by
  obtain ⟨W, hW, hb, hs⟩ := exists_clifford_blockAt_eq he hC
  exact (Subtype.ext (eq_embMat_of_blockAt he hb hs) : W = embU he C) ▸ hW

/-- **A gate placed on a register is a Clifford gate if and only if the gate is** (Section
13.2.3). -/
theorem embU_mem_clifford_iff {e : κ → ι} (he : Function.Injective e)
    {U : Matrix.unitaryGroup (κ → F2) ℂ} : embU he U ∈ Clifford ι ↔ U ∈ Clifford κ := by
  refine ⟨fun h => ?_, embU_mem_clifford he⟩
  obtain ⟨H, hCH, hH, V, hV, hVU⟩ := exists_subgroup_blockAt_mem he le_rfl
    (finiteModPhases_clifford ι) h (isBlockDiag_embMat e _) 0
  have h1 : V = U := Subtype.ext (hVU.trans (blockAt_embMat he 0 _))
  exact h1 ▸ cliffordMaximal κ H hCH hH hV

/-- The Pauli operator `X_k` placed on a register is `X_{e k}`. -/
theorem embU_toUnitary_X {e : κ → ι} (he : Function.Injective e) (k : κ) :
    embU he (Pauli.toUnitary (Pauli.X k)) = Pauli.toUnitary (Pauli.X (e k)) := by
  refine Subtype.ext ?_
  change embMat e (Pauli.toMatrix (Pauli.X k)) = Pauli.toMatrix (Pauli.X (e k))
  ext t s
  rw [embMat_apply, Pauli.toMatrix_X_apply, Pauli.toMatrix_X_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h, hk⟩ => funext fun i => ?_, fun h => ⟨fun i hi => ?_, ?_⟩⟩ rfl rfl
  · by_cases hi : ∃ k', e k' = i
    · obtain ⟨k', rfl⟩ := hi
      have h1 := congrFun hk k'
      rw [Function.comp_apply, Pi.add_apply, Function.comp_apply] at h1
      rw [h1, Pi.add_apply, Pi.single_apply, Pi.single_apply]
      exact congrArg _ (if_congr he.eq_iff.symm rfl rfl)
    · rw [h i fun k' hk' => hi ⟨k', hk'⟩, Pi.add_apply,
        Pi.single_eq_of_ne fun h' => hi ⟨k, h'.symm⟩, add_zero]
  · rw [h, Pi.add_apply, Pi.single_eq_of_ne fun h' => hi k h'.symm, add_zero]
  · subst h
    funext k'
    rw [Function.comp_apply, Pi.add_apply, Pi.add_apply, Function.comp_apply, Pi.single_apply,
      Pi.single_apply]
    exact congrArg _ (if_congr he.eq_iff rfl rfl)

/-- The Pauli operator `Z_k` placed on a register is `Z_{e k}`. -/
theorem embU_toUnitary_Z {e : κ → ι} (he : Function.Injective e) (k : κ) :
    embU he (Pauli.toUnitary (Pauli.Z k)) = Pauli.toUnitary (Pauli.Z (e k)) := by
  refine Subtype.ext ?_
  change embMat e (Pauli.toMatrix (Pauli.Z k)) = Pauli.toMatrix (Pauli.Z (e k))
  ext t s
  rw [embMat_apply, Pauli.toMatrix_Z_apply, Pauli.toMatrix_Z_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h, hk⟩ => funext fun i => ?_, fun h => ⟨fun i _ => ?_, ?_⟩⟩ rfl rfl
  · by_cases hi : ∃ k', e k' = i
    · obtain ⟨k', rfl⟩ := hi
      exact congrFun hk k'
    · exact h i fun k' hk' => hi ⟨k', hk'⟩
  · rw [h]
  · rw [h]

/-- A Pauli operator `X_i` outside the range of the injection commutes with a placed gate. -/
theorem embU_mul_toUnitary_X {e : κ → ι} (he : Function.Injective e)
    (U : Matrix.unitaryGroup (κ → F2) ℂ) {i : ι} (hi : ∀ k, e k ≠ i) :
    embU he U * Pauli.toUnitary (Pauli.X i) = Pauli.toUnitary (Pauli.X i) * embU he U := by
  refine Subtype.ext ?_
  change embMat e (U : Matrix (κ → F2) (κ → F2) ℂ) * Pauli.toMatrix (Pauli.X i) =
    Pauli.toMatrix (Pauli.X i) * embMat e (U : Matrix (κ → F2) (κ → F2) ℂ)
  have hcomp : ∀ s : ι → F2, (s + Pi.single i 1) ∘ e = s ∘ e := fun s => funext fun k => by
    rw [Function.comp_apply, Pi.add_apply, Pi.single_eq_of_ne (hi k), add_zero,
      Function.comp_apply]
  have htwo : ∀ s : ι → F2, s + Pi.single i 1 + Pi.single i 1 = s := fun s => by
    rw [add_assoc, F2.vec_add_self, add_zero]
  ext t s
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (s + Pi.single i 1),
    Finset.sum_eq_single (t + Pi.single i 1), Pauli.toMatrix_X_apply, Pauli.toMatrix_X_apply,
    ite_eq_left rfl, ite_eq_left (htwo t).symm, mul_one, one_mul, embMat_apply, embMat_apply,
    hcomp, hcomp]
  · refine if_congr (forall_congr' fun i' => imp_congr_right fun _ => ?_) rfl rfl
    rw [Pi.add_apply, Pi.add_apply]
    exact ⟨fun h => by rw [h, add_assoc, F2.add_self, add_zero],
      fun h => by rw [← h, add_assoc, F2.add_self, add_zero]⟩
  · intro u _ hu
    rw [Pauli.toMatrix_X_apply, ite_eq_right fun h => hu (by rw [h, htwo]), zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro u _ hu
    rw [Pauli.toMatrix_X_apply, ite_eq_right hu, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A Pauli operator `Z_i` outside the range of the injection commutes with a placed gate. -/
theorem embU_mul_toUnitary_Z {e : κ → ι} (he : Function.Injective e)
    (U : Matrix.unitaryGroup (κ → F2) ℂ) {i : ι} (hi : ∀ k, e k ≠ i) :
    embU he U * Pauli.toUnitary (Pauli.Z i) = Pauli.toUnitary (Pauli.Z i) * embU he U := by
  refine Subtype.ext ?_
  change embMat e (U : Matrix (κ → F2) (κ → F2) ℂ) * Pauli.toMatrix (Pauli.Z i) =
    Pauli.toMatrix (Pauli.Z i) * embMat e (U : Matrix (κ → F2) (κ → F2) ℂ)
  ext t s
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single s, Finset.sum_eq_single t,
    Pauli.toMatrix_Z_apply, Pauli.toMatrix_Z_apply, ite_eq_left rfl, ite_eq_left rfl,
    embMat_apply]
  · split_ifs with h
    · rw [h i hi, mul_comm]
    · rw [zero_mul, mul_zero]
  · intro u _ hu
    rw [Pauli.toMatrix_Z_apply, ite_eq_right hu.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro u _ hu
    rw [Pauli.toMatrix_Z_apply, ite_eq_right hu, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **A gate of the third level of the Clifford hierarchy, placed on a register, is of the third
level** (Definition 13.1): conjugation of a Pauli operator on the qubits of the gate gives a
placed Clifford gate, and the Pauli operators on the other qubits commute with it. -/
theorem embU_mem_hierarchy_three {e : κ → ι} (he : Function.Injective e)
    {U : Matrix.unitaryGroup (κ → F2) ℂ} (hU : U ∈ hierarchy κ 3) :
    embU he U ∈ hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff] at hU
  rw [mem_hierarchy_three_iff_generators]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [← embU_toUnitary_X he, ← embU_inv, ← embU_mul, ← embU_mul]
      exact embU_mem_clifford he (hU _)
    · rw [embU_mul_toUnitary_X he U fun k hk => hi ⟨k, hk⟩, mul_inv_cancel_right]
      exact (ofPauli (Pauli.X i)).property
  · by_cases hi : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := hi
      rw [← embU_toUnitary_Z he, ← embU_inv, ← embU_mul, ← embU_mul]
      exact embU_mem_clifford he (hU _)
    · rw [embU_mul_toUnitary_Z he U fun k hk => hi ⟨k, hk⟩, mul_inv_cancel_right]
      exact (ofPauli (Pauli.Z i)).property

end Clifford
