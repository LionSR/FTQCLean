/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamEffects

/-!
# Stabilizers of the merged branch on two encoded open patches

The circuit reads the added Z seam rows. The old patch Z checks and the
bridge-extended X checks have known positive eigenvalues. Together these
give the full outcome sector of the existing merged CSS check matrices.
-/

open Matrix Finset QuantumCircuit

namespace LatticeSurgery.Seam

variable {m : ℕ}

abbrev incoming (m : ℕ) :=
  (surfaceCode m).toStabCode.sumBlock (surfaceCode m).toStabCode

private theorem restrict_x (r : SurfaceMergeXCheck m) :
    Pauli.ofX ((surfaceMergeHX m).row r ∘ Sum.inl) ∈ incoming m := by
  let H := hgpHX (openRepCheck m) (openRepCheck m)
  have old (i) : Pauli.ofX (H.row i) ∈ (surfaceCode m).toStabCode :=
    CSSCode.ofX_mem_toStabCode (LinearCode.row_mem_ofGenerator H i)
  cases r with
  | inl r =>
    refine StabCode.mem_sumBlock.mpr ⟨_,old r,1,Subgroup.one_mem _,?_⟩
    ext1
    · funext q
      rcases r with ⟨i,c⟩
      cases q <;> rfl
    · funext q
      cases q <;> rfl
    · rfl
  | inr r =>
    refine StabCode.mem_sumBlock.mpr ⟨1,Subgroup.one_mem _,_,old r,?_⟩
    ext1
    · funext q
      rcases r with ⟨i,c⟩
      cases q <;> rfl
    · funext q
      cases q <;> rfl
    · rfl

private abbrev OldZ (m : ℕ) := (Fin (m+1) × Fin m) ⊕ (Fin (m+1) × Fin m)

private theorem restrict_z (r : OldZ m) :
    Pauli.ofZ ((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl) ∈ incoming m := by
  let H := hgpHZ (openRepCheck m) (openRepCheck m)
  have old (i) : Pauli.ofZ (H.row i) ∈ (surfaceCode m).toStabCode :=
    CSSCode.ofZ_mem_toStabCode (LinearCode.row_mem_ofGenerator H i)
  cases r with
  | inl r =>
    refine StabCode.mem_sumBlock.mpr ⟨_,old r,1,Subgroup.one_mem _,?_⟩
    ext1
    · funext q
      cases q <;> rfl
    · funext q
      rcases r with ⟨i,c⟩
      cases q <;> rfl
    · rfl
  | inr r =>
    refine StabCode.mem_sumBlock.mpr ⟨1,Subgroup.one_mem _,_,old r,?_⟩
    ext1
    · funext q
      cases q <;> rfl
    · funext q
      rcases r with ⟨i,c⟩
      cases q <;> rfl
    · rfl

/-- Action on an arbitrary incoming patch wavefunction, without collapsing
the unmeasured patch degrees of freedom or eliminating the bridge. -/
theorem branch_state (p : (round m).Index) (ψ : (Patches m → F2) → ℂ) (y : Data m → F2) :
    (branch p *ᵥ ψ) y =
      if syndrome y = record p then plusAmp ^ m * ψ (y ∘ Sum.inl) else 0 := by
  classical
  simp only [Matrix.mulVec,dotProduct,branch_apply]
  by_cases h : syndrome y = record p <;> simp [h,ite_mul]

private theorem translate {Q : Type} [Fintype Q] [DecidableEq Q] (u : Q → F2)
    (ψ : (Q → F2) → ℂ) (y : Q → F2) :
    (Pauli.toMatrix (Pauli.ofX u) *ᵥ ψ) y = ψ (y - u) := by
  rw [Matrix.mulVec,dotProduct,sum_eq_single (y-u)]
  · simp [Pauli.toMatrix_apply]
  · intro x _ hx
    rw [Pauli.toMatrix_apply,GenPauli.ofX_x,ite_eq_right (fun e => hx (eq_sub_of_add_eq e.symm)),
      zero_mul]
  · simp

private theorem signZ {Q : Type} [Fintype Q] [DecidableEq Q] (u : Q → F2)
    (ψ : (Q → F2) → ℂ) (y : Q → F2) :
    (Pauli.toMatrix (Pauli.ofZ u) *ᵥ ψ) y = (-1 : ℂ) ^ (u ⬝ᵥ y).val * ψ y := by
  simp [Matrix.mulVec,dotProduct,Pauli.toMatrix_apply,ite_mul]

/-- Every extended boundary or bulk X row fixes the output of every
branch on the full two-block incoming code space. -/
theorem merged_X (p : (round m).Index) {ψ : (Patches m → F2) → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) (r : SurfaceMergeXCheck m) :
    Pauli.toMatrix (Pauli.ofX ((surfaceMergeHX m).row r)) *ᵥ (branch p *ᵥ ψ) =
      branch p *ᵥ ψ := by
  let u := (surfaceMergeHX m).row r
  have fixed := StabCode.mem_codeSpace.mp enc _ (restrict_x r)
  funext y
  have inv : syndrome (y-u) = syndrome y := by
    funext t
    have h := congrFun (congrFun (surfaceMerge_css m) r) (.inr t)
    change u ⬝ᵥ (surfaceMergeHZ m).row (.inr t) = 0 at h
    rw [dotProduct_comm] at h
    simp [syndrome,dotProduct_sub,h]
  have same := congrFun fixed (y ∘ Sum.inl)
  rw [translate] at same
  rw [translate,branch_state,branch_state]
  change (if syndrome (y-u) = _ then _ * ψ ((y-u) ∘ Sum.inl) else _) = _
  rw [inv]
  exact if_ctx_congr Iff.rfl (fun _ => congrArg (plusAmp ^ m * ·) same) (fun _ => rfl)

/-- The complete Z check sector: unchanged rows read positive and every
seam row has exactly its reported sign, jointly on the same output state. -/
theorem merged_Z (p : (round m).Index) {ψ : (Patches m → F2) → ℂ}
    (enc : ψ ∈ (incoming m).codeSpace) (r : SurfaceMergeZCheck m) :
    Pauli.toMatrix (Pauli.ofZ ((surfaceMergeHZ m).row r)) *ᵥ (branch p *ᵥ ψ) =
      ((-1 : ℂ) ^ (r.elim (fun _ => 0) (record p)).val) • (branch p *ᵥ ψ) := by
  funext y
  rw [signZ,Pi.smul_apply,smul_eq_mul,branch_state]
  split
  · rename_i fit
    cases r with
    | inr r =>
      have h := congrFun fit r
      change (surfaceMergeHZ m).row (.inr r) ⬝ᵥ y = record p r at h
      rw [h]
      rfl
    | inl r =>
      let u := (surfaceMergeHZ m).row (.inl r)
      have restrict : u ⬝ᵥ y = (u ∘ Sum.inl) ⬝ᵥ (y ∘ Sum.inl) := by
        rw [dotProduct,Fintype.sum_sum_type]
        have silent (i : Fin m) : u (.inr i) = 0 := by rcases r with ⟨a,b⟩|⟨a,b⟩ <;> rfl
        simp only [silent,zero_mul,sum_const_zero,add_zero]
        rfl
      have fixed := congrFun (StabCode.mem_codeSpace.mp enc _ (restrict_z r)) (y ∘ Sum.inl)
      rw [signZ] at fixed
      change (-1 : ℂ) ^ (u ⬝ᵥ y).val * _ = (-1 : ℂ)^((0 : F2).val) * _
      rw [restrict,mul_left_comm,fixed]
      simp
  · simp

/-- The all-positive outcome lies in the precise existing static merged
code. Other outcomes have the signed sector specified by `merged_Z`. -/
theorem zero_record_mem_merged (p : (round m).Index) (zero : record p = 0)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    branch p *ᵥ ψ ∈ (surfaceMergeCode m).toStabCode.codeSpace := by
  apply (CSSCode.ofCheck_isGeneratedBy _ _ (surfaceMerge_css m)).mem_codeSpace_iff.mpr
  rintro (r|r)
  · exact merged_X p enc r
  · have h := merged_Z p enc r
    rw [zero] at h
    cases r <;> simpa using h

end LatticeSurgery.Seam
