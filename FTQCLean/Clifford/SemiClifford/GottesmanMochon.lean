/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.SemiClifford.SignedPerm

/-!
# The Gottesman–Mochon gate

Seven qubits `A₁, A₂, A₃, B₁, B₂, B₃, R` (here `0, 1, 2, 3, 4, 5, 6`). The gate is `W = U V`, with
`U` the product of the three controlled-swaps of `Aᵢ` and `Bᵢ` controlled by `R`, and `V` the
product of the four controlled-controlled-`Z` gates on `(A₁, A₂, A₃)`, `(A₁, B₂, B₃)`,
`(B₁, A₂, B₃)`, `(B₁, B₂, A₃)` (Beigi and Shor, arXiv:0810.5108, Section 1.1, reporting a
counterexample of Gottesman and Mochon).

This file proves `W ∈ C₃` (`gm_mem_hierarchy_three`) and `W⁻¹ = V U ∉ C₃`
(`gm_inv_notMem_hierarchy_three`): `V U` conjugates `X_R` to `X_R S D`, with `S` the swaps of the
pairs and `D` the diagonal gate of the cubic `(a₁ + b₁)(a₂ + b₂)(a₃ + b₃)`, which `CNOT`s turn into
`CCZ`. The identities are checked on the `2⁷` basis states.
-/

open Matrix

namespace Clifford

namespace GottesmanMochon

open SignedPerm

/-! ### Basis states as numbers -/

/-- The basis state of the binary digits of `k`. -/
def bits (k : Fin 128) : Fin 7 → F2 := fun i => ((k.val / 2 ^ i.val % 2 : ℕ) : F2)

/-- The number of a basis state. -/
def code (s : Fin 7 → F2) : ℕ := ∑ i : Fin 7, (s i).val * 2 ^ i.val

theorem code_lt (s : Fin 7 → F2) : code s < 128 := by
  have h : ∀ i : Fin 7, (s i).val * 2 ^ i.val ≤ 2 ^ i.val := fun i => by
    have := ZMod.val_lt (s i)
    exact Nat.mul_le_of_le_div _ _ _ (by simp; omega)
  calc code s ≤ ∑ i : Fin 7, 2 ^ i.val := Finset.sum_le_sum fun i _ => h i
    _ < 128 := by decide

theorem code_bits : ∀ k : Fin 128, code (bits k) = k.val := by decide

theorem bits_surjective : Function.Surjective bits := by
  have hinj : Function.Injective bits := fun k k' h => Fin.ext (by
    rw [← code_bits k, ← code_bits k', h])
  exact (Fintype.bijective_iff_injective_and_card bits).mpr ⟨hinj, by simp⟩ |>.2

/-- **Checking on the basis states**: a property of all basis states holds if it holds for the
basis states of the numbers below `2⁷`. -/
theorem forall_of_bits {P : (Fin 7 → F2) → Prop} (h : ∀ k : Fin 128, P (bits k)) : ∀ s, P s :=
  fun s => by obtain ⟨k, rfl⟩ := bits_surjective s; exact h k

/-! ### The gate -/

/-- The three controlled-swaps `C-SWAP(R; Aᵢ, Bᵢ)`. -/
def gmU : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ := cswap 6 0 3 * cswap 6 1 4 * cswap 6 2 5

/-- The four controlled-controlled-`Z` gates. -/
def gmV : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  ccz 0 1 2 * ccz 0 4 5 * ccz 3 1 5 * ccz 3 4 2

/-- The permutation of `U`. -/
def σU (s : Fin 7 → F2) : Fin 7 → F2 :=
  if s 6 = 1 then s ∘ Equiv.swap 0 3 ∘ Equiv.swap 1 4 ∘ Equiv.swap 2 5 else s

/-- The sign of `V`. -/
def fV (s : Fin 7 → F2) : F2 :=
  s 0 * s 1 * s 2 + s 0 * s 4 * s 5 + s 3 * s 1 * s 5 + s 3 * s 4 * s 2

theorem gmU_eq : gmU = spMat σU (fun _ => 0) := by
  simp only [gmU, cswap, spMat_mul]
  exact spMat_congr (forall_of_bits (by decide))

theorem gmV_eq : gmV = spMat id fV := by
  simp only [gmV, ccz_sp, spMat_mul]
  exact spMat_congr (forall_of_bits (by decide))

theorem σU_σU : ∀ s, σU (σU s) = s := forall_of_bits (by decide)

theorem gmU_conjTranspose : gmUᴴ = gmU := by
  rw [gmU_eq]; exact spMat_conjTranspose σU_σU fun _ => rfl

theorem gmV_conjTranspose : gmVᴴ = gmV := by
  rw [gmV_eq]; exact spMat_conjTranspose (fun _ => rfl) fun _ => rfl

theorem gmU_mul_self : gmU * gmU = 1 := by
  rw [gmU_eq, spMat_mul, ← spMat_id]
  exact spMat_congr fun s => ⟨σU_σU s, by simp⟩

theorem gmV_mul_self : gmV * gmV = 1 := by
  rw [gmV_eq, spMat_mul, ← spMat_id]
  exact spMat_congr fun s => ⟨rfl, by simp [CharTwo.add_self_eq_zero]⟩

theorem gmU_mem : gmU ∈ Matrix.unitaryGroup (Fin 7 → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gmU_conjTranspose]
  exact gmU_mul_self

theorem gmV_mem : gmV ∈ Matrix.unitaryGroup (Fin 7 → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, gmV_conjTranspose]
  exact gmV_mul_self

/-- **The Gottesman–Mochon gate** `W = U V`. -/
def gmW : Matrix.unitaryGroup (Fin 7 → F2) ℂ :=
  ⟨gmU, gmU_mem⟩ * ⟨gmV, gmV_mem⟩

theorem coe_gmW : (gmW : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) = gmU * gmV := rfl

theorem coe_gmW_inv : ((gmW⁻¹ : Matrix.unitaryGroup (Fin 7 → F2) ℂ) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) = gmV * gmU := by
  rw [← gmU_conjTranspose, ← gmV_conjTranspose, ← Matrix.conjTranspose_mul, ← coe_gmW,
    ← Matrix.star_eq_conjTranspose]
  rfl

/-! ### `W ∈ C₃` -/

/-- A Pauli operator as a Clifford unitary. -/
noncomputable abbrev pC (P : Pauli (Fin 7)) : Clifford (Fin 7) := ofPauli P

/-- The controlled-`Z` as a Clifford unitary. -/
def czC (a b : Fin 7) (h : a ≠ b) : Clifford (Fin 7) :=
  ⟨⟨cz a b, cz_mem_unitaryGroup a b⟩, cz_mem_clifford h⟩

/-- The controlled-`NOT` as a Clifford unitary. -/
noncomputable def cnotC (c t : Fin 7) (h : c ≠ t) : Clifford (Fin 7) :=
  ⟨⟨cnot c t, cnot_mem_unitaryGroup h⟩,
    (exists_conjAut_eq_of_forall_mul_eq (cnot_mem_unitaryGroup h) (PauliAut.cnot c t h)
      (cnot_mul_toMatrix c t h)).1⟩

theorem conj_mem {W : Matrix.unitaryGroup (Fin 7 → F2) ℂ} {P : Pauli (Fin 7)}
    (C : Clifford (Fin 7))
    (h : (W : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) * Pauli.toMatrix P *
      ((W⁻¹ : Matrix.unitaryGroup (Fin 7 → F2) ℂ) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) =
        ((C : Matrix.unitaryGroup (Fin 7 → F2) ℂ) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)) :
    W * Pauli.toUnitary P * W⁻¹ ∈ Clifford (Fin 7) := by
  have : W * Pauli.toUnitary P * W⁻¹ = (C : Matrix.unitaryGroup (Fin 7 → F2) ℂ) :=
    Subtype.ext h
  rw [this]
  exact C.property

set_option maxRecDepth 20000 in
/-- **The Gottesman–Mochon gate is in the third level of the Clifford hierarchy.** -/
theorem gm_mem_hierarchy_three : gmW ∈ hierarchy (Fin 7) 3 := by
  rw [mem_hierarchy_three_iff_generators]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · refine conj_mem (pC (Pauli.X 0) * cnotC 6 0 (by decide) * cnotC 6 3 (by decide) *
        czC 1 2 (by decide) * czC 4 5 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, cnotC, toMatrix_X_sp, cz_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.X 1) * cnotC 6 1 (by decide) * cnotC 6 4 (by decide) *
        czC 0 2 (by decide) * czC 3 5 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, cnotC, toMatrix_X_sp, cz_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.X 2) * cnotC 6 2 (by decide) * cnotC 6 5 (by decide) *
        czC 0 1 (by decide) * czC 3 4 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, cnotC, toMatrix_X_sp, cz_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.X 3) * cnotC 6 0 (by decide) * cnotC 6 3 (by decide) *
        czC 1 5 (by decide) * czC 4 2 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, cnotC, toMatrix_X_sp, cz_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.X 4) * cnotC 6 1 (by decide) * cnotC 6 4 (by decide) *
        czC 0 5 (by decide) * czC 3 2 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, cnotC, toMatrix_X_sp, cz_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.X 5) * cnotC 6 2 (by decide) * cnotC 6 5 (by decide) *
        czC 0 4 (by decide) * czC 3 1 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, cnotC, toMatrix_X_sp, cz_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.X 6) *
        cnotC 0 3 (by decide) * cnotC 3 0 (by decide) * cnotC 0 3 (by decide) *
        cnotC 1 4 (by decide) * cnotC 4 1 (by decide) * cnotC 1 4 (by decide) *
        cnotC 2 5 (by decide) * cnotC 5 2 (by decide) * cnotC 2 5 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, cnotC, toMatrix_X_sp, cnot_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
  · fin_cases i
    · refine conj_mem (pC (Pauli.Z 0) * czC 6 0 (by decide) * czC 6 3 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, toMatrix_Z_sp, cz_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.Z 1) * czC 6 1 (by decide) * czC 6 4 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, toMatrix_Z_sp, cz_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.Z 2) * czC 6 2 (by decide) * czC 6 5 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, toMatrix_Z_sp, cz_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.Z 3) * czC 6 0 (by decide) * czC 6 3 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, toMatrix_Z_sp, cz_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.Z 4) * czC 6 1 (by decide) * czC 6 4 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, toMatrix_Z_sp, cz_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.Z 5) * czC 6 2 (by decide) * czC 6 5 (by decide)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, Subgroup.coe_mul, Submonoid.coe_mul,
        coe_ofPauli, czC, toMatrix_Z_sp, cz_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))
    · refine conj_mem (pC (Pauli.Z 6)) ?_
      simp only [coe_gmW, coe_gmW_inv, gmU_eq, gmV_eq, coe_ofPauli, toMatrix_Z_sp, spMat_mul]
      exact spMat_congr (forall_of_bits (by decide))

/-! ### `W⁻¹ ∉ C₃` -/

set_option maxRecDepth 20000 in
/-- **The inverse `V U` of the Gottesman–Mochon gate is not in the third level**: it conjugates
`X_R` to `X_R S D`, and the `CNOT`s from `Bᵢ` to `Aᵢ` turn `D` into `CCZ(A₁, A₂, A₃)`, which is not
Clifford. -/
theorem gm_inv_notMem_hierarchy_three : gmW⁻¹ ∉ hierarchy (Fin 7) 3 := by
  intro h
  rw [mem_hierarchy_three_iff] at h
  have hE := h (Pauli.X 6)
  rw [inv_inv] at hE
  set E := gmW⁻¹ * Pauli.toUnitary (Pauli.X 6) * gmW with hEdef
  set Cc : Clifford (Fin 7) :=
    cnotC 3 0 (by decide) * cnotC 4 1 (by decide) * cnotC 5 2 (by decide) with hCc
  set Sc : Clifford (Fin 7) :=
    cnotC 0 3 (by decide) * cnotC 3 0 (by decide) * cnotC 0 3 (by decide) *
      (cnotC 1 4 (by decide) * cnotC 4 1 (by decide) * cnotC 1 4 (by decide)) *
      (cnotC 2 5 (by decide) * cnotC 5 2 (by decide) * cnotC 2 5 (by decide)) with hSc
  have heq : (⟨ccz 0 1 2, ccz_mem_unitaryGroup 0 1 2⟩ : Matrix.unitaryGroup (Fin 7 → F2) ℂ) =
      ((Cc * (Sc * pC (Pauli.X 6)) : Clifford (Fin 7)) : Matrix.unitaryGroup (Fin 7 → F2) ℂ) *
        E * (Cc : Matrix.unitaryGroup (Fin 7 → F2) ℂ) := by
    apply Subtype.ext
    simp only [hEdef, hCc, hSc, Submonoid.coe_mul, Subgroup.coe_mul, coe_gmW, coe_gmW_inv,
      Pauli.coe_toUnitary, coe_ofPauli, cnotC, toMatrix_X_sp, cnot_sp, ccz_sp, gmU_eq, gmV_eq,
      spMat_mul]
    exact spMat_congr (forall_of_bits (by decide))
  refine ccz_notMem_clifford (ι := Fin 7) (a := 0) (b := 1) (c := 2) (by decide) (by decide)
    (by decide) ?_
  rw [heq]
  exact mul_mem (mul_mem (Cc * (Sc * pC (Pauli.X 6))).property hE) Cc.property

end GottesmanMochon

end Clifford
