/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels

/-!
# Which levels of the Clifford hierarchy are groups

Bravyi and König (arXiv:1206.1609, after the definition of `P_j`) state without proof that the
level `P_j` of the Clifford hierarchy is not a group unless `j = 1, 2`. In the library's
indexing `P_j` is `Clifford.hierarchy ι j`. This file proves the statement for every `j`:
`C_0`, `C_1` and `C_2` are subgroups of the unitary group, and for every `k ≥ 3` and every
qubit `j` the two elements `R_θ ∈ C_k` and `H R_θ ∈ C_k`, with `θ = π / 2^k`, have a product
`R_θ H R_θ ∉ C_k`. For `k = 3` this is the one-qubit counterexample `T, HT ∈ C_3`,
`THT ∉ C_3`.

The proof uses only conjugation identities. Write `R_φ` for the rotation on qubit `j` and set
`M_φ = R_θ (H R_φ H†) R_θ†`. Since `R_φ X R_φ† = R_{2φ} X`, `R_θ` commutes with `Z` and
`H Z H† = X`, `H X H† = Z`, one has `M_φ Z M_φ† = M_{2φ} Z`. Hence `M_φ ∈ C_{l+2}` forces
`M_{2φ} ∈ C_{l+1}`, and `M_φ ∈ C_{n+1}` forces `M_{2^n φ} ∈ C_1`. For `W = R_θ H R_θ` one has
`W X W† = M_{2θ} Z`, so `W ∈ C_k` would force `M_{π/2} ∈ C_1`. Since `R_{π/2} = -i Z`,
`M_{π/2} = -i R_{2θ} X`, so `R_{2θ} ∈ C_1`, which `rot_mem_hierarchy_iff` excludes for
`2θ = π / 2^{k-1}` with `k ≥ 3`.

Source: S. Bravyi, R. König, *Classification of topologically protected gates for local
stabilizer codes*, arXiv:1206.1609v1, `main2.tex`, the paragraph defining `P_j`.

## Main statements

* `Clifford.exists_subgroup_eq_hierarchy_iff`: on a nonempty register, `C_k` is the carrier of
  a subgroup of the unitary group if and only if `k ≤ 2`.
* `Clifford.rotU_mul_hadamard_mul_rotU_notMem_hierarchy`: `R_θ H R_θ ∉ C_{k+3}` for
  `θ = π / 2^{k+3}`.
* `Clifford.tGate_mul_hadamard_mul_tGate_notMem_hierarchy_three`: `THT ∉ C_3`.
-/

open Matrix

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Hadamard gate on qubit `j` as an element of the unitary group (Gottesman, eq. (6.5)). -/
noncomputable def hadamardU (j : ι) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨hadamard j, hadamard_mem_unitaryGroup j⟩

/-- The Hadamard unitary is in the Clifford group (Gottesman, eq. (6.6)). -/
theorem hadamardU_mem_clifford (j : ι) : hadamardU j ∈ Clifford ι :=
  hadamard_mem_clifford j

section Conjugation

variable (j : ι)

/-- `H X H† = Z` in the unitary group (Gottesman, eq. (6.6)). -/
theorem hadamardU_conj_X :
    hadamardU j * Pauli.toUnitary (Pauli.X j) * (hadamardU j)⁻¹ = Pauli.toUnitary (Pauli.Z j) := by
  apply Subtype.ext
  change hadamard j * Pauli.toMatrix (Pauli.X j) * star (hadamard j) = Pauli.toMatrix (Pauli.Z j)
  rw [hadamard_mul_toMatrix, PauliAut.hadamard_X, Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff.mp (hadamard_mem_unitaryGroup j), Matrix.mul_one]

/-- `H Z H† = X` in the unitary group (Gottesman, eq. (6.6)). -/
theorem hadamardU_conj_Z :
    hadamardU j * Pauli.toUnitary (Pauli.Z j) * (hadamardU j)⁻¹ = Pauli.toUnitary (Pauli.X j) := by
  apply Subtype.ext
  change hadamard j * Pauli.toMatrix (Pauli.Z j) * star (hadamard j) = Pauli.toMatrix (Pauli.X j)
  rw [hadamard_mul_toMatrix, PauliAut.hadamard_Z, Matrix.mul_assoc,
    Matrix.mem_unitaryGroup_iff.mp (hadamard_mem_unitaryGroup j), Matrix.mul_one]

/-- The commutator of `R_θ` with a Pauli `P`, in the unitary group (Gottesman,
eqs. (13.10)–(13.11)). -/
theorem rotU_commutator (θ : ℝ) (P : Pauli ι) :
    rotU θ j * Pauli.toUnitary P * (rotU θ j)⁻¹ * (Pauli.toUnitary P)⁻¹ =
      if P.x j = 1 then rotU (2 * θ) j else 1 := by
  have h : ((rotU θ j * Pauli.toUnitary P * (rotU θ j)⁻¹ * (Pauli.toUnitary P)⁻¹ :
      Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      if P.x j = 1 then rot (2 * θ) j else 1 := by
    change rot θ j * Pauli.toMatrix P * star (rot θ j) * star (Pauli.toMatrix P) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, rot_comm_toMatrix]
  split_ifs with hx
  · simp only [hx, ↓reduceIte] at h
    exact Subtype.ext h
  · simp only [hx, ↓reduceIte] at h
    exact Subtype.ext h

/-- `R_θ X R_θ† = R_{2θ} X` on the qubit `j` (Gottesman, eqs. (13.10)–(13.11)). -/
theorem rotU_conj_X (θ : ℝ) :
    rotU θ j * Pauli.toUnitary (Pauli.X j) * (rotU θ j)⁻¹ =
      rotU (2 * θ) j * Pauli.toUnitary (Pauli.X j) := by
  have h := rotU_commutator j θ (Pauli.X j)
  simp only [show (Pauli.X j : Pauli ι).x j = 1 by simp, ↓reduceIte] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- `R_θ` commutes with `Z` on the qubit `j` (Gottesman, eqs. (13.10)–(13.11)). -/
theorem rotU_conj_Z (θ : ℝ) :
    rotU θ j * Pauli.toUnitary (Pauli.Z j) * (rotU θ j)⁻¹ = Pauli.toUnitary (Pauli.Z j) := by
  have h := rotU_commutator j θ (Pauli.Z j)
  simp only [show ¬ (Pauli.Z j : Pauli ι).x j = 1 by simp, ↓reduceIte] at h
  exact mul_inv_eq_one.mp h

/-- The global phase `-i`, as the Pauli scalar of phase `3`, lies in `C_0`. -/
theorem toUnitary_scalar_mem_hierarchy_zero (k : ZMod 4) :
    Pauli.toUnitary (Pauli.scalar k : Pauli ι) ∈ hierarchy ι 0 :=
  ⟨Complex.I ^ k.val, by rw [Pauli.coe_toUnitary, toMatrix_scalar]⟩

/-- `R_{π/2} = -i Z`: the rotation by `π/2` on qubit `j` is the Pauli `Z j` times the phase
`i^3 = -i` (Gottesman, eq. (6.7)). -/
theorem rotU_pi_div_two :
    rotU (Real.pi / 2) j =
      Pauli.toUnitary (Pauli.scalar 3 : Pauli ι) * Pauli.toUnitary (Pauli.Z j) := by
  apply Subtype.ext
  change rot (Real.pi / 2) j =
    Pauli.toMatrix (Pauli.scalar 3 : Pauli ι) * Pauli.toMatrix (Pauli.Z j)
  rw [rot_eq_diagonal, toMatrix_scalar, show ZMod.val (3 : ZMod 4) = 3 from rfl,
    Complex.I_pow_three, Matrix.smul_mul, Matrix.one_mul,
    toMatrix_Z_eq_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext s
  have e : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one (s j) with h | h <;> simp only [h]
  · rw [show (-1 : ℂ) ^ ((0 : F2).val + 1) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by simp [show (0 : F2).val = 0 from rfl],
      Complex.exp_neg, e, Complex.inv_I]
    simp [show (0 : F2).val = 0 from rfl]
  · rw [show (-1 : ℂ) ^ ((1 : F2).val + 1) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by simp [show (1 : F2).val = 1 from rfl], e]
    simp [show (1 : F2).val = 1 from rfl]

end Conjugation

section Counterexample

variable (j : ι)

/-- The unitary `M_φ = R_θ (H R_φ H†) R_θ†` on the qubit `j`, used to show that
`R_θ H R_θ ∉ C_k` (Bravyi–König, arXiv:1206.1609, the claim that `P_j` is not a group). -/
noncomputable def sandwich (θ φ : ℝ) : Matrix.unitaryGroup (ι → F2) ℂ :=
  rotU θ j * (hadamardU j * rotU φ j * (hadamardU j)⁻¹) * (rotU θ j)⁻¹

/-- `R_θ (H (R_φ X R_φ†) H†) R_θ† = M_{2φ} Z`. -/
theorem conj_conj_X_eq_sandwich (θ φ : ℝ) :
    rotU θ j * (hadamardU j * (rotU φ j * Pauli.toUnitary (Pauli.X j) * (rotU φ j)⁻¹) *
      (hadamardU j)⁻¹) * (rotU θ j)⁻¹ = sandwich j θ (2 * φ) * Pauli.toUnitary (Pauli.Z j) := by
  rw [rotU_conj_X]
  calc rotU θ j * (hadamardU j * (rotU (2 * φ) j * Pauli.toUnitary (Pauli.X j)) *
        (hadamardU j)⁻¹) * (rotU θ j)⁻¹
      = rotU θ j * (hadamardU j * rotU (2 * φ) j * (hadamardU j)⁻¹) *
          (hadamardU j * Pauli.toUnitary (Pauli.X j) * (hadamardU j)⁻¹) * (rotU θ j)⁻¹ := by
        group
    _ = sandwich j θ (2 * φ) *
          (rotU θ j * Pauli.toUnitary (Pauli.Z j) * (rotU θ j)⁻¹) := by
        rw [hadamardU_conj_X, sandwich]
        group
    _ = sandwich j θ (2 * φ) * Pauli.toUnitary (Pauli.Z j) := by rw [rotU_conj_Z]

/-- `M_φ Z M_φ† = M_{2φ} Z`. -/
theorem sandwich_conj_Z (θ φ : ℝ) :
    sandwich j θ φ * Pauli.toUnitary (Pauli.Z j) * (sandwich j θ φ)⁻¹ =
      sandwich j θ (2 * φ) * Pauli.toUnitary (Pauli.Z j) := by
  have hRZ : (rotU θ j)⁻¹ * Pauli.toUnitary (Pauli.Z j) * rotU θ j =
      Pauli.toUnitary (Pauli.Z j) := by
    calc (rotU θ j)⁻¹ * Pauli.toUnitary (Pauli.Z j) * rotU θ j
        = (rotU θ j)⁻¹ * (rotU θ j * Pauli.toUnitary (Pauli.Z j) * (rotU θ j)⁻¹) *
            rotU θ j := by rw [rotU_conj_Z]
      _ = Pauli.toUnitary (Pauli.Z j) := by group
  have hHZ : (hadamardU j)⁻¹ * Pauli.toUnitary (Pauli.Z j) * hadamardU j =
      Pauli.toUnitary (Pauli.X j) := by
    calc (hadamardU j)⁻¹ * Pauli.toUnitary (Pauli.Z j) * hadamardU j
        = (hadamardU j)⁻¹ * (hadamardU j * Pauli.toUnitary (Pauli.X j) * (hadamardU j)⁻¹) *
            hadamardU j := by rw [hadamardU_conj_X]
      _ = Pauli.toUnitary (Pauli.X j) := by group
  rw [← conj_conj_X_eq_sandwich]
  calc sandwich j θ φ * Pauli.toUnitary (Pauli.Z j) * (sandwich j θ φ)⁻¹
      = rotU θ j * (hadamardU j * (rotU φ j * ((hadamardU j)⁻¹ *
          ((rotU θ j)⁻¹ * Pauli.toUnitary (Pauli.Z j) * rotU θ j) * hadamardU j) *
          (rotU φ j)⁻¹) * (hadamardU j)⁻¹) * (rotU θ j)⁻¹ := by
        rw [sandwich]
        group
    _ = _ := by rw [hRZ, hHZ]

/-- One step down the hierarchy: `M_φ ∈ C_{l+2}` implies `M_{2φ} ∈ C_{l+1}`. -/
theorem sandwich_mem_of_mem_add_two {θ φ : ℝ} {l : ℕ}
    (h : sandwich j θ φ ∈ hierarchy ι (l + 2)) : sandwich j θ (2 * φ) ∈ hierarchy ι (l + 1) := by
  have h1 := h (Pauli.Z j)
  rw [sandwich_conj_Z] at h1
  have h2 := mul_mem_hierarchy_of_mem_one_right (Nat.le_add_left 1 l) h1
    (inv_mem_hierarchy_one (toUnitary_mem_hierarchy_one (Pauli.Z j)))
  rwa [mul_inv_cancel_right] at h2

/-- Iterating: `M_φ ∈ C_{n+1}` implies `M_{2^n φ} ∈ C_1`. -/
theorem sandwich_mem_one_of_mem {θ : ℝ} (n : ℕ) {φ : ℝ}
    (h : sandwich j θ φ ∈ hierarchy ι (n + 1)) : sandwich j θ (2 ^ n * φ) ∈ hierarchy ι 1 := by
  induction n generalizing φ with
  | zero => simpa using h
  | succ n ih =>
    have h' := ih (sandwich_mem_of_mem_add_two j h)
    rwa [← mul_assoc, ← pow_succ] at h'

/-- If `M_{π/2} ∈ C_1` then `R_{2θ} ∈ C_1`: `M_{π/2} = -i R_{2θ} X`. -/
theorem rotU_two_mul_mem_one_of_sandwich {θ : ℝ}
    (h : sandwich j θ (Real.pi / 2) ∈ hierarchy ι 1) : rotU (2 * θ) j ∈ hierarchy ι 1 := by
  set ph : Matrix.unitaryGroup (ι → F2) ℂ := Pauli.toUnitary (Pauli.scalar 3 : Pauli ι)
  have hph0 : ph ∈ hierarchy ι 0 := toUnitary_scalar_mem_hierarchy_zero 3
  have hph : ∀ g, ph * g = g * ph := commute_of_mem_hierarchy_zero hph0
  have hM : sandwich j θ (Real.pi / 2) =
      ph * (rotU (2 * θ) j * Pauli.toUnitary (Pauli.X j)) := by
    rw [sandwich, rotU_pi_div_two]
    calc rotU θ j * (hadamardU j * (ph * Pauli.toUnitary (Pauli.Z j)) * (hadamardU j)⁻¹) *
          (rotU θ j)⁻¹
        = rotU θ j * (hadamardU j * ph) * Pauli.toUnitary (Pauli.Z j) * (hadamardU j)⁻¹ *
            (rotU θ j)⁻¹ := by group
      _ = (rotU θ j * ph) * (hadamardU j * Pauli.toUnitary (Pauli.Z j) * (hadamardU j)⁻¹) *
            (rotU θ j)⁻¹ := by rw [← hph (hadamardU j)]; group
      _ = ph * (rotU θ j * Pauli.toUnitary (Pauli.X j) * (rotU θ j)⁻¹) := by
            rw [hadamardU_conj_Z, ← hph (rotU θ j)]; group
      _ = ph * (rotU (2 * θ) j * Pauli.toUnitary (Pauli.X j)) := by rw [rotU_conj_X]
  have hR : rotU (2 * θ) j =
      ph⁻¹ * sandwich j θ (Real.pi / 2) * (Pauli.toUnitary (Pauli.X j))⁻¹ := by
    rw [hM]; group
  rw [hR]
  exact mul_mem_hierarchy_one
    (mul_mem_hierarchy_one (hierarchy_subset_succ 0 (inv_mem_hierarchy_zero hph0)) h)
    (inv_mem_hierarchy_one (toUnitary_mem_hierarchy_one (Pauli.X j)))

/-- **`C_{k+3}` is not closed under multiplication** (Bravyi–König, arXiv:1206.1609v1,
`main2.tex`, "`P_j` is not a group unless `j = 1, 2`"): with `θ = π / 2^{k+3}`, the
rotation `R_θ` and `H R_θ` lie in `C_{k+3}` but `R_θ H R_θ` does not. -/
theorem rotU_mul_hadamard_mul_rotU_notMem_hierarchy (k : ℕ) :
    rotU (Real.pi / 2 ^ (k + 3)) j ∈ hierarchy ι (k + 3) ∧
      hadamardU j * rotU (Real.pi / 2 ^ (k + 3)) j ∈ hierarchy ι (k + 3) ∧
      rotU (Real.pi / 2 ^ (k + 3)) j * (hadamardU j * rotU (Real.pi / 2 ^ (k + 3)) j) ∉
        hierarchy ι (k + 3) := by
  set θ : ℝ := Real.pi / 2 ^ (k + 3) with hθ
  have hR : rotU θ j ∈ hierarchy ι (k + 3) :=
    (rot_mem_hierarchy_iff _ _ j).mpr ⟨1, by rw [hθ]; push_cast; ring⟩
  refine ⟨hR, mul_mem_hierarchy_of_clifford_left (by omega) (hadamardU_mem_clifford j) hR, ?_⟩
  intro hW
  have h1 := hW (Pauli.X j)
  have hconj : rotU θ j * (hadamardU j * rotU θ j) * Pauli.toUnitary (Pauli.X j) *
      (rotU θ j * (hadamardU j * rotU θ j))⁻¹ =
      rotU θ j * (hadamardU j * (rotU θ j * Pauli.toUnitary (Pauli.X j) * (rotU θ j)⁻¹) *
        (hadamardU j)⁻¹) * (rotU θ j)⁻¹ := by group
  rw [hconj, conj_conj_X_eq_sandwich] at h1
  have h2 := mul_mem_hierarchy_of_mem_one_right (by omega) h1
    (inv_mem_hierarchy_one (toUnitary_mem_hierarchy_one (Pauli.Z j)))
  rw [mul_inv_cancel_right] at h2
  have h3 := sandwich_mem_one_of_mem j (k + 1) h2
  have hang : (2 : ℝ) ^ (k + 1) * (2 * θ) = Real.pi / 2 := by
    rw [hθ, pow_succ, pow_succ, pow_succ]
    field_simp
    ring
  rw [hang] at h3
  obtain ⟨m, hm⟩ := (rot_mem_hierarchy_iff 1 _ j).mp (rotU_two_mul_mem_one_of_sandwich j h3)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : (4 : ℝ) = m * 2 ^ (k + 3) := by
    rw [hθ] at hm
    field_simp at hm
    linarith
  have hmZ : (4 : ℤ) = m * 2 ^ (k + 3) := by exact_mod_cast hm'
  have hdvd : (8 : ℤ) ∣ 4 := ⟨m * 2 ^ k, by rw [hmZ, pow_add]; ring⟩
  norm_num at hdvd

/-- **`T, HT ∈ C_3` but `THT ∉ C_3`** on any qubit `j` (Bravyi–König, arXiv:1206.1609v1,
`main2.tex`: `P_3` is not a group), with `T = R_{π/8}` (`tGate`) and `H` the Hadamard gate. -/
theorem tGate_mul_hadamard_mul_tGate_notMem_hierarchy_three :
    (⟨tGate j, tGate_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ hierarchy ι 3 ∧
      hadamardU j * ⟨tGate j, tGate_mem_unitaryGroup j⟩ ∈ hierarchy ι 3 ∧
      (⟨tGate j, tGate_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) *
          (hadamardU j * ⟨tGate j, tGate_mem_unitaryGroup j⟩) ∉ hierarchy ι 3 := by
  have hT : rotU (Real.pi / 2 ^ (0 + 3)) j =
      (⟨tGate j, tGate_mem_unitaryGroup j⟩ : Matrix.unitaryGroup (ι → F2) ℂ) := by
    apply Subtype.ext
    change rot (Real.pi / 2 ^ (0 + 3)) j = rot (Real.pi / 8) j
    norm_num
  have h := rotU_mul_hadamard_mul_rotU_notMem_hierarchy j 0
  rw [hT] at h
  exact h

end Counterexample

section Subgroups

/-- `C_0` as a subgroup of the unitary group: the global phases (Gottesman, Section 13.2). -/
def hierarchyZeroSubgroup : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) where
  carrier := hierarchy ι 0
  one_mem' := one_mem_hierarchy_zero
  mul_mem' := mul_mem_hierarchy_zero
  inv_mem' := inv_mem_hierarchy_zero

/-- `C_1` as a subgroup of the unitary group: the Pauli group with phases (Bravyi–König,
arXiv:1206.1609v1, `P_1`). -/
def hierarchyOneSubgroup : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) where
  carrier := hierarchy ι 1
  one_mem' := one_mem_hierarchy 1
  mul_mem' := mul_mem_hierarchy_one
  inv_mem' := inv_mem_hierarchy_one

/-- `C_2` is the carrier of the Clifford group (Bravyi–König, arXiv:1206.1609v1, `P_2`). -/
theorem coe_clifford_eq_hierarchy_two :
    ((Clifford ι : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)) : Set _) = hierarchy ι 2 := by
  ext U
  exact mem_hierarchy_two_iff.symm

/-- **Which levels of the Clifford hierarchy are groups** (Bravyi–König, arXiv:1206.1609v1,
`main2.tex`: "`P_j` is not a group unless `j = 1, 2`"; the level `0` of the phases, which the
source does not define, is a group as well). On a nonempty register, `C_k` is the carrier of a
subgroup of the unitary group if and only if `k ≤ 2`. -/
theorem exists_subgroup_eq_hierarchy_iff [Nonempty ι] (k : ℕ) :
    (∃ G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ), (G : Set _) = hierarchy ι k) ↔ k ≤ 2 := by
  constructor
  · rintro ⟨G, hG⟩
    by_contra hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    obtain ⟨j⟩ := ‹Nonempty ι›
    obtain ⟨h1, h2, h3⟩ := rotU_mul_hadamard_mul_rotU_notMem_hierarchy j m
    rw [← hG] at h1 h2 h3
    exact h3 (G.mul_mem h1 h2)
  · intro hk
    interval_cases k
    · exact ⟨hierarchyZeroSubgroup, rfl⟩
    · exact ⟨hierarchyOneSubgroup, rfl⟩
    · exact ⟨Clifford ι, coe_clifford_eq_hierarchy_two⟩

end Subgroups

end Clifford
