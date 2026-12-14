/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Pauli.Matrix.Tensor
import FTQCLean.Stabilizer.ConcatDecoding
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Ancilla circuits for Pauli and syndrome measurements

Hilbert-space semantics of the ancilla circuits with which Gottesman measures Pauli operators and
error syndromes, and of the discretization of a coherent error by syndrome measurement.

A data register `ι` and an ancilla register `α` form the register `ι ⊕ α`; `joint ψ φ` is the
product state `|ψ⟩ ⊗ |φ⟩` and `ancKet a` the ancilla basis state `|a⟩`. For a single ancilla
(`α = Unit`) a state is written `branch v₀ v₁ = |0⟩ ⊗ v₀ + |1⟩ ⊗ v₁`, and `ancBranch b` extracts
the data state of the ancilla outcome `b`; applied to the output of a circuit on `|ψ⟩ ⊗ |0⟩` it
is the Kraus operator of the outcome `b`. Gates are the matrices of
`FTQCLean.Clifford.Matrix.Gates` (`Clifford.hadamard`, `Clifford.cnot`, `Clifford.rot`) and the
controlled-Pauli gate `ctrlPauli P = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ P`.

* **The one-ancilla circuit** (Figures 3.1 and 12.1a, Section 12.1.1): `|0⟩`, `H`,
  controlled-`P`, `H`, `Z` measurement. Its output on `|ψ⟩ ⊗ |0⟩` is
  `|0⟩ ⊗ (1 + P)ψ/2 + |1⟩ ⊗ (1 - P)ψ/2`, so its Kraus operators are the projectors
  `(I ± P)/2 = Pauli.measProj P b`; on a codeword stabilized by `±P` it returns the outcome with
  certainty and leaves the codeword unchanged.
* **Figure 12.1b**: a bit flip of the ancilla between the controlled-`L` and the controlled-`R`
  gates (for `P = R L`) is the ideal measurement followed by the data error `R` on every qubit
  touched after the fault; for `X^{⊗6}` and a fault after the first gate the error has weight
  five.
* **CNOTs into ancillas in `|0⟩`** (Figures 2.1 and 5.1): the circuit `cnotList l` writes the
  parities of the data into the ancillas, `∑_a |ψ_a⟩ ⊗ |a⟩` with `ψ_a` the part of `ψ` of
  parities `a`; with one ancilla the Kraus operators are the projectors `(I ± Z^h)/2` of the
  parity check, and a state of definite syndrome is not disturbed. In general the circuit is the
  ideal syndrome extraction `extract` of its parity checks.
* **The three-qubit code** (Section 2.2.2, Figure 2.1): the two-CNOT encoder maps
  `(α|0⟩ + β|1⟩)|00⟩` to `α|000⟩ + β|111⟩`, onto the code space of `BitFlip3.code`; the four-CNOT
  syndrome circuit returns the syndrome of a Pauli error `E` (table `X₀ ↦ 10`, `X₁ ↦ 11`,
  `X₂ ↦ 01`) and leaves the corrupted codeword `E ψ` unchanged.
* **Eqs. (2.21)–(2.24)**: for any stabilizer code, `R_θ` on qubit `i` is `cos θ - i sin θ Z_i`;
  syndrome extraction of the rotated codeword gives `cos θ |ψ⟩|0⟩ - i sin θ Z_i|ψ⟩|σ(Z_i)⟩`, and
  the syndrome measurement yields `ψ` with probability `cos² θ` and `Z_i ψ` with probability
  `sin² θ`, independently of the codeword.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 2.2.2 (Figure 2.1, eq. (2.8)), Section 2.4.1 (eqs. (2.21)–(2.24)), Section 3.3
(Figure 3.1), Section 5.1.4 (Figure 5.1), Section 12.1.1 (Figure 12.1).

## Main definitions

* `AncillaMeas.joint`, `AncillaMeas.ancKet`, `AncillaMeas.branch`, `AncillaMeas.ancBranch`.
* `AncillaMeas.ctrlPauli`, `AncillaMeas.pauliMeasCircuit`, `AncillaMeas.faultyPauliMeasCircuit`.
* `AncillaMeas.cnotList`, `AncillaMeas.parityMap`, `AncillaMeas.parityCheck`,
  `AncillaMeas.synFilter`.
* `AncillaMeas.bitFlipEncoder`, `AncillaMeas.encInput`, `AncillaMeas.bitFlipWiring`.
* `AncillaMeas.synProj`, `AncillaMeas.extract`: syndrome projectors and ideal syndrome
  extraction.
* `AncillaMeas.intAct`: Pauli operators on integer-valued states (for `decide`).

## Main statements

* `AncillaMeas.pauliMeasCircuit_mulVec`, `AncillaMeas.ancBranch_pauliMeasCircuit`,
  `AncillaMeas.sum_star_ancBranch_pauliMeasCircuit`, `AncillaMeas.pauliMeasCircuit_mulVec_of_mem`:
  the one-ancilla circuit measures `P` with Kraus operators `(I ± P)/2`.
* `AncillaMeas.ctrlPauli_mul`: the controlled product is the product of controlled factors.
* `AncillaMeas.faultyPauliMeasCircuit_mulVec`, `AncillaMeas.faultyPauliMeasCircuit_ofX_six`:
  Figure 12.1b.
* `AncillaMeas.cnotList_mulVec_joint`, `AncillaMeas.synFilter_unit`,
  `AncillaMeas.cnotList_mulVec_joint_of_mem_syndromeSpace`,
  `AncillaMeas.cnotList_mulVec_joint_eq_extract`: Figures 2.1 and 5.1.
* `AncillaMeas.bitFlipEncoder_mulVec`, `AncillaMeas.exists_encInput_of_mem_codeSpace`,
  `AncillaMeas.bitFlipEncoder_apply`, `AncillaMeas.cnotList_bitFlipWiring_mulVec`,
  `AncillaMeas.bitFlip_syndrome_table`: Section 2.2.2.
* `AncillaMeas.rot_eq_cos_smul_sub_sin_smul`, `AncillaMeas.extract_rot`,
  `AncillaMeas.syndrome_measurement_rot`: eqs. (2.21)–(2.24).
-/

open Matrix

namespace AncillaMeas

open Pauli

/-! ### States of a data register together with an ancilla register -/

section Joint

variable {ι α : Type*}

/-- The product state `|ψ⟩ ⊗ |φ⟩` of a data register `ι` and an ancilla register `α`, as a state
of the joint register `ι ⊕ α`. -/
def joint (ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) : (ι ⊕ α → F2) → ℂ :=
  fun s => ψ (s ∘ Sum.inl) * φ (s ∘ Sum.inr)

/-- The computational basis state `|a⟩` of the ancilla register. -/
def ancKet [Fintype α] [DecidableEq α] (a : α → F2) : (α → F2) → ℂ :=
  fun s => if s = a then 1 else 0

theorem joint_add_left (ψ ψ' : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    joint (ψ + ψ') φ = joint ψ φ + joint ψ' φ := by
  ext s
  simp [joint, add_mul]

theorem joint_smul_left (c : ℂ) (ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    joint (c • ψ) φ = c • joint ψ φ := by
  ext s
  simp [joint, mul_assoc]

theorem joint_sub_left (ψ ψ' : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    joint (ψ - ψ') φ = joint ψ φ - joint ψ' φ := by
  ext s
  simp [joint, sub_mul]

theorem joint_zero_left (φ : (α → F2) → ℂ) : joint (0 : (ι → F2) → ℂ) φ = 0 := by
  ext s
  simp [joint]

variable [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- The action of a Pauli matrix on a state: `i^k X^x Z^z` sends the amplitude at `t + x` to `t`
with the sign `(-1)^(z · (t + x))`. -/
theorem toMatrix_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ] (P : Pauli κ)
    (ψ : (κ → F2) → ℂ) (t : κ → F2) :
    (toMatrix P *ᵥ ψ) t =
      Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.z ⬝ᵥ (t + P.x)).val * ψ (t + P.x) := by
  have hxx : P.x + P.x = 0 := funext fun i => F2.add_self (P.x i)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (t + P.x)]
  · rw [toMatrix_apply, add_assoc, hxx, add_zero, ite_eq_left rfl]
  · intro s _ hs
    rw [toMatrix_apply]
    have hne : t ≠ s + P.x := fun h => hs (by rw [h, add_assoc, hxx, add_zero])
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- The action of a Pauli operator on integer-valued states, without its phase: the amplitude at
`t + x` moves to `t` with the sign `(-1)^(z · (t + x))`. It computes Pauli matrices on states
with integer amplitudes by `decide`. -/
def intAct {κ : Type*} [Fintype κ] (P : Pauli κ) (v : (κ → F2) → ℤ) : (κ → F2) → ℤ :=
  fun t => (-1) ^ (P.z ⬝ᵥ (t + P.x)).val * v (t + P.x)

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- A Pauli operator of phase `0` acts on integer-valued states by `intAct`. -/
theorem toMatrix_mulVec_intCast {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Pauli κ}
    (hP : P.phase = 0) (v : (κ → F2) → ℤ) :
    toMatrix P *ᵥ (fun t => (v t : ℂ)) = fun t => (intAct P v t : ℂ) := by
  ext t
  rw [toMatrix_mulVec_apply, hP]
  simp [intAct]

omit [DecidableEq ι] [DecidableEq α] in
private theorem sumElim_dotProduct_eq {a : ι → F2} {b : α → F2}
    (t : ι ⊕ α → F2) : Sum.elim a b ⬝ᵥ t = a ⬝ᵥ (t ∘ Sum.inl) + b ⬝ᵥ (t ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- A Pauli operator on the data register acts on the data factor of a product state. -/
theorem toMatrix_inl_mulVec_joint (P : Pauli ι) (ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    toMatrix (GenPauli.inl P : Pauli (ι ⊕ α)) *ᵥ joint ψ φ = joint (toMatrix P *ᵥ ψ) φ := by
  ext t
  rw [toMatrix_mulVec_apply]
  simp only [joint]
  rw [toMatrix_mulVec_apply]
  have hx : (GenPauli.inl P : Pauli (ι ⊕ α)).x = Sum.elim P.x 0 := rfl
  have hz : (GenPauli.inl P : Pauli (ι ⊕ α)).z = Sum.elim P.z 0 := rfl
  have hp : (GenPauli.inl P : Pauli (ι ⊕ α)).phase = P.phase := by
    change P.phase + (1 : Pauli α).phase = P.phase
    simp
  have h1 : (t + Sum.elim P.x 0) ∘ Sum.inl = t ∘ Sum.inl + P.x := by
    ext i; simp
  have h2 : (t + Sum.elim P.x 0) ∘ Sum.inr = t ∘ Sum.inr := by
    ext i; simp
  rw [hx, hz, hp, sumElim_dotProduct_eq, h1, h2, zero_dotProduct, add_zero]
  ring

/-- A Pauli operator on the ancilla register acts on the ancilla factor of a product state. -/
theorem toMatrix_inr_mulVec_joint (Q : Pauli α) (ψ : (ι → F2) → ℂ) (φ : (α → F2) → ℂ) :
    toMatrix (GenPauli.inr Q : Pauli (ι ⊕ α)) *ᵥ joint ψ φ = joint ψ (toMatrix Q *ᵥ φ) := by
  ext t
  rw [toMatrix_mulVec_apply]
  simp only [joint]
  rw [toMatrix_mulVec_apply]
  have hx : (GenPauli.inr Q : Pauli (ι ⊕ α)).x = Sum.elim (0 : ι → F2) Q.x := rfl
  have hz : (GenPauli.inr Q : Pauli (ι ⊕ α)).z = Sum.elim (0 : ι → F2) Q.z := rfl
  have hp : (GenPauli.inr Q : Pauli (ι ⊕ α)).phase = Q.phase := by
    change (1 : Pauli ι).phase + Q.phase = Q.phase
    simp
  have h1 : (t + Sum.elim (0 : ι → F2) Q.x) ∘ Sum.inl = t ∘ Sum.inl := by
    ext i; simp
  have h2 : (t + Sum.elim (0 : ι → F2) Q.x) ∘ Sum.inr = t ∘ Sum.inr + Q.x := by
    ext i; simp
  rw [hx, hz, hp, sumElim_dotProduct_eq, h1, h2, zero_dotProduct, zero_add]
  ring

end Joint

/-! ### The Hadamard gate as a combination of Pauli matrices -/

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem onSite_apply' (j : κ) (K : Matrix F2 F2 ℂ) (t s : κ → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  rw [Qubit.onSite_eq_piKronecker]
  rw [Matrix.piKronecker_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

omit [Fintype κ] in
private theorem eq_add_single_iff' (j : κ) (t s : κ → F2) :
    t = s + Pi.single j 1 ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j + 1 := by
  constructor
  · rintro rfl
    exact ⟨fun i hi => by simp [Pi.single_eq_of_ne hi], by simp⟩
  · rintro ⟨hne, hj⟩
    ext i
    by_cases hi : i = j
    · subst hi; simpa using hj
    · simp [Pi.single_eq_of_ne hi, hne i hi]

omit [Fintype κ] [DecidableEq κ] in
private theorem eq_iff' (j : κ) (t s : κ → F2) :
    t = s ↔ (∀ i ≠ j, t i = s i) ∧ t j = s j := by
  constructor
  · rintro rfl
    exact ⟨fun _ _ => rfl, rfl⟩
  · rintro ⟨hne, hj⟩
    ext i
    by_cases hi : i = j
    · subst hi; exact hj
    · exact hne i hi

/-- The Hadamard gate on qubit `j` is `(X_j + Z_j) / √2` (Gottesman, eq. (6.5)). -/
theorem hadamard_eq_smul (j : κ) :
    Clifford.hadamard j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (toMatrix (X j) + toMatrix (Z j)) := by
  ext t s
  rw [Clifford.hadamard, onSite_apply', Matrix.smul_apply, Matrix.add_apply, toMatrix_X_apply,
    toMatrix_Z_apply]
  simp only [eq_add_single_iff' j t s, eq_iff' j t s]
  by_cases h : ∀ i ≠ j, t i = s i
  · rcases F2.eq_zero_or_eq_one (t j) with ht | ht <;>
      rcases F2.eq_zero_or_eq_one (s j) with hs | hs <;>
      simp [ht, hs, Qubit.hadamard, show (1 : F2).val = 1 from rfl,
        show (1 : F2) + 1 = 0 from rfl]
  · simp [h]

end Hadamard

/-! ### The one-ancilla measurement of a Pauli operator (Figures 3.1 and 12.1) -/

section OneAncilla

variable {ι : Type*}

/-- The ancilla qubit of the register `ι ⊕ Unit`. -/
abbrev anc : ι ⊕ Unit := Sum.inr ()

/-- The state `|0⟩ ⊗ v₀ + |1⟩ ⊗ v₁` of the register `ι ⊕ Unit`, given by its two branches for
the ancilla qubit. Every state of the register has this form (`branch_ancBranch`). -/
def branch (v₀ v₁ : (ι → F2) → ℂ) : (ι ⊕ Unit → F2) → ℂ :=
  fun s => if s anc = 0 then v₀ (s ∘ Sum.inl) else v₁ (s ∘ Sum.inl)

/-- The data state left by the outcome `b` of a `Z` measurement of the ancilla: the
(unnormalized) branch `(⟨b| ⊗ 1) Φ`. Applied to the output of a circuit run on `|ψ⟩ ⊗ |0⟩` it
is the Kraus operator of the outcome `b` applied to `ψ`. -/
def ancBranch (b : F2) (Φ : (ι ⊕ Unit → F2) → ℂ) : (ι → F2) → ℂ :=
  fun x => Φ (Sum.elim x fun _ => b)

@[simp] theorem ancBranch_branch_zero (v₀ v₁ : (ι → F2) → ℂ) :
    ancBranch 0 (branch v₀ v₁) = v₀ := by
  ext x
  simp [ancBranch, branch]

@[simp] theorem ancBranch_branch_one (v₀ v₁ : (ι → F2) → ℂ) :
    ancBranch 1 (branch v₀ v₁) = v₁ := by
  ext x
  simp [ancBranch, branch]

/-- Every state of `ι ⊕ Unit` is the sum of its two ancilla branches. -/
theorem branch_ancBranch (Φ : (ι ⊕ Unit → F2) → ℂ) :
    branch (ancBranch 0 Φ) (ancBranch 1 Φ) = Φ := by
  ext s
  have hs : ∀ b : F2, s anc = b → (Sum.elim (s ∘ Sum.inl) fun _ => b) = s := by
    rintro b rfl
    ext k
    cases k with
    | inl i => rfl
    | inr u => cases u; rfl
  unfold branch ancBranch
  split_ifs with h
  · rw [hs 0 h]
  · rw [hs 1 ((F2.eq_zero_or_eq_one _).resolve_left h)]

/-- The branch form is the sum of the product states `|ψ_b⟩ ⊗ |b⟩`. -/
theorem branch_eq_joint (v₀ v₁ : (ι → F2) → ℂ) :
    branch v₀ v₁ = joint v₀ (ancKet fun _ => 0) + joint v₁ (ancKet fun _ => 1) := by
  ext s
  have h0 : (s ∘ Sum.inr = fun _ : Unit => (0 : F2)) ↔ s anc = 0 :=
    ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
  have h1 : (s ∘ Sum.inr = fun _ : Unit => (1 : F2)) ↔ s anc = 1 :=
    ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
  simp only [branch, Pi.add_apply, joint, ancKet, h0, h1]
  rcases F2.eq_zero_or_eq_one (s anc) with h | h <;> simp [h]

theorem joint_ancKet_zero (ψ : (ι → F2) → ℂ) :
    joint ψ (ancKet fun _ => 0) = branch ψ 0 := by
  rw [branch_eq_joint, joint_zero_left, add_zero]

theorem branch_add (v₀ v₁ w₀ w₁ : (ι → F2) → ℂ) :
    branch v₀ v₁ + branch w₀ w₁ = branch (v₀ + w₀) (v₁ + w₁) := by
  ext s
  simp only [branch, Pi.add_apply]
  split_ifs <;> rfl

theorem branch_smul (c : ℂ) (v₀ v₁ : (ι → F2) → ℂ) :
    c • branch v₀ v₁ = branch (c • v₀) (c • v₁) := by
  ext s
  simp only [branch, Pi.smul_apply]
  split_ifs <;> rfl

theorem branch_neg (v₀ v₁ : (ι → F2) → ℂ) : -branch v₀ v₁ = branch (-v₀) (-v₁) := by
  ext s
  simp only [branch, Pi.neg_apply]
  split_ifs <;> rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem comp_inl_add_single (s : ι ⊕ Unit → F2) :
    (s + Pi.single (anc : ι ⊕ Unit) (1 : F2)) ∘ Sum.inl = s ∘ Sum.inl := by
  ext i
  simp

/-- A bit flip of the ancilla exchanges the two branches. -/
theorem toMatrix_X_anc_mulVec_branch (v₀ v₁ : (ι → F2) → ℂ) :
    toMatrix (X anc) *ᵥ branch v₀ v₁ = branch v₁ v₀ := by
  ext s
  rw [toMatrix_mulVec_apply]
  simp only [GenPauli.X_phase, GenPauli.X_z, GenPauli.X_x, zero_dotProduct, ZMod.val_zero,
    pow_zero, one_mul]
  simp only [branch, comp_inl_add_single]
  rcases F2.eq_zero_or_eq_one (s anc) with h | h <;>
    simp [h, show (1 : F2) + 1 = 0 from rfl]

/-- A phase flip of the ancilla changes the sign of the branch `|1⟩`. -/
theorem toMatrix_Z_anc_mulVec_branch (v₀ v₁ : (ι → F2) → ℂ) :
    toMatrix (Z anc) *ᵥ branch v₀ v₁ = branch v₀ (-v₁) := by
  ext s
  rw [toMatrix_mulVec_apply]
  simp only [GenPauli.Z_phase, GenPauli.Z_z, GenPauli.Z_x, add_zero, ZMod.val_zero, pow_zero,
    one_mul, single_dotProduct, branch]
  rcases F2.eq_zero_or_eq_one (s anc) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

/-- A Pauli operator on the data acts on both branches. -/
theorem toMatrix_inl_mulVec_branch (P : Pauli ι) (v₀ v₁ : (ι → F2) → ℂ) :
    toMatrix (GenPauli.inl P : Pauli (ι ⊕ Unit)) *ᵥ branch v₀ v₁ =
      branch (toMatrix P *ᵥ v₀) (toMatrix P *ᵥ v₁) := by
  rw [branch_eq_joint, Matrix.mulVec_add, toMatrix_inl_mulVec_joint, toMatrix_inl_mulVec_joint,
    branch_eq_joint]

/-- The Hadamard gate on the ancilla. -/
theorem hadamard_anc_mulVec_branch (v₀ v₁ : (ι → F2) → ℂ) :
    Clifford.hadamard anc *ᵥ branch v₀ v₁ =
      branch (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (v₀ + v₁)) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (v₀ - v₁)) := by
  rw [hadamard_eq_smul, Matrix.smul_mulVec, Matrix.add_mulVec, toMatrix_X_anc_mulVec_branch,
    toMatrix_Z_anc_mulVec_branch, branch_add, branch_smul, add_comm v₁ v₀, ← sub_eq_add_neg]

/-- The controlled-`P` gate with the ancilla as control and the data as target:
`|0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ P`, written with the projectors `(1 ± Z_a)/2` of the ancilla
(Gottesman, Section 12.1.1, Figure 12.1a). See `ctrlPauli_mulVec_branch` for its action. -/
noncomputable def ctrlPauli (P : Pauli ι) : Matrix (ι ⊕ Unit → F2) (ι ⊕ Unit → F2) ℂ :=
  (1 / 2 : ℂ) • (1 + toMatrix (Z anc)) +
    (1 / 2 : ℂ) • ((1 - toMatrix (Z anc)) * toMatrix (GenPauli.inl P : Pauli (ι ⊕ Unit)))

/-- The controlled-`P` gate does nothing on the branch `|0⟩` and applies `P` on the branch
`|1⟩`. -/
theorem ctrlPauli_mulVec_branch (P : Pauli ι) (v₀ v₁ : (ι → F2) → ℂ) :
    ctrlPauli P *ᵥ branch v₀ v₁ = branch v₀ (toMatrix P *ᵥ v₁) := by
  rw [ctrlPauli, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, toMatrix_inl_mulVec_branch, Matrix.one_mulVec,
    Matrix.one_mulVec, toMatrix_Z_anc_mulVec_branch, toMatrix_Z_anc_mulVec_branch]
  ext s
  simp only [branch, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  split_ifs <;> ring

/-- A controlled product is the product of the controlled factors: the controlled-`P` of
Figure 12.1a is the sequence of the controlled single-qubit Paulis `P_i`. -/
theorem ctrlPauli_mul (P Q : Pauli ι) : ctrlPauli (P * Q) = ctrlPauli P * ctrlPauli Q := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun Φ => ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← branch_ancBranch Φ,
    ctrlPauli_mulVec_branch, ctrlPauli_mulVec_branch, ctrlPauli_mulVec_branch, map_mul,
    Matrix.mulVec_mulVec]

/-- The non-fault-tolerant measurement circuit of a Pauli operator `P` (Gottesman, Figures 3.1
and 12.1a): the ancilla starts in `|0⟩`, a Hadamard prepares `|+⟩`, the ancilla controls `P` on
the data, a second Hadamard is applied and the ancilla is measured in the `Z` basis. The matrix
is the product of the three gates, the first gate rightmost. -/
noncomputable def pauliMeasCircuit (P : Pauli ι) : Matrix (ι ⊕ Unit → F2) (ι ⊕ Unit → F2) ℂ :=
  Clifford.hadamard anc * ctrlPauli P * Clifford.hadamard anc

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_F2 {M : Type*} [AddCommMonoid M] (f : F2 → M) : ∑ b : F2, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem inv_sqrt_two_mul_self' :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem measProj_zero_eq (P : Pauli ι) : measProj P 0 = (1 / 2 : ℂ) • (1 + toMatrix P) := by
  rw [measProj, signed_zero]

theorem measProj_one_eq (P : Pauli ι) : measProj P 1 = (1 / 2 : ℂ) • (1 - toMatrix P) := by
  rw [measProj, signed_one, toMatrix_neg, sub_eq_add_neg]

/-- **The one-ancilla circuit measures `P`** (Gottesman, Figure 3.1, Section 12.1.1,
Figure 12.1a): on `|ψ⟩ ⊗ |0⟩` the circuit produces `|0⟩ ⊗ (1 + P)ψ/2 + |1⟩ ⊗ (1 - P)ψ/2`. -/
theorem pauliMeasCircuit_mulVec (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    pauliMeasCircuit P *ᵥ joint ψ (ancKet fun _ => 0) =
      branch (measProj P 0 *ᵥ ψ) (measProj P 1 *ᵥ ψ) := by
  rw [pauliMeasCircuit, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, joint_ancKet_zero,
    hadamard_anc_mulVec_branch, ctrlPauli_mulVec_branch, hadamard_anc_mulVec_branch,
    measProj_zero_eq, measProj_one_eq]
  have h := inv_sqrt_two_mul_self'
  congr 1 <;> ext x <;>
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Matrix.smul_mulVec,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, add_zero,
      sub_zero]
  · linear_combination (ψ x + (toMatrix P *ᵥ ψ) x) * h
  · linear_combination (ψ x - (toMatrix P *ᵥ ψ) x) * h

/-- The same output as a superposition of product states: `∑_b ((1 + (-1)^b P)/2) ψ ⊗ |b⟩`. -/
theorem pauliMeasCircuit_mulVec_eq_sum (P : Pauli ι) (ψ : (ι → F2) → ℂ) :
    pauliMeasCircuit P *ᵥ joint ψ (ancKet fun _ => 0) =
      ∑ b : F2, joint (measProj P b *ᵥ ψ) (ancKet fun _ => b) := by
  rw [pauliMeasCircuit_mulVec, branch_eq_joint, sum_F2]

/-- **Kraus operators of the one-ancilla circuit.** The data state left by the ancilla outcome
`b` is `(1 + (-1)^b P) ψ / 2`: the Kraus operators of the circuit are the projectors
`(I ± P)/2` (Gottesman, Section 12.1.1). -/
theorem ancBranch_pauliMeasCircuit (P : Pauli ι) (ψ : (ι → F2) → ℂ) (b : F2) :
    ancBranch b (pauliMeasCircuit P *ᵥ joint ψ (ancKet fun _ => 0)) = measProj P b *ᵥ ψ := by
  rw [pauliMeasCircuit_mulVec]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp

/-- The two Kraus operators add up to the identity. -/
theorem measProj_zero_add_measProj_one (P : Pauli ι) : measProj P 0 + measProj P 1 = 1 := by
  rw [measProj_zero_eq, measProj_one_eq, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : _),
    smul_smul]
  norm_num

/-- For a Hermitian Pauli operator `P` the Kraus operators `(1 ± P)/2` are orthogonal
projectors. -/
theorem conjTranspose_measProj_mul_self {P : Pauli ι} (hP : P.IsHermitian) (b : F2) :
    (measProj P b)ᴴ * measProj P b = measProj P b := by
  have hH : (toMatrix P)ᴴ = toMatrix P := (isHermitian_toMatrix_iff.2 hP).eq
  have hsq : toMatrix P * toMatrix P = 1 := toMatrix_mul_self_of_isHermitian hP
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [measProj_zero_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hH,
      Matrix.conjTranspose_one, hhalf, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hsq, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    rw [show (1 : Matrix (ι → F2) (ι → F2) ℂ) + toMatrix P + (toMatrix P + 1) =
      (2 : ℂ) • (1 + toMatrix P) by rw [two_smul]; abel, smul_smul]
    norm_num
  · rw [measProj_one_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hH,
      Matrix.conjTranspose_one, hhalf, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hsq, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul]
    rw [show (1 : Matrix (ι → F2) (ι → F2) ℂ) - toMatrix P - (toMatrix P - 1) =
      (2 : ℂ) • (1 - toMatrix P) by rw [two_smul]; abel, smul_smul]
    norm_num

/-- **Born rule for the one-ancilla circuit.** For a Hermitian Pauli operator the probabilities
`‖(1 ± P) ψ / 2‖²` of the two ancilla outcomes add up to `‖ψ‖²`. -/
theorem sum_star_ancBranch_pauliMeasCircuit {P : Pauli ι} (hP : P.IsHermitian)
    (ψ : (ι → F2) → ℂ) :
    ∑ b : F2, star (ancBranch b (pauliMeasCircuit P *ᵥ joint ψ (ancKet fun _ => 0))) ⬝ᵥ
        ancBranch b (pauliMeasCircuit P *ᵥ joint ψ (ancKet fun _ => 0)) = star ψ ⬝ᵥ ψ := by
  simp only [ancBranch_pauliMeasCircuit, Matrix.star_mulVec_dotProduct_mulVec,
    conjTranspose_measProj_mul_self hP]
  rw [sum_F2, ← dotProduct_add, ← Matrix.add_mulVec, measProj_zero_add_measProj_one,
    Matrix.one_mulVec]

/-- **Measuring a stabilizer element does not disturb a codeword.** If `(-1)^b P` stabilizes
`ψ`, the one-ancilla circuit returns the outcome `b` with certainty and leaves `ψ` unchanged
(Gottesman, Sections 3.3 and 12.1.1). -/
theorem pauliMeasCircuit_mulVec_of_mem {S : Set (Pauli ι)} {P : Pauli ι} {b : F2}
    (h : signed b P ∈ S) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ fixedSpace S) :
    pauliMeasCircuit P *ᵥ joint ψ (ancKet fun _ => 0) = joint ψ (ancKet fun _ => b) := by
  have h' : signed (b + 1 + 1) P ∈ S := by
    rwa [add_assoc, show (1 : F2) + 1 = 0 from rfl, add_zero]
  have hb := measProj_mulVec_of_mem h hψ
  have hb1 := measProj_mulVec_of_neg_mem h' hψ
  rw [pauliMeasCircuit_mulVec_eq_sum, Fintype.sum_eq_single b]
  · rw [hb]
  · intro c hc
    have hc' : c = b + 1 := (by decide : ∀ b c : F2, c ≠ b → c = b + 1) b c hc
    rw [hc', hb1, joint_zero_left]

/-- The circuit of Figure 12.1b: the controlled-`P = R L` gate is performed as the controlled-`L`
gates followed by the controlled-`R` gates, and a bit flip `X` hits the ancilla in between. -/
noncomputable def faultyPauliMeasCircuit (L R : Pauli ι) :
    Matrix (ι ⊕ Unit → F2) (ι ⊕ Unit → F2) ℂ :=
  Clifford.hadamard anc * ctrlPauli R * toMatrix (X anc) * ctrlPauli L * Clifford.hadamard anc

/-- **Figure 12.1b: one fault, many data errors.** A single bit flip of the ancilla between the
controlled-`L` and the controlled-`R` gates has the same effect as the ideal measurement of
`R L` followed by the error `R` on the data (and a harmless phase flip of the ancilla): every
data qubit acted on after the fault receives an error (Gottesman, Section 12.1.1). -/
theorem faultyPauliMeasCircuit_mulVec {L R : Pauli ι} (hR : R.IsHermitian)
    (ψ : (ι → F2) → ℂ) :
    faultyPauliMeasCircuit L R *ᵥ joint ψ (ancKet fun _ => 0) =
      toMatrix (Z anc) *ᵥ (toMatrix (GenPauli.inl R : Pauli (ι ⊕ Unit)) *ᵥ
        (pauliMeasCircuit (R * L) *ᵥ joint ψ (ancKet fun _ => 0))) := by
  have hRR : ∀ v : (ι → F2) → ℂ, toMatrix R *ᵥ (toMatrix R *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, toMatrix_mul_self_of_isHermitian hR, Matrix.one_mulVec]
  rw [pauliMeasCircuit_mulVec, faultyPauliMeasCircuit, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, joint_ancKet_zero,
    hadamard_anc_mulVec_branch, ctrlPauli_mulVec_branch, toMatrix_X_anc_mulVec_branch,
    ctrlPauli_mulVec_branch, hadamard_anc_mulVec_branch, toMatrix_inl_mulVec_branch,
    toMatrix_Z_anc_mulVec_branch, measProj_zero_eq, measProj_one_eq, map_mul]
  have h := inv_sqrt_two_mul_self'
  congr 1 <;> ext x <;>
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, hRR,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, add_zero, sub_zero]
  · linear_combination ((toMatrix L *ᵥ ψ) x + (toMatrix R *ᵥ ψ) x) * h
  · linear_combination ((toMatrix L *ᵥ ψ) x - (toMatrix R *ᵥ ψ) x) * h

/-- The branch of the outcome `b` after the faulty circuit of Figure 12.1b: up to a sign, the
error `R` applied to the state the ideal measurement of `R L` leaves. -/
theorem ancBranch_faultyPauliMeasCircuit {L R : Pauli ι} (hR : R.IsHermitian)
    (ψ : (ι → F2) → ℂ) (b : F2) :
    ancBranch b (faultyPauliMeasCircuit L R *ᵥ joint ψ (ancKet fun _ => 0)) =
      (-1 : ℂ) ^ b.val • (toMatrix R *ᵥ (measProj (R * L) b *ᵥ ψ)) := by
  rw [faultyPauliMeasCircuit_mulVec hR, pauliMeasCircuit_mulVec, toMatrix_inl_mulVec_branch,
    toMatrix_Z_anc_mulVec_branch]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · ext x
    simp [show (1 : F2).val = 1 from rfl]


/-- **Figures 3.1 and 12.1b for `X^{⊗6}`.** Measuring `X^{⊗6}` with one ancilla, a bit flip of
the ancilla right after the first controlled-`X` leaves the error `X` on the other five data
qubits: a single fault produces a weight-five data error. -/
theorem faultyPauliMeasCircuit_ofX_six (ψ : (Fin 6 → F2) → ℂ) :
    faultyPauliMeasCircuit (X 0) (GenPauli.ofX ![0, 1, 1, 1, 1, 1]) *ᵥ
        joint ψ (ancKet fun _ => 0) =
      toMatrix (Z anc) *ᵥ (toMatrix (GenPauli.inl (GenPauli.ofX ![0, 1, 1, 1, 1, 1]) :
        Pauli (Fin 6 ⊕ Unit)) *ᵥ
        (pauliMeasCircuit (GenPauli.ofX 1) *ᵥ joint ψ (ancKet fun _ => 0))) ∧
    (GenPauli.ofX ![0, 1, 1, 1, 1, 1] : Pauli (Fin 6)).weight = 5 := by
  have h : (GenPauli.ofX ![0, 1, 1, 1, 1, 1] : Pauli (Fin 6)) * X 0 = GenPauli.ofX 1 := by
    decide
  refine ⟨?_, by decide⟩
  rw [← h]
  exact faultyPauliMeasCircuit_mulVec (by decide) ψ

end OneAncilla


/-! ### Parity measurement by CNOTs into ancillas (Figures 2.1 and 5.1) -/

section CNOT

/-- The controlled-NOT acts on states by the permutation of the basis that adds the control bit to
the target bit. -/
theorem cnot_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {c t : κ} (h : c ≠ t)
    (Φ : (κ → F2) → ℂ) (s : κ → F2) :
    (Clifford.cnot c t *ᵥ Φ) s = Φ (s + Pi.single t (s c)) := by
  have key : ∀ u : κ → F2, s = Function.update u t (u t + u c) ↔ u = s + Pi.single t (s c) := by
    intro u
    constructor
    · rintro rfl
      ext k
      by_cases hk : k = t
      · subst hk
        simp [Function.update_of_ne h, add_assoc, F2.add_self]
      · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
    · rintro rfl
      ext k
      by_cases hk : k = t
      · subst hk
        simp [Pi.single_eq_of_ne h, add_assoc, F2.add_self]
      · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (s + Pi.single t (s c))]
  · have hk := (key (s + Pi.single t (s c))).2 rfl
    simp only [Clifford.cnot, Matrix.of_apply]
    split_ifs
    rw [one_mul]
  · intro u _ hu
    have hk : ¬ s = Function.update u t (u t + u c) := fun h' => hu ((key u).1 h')
    simp only [Clifford.cnot, Matrix.of_apply]
    split_ifs
    rw [zero_mul]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The circuit of `CNOT` gates from the data qubit `p.1` to the ancilla qubit `p.2` for each
pair `p` of the list (Gottesman, Figures 2.1 and 5.1). -/
noncomputable def cnotList (l : List (ι × α)) : Matrix (ι ⊕ α → F2) (ι ⊕ α → F2) ℂ :=
  (l.map fun p => Clifford.cnot (Sum.inl p.1) (Sum.inr p.2)).prod

/-- The parity written into the ancilla `j` by the circuit `cnotList l` on the data `x`: the sum of
the data bits wired to `j`. -/
def parityMap (l : List (ι × α)) (x : ι → F2) : α → F2 :=
  fun j => (l.map fun p => if p.2 = j then x p.1 else 0).sum

omit [Fintype ι] [DecidableEq ι] [Fintype α] in
private theorem parityMap_cons (p : ι × α) (l : List (ι × α)) (x : ι → F2) :
    parityMap (p :: l) x = Pi.single p.2 (x p.1) + parityMap l x := by
  ext j
  simp only [parityMap, List.map_cons, List.sum_cons, Pi.add_apply]
  by_cases hj : p.2 = j
  · subst hj; simp
  · simp [hj]

/-- The circuit `cnotList l` adds to the ancillas the parities of the data. -/
theorem cnotList_mulVec_apply (l : List (ι × α)) (Φ : (ι ⊕ α → F2) → ℂ) (s : ι ⊕ α → F2) :
    (cnotList l *ᵥ Φ) s = Φ (s + Sum.elim (0 : ι → F2) (parityMap l (s ∘ Sum.inl))) := by
  induction l generalizing s with
  | nil =>
    have h0 : (Sum.elim (0 : ι → F2) (parityMap ([] : List (ι × α)) (s ∘ Sum.inl)) :
        ι ⊕ α → F2) = 0 := by
      ext k; cases k <;> simp [parityMap]
    rw [h0, add_zero]
    simp [cnotList]
  | cons p l ih =>
    rw [cnotList, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      cnot_mulVec_apply Sum.inl_ne_inr]
    change (cnotList l *ᵥ Φ) _ = _
    have hcomp : (s + Pi.single (Sum.inr p.2) (s (Sum.inl p.1))) ∘ Sum.inl = s ∘ Sum.inl := by
      ext i; simp
    rw [ih, hcomp]
    congr 1
    ext k
    cases k with
    | inl i => simp
    | inr j =>
      by_cases hj : p.2 = j
      · subst hj
        simp [parityMap_cons, add_assoc]
      · simp [parityMap_cons, Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_of_ne
          (fun h => hj (Sum.inr_injective h).symm)]

/-- The data state for the ancilla outcome `a`: the part of `ψ` on the data strings with
parities `a`. -/
def synFilter (l : List (ι × α)) (a : α → F2) (ψ : (ι → F2) → ℂ) : (ι → F2) → ℂ :=
  fun x => if parityMap l x = a then ψ x else 0

/-- **CNOTs into ancillas in `|0⟩` measure parities** (Gottesman, Figures 2.1 and 5.1): on
`|ψ⟩ ⊗ |0⟩` the circuit produces `∑_a |ψ_a⟩ ⊗ |a⟩`, where `ψ_a` is the part of `ψ` on the data
strings with parities `a`. -/
theorem cnotList_mulVec_joint (l : List (ι × α)) (ψ : (ι → F2) → ℂ) :
    cnotList l *ᵥ joint ψ (ancKet 0) = ∑ a, joint (synFilter l a ψ) (ancKet a) := by
  ext s
  rw [cnotList_mulVec_apply, Finset.sum_apply, Fintype.sum_eq_single (s ∘ Sum.inr)]
  · have h1 : (s + Sum.elim (0 : ι → F2) (parityMap l (s ∘ Sum.inl))) ∘ Sum.inl = s ∘ Sum.inl := by
      ext i; simp
    have h2 : (s + Sum.elim (0 : ι → F2) (parityMap l (s ∘ Sum.inl))) ∘ Sum.inr =
        s ∘ Sum.inr + parityMap l (s ∘ Sum.inl) := by
      ext j; simp
    have hiff : s ∘ Sum.inr + parityMap l (s ∘ Sum.inl) = 0 ↔
        parityMap l (s ∘ Sum.inl) = s ∘ Sum.inr := by
      constructor
      · intro h
        ext j
        exact (CharTwo.add_eq_zero.1 (congrFun h j)).symm
      · intro h
        ext j
        simp [h, F2.add_self]
    simp only [joint, ancKet, synFilter, h1, h2, hiff]
    split_ifs <;> simp
  · intro a ha
    simp [joint, ancKet, Ne.symm ha]

/-- The `Z`-type parity checks measured by `cnotList l`: the check of the ancilla `j` acts on the
data qubits wired to `j` (with multiplicity). -/
def parityCheck (l : List (ι × α)) (j : α) : Pauli ι :=
  GenPauli.ofZ fun i => ((l.count (i, j) : ℕ) : F2)

omit [Fintype α] in
theorem parityMap_eq_dotProduct (l : List (ι × α)) (x : ι → F2) (j : α) :
    parityMap l x j = (parityCheck l j).z ⬝ᵥ x := by
  induction l with
  | nil => simp [parityMap, parityCheck]
  | cons p l ih =>
    rw [parityMap_cons, Pi.add_apply, ih]
    simp only [parityCheck, GenPauli.ofZ_z, List.count_cons, Nat.cast_add, dotProduct,
      add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single p.1]
    · by_cases hj : p.2 = j
      · subst hj; simp
      · simp [hj, Prod.ext_iff]
    · intro i _ hi
      simp [Prod.ext_iff, Ne.symm hi]
    · intro habs
      exact absurd (Finset.mem_univ _) habs

omit [Fintype α] in
/-- The amplitudes of a state of the syndrome space `a'` of the parity checks vanish outside the
data strings with parities `a'`. -/
theorem parityMap_eq_of_mem_syndromeSpace {l : List (ι × α)} {a' : α → F2}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace (parityCheck l) a') {x : ι → F2}
    (hx : ψ x ≠ 0) : parityMap l x = a' := by
  ext j
  have h := congrFun (hψ j) x
  rw [toMatrix_mulVec_apply] at h
  simp only [parityCheck, GenPauli.ofZ_phase, GenPauli.ofZ_x, GenPauli.ofZ_z, add_zero,
    ZMod.val_zero, pow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at h
  have h' := mul_right_cancel₀ hx h
  rw [← phaseChar_toPhase, ← phaseChar_toPhase] at h'
  rw [parityMap_eq_dotProduct]
  exact F2.toPhase_injective (phaseChar_injective h')

/-- On a state with definite parities `a'` the outcome is `a'` with certainty and the data is not
disturbed. -/
theorem synFilter_of_mem_syndromeSpace {l : List (ι × α)} {a' : α → F2} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ syndromeSpace (parityCheck l) a') (a : α → F2) :
    synFilter l a ψ = if a = a' then ψ else 0 := by
  ext x
  by_cases hx : ψ x = 0
  · by_cases ha : a = a' <;> simp [synFilter, hx, ha]
  · rw [synFilter, parityMap_eq_of_mem_syndromeSpace hψ hx]
    by_cases ha : a = a'
    · simp [ha]
    · simp [ha, Ne.symm ha]

/-- **The parity circuit does not disturb a state of definite syndrome.** On `|ψ⟩ ⊗ |0⟩` with
`ψ` in the syndrome space `a'` of the parity checks, `cnotList l` writes `a'` into the ancillas
and leaves the data unchanged (Gottesman, Section 2.2.2 and Figure 5.1). -/
theorem cnotList_mulVec_joint_of_mem_syndromeSpace {l : List (ι × α)} {a' : α → F2}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace (parityCheck l) a') :
    cnotList l *ᵥ joint ψ (ancKet 0) = joint ψ (ancKet a') := by
  rw [cnotList_mulVec_joint, Fintype.sum_eq_single a']
  · simp only [synFilter_of_mem_syndromeSpace hψ, ↓reduceIte]
  · intro a ha
    simp only [synFilter_of_mem_syndromeSpace hψ, ha, ↓reduceIte, joint_zero_left]

/-- **Figure 5.1: one ancilla in `|0⟩` and `CNOT`s from the data measure the parity check
`Z^h`.** With a single ancilla the data state of the outcome `b` is `(1 + (-1)^b Z^h) ψ / 2`:
the Kraus operators of the circuit are the projectors of the measurement of `Z^h`, where `h` is
the parity check of the data qubits wired to the ancilla. -/
theorem synFilter_unit (l : List (ι × Unit)) (b : F2) (ψ : (ι → F2) → ℂ) :
    synFilter l (fun _ => b) ψ = measProj (parityCheck l ()) b *ᵥ ψ := by
  ext x
  rw [measProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    Pi.add_apply, toMatrix_mulVec_apply]
  have hp : parityMap l x = (fun _ => b) ↔ (parityCheck l ()).z ⬝ᵥ x = b := by
    rw [← parityMap_eq_dotProduct]
    exact ⟨fun h => congrFun h (), fun h => funext fun u => by cases u; exact h⟩
  simp only [synFilter, hp, signed, parityCheck, GenPauli.ofZ_x, GenPauli.ofZ_z,
    GenPauli.ofZ_phase, add_zero, zero_add, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one ((fun i => ((l.count (i, ()) : ℕ) : F2)) ⬝ᵥ x) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [h1, F2.toPhase, show (1 : F2).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      Complex.I_sq] <;> ring

end CNOT


/-! ### The three-qubit bit-flip code: encoder and syndrome circuit (Figure 2.1) -/

section BitFlip

open CSSCode

/-- The encoder of Figure 2.1: `CNOT` from qubit `0` to qubit `1`, then from qubit `0` to
qubit `2`. -/
def bitFlipEncoder : CliffordCircuit (Fin 3) :=
  [CliffordGate.CNOT 0 1 (by decide), CliffordGate.CNOT 0 2 (by decide)]

/-- The input `|ψ⟩ ⊗ |00⟩` of the encoder, for a one-qubit state `ψ`. -/
def encInput (ψ₁ : F2 → ℂ) : (Fin 3 → F2) → ℂ :=
  fun s => if s 1 = 0 ∧ s 2 = 0 then ψ₁ (s 0) else 0

private theorem fin3_eq (s : Fin 3 → F2) : s = ![s 0, s 1, s 2] := by
  ext i; fin_cases i <;> rfl

/-- **Figure 2.1, encoding.** The two `CNOT`s map `(α |0⟩ + β |1⟩) ⊗ |00⟩` to
`α |000⟩ + β |111⟩` (Gottesman, eq. (2.8) and Section 2.2.2). -/
theorem bitFlipEncoder_mulVec (ψ₁ : F2 → ℂ) :
    CliffordCircuit.toMatrix bitFlipEncoder *ᵥ encInput ψ₁ =
      ψ₁ 0 • basisVec 0 + ψ₁ 1 • basisVec 1 := by
  ext s
  simp only [bitFlipEncoder, CliffordCircuit.toMatrix, CliffordGate.toMatrix, Matrix.one_mul,
    ← Matrix.mulVec_mulVec]
  rw [cnot_mulVec_apply (by decide), cnot_mulVec_apply (by decide)]
  have h1 : (Pi.single (1 : Fin 3) (1 : F2) : Fin 3 → F2) = ![0, 1, 0] := by decide
  have h2 : (Pi.single (2 : Fin 3) (1 : F2) : Fin 3 → F2) = ![0, 0, 1] := by decide
  rw [fin3_eq s]
  generalize s 0 = a
  generalize s 1 = b
  generalize s 2 = c
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [encInput, basisVec, h1, h2, funext_iff, Fin.forall_fin_succ,
      show (1 : F2) + 1 = 0 from rfl]

/-- The encoded state lies in the code space of the bit-flip code. -/
theorem bitFlipEncoder_mulVec_mem_codeSpace (ψ₁ : F2 → ℂ) :
    CliffordCircuit.toMatrix bitFlipEncoder *ᵥ encInput ψ₁ ∈ BitFlip3.code.codeSpace := by
  rw [bitFlipEncoder_mulVec]
  exact add_mem (Submodule.smul_mem _ _ (BitFlip3.basisVec_mem_codeSpace_iff.2 (Or.inl rfl)))
    (Submodule.smul_mem _ _ (BitFlip3.basisVec_mem_codeSpace_iff.2 (Or.inr rfl)))

/-- Every codeword of the bit-flip code is the encoding of a one-qubit state. -/
theorem exists_encInput_of_mem_codeSpace {φ : (Fin 3 → F2) → ℂ}
    (hφ : φ ∈ BitFlip3.code.codeSpace) :
    ∃ ψ₁ : F2 → ℂ, CliffordCircuit.toMatrix bitFlipEncoder *ᵥ encInput ψ₁ = φ := by
  have himage : (basisVec '' (Repetition3.code : Set (Fin 3 → F2))) =
      {basisVec 0, basisVec 1} := by
    ext v
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x = 0 ∨ x = 1 := by
        rw [Repetition3.code, LinearCode.mem_ofCheck] at hx
        revert x
        decide
      rcases hx' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, Submodule.zero_mem _, rfl⟩
      · refine ⟨1, ?_, rfl⟩
        rw [Repetition3.code, LinearCode.mem_ofCheck]
        decide
  rw [BitFlip3.code, BitFlip3.css, ← span_basisVec_eq_codeSpace_zType, himage,
    Submodule.mem_span_pair] at hφ
  obtain ⟨a, b, rfl⟩ := hφ
  refine ⟨fun c => if c = 0 then a else b, ?_⟩
  rw [bitFlipEncoder_mulVec]
  simp

/-- The encoder on Pauli operators: it maps the ancilla checks `Z₁`, `Z₂` to the stabilizer
generators `Z₀Z₁`, `Z₀Z₂` and the Paulis of the input qubit to the logical operators
`X̄ = X₀X₁X₂` and `Z̄ = Z₀` of `BitFlip3`. -/
theorem bitFlipEncoder_apply :
    bitFlipEncoder.apply (Z 1) = Z 0 * Z 1 ∧ bitFlipEncoder.apply (Z 2) = Z 0 * Z 2 ∧
      bitFlipEncoder.apply (X 0) = BitFlip3.logicalX ∧
      bitFlipEncoder.apply (Z 0) = BitFlip3.logicalZ := by
  decide

/-- The wiring of the syndrome circuit of Figure 2.1: data qubits `0, 1` into ancilla `0` and
data qubits `1, 2` into ancilla `1`. -/
def bitFlipWiring : List (Fin 3 × Fin 2) := [(0, 0), (1, 0), (1, 1), (2, 1)]

/-- The ancillas of Figure 2.1 measure the checks `Z₀Z₁` and `Z₁Z₂` of the bit-flip code. -/
theorem parityCheck_bitFlipWiring : parityCheck bitFlipWiring =
    fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3)) := by
  funext j
  fin_cases j <;> decide

/-- **Figure 2.1, syndrome measurement.** For a codeword `ψ` of the bit-flip code and any Pauli
error `E`, the circuit writes the syndrome of `E` into the two ancillas and leaves the corrupted
state `E ψ` unchanged: the measurement learns the error without learning (or disturbing) the
encoded state (Gottesman, Section 2.2.2). -/
theorem cnotList_bitFlipWiring_mulVec {ψ : (Fin 3 → F2) → ℂ}
    (hψ : ψ ∈ BitFlip3.code.codeSpace) (E : Pauli (Fin 3)) :
    cnotList bitFlipWiring *ᵥ joint (toMatrix E *ᵥ ψ) (ancKet 0) =
      joint (toMatrix E *ᵥ ψ)
        (ancKet (syndrome (fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3))) E)) := by
  refine cnotList_mulVec_joint_of_mem_syndromeSpace ?_
  rw [parityCheck_bitFlipWiring]
  have h0 : ψ ∈ syndromeSpace
      (fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3))) 0 := by
    rw [syndromeSpace_zero]
    rintro _ ⟨j, rfl⟩
    exact hψ _ (BitFlip3.ofZ_checkVec_mem j)
  simpa using toMatrix_mulVec_mem_syndromeSpace E h0

/-- The syndrome table of Section 2.2.2: no error gives `00`, and the bit flips `X₀`, `X₁`, `X₂`
give `10`, `11`, `01`. -/
theorem bitFlip_syndrome_table :
    syndrome (fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3))) 1 = ![0, 0] ∧
    syndrome (fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3))) (X 0) = ![1, 0] ∧
    syndrome (fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3))) (X 1) = ![1, 1] ∧
    syndrome (fun j => (GenPauli.ofZ (BitFlip3.checkVec j) : Pauli (Fin 3))) (X 2) = ![0, 1] := by
  decide

end BitFlip


/-! ### Syndrome measurement discretizes a coherent rotation (eqs. (2.21)–(2.24)) -/

section Discretization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Eq. (2.21).** The rotation `R_θ` on qubit `i` is `cos θ · I - i sin θ · Z_i`. -/
theorem rot_eq_cos_smul_sub_sin_smul (θ : ℝ) (i : ι) :
    Clifford.rot θ i =
      (Real.cos θ : ℂ) • (1 : Matrix (ι → F2) (ι → F2) ℂ) -
        (Complex.I * Real.sin θ) • toMatrix (Z i) := by
  ext t s
  have hexp : ∀ a : F2, Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) =
      Real.cos θ - Complex.I * Real.sin θ * (-1) ^ a.val := by
    intro a
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · rw [show ((-1 : ℂ) ^ ((0 : F2).val + 1) * θ * Complex.I) = (-θ : ℂ) * Complex.I by
        simp [show (0 : F2).val = 0 from rfl], Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [show (0 : F2).val = 0 from rfl]
      ring
    · rw [show ((-1 : ℂ) ^ ((1 : F2).val + 1) * θ * Complex.I) = (θ : ℂ) * Complex.I by
        simp [show (1 : F2).val = 1 from rfl], Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      simp [show (1 : F2).val = 1 from rfl]
      ring
  rw [Clifford.rot, onSite_apply', Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    toMatrix_Z_apply, Matrix.one_apply]
  by_cases hts : t = s
  · subst hts
    simp [Qubit.rot, hexp]
  · simp only [hts, ↓reduceIte, smul_zero, sub_zero]
    split_ifs with h
    · have hi : t i ≠ s i := fun hi => hts ((eq_iff' i t s).2 ⟨h, hi⟩)
      simp [Qubit.rot, Matrix.diagonal_apply_ne _ hi]
    · rfl

/-- On a state of the syndrome space `s'`, the measurement of `M j` gives the outcome `s' j`
with certainty. -/
theorem measProj_mulVec_of_mem_syndromeSpace {κ : Type*} {M : κ → Pauli ι} {s' : κ → F2}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace M s') (j : κ) (b : F2) :
    measProj (M j) b *ᵥ ψ = if b = s' j then ψ else 0 := by
  have hj := hψ j
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [measProj_zero_eq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hj]
    rcases F2.eq_zero_or_eq_one (s' j) with h | h <;> rw [h]
    · ext x; simp; ring
    · ext x; simp [show (1 : F2).val = 1 from rfl]
  · rw [measProj_one_eq, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hj]
    rcases F2.eq_zero_or_eq_one (s' j) with h | h <;> rw [h]
    · ext x; simp
    · ext x; simp [show (1 : F2).val = 1 from rfl]; ring

/-- The projector of the syndrome `s` of a family of `r` Pauli operators: the product of the
projectors of the outcomes `s j` of the measurements of the operators `M j`. -/
noncomputable def synProj {r : ℕ} (M : Fin r → Pauli ι) (s : Fin r → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  (List.ofFn fun j => measProj (M j) (s j)).prod

/-- On a state of the syndrome space `s'` the syndrome measurement gives `s'` with certainty
and leaves the state unchanged. -/
theorem synProj_mulVec_of_mem_syndromeSpace {r : ℕ} {M : Fin r → Pauli ι} {s' : Fin r → F2}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ syndromeSpace M s') (s : Fin r → F2) :
    synProj M s *ᵥ ψ = if s = s' then ψ else 0 := by
  induction r with
  | zero =>
    have hs : s = s' := Subsingleton.elim _ _
    simp [synProj, hs]
  | succ r ih =>
    have hψ' : ψ ∈ syndromeSpace (fun j : Fin r => M j.succ) (fun j => s' j.succ) :=
      fun j => hψ j.succ
    have hiff : s = s' ↔ s 0 = s' 0 ∧ (fun j : Fin r => s j.succ) = fun j => s' j.succ := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, hs⟩
        ext j
        refine Fin.cases h0 (fun k => congrFun hs k) j
    rw [synProj, List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    change measProj (M 0) (s 0) *ᵥ (synProj (fun j : Fin r => M j.succ)
      (fun j => s j.succ) *ᵥ ψ) = _
    rw [ih hψ' (fun j => s j.succ)]
    by_cases hs : (fun j : Fin r => s j.succ) = fun j => s' j.succ
    · simp only [hs, ↓reduceIte, measProj_mulVec_of_mem_syndromeSpace hψ 0]
      by_cases h0 : s 0 = s' 0
      · have hss : s = s' := hiff.2 ⟨h0, hs⟩
        simp [hss]
      · have hss : s ≠ s' := fun h => h0 (hiff.1 h).1
        simp [h0, hss]
    · have hss : s ≠ s' := fun h => hs (hiff.1 h).2
      simp [hs, hss]

/-- The ideal syndrome extraction into an ancilla register: `ψ ↦ ∑_s Π_s ψ ⊗ |s⟩`, the state
the error-correction circuit produces before the ancillas are measured (Gottesman, eq. (2.22)).
`cnotList_mulVec_joint` is this map for `Z`-type checks. -/
noncomputable def extract {r : ℕ} (M : Fin r → Pauli ι) (ψ : (ι → F2) → ℂ) :
    (ι ⊕ Fin r → F2) → ℂ :=
  ∑ s, joint (synProj M s *ᵥ ψ) (ancKet s)

variable {S : StabCode ι} {r : ℕ} {M : Fin r → Pauli ι}

/-- The rotated codeword, measured: the syndrome `0` keeps `cos θ ψ`, the syndrome of `Z_i`
keeps `-i sin θ Z_i ψ`, every other syndrome has amplitude zero. -/
theorem synProj_mulVec_rot (hM : S.IsGeneratedBy M) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) (θ : ℝ) (i : ι) (s : Fin r → F2) :
    synProj M s *ᵥ (Clifford.rot θ i *ᵥ ψ) =
      (if s = 0 then (Real.cos θ : ℂ) • ψ else 0) -
        (if s = syndrome M (Z i) then (Complex.I * Real.sin θ) • (toMatrix (Z i) *ᵥ ψ)
          else 0) := by
  have h0 : ψ ∈ syndromeSpace M 0 := by rwa [hM.syndromeSpace_zero]
  have hZ : toMatrix (Z i) *ᵥ ψ ∈ syndromeSpace M (syndrome M (Z i)) := by
    simpa using toMatrix_mulVec_mem_syndromeSpace (Z i) h0
  rw [rot_eq_cos_smul_sub_sin_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    synProj_mulVec_of_mem_syndromeSpace h0, synProj_mulVec_of_mem_syndromeSpace hZ]
  split_ifs <;> simp

/-- **Eq. (2.22).** Syndrome extraction entangles the rotated codeword with the ancillas as
`cos θ |ψ⟩|I⟩_syn - i sin θ Z_i|ψ⟩|Z_i⟩_syn`. -/
theorem extract_rot (hM : S.IsGeneratedBy M) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (θ : ℝ) (i : ι) :
    extract M (Clifford.rot θ i *ᵥ ψ) =
      (Real.cos θ : ℂ) • joint ψ (ancKet 0) -
        (Complex.I * Real.sin θ) • joint (toMatrix (Z i) *ᵥ ψ) (ancKet (syndrome M (Z i))) := by
  simp only [extract, synProj_mulVec_rot hM hψ, joint_sub_left, Finset.sum_sub_distrib]
  congr 1
  · rw [Fintype.sum_eq_single 0 (fun s hs => by simp [hs, joint_zero_left])]
    simp [joint_smul_left]
  · rw [Fintype.sum_eq_single (syndrome M (Z i)) (fun s hs => by simp [hs, joint_zero_left])]
    simp [joint_smul_left]

private theorem star_smul_dotProduct_smul (c : ℂ) (v : (ι → F2) → ℂ) :
    star (c • v) ⬝ᵥ (c • v) = (star c * c) * (star v ⬝ᵥ v) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **Eqs. (2.23)–(2.24).** If `Z_i` has a nonzero syndrome, the syndrome measurement of the
rotated codeword gives the syndrome `0` with probability `cos² θ`, leaving `ψ`, and the
syndrome of `Z_i` with probability `sin² θ`, leaving `Z_i ψ` up to a phase; no other syndrome
occurs. The probabilities do not depend on the codeword: the coherent rotation has become a
`Z_i` error with probability `sin² θ` (Gottesman, Section 2.4.1). -/
theorem syndrome_measurement_rot (hM : S.IsGeneratedBy M) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.codeSpace) (θ : ℝ) (i : ι) (hσ : syndrome M (Z i) ≠ 0) :
    synProj M 0 *ᵥ (Clifford.rot θ i *ᵥ ψ) = (Real.cos θ : ℂ) • ψ ∧
    synProj M (syndrome M (Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ) =
      (-(Complex.I * Real.sin θ)) • (toMatrix (Z i) *ᵥ ψ) ∧
    (∀ s, s ≠ 0 → s ≠ syndrome M (Z i) → synProj M s *ᵥ (Clifford.rot θ i *ᵥ ψ) = 0) ∧
    star (synProj M 0 *ᵥ (Clifford.rot θ i *ᵥ ψ)) ⬝ᵥ
        (synProj M 0 *ᵥ (Clifford.rot θ i *ᵥ ψ)) =
      ((Real.cos θ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) ∧
    star (synProj M (syndrome M (Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ)) ⬝ᵥ
        (synProj M (syndrome M (Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ)) =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ ψ) := by
  have h0 : synProj M 0 *ᵥ (Clifford.rot θ i *ᵥ ψ) = (Real.cos θ : ℂ) • ψ := by
    rw [synProj_mulVec_rot hM hψ]
    simp [Ne.symm hσ]
  have h1 : synProj M (syndrome M (Z i)) *ᵥ (Clifford.rot θ i *ᵥ ψ) =
      (-(Complex.I * Real.sin θ)) • (toMatrix (Z i) *ᵥ ψ) := by
    rw [synProj_mulVec_rot hM hψ]
    simp [hσ]
  refine ⟨h0, h1, fun s hs0 hs1 => ?_, ?_, ?_⟩
  · rw [synProj_mulVec_rot hM hψ]
    simp [hs0, hs1]
  · rw [h0, star_smul_dotProduct_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  · rw [h1, star_smul_dotProduct_smul, Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (Unitary.star_mul_self_of_mem (toMatrix_mem_unitaryGroup _))]
    congr 1
    rw [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The part of `ψ` with parities `a` lies in the syndrome space `a` of the parity checks. -/
theorem synFilter_mem_syndromeSpace {α : Type*} [Fintype α] [DecidableEq α]
    (l : List (ι × α)) (a : α → F2) (ψ : (ι → F2) → ℂ) :
    synFilter l a ψ ∈ syndromeSpace (parityCheck l) a := by
  intro j
  ext x
  rw [toMatrix_mulVec_apply]
  simp only [parityCheck, GenPauli.ofZ_phase, GenPauli.ofZ_x, GenPauli.ofZ_z, add_zero,
    ZMod.val_zero, pow_zero, one_mul, Pi.smul_apply, smul_eq_mul, synFilter]
  split_ifs with h
  · have hj := congrFun h j
    rw [parityMap_eq_dotProduct] at hj
    simp only [parityCheck, GenPauli.ofZ_z] at hj
    rw [hj]
  · rw [mul_zero, mul_zero]

/-- **The CNOT circuit is the ideal syndrome extraction of its parity checks**: on
`|ψ⟩ ⊗ |0…0⟩`, `cnotList l` produces `extract (parityCheck l) ψ` (Gottesman, Figures 2.1 and 5.1
and eq. (2.22)). -/
theorem cnotList_mulVec_joint_eq_extract {r : ℕ} (l : List (ι × Fin r)) (ψ : (ι → F2) → ℂ) :
    cnotList l *ᵥ joint ψ (ancKet 0) = extract (parityCheck l) ψ := by
  have hsum : ψ = ∑ a', synFilter l a' ψ := by
    ext x
    simp [synFilter, Finset.sum_apply]
  have hproj : ∀ a, synProj (parityCheck l) a *ᵥ ψ = synFilter l a ψ := by
    intro a
    conv_lhs => rw [hsum]
    rw [Matrix.mulVec_sum]
    simp only [synProj_mulVec_of_mem_syndromeSpace (synFilter_mem_syndromeSpace l _ ψ)]
    rw [Finset.sum_ite_eq]
    simp
  rw [cnotList_mulVec_joint, extract]
  simp only [hproj]

end Discretization

end AncillaMeas
