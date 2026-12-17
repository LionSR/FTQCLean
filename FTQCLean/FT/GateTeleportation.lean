/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Clifford.Matrix.Stabilizer
import Mathlib.Data.Finset.NoncommProd

/-!
# Magic-state gate teleportation for the Clifford hierarchy

Gottesman and Chuang (1999) showed that universal quantum computation can be realized using only
Clifford operations, Pauli measurements, and offline-prepared resource ("magic") states: a gate `U`
from the third level `C_3` of the Clifford hierarchy is applied to an arbitrary unknown input state
`|ψ⟩` by coupling `|ψ⟩` to the magic state `|U⟩ = U |+⟩^{⊗ n}` via transversal `CNOT` gates,
measuring the ancilla qubits in the computational (`Z`) basis to obtain a classical bitstring `b`,
and applying an adaptive Clifford correction `C_b` to the data register.

More generally, for any diagonal unitary `U = diag(u)` on a finite register `ι` (with `n = |ι|`
qubits), coupling `|ψ⟩ ⊗ U |+⟩^{⊗ n}` by the transversal CNOT from data to ancilla and projecting
the ancilla register onto the `Z`-basis outcome `b : ι → F2` leaves the data register in the state
`u(x + b) ψ(x)` (times `2^{-n/2}`), with every outcome `b` occurring with uniform probability
`2^{-n}` independent of `ψ`. Applying the diagonal group-commutator correction
`C_b = U X^b U† X^b` to the data register restores `U |ψ⟩` deterministically with zero global
phase. By the commutator characterization of the Clifford hierarchy
(`Clifford.mem_hierarchy_succ_iff_commutator`), whenever `U ∈ C_{k+1}` the adaptive correction
`C_b` belongs to `C_k`; in particular, for any diagonal gate `U ∈ C_3`, every adaptive correction
`C_b` is a Clifford unitary (`C_b ∈ C_2 = Clifford`).

We formalize this general diagonal gate-teleportation theorem and then specialize it to the two
canonical non-Clifford gates of universal fault-tolerant quantum computation:

1. **Single-qubit `T = R_{π/8}` gate teleportation** (Gottesman, Sections 13.1–13.2):
   starting from `|ψ⟩ ⊗ |T⟩` with `|T⟩ = R_{π/8} |+⟩`, applying `CNOT_{0→1}`, measuring qubit `1`
   in the `Z` basis with outcome `b : F2`, and conditionally applying the Clifford phase gate
   `R_{π/4}` on qubit `0` when `b = 1` deterministically produces `(1/√2) (R_{π/8} |ψ⟩) ⊗ |b⟩`,
   with each outcome occurring with probability `1/2`.
2. **Three-qubit `CCZ` gate teleportation** (Gottesman–Chuang 1999; Gottesman, Chapter 13;
   Bluvstein et al. 2023/2025): starting from `|ψ⟩ ⊗ |CCZ⟩` on `Bool × Fin 3` with
   `|CCZ⟩ = CCZ |+⟩^{⊗ 3}`, applying transversal `CNOT` from data to ancilla, measuring the three
   ancilla qubits in the `Z` basis with outcome `b : Fin 3 → F2`, and applying the adaptive Clifford
   circuit `cczCorr b` composed exclusively of `CZ` and `Z` gates on the data qubits produces
   `((1/√8) (-1)^{b₀ b₁ b₂}) (CCZ |ψ⟩) ⊗ |b⟩`, with each of the `8` outcomes occurring with
   probability `1/8`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapter 13 (Sections 13.1–13.3); D. Gottesman and I. L. Chuang, *Demonstrating the
viability of universal quantum computation using teleportation and single-qubit operations*,
Nature 402 (1999), 390–393 (`quant-ph/9908010`).

## Main definitions

* `GateTeleportation.ketZero`, `GateTeleportation.ketOne`, `GateTeleportation.ketPlus`,
  `GateTeleportation.magicStateT`: single-qubit basis, `|+⟩`, and magic state `|T⟩ = R_{π/8}|+⟩`.
* `GateTeleportation.tensorVec`, `GateTeleportation.tensorBlock`: two-qubit and two-block product
  state embeddings.
* `GateTeleportation.plusState`, `GateTeleportation.magicState`: `|+⟩^{⊗ n}` and `U |+⟩^{⊗ n}` on
  an arbitrary finite register `ι`.
* `GateTeleportation.blockCNOT`, `GateTeleportation.ancProj`, `GateTeleportation.onData`,
  `GateTeleportation.diagCorr`: transversal CNOT, ancilla `Z`-measurement projector, data-register
  operator placement, and the commutator correction `U X^b U† X^b`.
* `GateTeleportation.tGateCorr`: adaptive Clifford correction for `T`-gate teleportation.
* `GateTeleportation.plusState3`, `GateTeleportation.magicStateCCZ`, `GateTeleportation.cnot3`,
  `GateTeleportation.ancProj3`, `GateTeleportation.cczCorr`: three-qubit `CCZ` teleportation
  magic state, transversal CNOT, ancilla projector, and explicit `CZ`/`Z` Clifford correction.

## Main statements

* `GateTeleportation.star_magicStateT_dotProduct`, `GateTeleportation.star_magicState_dotProduct`,
  `GateTeleportation.star_magicStateCCZ_dotProduct`: normalization of magic states.
* `GateTeleportation.diagCorr_mem_hierarchy`, `GateTeleportation.diagCorr_mem_clifford`,
  `GateTeleportation.onData_diagCorr_mem_clifford`: `U ∈ C_{k+1} → C_b ∈ C_k` and
  `U ∈ C_3 → C_b ∈ Clifford`.
* `GateTeleportation.diag_gate_teleportation`, `GateTeleportation.diag_gate_teleportation_prob`:
  exact gate teleportation and uniform `2^{-n}` outcome probability for any diagonal unitary.
* `GateTeleportation.tGateCorr_mem_clifford`, `GateTeleportation.tGate_teleportation`,
  `GateTeleportation.tGate_teleportation_prob`: exact `T`-gate teleportation with Clifford
  correction and outcome probability `1/2`.
* `GateTeleportation.cczCorr_mem_clifford`, `GateTeleportation.ccz_teleportation`,
  `GateTeleportation.ccz_teleportation_prob`: exact `CCZ`-gate teleportation with explicit
  `CZ`/`Z` Clifford correction and outcome probability `1/8`.
-/

open Finset Matrix

namespace GateTeleportation

/-! ### Computational, `|+⟩`, and magic states -/

private theorem sum_F2 (f : F2 → ℂ) : ∑ x : F2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem star_single_one_dotProduct {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ Pi.single a (1 : ℂ) = 1 := by
  rw [← Pi.single_star, star_one, single_one_dotProduct, Pi.single_eq_same]

/-- The single-qubit computational basis state `|0⟩`. -/
def ketZero : F2 → ℂ := Pi.single 0 1

/-- The single-qubit computational basis state `|1⟩`. -/
def ketOne : F2 → ℂ := Pi.single 1 1

/-- The single-qubit Hadamard state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : F2 → ℂ := fun _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-- The single-qubit `T`-gate magic state `|T⟩ = R_{π/8} |+⟩` (Gottesman, Section 13.1). -/
noncomputable def magicStateT : F2 → ℂ := Qubit.rot (Real.pi / 8) *ᵥ ketPlus

private theorem star_inv_sqrt_mul_self {r : ℝ} (hr : 0 ≤ r) :
    star (((Real.sqrt r : ℝ) : ℂ)⁻¹) * ((Real.sqrt r : ℝ) : ℂ)⁻¹ = (r : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hr]

private theorem qubit_rot_mem_unitaryGroup (θ : ℝ) :
    Qubit.rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Qubit.rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- `|0⟩` has unit squared norm. -/
theorem star_ketZero_dotProduct : star ketZero ⬝ᵥ ketZero = 1 :=
  star_single_one_dotProduct (0 : F2)

/-- `|1⟩` has unit squared norm. -/
theorem star_ketOne_dotProduct : star ketOne ⬝ᵥ ketOne = 1 :=
  star_single_one_dotProduct (1 : F2)

/-- `|+⟩` has unit squared norm. -/
theorem star_ketPlus_dotProduct : star ketPlus ⬝ᵥ ketPlus = 1 := by
  rw [dotProduct, sum_F2]
  simp only [Pi.star_apply, ketPlus, star_inv_sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Applying the Hadamard gate to `|0⟩` prepares `|+⟩`. -/
theorem hadamard_mulVec_ketZero : Qubit.hadamard *ᵥ ketZero = ketPlus := by
  ext a
  simp only [ketZero, ketPlus, Matrix.mulVec_single_one, Matrix.col_apply, Qubit.hadamard,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, show (0 : F2).val = 0 from rfl, mul_zero,
    pow_zero, mul_one]

/-- The `T`-gate magic state `|T⟩ = R_{π/8} |+⟩` is normalized. -/
theorem star_magicStateT_dotProduct : star magicStateT ⬝ᵥ magicStateT = 1 := by
  rw [magicStateT,
    Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (Unitary.star_mul_self_of_mem (qubit_rot_mem_unitaryGroup (Real.pi / 8))),
    star_ketPlus_dotProduct]

/-- Explicit amplitudes of the magic state `|T⟩`. -/
theorem magicStateT_apply (a : F2) :
    magicStateT a =
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (Real.pi / 8 : ℝ) * Complex.I) *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [magicStateT, Qubit.rot, ketPlus, Matrix.mulVec_diagonal]

/-- Product of two single-qubit state vectors as a 2-qubit state vector on `Fin 2 → F2`. -/
def tensorVec (ψ φ : F2 → ℂ) : (Fin 2 → F2) → ℂ :=
  fun s => ψ (s 0) * φ (s 1)

/-- Inner product of two 2-qubit product states factors into the product of inner products. -/
theorem star_tensorVec_dotProduct (ψ₁ φ₁ ψ₂ φ₂ : F2 → ℂ) :
    star (tensorVec ψ₁ φ₁) ⬝ᵥ tensorVec ψ₂ φ₂ = (star ψ₁ ⬝ᵥ ψ₂) * (star φ₁ ⬝ᵥ φ₂) := by
  let e : (Fin 2 → F2) ≃ F2 × F2 :=
    { toFun := fun s => (s 0, s 1)
      invFun := fun p => Fin.cons p.1 (Fin.cons p.2 finZeroElim)
      left_inv := fun s => by ext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  calc star (tensorVec ψ₁ φ₁) ⬝ᵥ tensorVec ψ₂ φ₂
      = ∑ s : Fin 2 → F2, (star (ψ₁ (s 0)) * ψ₂ (s 0)) * (star (φ₁ (s 1)) * φ₂ (s 1)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Pi.star_apply, tensorVec, star_mul']
          ring
    _ = ∑ p : F2 × F2, (star (ψ₁ p.1) * ψ₂ p.1) * (star (φ₁ p.2) * φ₂ p.2) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ x : F2, ∑ y : F2, (star (ψ₁ x) * ψ₂ x) * (star (φ₁ y) * φ₂ y) :=
          Fintype.sum_prod_type _
    _ = (star ψ₁ ⬝ᵥ ψ₂) * (star φ₁ ⬝ᵥ φ₂) := by
          rw [← Finset.sum_mul_sum]
          rfl

/-- Product of two `ι`-qubit state vectors on the two-block register `Bool × ι`, placing `ψ` on
the data block (`false`) and `φ` on the ancilla block (`true`). -/
def tensorBlock {ι : Type*} (ψ φ : (ι → F2) → ℂ) : (Bool × ι → F2) → ℂ :=
  fun s => ψ (fun i => s (false, i)) * φ (fun i => s (true, i))

private def blockEquiv (ι : Type*) : (Bool × ι → F2) ≃ (ι → F2) × (ι → F2) where
  toFun s := (fun i => s (false, i), fun i => s (true, i))
  invFun p q := if q.1 then p.2 q.2 else p.1 q.2
  left_inv s := by ext ⟨b, i⟩; cases b <;> rfl
  right_inv p := by ext <;> rfl

/-- Inner product of two two-block product states factors into the product of block inner
products. -/
theorem star_tensorBlock_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ₁ φ₁ ψ₂ φ₂ : (ι → F2) → ℂ) :
    star (tensorBlock ψ₁ φ₁) ⬝ᵥ tensorBlock ψ₂ φ₂ = (star ψ₁ ⬝ᵥ ψ₂) * (star φ₁ ⬝ᵥ φ₂) := by
  calc star (tensorBlock ψ₁ φ₁) ⬝ᵥ tensorBlock ψ₂ φ₂
      = ∑ s : Bool × ι → F2,
          (star (ψ₁ (fun i => s (false, i))) * ψ₂ (fun i => s (false, i))) *
            (star (φ₁ (fun i => s (true, i))) * φ₂ (fun i => s (true, i))) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [Pi.star_apply, tensorBlock, star_mul']
          ring
    _ = ∑ p : (ι → F2) × (ι → F2),
          (star (ψ₁ p.1) * ψ₂ p.1) * (star (φ₁ p.2) * φ₂ p.2) :=
          Fintype.sum_equiv (blockEquiv ι) _ _ fun _ => rfl
    _ = ∑ x : ι → F2, ∑ y : ι → F2,
          (star (ψ₁ x) * ψ₂ x) * (star (φ₁ y) * φ₂ y) :=
          Fintype.sum_prod_type _
    _ = (star ψ₁ ⬝ᵥ ψ₂) * (star φ₁ ⬝ᵥ φ₂) := by
          rw [← Finset.sum_mul_sum]
          rfl

/-- The uniform superposition state `|+⟩^{⊗ n}` on the qubit register `ι`. -/
noncomputable def plusState (ι : Type*) [Fintype ι] : (ι → F2) → ℂ :=
  fun _ => ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹

/-- `|+⟩^{⊗ n}` has unit squared norm. -/
theorem star_plusState_dotProduct (ι : Type*) [Fintype ι] [DecidableEq ι] :
    star (plusState ι) ⬝ᵥ plusState ι = 1 := by
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι := by positivity
  have hne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [dotProduct, Pi.star_apply, plusState, star_inv_sqrt_mul_self hnonneg,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hne

/-- The magic state `|U⟩ = U |+⟩^{⊗ n}` associated with an `ι`-qubit operator `U`
(Gottesman–Chuang 1999; Gottesman, Section 13.2). -/
noncomputable def magicState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix (ι → F2) (ι → F2) ℂ) : (ι → F2) → ℂ :=
  U *ᵥ plusState ι

/-- For any unitary `U`, the magic state `U |+⟩^{⊗ n}` has unit squared norm. -/
theorem star_magicState_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix (ι → F2) (ι → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) :
    star (magicState U) ⬝ᵥ magicState U = 1 := by
  rw [magicState,
    Matrix.star_mulVec_dotProduct_mulVec_of_isometry (Unitary.star_mul_self_of_mem hU),
    star_plusState_dotProduct]

/-! ### General diagonal Clifford-hierarchy gate teleportation -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The single-qubit `Z`-measurement projector `Pauli.measProj (Pauli.Z j) b` is the diagonal
projection onto computational basis states with bit `b` at site `j`. -/
theorem measProj_Z_eq_diagonal (j : ι) (b : F2) :
    Pauli.measProj (Pauli.Z j) b = Matrix.diagonal fun s : ι → F2 => if s j = b then 1 else 0 := by
  ext t s
  rw [Pauli.measProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hts : t = s
  · subst hts
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · rw [Pauli.signed_zero, Pauli.toMatrix_Z_apply]
      rcases F2.eq_zero_or_eq_one (t j) with ht | ht
      · simp [ht]; norm_num
      · simp [ht, show (1 : F2).val = 1 from rfl]
    · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_apply, Pauli.toMatrix_Z_apply]
      rcases F2.eq_zero_or_eq_one (t j) with ht | ht
      · simp [ht]
      · simp [ht, show (1 : F2).val = 1 from rfl]; norm_num
  · rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp [hts, Pauli.toMatrix_Z_apply]
    · simp [hts, Pauli.toMatrix_neg, Pauli.toMatrix_Z_apply]

/-- The controlled-NOT gate on distinct qubits belongs to the Clifford group. -/
theorem cnot_mem_clifford {c t : ι} (h : c ≠ t) :
    (⟨Clifford.cnot c t, Clifford.cnot_mem_unitaryGroup h⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      Clifford ι :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq (Clifford.cnot_mem_unitaryGroup h)
    (PauliAut.cnot c t h) (Clifford.cnot_mul_toMatrix c t h)).1

/-- Action of `Clifford.cnot c t` on a state vector: it adds the control bit `s c` to the target
bit `s t`. -/
theorem cnot_mulVec_apply {c t : ι} (h : c ≠ t) (v : (ι → F2) → ℂ) (s : ι → F2) :
    (Clifford.cnot c t *ᵥ v) s = v (Function.update s t (s t + s c)) := by
  have hinvol : ∀ u : ι → F2,
      s = Function.update u t (u t + u c) ↔ u = Function.update s t (s t + s c) := by
    have step : ∀ a b : ι → F2, a = Function.update b t (b t + b c) →
        b = Function.update a t (a t + a c) := by
      intro a b hab
      ext i
      by_cases hi : i = t
      · subst hi
        have hat := congrFun hab i
        have hac := congrFun hab c
        simp only [Function.update_self] at hat
        simp only [Function.update_of_ne h] at hac
        rw [Function.update_self, hat, hac, add_assoc, F2.add_self, add_zero]
      · have hai := congrFun hab i
        simp only [Function.update_of_ne hi] at hai
        rw [Function.update_of_ne hi, hai]
    intro u
    exact ⟨step s u, step u s⟩
  simp only [Matrix.mulVec, dotProduct, Clifford.cnot, Matrix.of_apply, hinvol, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem pairwise_commute_cnot_block :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (Clifford.cnot (false, i) (true, i)) (Clifford.cnot (false, j) (true, j)) := by
  intro i _ j _ hij
  change Clifford.cnot (false, i) (true, i) * Clifford.cnot (false, j) (true, j) =
    Clifford.cnot (false, j) (true, j) * Clifford.cnot (false, i) (true, i)
  ext t s
  simp only [Matrix.mul_apply, Clifford.cnot, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcomm :
      Function.update (Function.update s (true, j) (s (true, j) + s (false, j)))
        (true, i)
        (Function.update s (true, j) (s (true, j) + s (false, j)) (true, i) +
          Function.update s (true, j) (s (true, j) + s (false, j)) (false, i)) =
      Function.update (Function.update s (true, i) (s (true, i) + s (false, i)))
        (true, j)
        (Function.update s (true, i) (s (true, i) + s (false, i)) (true, j) +
          Function.update s (true, i) (s (true, i) + s (false, i)) (false, j)) := by
    ext ⟨b, k⟩
    cases b
    · simp
    · by_cases hki : k = i
      · subst hki
        simp [hij]
      · by_cases hkj : k = j
        · subst hkj
          simp [hij.symm]
        · simp [hki, hkj]
  rw [hcomm]

/-- Transversal controlled-NOT from the data block (`false`) to the ancilla block (`true`) on the
two-block register `Bool × ι`, defined as the product of `CNOT_{(false, i) → (true, i)}` over all
qubits `i : ι`. -/
def blockCNOT (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Finset.univ.noncommProd (fun i => Clifford.cnot (false, i) (true, i)) pairwise_commute_cnot_block

private theorem noncommProd_cnot_mulVec_apply (S : Finset ι)
    (hcomm : (S : Set ι).Pairwise fun i j =>
      Commute (Clifford.cnot (false, i) (true, i)) (Clifford.cnot (false, j) (true, j)))
    (v : (Bool × ι → F2) → ℂ) (s : Bool × ι → F2) :
    (S.noncommProd (fun i => Clifford.cnot (false, i) (true, i)) hcomm *ᵥ v) s =
      v (fun p => if p.1 = true ∧ p.2 ∈ S then s (true, p.2) + s (false, p.2) else s p) := by
  induction S using Finset.induction generalizing s with
  | empty =>
    simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ hcomm ha, ← Matrix.mulVec_mulVec,
      cnot_mulVec_apply (by simp : (false, a) ≠ (true, a)), ih]
    congr 1
    ext ⟨b, k⟩
    cases b
    · simp
    · by_cases hka : k = a
      · subst hka
        simp [ha]
      · simp [hka]

/-- Action of `blockCNOT ι` on a state vector: on each qubit index `i`, it adds the data bit
`s (false, i)` to the ancilla bit `s (true, i)`. -/
theorem blockCNOT_mulVec_apply (v : (Bool × ι → F2) → ℂ) (s : Bool × ι → F2) :
    (blockCNOT ι *ᵥ v) s =
      v (fun p => if p.1 then s (true, p.2) + s (false, p.2) else s (false, p.2)) := by
  rw [blockCNOT, noncommProd_cnot_mulVec_apply]
  congr 1
  ext ⟨b, k⟩
  cases b <;> simp

/-- `blockCNOT ι` is unitary. -/
theorem blockCNOT_mem_unitaryGroup :
    blockCNOT ι ∈ Matrix.unitaryGroup (Bool × ι → F2) ℂ := by
  unfold blockCNOT
  refine Finset.noncommProd_induction _ _ _ (· ∈ Matrix.unitaryGroup (Bool × ι → F2) ℂ)
    (fun _ _ hA hB => mul_mem hA hB) (one_mem _) ?_
  intro i _
  exact Clifford.cnot_mem_unitaryGroup (by simp)

/-- `blockCNOT ι` belongs to the Clifford group on `Bool × ι`. -/
theorem blockCNOT_mem_clifford :
    (⟨blockCNOT ι, blockCNOT_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Bool × ι → F2) ℂ) ∈
      Clifford (Bool × ι) := by
  let f : ι → Matrix.unitaryGroup (Bool × ι → F2) ℂ :=
    fun i => ⟨Clifford.cnot (false, i) (true, i), Clifford.cnot_mem_unitaryGroup (by simp)⟩
  have hfcomm : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j => Commute (f i) (f j) := by
    intro i _ j _ hij
    exact Subtype.ext (pairwise_commute_cnot_block (Finset.mem_univ i) (Finset.mem_univ j) hij)
  let coeHom : Matrix.unitaryGroup (Bool × ι → F2) ℂ →*
      Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have heq : (⟨blockCNOT ι, blockCNOT_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Bool × ι → F2) ℂ) =
      Finset.univ.noncommProd f hfcomm := by
    apply Subtype.ext
    change blockCNOT ι = coeHom (Finset.univ.noncommProd f hfcomm)
    rw [map_noncommProd]
    rfl
  rw [heq]
  refine Finset.noncommProd_induction _ _ _ (· ∈ Clifford (Bool × ι))
    (fun _ _ hA hB => mul_mem hA hB) (one_mem _) ?_
  intro i _
  exact cnot_mem_clifford (by simp)

private theorem pairwise_commute_measProj_Z (b : ι → F2) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (Pauli.measProj (Pauli.Z (true, i)) (b i))
        (Pauli.measProj (Pauli.Z (true, j)) (b j)) := by
  intro i _ j _ _
  change Pauli.measProj (Pauli.Z (true, i)) (b i) * Pauli.measProj (Pauli.Z (true, j)) (b j) =
    Pauli.measProj (Pauli.Z (true, j)) (b j) * Pauli.measProj (Pauli.Z (true, i)) (b i)
  rw [measProj_Z_eq_diagonal, measProj_Z_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

/-- The joint projector onto `Z`-measurement outcomes `b : ι → F2` on the ancilla register
`true × ι`. -/
noncomputable def ancProj (b : ι → F2) : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Finset.univ.noncommProd (fun i => Pauli.measProj (Pauli.Z (true, i)) (b i))
    (pairwise_commute_measProj_Z b)

private theorem noncommProd_measProj_Z_eq_diagonal (b : ι → F2) (S : Finset ι)
    (hcomm : (S : Set ι).Pairwise fun i j =>
      Commute (Pauli.measProj (Pauli.Z (true, i)) (b i))
        (Pauli.measProj (Pauli.Z (true, j)) (b j))) :
    S.noncommProd (fun i => Pauli.measProj (Pauli.Z (true, i)) (b i)) hcomm =
      Matrix.diagonal fun s : Bool × ι → F2 => if ∀ i ∈ S, s (true, i) = b i then 1 else 0 := by
  induction S using Finset.induction with
  | empty =>
    simp [Matrix.diagonal_one]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ hcomm ha, ih, measProj_Z_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    by_cases hsa : s (true, a) = b a <;> by_cases hS : ∀ i ∈ S, s (true, i) = b i <;>
      simp [hsa, hS]

/-- `ancProj b` is the diagonal projection onto states whose ancilla register equals `b`. -/
theorem ancProj_eq_diagonal (b : ι → F2) :
    ancProj b = Matrix.diagonal fun s : Bool × ι → F2 =>
      if (fun i => s (true, i)) = b then 1 else 0 := by
  rw [ancProj, noncommProd_measProj_Z_eq_diagonal]
  congr 1
  funext s
  simp [funext_iff]

/-- Placement `A ⊗ I` of an `ι`-qubit operator `A` on the data block (`false`) of the two-block
register `Bool × ι`, acting as the identity on the ancilla block (`true`). -/
def onData (A : Matrix (ι → F2) (ι → F2) ℂ) : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Matrix.of fun t s =>
    if (fun i => t (true, i)) = (fun i => s (true, i)) then
      A (fun i => t (false, i)) (fun i => s (false, i))
    else 0

omit [DecidableEq ι] in
/-- Placing the identity on the data block yields the identity. -/
@[simp] theorem onData_one : onData (1 : Matrix (ι → F2) (ι → F2) ℂ) = 1 := by
  ext t s
  simp only [onData, Matrix.of_apply, Matrix.one_apply]
  have hiff : t = s ↔
      (fun i => t (true, i)) = (fun i => s (true, i)) ∧
        (fun i => t (false, i)) = (fun i => s (false, i)) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨ht, hf⟩
      ext ⟨b, i⟩
      cases b
      · exact congrFun hf i
      · exact congrFun ht i
  simp only [hiff]
  split_ifs <;> simp_all

/-- Placement on the data block is multiplicative. -/
theorem onData_mul (A B : Matrix (ι → F2) (ι → F2) ℂ) :
    onData (A * B) = onData A * onData B := by
  ext t s
  simp only [onData, Matrix.of_apply, Matrix.mul_apply]
  have hsum :
      (∑ u : Bool × ι → F2,
        (if (fun i => t (true, i)) = (fun i => u (true, i)) then
          A (fun i => t (false, i)) (fun i => u (false, i)) else 0) *
        (if (fun i => u (true, i)) = (fun i => s (true, i)) then
          B (fun i => u (false, i)) (fun i => s (false, i)) else 0)) =
      ∑ x : ι → F2, ∑ y : ι → F2,
        (if (fun i => t (true, i)) = y then A (fun i => t (false, i)) x else 0) *
        (if y = (fun i => s (true, i)) then B x (fun i => s (false, i)) else 0) := by
    calc (∑ u : Bool × ι → F2,
            (if (fun i => t (true, i)) = (fun i => u (true, i)) then
              A (fun i => t (false, i)) (fun i => u (false, i)) else 0) *
            (if (fun i => u (true, i)) = (fun i => s (true, i)) then
              B (fun i => u (false, i)) (fun i => s (false, i)) else 0))
        = ∑ p : (ι → F2) × (ι → F2),
            (if (fun i => t (true, i)) = p.2 then A (fun i => t (false, i)) p.1 else 0) *
            (if p.2 = (fun i => s (true, i)) then B p.1 (fun i => s (false, i)) else 0) :=
          Fintype.sum_equiv (blockEquiv ι) _ _ fun _ => rfl
      _ = _ := Fintype.sum_prod_type _
  rw [hsum]
  by_cases hts : (fun i => t (true, i)) = (fun i => s (true, i))
  · simp only [hts, ↓reduceIte]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun i => s (true, i))]
    · simp
    · intro y _ hy
      simp [hy]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  · simp only [hts, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_).symm
    by_cases hy : y = (fun i => s (true, i))
    · subst hy; simp [hts]
    · simp [hy]

omit [DecidableEq ι] in
/-- Placement on the data block respects scalar multiplication. -/
theorem onData_smul (c : ℂ) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    onData (c • A) = c • onData A := by
  ext t s
  simp only [onData, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- Placement on the data block commutes with conjugate transpose. -/
theorem onData_conjTranspose (A : Matrix (ι → F2) (ι → F2) ℂ) :
    (onData A)ᴴ = onData Aᴴ := by
  ext t s
  simp only [Matrix.conjTranspose_apply, onData, Matrix.of_apply]
  by_cases hts : (fun i => t (true, i)) = (fun i => s (true, i))
  · simp only [hts, ↓reduceIte]
  · have hst : (fun i => s (true, i)) ≠ (fun i => t (true, i)) := Ne.symm hts
    simp only [hts, hst, ↓reduceIte, star_zero]

omit [DecidableEq ι] in
/-- Placement of a diagonal matrix on the data block is diagonal. -/
theorem onData_diagonal (d : (ι → F2) → ℂ) :
    onData (Matrix.diagonal d) = Matrix.diagonal fun s : Bool × ι → F2 =>
      d (fun i => s (false, i)) := by
  ext t s
  simp only [onData, Matrix.of_apply, Matrix.diagonal_apply]
  have hiff : t = s ↔
      (fun i => t (true, i)) = (fun i => s (true, i)) ∧
        (fun i => t (false, i)) = (fun i => s (false, i)) := by
    constructor
    · intro h; subst h; exact ⟨rfl, rfl⟩
    · rintro ⟨ht, hf⟩
      ext ⟨b, i⟩
      cases b
      · exact congrFun hf i
      · exact congrFun ht i
  simp only [hiff]
  split_ifs <;> simp_all

/-- Placement of a unitary on the data block is unitary. -/
theorem onData_mem_unitaryGroup {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) :
    onData U ∈ Matrix.unitaryGroup (Bool × ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, onData_conjTranspose,
    ← onData_mul, Clifford.conjTranspose_mul_self ⟨U, hU⟩, onData_one]

/-- Placement of a unitary on the data block as a group homomorphism into the unitary group. -/
noncomputable def onDataUnitary :
    Matrix.unitaryGroup (ι → F2) ℂ →* Matrix.unitaryGroup (Bool × ι → F2) ℂ where
  toFun U := ⟨onData (U : Matrix (ι → F2) (ι → F2) ℂ), onData_mem_unitaryGroup U.property⟩
  map_one' := Subtype.ext onData_one
  map_mul' U V := Subtype.ext (onData_mul (U : Matrix (ι → F2) (ι → F2) ℂ)
    (V : Matrix (ι → F2) (ι → F2) ℂ))

private def liftData (P : Pauli ι) : Pauli (Bool × ι) :=
  ⟨fun p => if p.1 then 0 else P.x p.2, fun p => if p.1 then 0 else P.z p.2, P.phase⟩

private def liftAnc (P : Pauli ι) : Pauli (Bool × ι) :=
  ⟨fun p => if p.1 then P.x p.2 else 0, fun p => if p.1 then P.z p.2 else 0, P.phase⟩

private theorem toMatrix_liftData (P : Pauli ι) :
    Pauli.toMatrix (liftData P) = onData (Pauli.toMatrix P) := by
  ext t s
  rw [Pauli.toMatrix_apply, onData, Matrix.of_apply, Pauli.toMatrix_apply]
  have hcond : t = s + (liftData P).x ↔
      (fun i => t (true, i)) = (fun i => s (true, i)) ∧
        (fun i => t (false, i)) = (fun i => s (false, i)) + P.x := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · simpa [liftData] using congrFun h (true, i)
      · simpa [liftData] using congrFun h (false, i)
    · rintro ⟨ht, hf⟩
      ext ⟨b, i⟩
      cases b
      · simpa [liftData] using congrFun hf i
      · simpa [liftData] using congrFun ht i
  have hdot : (liftData P).z ⬝ᵥ s = P.z ⬝ᵥ (fun i => s (false, i)) := by
    simp only [dotProduct, liftData, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
  simp only [hcond, hdot]
  split_ifs <;> simp_all [liftData]

private theorem commute_onData_liftAnc (A : Matrix (ι → F2) (ι → F2) ℂ) (P : Pauli ι) :
    onData A * Pauli.toMatrix (liftAnc P) = Pauli.toMatrix (liftAnc P) * onData A := by
  ext t s
  simp only [Matrix.mul_apply, Pauli.toMatrix_apply, onData, Matrix.of_apply]
  have hL :
      (∑ u : Bool × ι → F2,
        (if (fun i => t (true, i)) = (fun i => u (true, i)) then
          A (fun i => t (false, i)) (fun i => u (false, i)) else 0) *
        (if u = s + (liftAnc P).x then
          Complex.I ^ (liftAnc P).phase.val * (-1) ^ ((liftAnc P).z ⬝ᵥ s).val else 0)) =
      (if (fun i => t (true, i)) = (fun i => s (true, i)) + P.x then
        A (fun i => t (false, i)) (fun i => s (false, i)) else 0) *
      (Complex.I ^ (liftAnc P).phase.val * (-1) ^ ((liftAnc P).z ⬝ᵥ s).val) := by
    rw [Finset.sum_eq_single (s + (liftAnc P).x)]
    · simp only [↓reduceIte]
      have h1 : (fun i => (s + (liftAnc P).x) (true, i)) = (fun i => s (true, i)) + P.x := by
        ext i; simp [liftAnc]
      have h2 : (fun i => (s + (liftAnc P).x) (false, i)) = (fun i => s (false, i)) := by
        ext i; simp [liftAnc]
      rw [h1, h2]
    · intro u _ hu
      simp [hu]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  have hR :
      (∑ u : Bool × ι → F2,
        (if t = u + (liftAnc P).x then
          Complex.I ^ (liftAnc P).phase.val * (-1) ^ ((liftAnc P).z ⬝ᵥ u).val else 0) *
        (if (fun i => u (true, i)) = (fun i => s (true, i)) then
          A (fun i => u (false, i)) (fun i => s (false, i)) else 0)) =
      (Complex.I ^ (liftAnc P).phase.val * (-1) ^ ((liftAnc P).z ⬝ᵥ s).val) *
      (if (fun i => t (true, i)) = (fun i => s (true, i)) + P.x then
        A (fun i => t (false, i)) (fun i => s (false, i)) else 0) := by
    have hiff : ∀ u : Bool × ι → F2, t = u + (liftAnc P).x ↔ u = t + (liftAnc P).x := by
      intro u
      constructor
      · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
      · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
    simp only [hiff]
    rw [Finset.sum_eq_single (t + (liftAnc P).x)]
    · simp only [↓reduceIte]
      have h1 : (fun i => (t + (liftAnc P).x) (true, i)) = (fun i => t (true, i)) + P.x := by
        ext i; simp [liftAnc]
      have h2 : (fun i => (t + (liftAnc P).x) (false, i)) = (fun i => t (false, i)) := by
        ext i; simp [liftAnc]
      have hcond : (fun i => t (true, i)) + P.x = (fun i => s (true, i)) ↔
          (fun i => t (true, i)) = (fun i => s (true, i)) + P.x := by
        constructor
        · intro h; rw [← h, add_assoc, F2.vec_add_self, add_zero]
        · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
      rw [h1, h2]
      simp only [hcond]
      by_cases hc : (fun i => t (true, i)) = (fun i => s (true, i)) + P.x
      · simp only [hc, ↓reduceIte]
        have hdot : (liftAnc P).z ⬝ᵥ (t + (liftAnc P).x) = (liftAnc P).z ⬝ᵥ s := by
          simp only [dotProduct, liftAnc, Fintype.sum_prod_type, Fintype.sum_bool,
            Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hti := congrFun hc i
          simp only [Pi.add_apply] at hti ⊢
          rw [hti, add_assoc]
          simp only [↓reduceIte, F2.add_self, add_zero]
        rw [hdot]
      · simp [hc]
    · intro u _ hu
      simp [hu]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hL, hR, mul_comm]

omit [DecidableEq ι] in
private theorem pauli_eq_liftData_mul_liftAnc (P : Pauli (Bool × ι)) :
    P = liftData ⟨fun i => P.x (false, i), fun i => P.z (false, i), P.phase⟩ *
      liftAnc ⟨fun i => P.x (true, i), fun i => P.z (true, i), 0⟩ := by
  ext1
  · ext ⟨b, i⟩; cases b <;> simp [liftData, liftAnc]
  · ext ⟨b, i⟩; cases b <;> simp [liftData, liftAnc]
  · have hdot :
        (liftData ⟨fun i => P.x (false, i), fun i => P.z (false, i), P.phase⟩).z ⬝ᵥ
          (liftAnc ⟨fun i => P.x (true, i), fun i => P.z (true, i), 0⟩).x = 0 := by
      simp [dotProduct, liftData, liftAnc, Fintype.sum_prod_type]
    rw [GenPauli.mul_phase, hdot, F2.toPhase_zero, add_zero]
    exact (add_zero P.phase).symm

/-- Placing a unitary from level `C_k` of the Clifford hierarchy on the data block produces a
unitary in level `C_k` on the two-block register `Bool × ι`. -/
theorem onData_mem_hierarchy {k : ℕ} {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι k) :
    onDataUnitary U ∈ Clifford.hierarchy (Bool × ι) k := by
  induction k generalizing U with
  | zero =>
    obtain ⟨c, hc⟩ := hU
    refine ⟨c, ?_⟩
    change onData (U : Matrix (ι → F2) (ι → F2) ℂ) = c • 1
    rw [hc, onData_smul, onData_one]
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨c, Q, hQ⟩ := hU
      refine ⟨c, liftData Q, ?_⟩
      change onData (U : Matrix (ι → F2) (ι → F2) ℂ) = c • Pauli.toMatrix (liftData Q)
      rw [hQ, onData_smul, toMatrix_liftData]
    | succ k =>
      intro P
      let P₁ : Pauli ι := ⟨fun i => P.x (false, i), fun i => P.z (false, i), P.phase⟩
      let P₂ : Pauli ι := ⟨fun i => P.x (true, i), fun i => P.z (true, i), 0⟩
      have hP : P = liftData P₁ * liftAnc P₂ := pauli_eq_liftData_mul_liftAnc P
      have hlift1 : Pauli.toUnitary (liftData P₁) = onDataUnitary (Pauli.toUnitary P₁) :=
        Subtype.ext (toMatrix_liftData P₁)
      have hcomm : onDataUnitary U * Pauli.toUnitary (liftAnc P₂) =
          Pauli.toUnitary (liftAnc P₂) * onDataUnitary U :=
        Subtype.ext (commute_onData_liftAnc (U : Matrix (ι → F2) (ι → F2) ℂ) P₂)
      have hcomm' : Pauli.toUnitary (liftAnc P₂) * (onDataUnitary U)⁻¹ =
          (onDataUnitary U)⁻¹ * Pauli.toUnitary (liftAnc P₂) := by
        calc Pauli.toUnitary (liftAnc P₂) * (onDataUnitary U)⁻¹
            = (onDataUnitary U)⁻¹ * (onDataUnitary U * Pauli.toUnitary (liftAnc P₂)) *
                (onDataUnitary U)⁻¹ := by group
          _ = (onDataUnitary U)⁻¹ * (Pauli.toUnitary (liftAnc P₂) * onDataUnitary U) *
                (onDataUnitary U)⁻¹ := by rw [hcomm]
          _ = (onDataUnitary U)⁻¹ * Pauli.toUnitary (liftAnc P₂) := by group
      have hconj :
          onDataUnitary U * Pauli.toUnitary P * (onDataUnitary U)⁻¹ =
            onDataUnitary (U * Pauli.toUnitary P₁ * U⁻¹) * Pauli.toUnitary (liftAnc P₂) := by
        rw [hP, map_mul, hlift1, map_mul, map_mul, map_inv]
        calc onDataUnitary U * (onDataUnitary (Pauli.toUnitary P₁) *
              Pauli.toUnitary (liftAnc P₂)) * (onDataUnitary U)⁻¹
            = onDataUnitary U * onDataUnitary (Pauli.toUnitary P₁) *
                (Pauli.toUnitary (liftAnc P₂) * (onDataUnitary U)⁻¹) := by group
          _ = onDataUnitary U * onDataUnitary (Pauli.toUnitary P₁) *
                ((onDataUnitary U)⁻¹ * Pauli.toUnitary (liftAnc P₂)) := by rw [hcomm']
          _ = onDataUnitary U * onDataUnitary (Pauli.toUnitary P₁) * (onDataUnitary U)⁻¹ *
                Pauli.toUnitary (liftAnc P₂) := by group
      rw [hconj]
      exact Clifford.mul_mem_hierarchy_of_mem_one_right (Nat.succ_pos k) (ih (hU P₁))
        (Clifford.toUnitary_mem_hierarchy_one (liftAnc P₂))

/-- Placing a Clifford unitary on the data block produces a Clifford unitary on `Bool × ι`. -/
theorem onData_mem_clifford {U : Matrix.unitaryGroup (ι → F2) ℂ} (hU : U ∈ Clifford ι) :
    onDataUnitary U ∈ Clifford (Bool × ι) :=
  Clifford.mem_hierarchy_two_iff.mp (onData_mem_hierarchy (Clifford.mem_hierarchy_two_iff.mpr hU))

/-- The adaptive correction operator `C_b = U X^b U† X^b` for teleporting a diagonal gate `U`
after measuring ancilla outcome `b : ι → F2` (Gottesman, Section 13.2). -/
noncomputable def diagCorr (U : Matrix (ι → F2) (ι → F2) ℂ) (b : ι → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  U * Pauli.toMatrix (Pauli.ofX b) * Uᴴ * Pauli.toMatrix (Pauli.ofX b)

/-- `diagCorr U b` is unitary whenever `U` is unitary. -/
theorem diagCorr_mem_unitaryGroup {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι → F2) ℂ) (b : ι → F2) :
    diagCorr U b ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  unfold diagCorr
  have hUH : Uᴴ ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  exact mul_mem (mul_mem (mul_mem hU (Pauli.toMatrix_mem_unitaryGroup _)) hUH)
    (Pauli.toMatrix_mem_unitaryGroup _)

/-- For a diagonal matrix `U = diag(u)`, the adaptive correction `diagCorr U b` is the diagonal
matrix with entries `u(x) * star (u (x + b))`. -/
theorem diagCorr_eq_diagonal (u : (ι → F2) → ℂ) (b : ι → F2) :
    diagCorr (Matrix.diagonal u) b =
      Matrix.diagonal fun x : ι → F2 => u x * star (u (x + b)) := by
  ext t s
  rw [diagCorr, Matrix.diagonal_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.diagonal_mul, Matrix.diagonal_apply]
  have hinner :
      (Pauli.toMatrix (Pauli.ofX b) *
        (Matrix.diagonal (star u) * Pauli.toMatrix (Pauli.ofX b))) t s =
      if t = s then star (u (t + b)) else 0 := by
    rw [Matrix.mul_apply]
    have hiff : ∀ r : ι → F2, t = r + b ↔ r = t + b := by
      intro r
      constructor
      · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
      · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
    simp only [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_phase, GenPauli.ofX_z,
      zero_dotProduct, Matrix.diagonal_mul, hiff, show (0 : ZMod 4).val = 0 from rfl,
      show (0 : F2).val = 0 from rfl, pow_zero, mul_one, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.star_apply]
    have hts : t + b = s + b ↔ t = s := by
      constructor
      · intro h
        have := congrArg (· + b) h
        simpa [add_assoc, F2.vec_add_self] using this
      · intro h; rw [h]
    simp only [hts]
    split_ifs <;> simp
  rw [hinner]
  split_ifs <;> simp

omit [DecidableEq ι] in
private theorem ofX_inv (b : ι → F2) : (Pauli.ofX b : Pauli ι)⁻¹ = Pauli.ofX b := by
  rw [inv_eq_iff_mul_eq_one]
  ext1 <;> simp [F2.vec_add_self]

/-- **Clifford-hierarchy reduction for gate teleportation** (Gottesman–Chuang 1999; Gottesman,
Section 13.2): if `U` belongs to level `C_{k+1}` of the Clifford hierarchy, then for every
measurement outcome `b : ι → F2`, the adaptive correction `diagCorr U b = U X^b U† X^b` belongs
to level `C_k`. -/
theorem diagCorr_mem_hierarchy {k : ℕ} {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι (k + 1)) (b : ι → F2) :
    (⟨diagCorr U b, diagCorr_mem_unitaryGroup U.property b⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      Clifford.hierarchy ι k := by
  have heq :
      (⟨diagCorr U b, diagCorr_mem_unitaryGroup U.property b⟩ : Matrix.unitaryGroup (ι → F2) ℂ) =
        U * Pauli.toUnitary (Pauli.ofX b) * U⁻¹ * (Pauli.toUnitary (Pauli.ofX b))⁻¹ := by
    apply Subtype.ext
    rw [← map_inv, ofX_inv]
    rfl
  rw [heq]
  exact Clifford.mem_hierarchy_succ_iff_commutator.mp hU (Pauli.ofX b)

/-- If `U` lies in the third level `C_3` of the Clifford hierarchy, then every adaptive
teleportation correction `diagCorr U b` is a Clifford unitary. -/
theorem diagCorr_mem_clifford {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι 3) (b : ι → F2) :
    (⟨diagCorr U b, diagCorr_mem_unitaryGroup U.property b⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      Clifford ι :=
  Clifford.mem_hierarchy_two_iff.mp (diagCorr_mem_hierarchy hU b)

/-- If `U ∈ C_3`, then the adaptive correction `onData (diagCorr U b)` on the two-block register
`Bool × ι` is a Clifford unitary. -/
theorem onData_diagCorr_mem_clifford {U : Matrix.unitaryGroup (ι → F2) ℂ}
    (hU : U ∈ Clifford.hierarchy ι 3) (b : ι → F2) :
    onDataUnitary
        (⟨diagCorr (U : Matrix (ι → F2) (ι → F2) ℂ) b, diagCorr_mem_unitaryGroup U.property b⟩ :
          Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford (Bool × ι) :=
  onData_mem_clifford (diagCorr_mem_clifford hU b)

/-- **General diagonal gate teleportation theorem** (Gottesman–Chuang 1999; Gottesman,
Section 13.2). For any diagonal unitary `U = diag(u)` on `ι`, any input state `ψ`, and any
ancilla `Z`-measurement outcome `b : ι → F2`: coupling `|ψ⟩ ⊗ U|+⟩^{⊗ n}` by transversal CNOT,
projecting the ancilla onto `|b⟩`, and applying the adaptive correction `onData (diagCorr U b)`
yields `2^{-n/2} (U |ψ⟩) ⊗ |b⟩` identically. When `U ∈ C_3`, the entire protocol uses only
Clifford gates (`blockCNOT` and `onData (diagCorr U b)`) and Pauli `Z`-measurements. -/
theorem diag_gate_teleportation {u : (ι → F2) → ℂ}
    (hU : Matrix.diagonal u ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (ψ : (ι → F2) → ℂ) (b : ι → F2) :
    onData (diagCorr (Matrix.diagonal u) b) *ᵥ
        (ancProj b *ᵥ (blockCNOT ι *ᵥ tensorBlock ψ (magicState (Matrix.diagonal u)))) =
      ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ •
        tensorBlock (Matrix.diagonal u *ᵥ ψ) (Pi.single b 1) := by
  have hunit : ∀ x : ι → F2, star (u x) * u x = 1 := by
    intro x
    have h1 := Unitary.star_mul_self_of_mem hU
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal] at h1
    simpa using congrFun (congrFun h1 x) x
  ext s
  rw [diagCorr_eq_diagonal, onData_diagonal, ancProj_eq_diagonal, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal, blockCNOT_mulVec_apply, Pi.smul_apply, smul_eq_mul, tensorBlock,
    tensorBlock, magicState, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, plusState]
  set x : ι → F2 := fun i => s (false, i)
  set y : ι → F2 := fun i => s (true, i)
  have hsum : (fun i => (if (true, i).1 then s (true, (true, i).2) + s (false, (true, i).2)
      else s (false, (true, i).2))) = y + x := rfl
  have hdata : (fun i => (if (false, i).1 then s (true, (false, i).2) + s (false, (false, i).2)
      else s (false, (false, i).2))) = x := rfl
  rw [hsum, hdata]
  by_cases hyb : y = b
  · subst hyb
    simp only [↓reduceIte, one_mul, Pi.single_eq_same, mul_one, add_comm y x]
    calc u x * star (u (x + y)) * (ψ x * (u (x + y) *
            ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹))
        = ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * (u x * ψ x) *
            (star (u (x + y)) * u (x + y)) := by ring
      _ = ((Real.sqrt ((2 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ)⁻¹ * (u x * ψ x) := by
            rw [hunit (x + y), mul_one]
  · simp [hyb]

/-- In diagonal gate teleportation, every ancilla `Z`-measurement outcome `b : ι → F2` occurs with
uniform probability `2^{-|ι|}` (times `⟨ψ, ψ⟩`), independent of the input state `ψ`. -/
theorem diag_gate_teleportation_prob {u : (ι → F2) → ℂ}
    (hU : Matrix.diagonal u ∈ Matrix.unitaryGroup (ι → F2) ℂ)
    (ψ : (ι → F2) → ℂ) (b : ι → F2) :
    star (ancProj b *ᵥ (blockCNOT ι *ᵥ tensorBlock ψ (magicState (Matrix.diagonal u)))) ⬝ᵥ
        (ancProj b *ᵥ (blockCNOT ι *ᵥ tensorBlock ψ (magicState (Matrix.diagonal u)))) =
      ((2 : ℂ) ^ Fintype.card ι)⁻¹ * (star ψ ⬝ᵥ ψ) := by
  have hC : onData (diagCorr (Matrix.diagonal u) b) ∈ Matrix.unitaryGroup (Bool × ι → F2) ℂ :=
    onData_mem_unitaryGroup (diagCorr_mem_unitaryGroup hU b)
  rw [← Matrix.star_mulVec_dotProduct_mulVec_of_isometry (Unitary.star_mul_self_of_mem hC),
    diag_gate_teleportation hU ψ b, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc,
    star_inv_sqrt_mul_self (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι),
    star_tensorBlock_dotProduct,
    Matrix.star_mulVec_dotProduct_mulVec_of_isometry (Unitary.star_mul_self_of_mem hU),
    star_single_one_dotProduct, mul_one]
  push_cast
  rfl

/-- For the `T` gate `Clifford.tGate j = R_{π/8}` on qubit `j`, the commutator correction for
outcome `1` at site `j` is exactly the Clifford phase gate `Clifford.phaseGate j = R_{π/4}` with
no global phase. -/
theorem diagCorr_tGate (j : ι) :
    diagCorr (Clifford.tGate j) (Pi.single j 1) = Clifford.phaseGate j := by
  have hX : (Pauli.ofX (Pi.single j (1 : F2)) : Pauli ι) = Pauli.X j := rfl
  rw [diagCorr, hX, Clifford.tGate_mul_toMatrix_X, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Clifford.tGate j),
    Clifford.mul_conjTranspose_self ⟨Clifford.tGate j, Clifford.tGate_mem_unitaryGroup j⟩,
    Matrix.one_mul, Matrix.mul_assoc, ← map_mul, Pauli.X_mul_X, map_one, Matrix.mul_one]

end General

/-! ### Single-qubit `T = R_{π/8}` magic-state gate teleportation -/

/-- The adaptive Clifford correction for `T`-gate teleportation on `Fin 2`: apply `R_{π/4}` on
data qubit `0` when the ancilla `Z`-measurement outcome is `b = 1`, and the identity otherwise
(Gottesman, Section 13.1). -/
noncomputable def tGateCorr (b : F2) : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ :=
  if b = 1 then Clifford.phaseGate 0 else 1

/-- The adaptive correction `tGateCorr b` is unitary. -/
theorem tGateCorr_mem_unitaryGroup (b : F2) :
    tGateCorr b ∈ Matrix.unitaryGroup (Fin 2 → F2) ℂ := by
  unfold tGateCorr
  split_ifs
  · exact Clifford.rot_mem_unitaryGroup (Real.pi / 4) 0
  · exact one_mem _

/-- The adaptive correction `tGateCorr b` belongs to the Clifford group for every outcome `b`. -/
theorem tGateCorr_mem_clifford (b : F2) :
    (⟨tGateCorr b, tGateCorr_mem_unitaryGroup b⟩ : Matrix.unitaryGroup (Fin 2 → F2) ℂ) ∈
      Clifford (Fin 2) := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · have h1 : (⟨tGateCorr 0, tGateCorr_mem_unitaryGroup 0⟩ : Matrix.unitaryGroup (Fin 2 → F2) ℂ) =
        1 := Subtype.ext (by simp [tGateCorr])
    rw [h1]
    exact one_mem _
  · have h1 : (⟨tGateCorr 1, tGateCorr_mem_unitaryGroup 1⟩ : Matrix.unitaryGroup (Fin 2 → F2) ℂ) =
        ⟨Clifford.phaseGate 0, Clifford.rot_mem_unitaryGroup (Real.pi / 4) 0⟩ :=
      Subtype.ext (by simp [tGateCorr])
    rw [h1]
    exact Clifford.phaseGate_mem_clifford 0

/-- **Exact `T`-gate teleportation identity** (Gottesman, Sections 13.1–13.2). Applying `CNOT_{0→1}`
to `|ψ⟩ ⊗ |T⟩`, projecting ancilla qubit `1` onto the `Z`-measurement outcome `b : F2`, and
applying the adaptive Clifford correction `tGateCorr b` yields `(1/√2) (R_{π/8} |ψ⟩) ⊗ |b⟩`
with no global phase. -/
theorem tGate_teleportation (ψ : F2 → ℂ) (b : F2) :
    tGateCorr b *ᵥ
        (Pauli.measProj (Pauli.Z 1) b *ᵥ (Clifford.cnot 0 1 *ᵥ tensorVec ψ magicStateT)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • tensorVec (Qubit.rot (Real.pi / 8) *ᵥ ψ) (Pi.single b 1) := by
  ext s
  rw [measProj_Z_eq_diagonal]
  have hcnot : (Clifford.cnot (0 : Fin 2) 1 *ᵥ tensorVec ψ magicStateT) s =
      ψ (s 0) * magicStateT (s 1 + s 0) := by
    rw [cnot_mulVec_apply (by decide : (0 : Fin 2) ≠ 1)]
    simp [tensorVec]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp only [tGateCorr, show (0 : F2) ≠ 1 by decide, ↓reduceIte, Matrix.one_mulVec,
      Matrix.mulVec_diagonal, hcnot, Pi.smul_apply, smul_eq_mul, tensorVec, Qubit.rot]
    by_cases hs1 : s 1 = 0
    · simp only [hs1, ↓reduceIte, one_mul, Pi.single_eq_same, mul_one, zero_add, magicStateT_apply]
      ring
    · simp [hs1]
  · simp only [tGateCorr, ↓reduceIte, Clifford.phaseGate, Clifford.rot_eq_diagonal,
      Matrix.mulVec_diagonal, hcnot, Pi.smul_apply, smul_eq_mul, tensorVec, Qubit.rot]
    by_cases hs1 : s 1 = 1
    · simp only [hs1, ↓reduceIte, one_mul, Pi.single_eq_same, mul_one, magicStateT_apply]
      have hexp :
          Complex.exp ((-1 : ℂ) ^ ((s 0).val + 1) * (Real.pi / 4 : ℝ) * Complex.I) *
            Complex.exp ((-1 : ℂ) ^ ((1 + s 0).val + 1) * (Real.pi / 8 : ℝ) * Complex.I) =
          Complex.exp ((-1 : ℂ) ^ ((s 0).val + 1) * (Real.pi / 8 : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rcases F2.eq_zero_or_eq_one (s 0) with h0 | h0 <;> rw [h0]
        · simp only [add_zero, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
            show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
          push_cast
          ring
        · simp only [show (1 : F2) + 1 = 0 by decide, show (0 : F2).val = 0 from rfl,
            show (1 : F2).val = 1 from rfl, zero_add, pow_one,
            show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
          push_cast
          ring
      calc Complex.exp ((-1 : ℂ) ^ ((s 0).val + 1) * (Real.pi / 4 : ℝ) * Complex.I) *
            (ψ (s 0) * (Complex.exp ((-1 : ℂ) ^ ((1 + s 0).val + 1) * (Real.pi / 8 : ℝ) *
              Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
          = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              ((Complex.exp ((-1 : ℂ) ^ ((s 0).val + 1) * (Real.pi / 4 : ℝ) * Complex.I) *
                Complex.exp ((-1 : ℂ) ^ ((1 + s 0).val + 1) * (Real.pi / 8 : ℝ) * Complex.I)) *
                ψ (s 0)) := by ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (Complex.exp ((-1 : ℂ) ^ ((s 0).val + 1) * (Real.pi / 8 : ℝ) * Complex.I) *
                ψ (s 0)) := by rw [hexp]
    · simp [hs1]

/-- In `T`-gate teleportation, each measurement outcome `b : F2` occurs with probability `1/2`
(times `⟨ψ, ψ⟩`), independent of the input state `ψ`. -/
theorem tGate_teleportation_prob (ψ : F2 → ℂ) (b : F2) :
    star (Pauli.measProj (Pauli.Z 1) b *ᵥ (Clifford.cnot 0 1 *ᵥ tensorVec ψ magicStateT)) ⬝ᵥ
        (Pauli.measProj (Pauli.Z 1) b *ᵥ (Clifford.cnot 0 1 *ᵥ tensorVec ψ magicStateT)) =
      (1 / 2 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  rw [← Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (Unitary.star_mul_self_of_mem (tGateCorr_mem_unitaryGroup b)),
    tGate_teleportation ψ b, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, star_inv_sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2), star_tensorVec_dotProduct,
    Matrix.star_mulVec_dotProduct_mulVec_of_isometry
      (Unitary.star_mul_self_of_mem (qubit_rot_mem_unitaryGroup (Real.pi / 8))),
    star_single_one_dotProduct, mul_one]
  norm_num

/-! ### Three-qubit `CCZ` magic-state gate teleportation -/

/-- The uniform superposition state `|+⟩^{⊗ 3}` on three qubits. -/
noncomputable def plusState3 : (Fin 3 → F2) → ℂ :=
  fun _ => ((Real.sqrt 8 : ℝ) : ℂ)⁻¹

/-- `plusState3` agrees with `plusState (Fin 3)`. -/
theorem plusState3_eq_plusState : plusState3 = plusState (Fin 3) := by
  ext x
  simp only [plusState3, plusState, Fintype.card_fin]
  norm_num

/-- The three-qubit `CCZ` magic state `|CCZ⟩ = CCZ |+⟩^{⊗ 3}` (Gottesman–Chuang 1999;
Gottesman, Chapter 13). -/
noncomputable def magicStateCCZ : (Fin 3 → F2) → ℂ :=
  Clifford.ccz 0 1 2 *ᵥ plusState3

/-- `magicStateCCZ` agrees with `magicState (Clifford.ccz 0 1 2)`. -/
theorem magicStateCCZ_eq_magicState : magicStateCCZ = magicState (Clifford.ccz 0 1 2) := by
  rw [magicStateCCZ, magicState, plusState3_eq_plusState]

/-- The `CCZ` magic state `|CCZ⟩` has unit squared norm. -/
theorem star_magicStateCCZ_dotProduct : star magicStateCCZ ⬝ᵥ magicStateCCZ = 1 := by
  rw [magicStateCCZ_eq_magicState]
  exact star_magicState_dotProduct (Clifford.ccz_mem_unitaryGroup 0 1 2)

/-- Three-qubit transversal CNOT from the data block (`false`) to the ancilla block (`true`) on
`Bool × Fin 3`. -/
def cnot3 : Matrix (Bool × Fin 3 → F2) (Bool × Fin 3 → F2) ℂ :=
  Clifford.cnot (false, 0) (true, 0) *
  Clifford.cnot (false, 1) (true, 1) *
  Clifford.cnot (false, 2) (true, 2)

/-- `cnot3` agrees with `blockCNOT (Fin 3)`. -/
theorem cnot3_eq_blockCNOT : cnot3 = blockCNOT (Fin 3) := by
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hcomm : (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)).Pairwise fun i j =>
      Commute (Clifford.cnot (false, i) (true, i)) (Clifford.cnot (false, j) (true, j)) :=
    fun i _ j _ hij => pairwise_commute_cnot_block (Finset.mem_univ i) (Finset.mem_univ j) hij
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  symm
  calc blockCNOT (Fin 3)
      = ({0, 1, 2} : Finset (Fin 3)).noncommProd
          (fun i => Clifford.cnot (false, i) (true, i)) hcomm :=
        Finset.noncommProd_congr huniv.symm (fun _ _ => rfl) _
    _ = Clifford.cnot (false, 0) (true, 0) *
          (Clifford.cnot (false, 1) (true, 1) * Clifford.cnot (false, 2) (true, 2)) := by
        rw [Finset.noncommProd_insert_of_notMem {1, 2} 0 _ hcomm h012,
          Finset.noncommProd_insert_of_notMem {2} 1 _ _ h12,
          Finset.noncommProd_singleton]
    _ = cnot3 := by rw [cnot3, Matrix.mul_assoc]

/-- `cnot3` is unitary. -/
theorem cnot3_mem_unitaryGroup : cnot3 ∈ Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ := by
  rw [cnot3_eq_blockCNOT]
  exact blockCNOT_mem_unitaryGroup

/-- `cnot3` belongs to the Clifford group on `Bool × Fin 3`. -/
theorem cnot3_mem_clifford :
    (⟨cnot3, cnot3_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ) ∈
      Clifford (Bool × Fin 3) := by
  have heq : (⟨cnot3, cnot3_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ) =
      ⟨blockCNOT (Fin 3), blockCNOT_mem_unitaryGroup⟩ := Subtype.ext cnot3_eq_blockCNOT
  rw [heq]
  exact blockCNOT_mem_clifford

/-- Joint `Z`-measurement projector on the three ancilla qubits `(true, 0), (true, 1), (true, 2)`
for outcomes `b : Fin 3 → F2`. -/
noncomputable def ancProj3 (b : Fin 3 → F2) : Matrix (Bool × Fin 3 → F2) (Bool × Fin 3 → F2) ℂ :=
  Pauli.measProj (Pauli.Z (true, 0)) (b 0) *
  Pauli.measProj (Pauli.Z (true, 1)) (b 1) *
  Pauli.measProj (Pauli.Z (true, 2)) (b 2)

/-- `ancProj3 b` agrees with `ancProj b`. -/
theorem ancProj3_eq_ancProj (b : Fin 3 → F2) : ancProj3 b = ancProj b := by
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  have hcomm : (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)).Pairwise fun i j =>
      Commute (Pauli.measProj (Pauli.Z (true, i)) (b i))
        (Pauli.measProj (Pauli.Z (true, j)) (b j)) :=
    fun i _ j _ hij => pairwise_commute_measProj_Z b (Finset.mem_univ i) (Finset.mem_univ j) hij
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h012 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  symm
  calc ancProj b
      = ({0, 1, 2} : Finset (Fin 3)).noncommProd
          (fun i => Pauli.measProj (Pauli.Z (true, i)) (b i)) hcomm :=
        Finset.noncommProd_congr huniv.symm (fun _ _ => rfl) _
    _ = Pauli.measProj (Pauli.Z (true, 0)) (b 0) *
          (Pauli.measProj (Pauli.Z (true, 1)) (b 1) *
            Pauli.measProj (Pauli.Z (true, 2)) (b 2)) := by
        rw [Finset.noncommProd_insert_of_notMem {1, 2} 0 _ hcomm h012,
          Finset.noncommProd_insert_of_notMem {2} 1 _ _ h12,
          Finset.noncommProd_singleton]
    _ = ancProj3 b := by rw [ancProj3, Matrix.mul_assoc]

/-- The adaptive Clifford correction circuit for `CCZ` gate teleportation on `Bool × Fin 3` given
ancilla measurement outcomes `b : Fin 3 → F2`: a product of conditional `CZ` and `Z` gates on the
three data qubits (Gottesman–Chuang 1999; Gottesman, Chapter 13). -/
noncomputable def cczCorr (b : Fin 3 → F2) : Matrix (Bool × Fin 3 → F2) (Bool × Fin 3 → F2) ℂ :=
  (if b 0 = 1 then Clifford.cz (false, 1) (false, 2) else 1) *
  (if b 1 = 1 then Clifford.cz (false, 0) (false, 2) else 1) *
  (if b 2 = 1 then Clifford.cz (false, 0) (false, 1) else 1) *
  (if b 1 * b 2 = 1 then Pauli.toMatrix (Pauli.Z (false, 0)) else 1) *
  (if b 0 * b 2 = 1 then Pauli.toMatrix (Pauli.Z (false, 1)) else 1) *
  (if b 0 * b 1 = 1 then Pauli.toMatrix (Pauli.Z (false, 2)) else 1)

private theorem ite_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ] (p : Prop)
    [Decidable p] {U : Matrix (κ → F2) (κ → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (κ → F2) ℂ) :
    (if p then U else 1) ∈ Matrix.unitaryGroup (κ → F2) ℂ := by
  split_ifs
  · exact hU
  · exact one_mem _

private theorem ite_mem_clifford {κ : Type*} [Fintype κ] [DecidableEq κ] (p : Prop) [Decidable p]
    {U : Matrix (κ → F2) (κ → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (κ → F2) ℂ)
    (hC : (⟨U, hU⟩ : Matrix.unitaryGroup (κ → F2) ℂ) ∈ Clifford κ) :
    (⟨if p then U else 1, ite_mem_unitaryGroup p hU⟩ : Matrix.unitaryGroup (κ → F2) ℂ) ∈
      Clifford κ := by
  by_cases hp : p
  · have heq :
        (⟨if p then U else 1, ite_mem_unitaryGroup p hU⟩ : Matrix.unitaryGroup (κ → F2) ℂ) =
          ⟨U, hU⟩ := Subtype.ext (by simp [hp])
    rw [heq]
    exact hC
  · have heq :
        (⟨if p then U else 1, ite_mem_unitaryGroup p hU⟩ : Matrix.unitaryGroup (κ → F2) ℂ) =
          1 := Subtype.ext (by simp [hp])
    rw [heq]
    exact one_mem _

/-- `cczCorr b` is unitary for every outcome `b : Fin 3 → F2`. -/
theorem cczCorr_mem_unitaryGroup (b : Fin 3 → F2) :
    cczCorr b ∈ Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ := by
  unfold cczCorr
  refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact ite_mem_unitaryGroup _ (Clifford.cz_mem_unitaryGroup _ _)
  · exact ite_mem_unitaryGroup _ (Clifford.cz_mem_unitaryGroup _ _)
  · exact ite_mem_unitaryGroup _ (Clifford.cz_mem_unitaryGroup _ _)
  · exact ite_mem_unitaryGroup _ (Pauli.toMatrix_mem_unitaryGroup _)
  · exact ite_mem_unitaryGroup _ (Pauli.toMatrix_mem_unitaryGroup _)
  · exact ite_mem_unitaryGroup _ (Pauli.toMatrix_mem_unitaryGroup _)

/-- For every ancilla measurement outcome `b : Fin 3 → F2`, the adaptive correction `cczCorr b`
belongs to the Clifford group `Clifford (Bool × Fin 3)`. -/
theorem cczCorr_mem_clifford (b : Fin 3 → F2) :
    (⟨cczCorr b, cczCorr_mem_unitaryGroup b⟩ : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ) ∈
      Clifford (Bool × Fin 3) := by
  let g1 : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ :=
    ⟨if b 0 = 1 then Clifford.cz (false, 1) (false, 2) else 1,
      ite_mem_unitaryGroup _ (Clifford.cz_mem_unitaryGroup _ _)⟩
  let g2 : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ :=
    ⟨if b 1 = 1 then Clifford.cz (false, 0) (false, 2) else 1,
      ite_mem_unitaryGroup _ (Clifford.cz_mem_unitaryGroup _ _)⟩
  let g3 : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ :=
    ⟨if b 2 = 1 then Clifford.cz (false, 0) (false, 1) else 1,
      ite_mem_unitaryGroup _ (Clifford.cz_mem_unitaryGroup _ _)⟩
  let g4 : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ :=
    ⟨if b 1 * b 2 = 1 then Pauli.toMatrix (Pauli.Z (false, 0)) else 1,
      ite_mem_unitaryGroup _ (Pauli.toMatrix_mem_unitaryGroup _)⟩
  let g5 : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ :=
    ⟨if b 0 * b 2 = 1 then Pauli.toMatrix (Pauli.Z (false, 1)) else 1,
      ite_mem_unitaryGroup _ (Pauli.toMatrix_mem_unitaryGroup _)⟩
  let g6 : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ :=
    ⟨if b 0 * b 1 = 1 then Pauli.toMatrix (Pauli.Z (false, 2)) else 1,
      ite_mem_unitaryGroup _ (Pauli.toMatrix_mem_unitaryGroup _)⟩
  have heq : (⟨cczCorr b, cczCorr_mem_unitaryGroup b⟩ : Matrix.unitaryGroup (Bool × Fin 3 → F2) ℂ) =
      g1 * g2 * g3 * g4 * g5 * g6 := Subtype.ext rfl
  rw [heq]
  refine mul_mem (mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact ite_mem_clifford _ _ (Clifford.cz_mem_clifford (by decide))
  · exact ite_mem_clifford _ _ (Clifford.cz_mem_clifford (by decide))
  · exact ite_mem_clifford _ _ (Clifford.cz_mem_clifford (by decide))
  · exact ite_mem_clifford _ _ (Clifford.ofPauli (Pauli.Z (false, 0))).property
  · exact ite_mem_clifford _ _ (Clifford.ofPauli (Pauli.Z (false, 1))).property
  · exact ite_mem_clifford _ _ (Clifford.ofPauli (Pauli.Z (false, 2))).property

private theorem toMatrix_Z_eq_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (j : κ) :
    Pauli.toMatrix (Pauli.Z j) = Matrix.diagonal fun s : κ → F2 => (-1 : ℂ) ^ (s j).val := by
  ext t s
  rw [Pauli.toMatrix_Z_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

private theorem ite_diagonal_one {κ : Type*} [Fintype κ] (p : Prop) [Decidable p]
    (d : (κ → F2) → ℂ) :
    (if p then Matrix.diagonal d else (1 : Matrix (κ → F2) (κ → F2) ℂ)) =
      Matrix.diagonal fun s => if p then d s else 1 := by
  split_ifs
  · rfl
  · exact Matrix.diagonal_one.symm

private theorem neg_one_pow_mul3 (a b c : F2) :
    (-1 : ℂ) ^ (a.val * b.val * c.val) = Pauli.phaseChar (F2.toPhase (a * b * c)) := by
  rw [Pauli.phaseChar_toPhase]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl]

private theorem ite_eq_one_neg_one_pow_mul2 (c a d : F2) :
    (if c = 1 then (-1 : ℂ) ^ (a.val * d.val) else 1) =
      Pauli.phaseChar (F2.toPhase (c * a * d)) := by
  rw [← neg_one_pow_mul3]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp [show (1 : F2).val = 1 from rfl]

private theorem ite_mul_eq_one_neg_one_pow (c d a : F2) :
    (if c * d = 1 then (-1 : ℂ) ^ a.val else 1) =
      Pauli.phaseChar (F2.toPhase (c * d * a)) := by
  rw [← neg_one_pow_mul3]
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl]

/-- The explicit Clifford correction `cczCorr b` agrees with the general commutator correction
`onData (diagCorr (Clifford.ccz 0 1 2) b)` up to the global sign `(-1)^{b₀ b₁ b₂}`. -/
theorem onData_diagCorr_ccz (b : Fin 3 → F2) :
    onData (diagCorr (Clifford.ccz 0 1 2) b) =
      (-1 : ℂ) ^ ((b 0).val * (b 1).val * (b 2).val) • cczCorr b := by
  rw [Clifford.ccz, diagCorr_eq_diagonal, onData_diagonal, cczCorr,
    Clifford.cz, Clifford.cz, Clifford.cz,
    toMatrix_Z_eq_diagonal, toMatrix_Z_eq_diagonal, toMatrix_Z_eq_diagonal,
    ite_diagonal_one, ite_diagonal_one, ite_diagonal_one,
    ite_diagonal_one, ite_diagonal_one, ite_diagonal_one,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, star_pow, star_neg, star_one]
  simp only [neg_one_pow_mul3, ite_eq_one_neg_one_pow_mul2, ite_mul_eq_one_neg_one_pow,
    ← AddChar.map_add_eq_mul, ← map_add]
  congr 2
  set x0 := s (false, 0)
  set x1 := s (false, 1)
  set x2 := s (false, 2)
  set b0 := b 0
  set b1 := b 1
  set b2 := b 2
  have h2 : (2 : F2) = 0 := rfl
  linear_combination x0 * x1 * x2 * h2

/-- **Exact `CCZ`-gate teleportation identity** (Gottesman–Chuang 1999; Gottesman, Chapter 13).
Applying transversal `CNOT` (`cnot3`) to `|ψ⟩ ⊗ |CCZ⟩`, projecting the ancilla register onto the
`Z`-measurement outcomes `b : Fin 3 → F2`, and applying the adaptive Clifford circuit `cczCorr b`
yields `((1/√8) (-1)^{b₀ b₁ b₂}) (CCZ |ψ⟩) ⊗ |b⟩`. -/
theorem ccz_teleportation (ψ : (Fin 3 → F2) → ℂ) (b : Fin 3 → F2) :
    cczCorr b *ᵥ (ancProj3 b *ᵥ (cnot3 *ᵥ tensorBlock ψ magicStateCCZ)) =
      (((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ ((b 0).val * (b 1).val * (b 2).val)) •
        tensorBlock (Clifford.ccz 0 1 2 *ᵥ ψ) (Pi.single b 1) := by
  have hsign_sq :
      ((-1 : ℂ) ^ ((b 0).val * (b 1).val * (b 2).val)) *
        ((-1 : ℂ) ^ ((b 0).val * (b 1).val * (b 2).val)) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hcorr :
      cczCorr b =
        (-1 : ℂ) ^ ((b 0).val * (b 1).val * (b 2).val) •
          onData (diagCorr (Clifford.ccz 0 1 2) b) := by
    rw [onData_diagCorr_ccz, smul_smul, hsign_sq, one_smul]
  have hsqrt : ((Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin 3)) : ℝ) : ℂ)⁻¹ =
      ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ := by
    simp only [Fintype.card_fin]
    norm_num
  have htel :
      onData (diagCorr (Clifford.ccz 0 1 2) b) *ᵥ
          (ancProj b *ᵥ (blockCNOT (Fin 3) *ᵥ tensorBlock ψ (magicState (Clifford.ccz 0 1 2)))) =
        ((Real.sqrt ((2 : ℝ) ^ Fintype.card (Fin 3)) : ℝ) : ℂ)⁻¹ •
          tensorBlock (Clifford.ccz 0 1 2 *ᵥ ψ) (Pi.single b 1) :=
    diag_gate_teleportation (Clifford.ccz_mem_unitaryGroup 0 1 2) ψ b
  rw [hcorr, ancProj3_eq_ancProj, cnot3_eq_blockCNOT, magicStateCCZ_eq_magicState,
    Matrix.smul_mulVec, htel, hsqrt, smul_smul, mul_comm]

/-- In `CCZ`-gate teleportation, each of the `8` ancilla `Z`-measurement outcomes `b : Fin 3 → F2`
occurs with probability `1/8` (times `⟨ψ, ψ⟩`), independent of the input state `ψ`. -/
theorem ccz_teleportation_prob (ψ : (Fin 3 → F2) → ℂ) (b : Fin 3 → F2) :
    star (ancProj3 b *ᵥ (cnot3 *ᵥ tensorBlock ψ magicStateCCZ)) ⬝ᵥ
        (ancProj3 b *ᵥ (cnot3 *ᵥ tensorBlock ψ magicStateCCZ)) =
      (1 / 8 : ℂ) * (star ψ ⬝ᵥ ψ) := by
  have hprob :
      star (ancProj b *ᵥ (blockCNOT (Fin 3) *ᵥ tensorBlock ψ (magicState (Clifford.ccz 0 1 2)))) ⬝ᵥ
          (ancProj b *ᵥ (blockCNOT (Fin 3) *ᵥ tensorBlock ψ (magicState (Clifford.ccz 0 1 2)))) =
        ((2 : ℂ) ^ Fintype.card (Fin 3))⁻¹ * (star ψ ⬝ᵥ ψ) :=
    diag_gate_teleportation_prob (Clifford.ccz_mem_unitaryGroup 0 1 2) ψ b
  rw [ancProj3_eq_ancProj, cnot3_eq_blockCNOT, magicStateCCZ_eq_magicState, hprob, Fintype.card_fin]
  norm_num

end GateTeleportation
