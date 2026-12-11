/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Model

/-!
# Hamiltonian models exist: the sequential schedule

The Hamiltonian model `QHam.HamModel` of Definition 15.2 asks for a system Hamiltonian that
performs the ideal circuit, measurements included, by a unitary evolution of the qubits and the
cells of the record. This file shows that the model has instances on every circuit of the tower,
with any bath: every ideal location is the evolution over one time step of a constant Hermitian
matrix on its cell and its qubits, and with one location per time step any bounded Hamiltonian
of the bath and any coupling of the qubits to the bath, switched on at the qubits of the current
location, give a model with at most two coupling terms at each location. So the hypotheses of
`QHam.exists_level_polylog_of_hamModel` are satisfied with `m = 2`.

## Main statements

* `QHam.stepExp_smul_of_isIdempotentElem`, `QHam.stepExp_of_mul_self_eq_one`: the exponential of
  a multiple of an idempotent, and the generator `(π / 2) (1 - V)` of an involution `V`.
* `QHam.stepExp_cellMat_of_involution`: an involution on a cell and the qubits whose column at
  the clear cell is a family of Kraus operators performs the location with these operators.
* `QHam.exists_ideal_generator`: every ideal location has a Hermitian generator.
* `QHam.exists_hamModel`: the sequential Hamiltonian model with a given bath Hamiltonian and
  given couplings of the qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

omit [NormOneClass A] in
/-- The exponential of a multiple of an idempotent: `exp (z P) = 1 + (e ^ z - 1) P`. -/
theorem exp_smul_of_isIdempotentElem {P : A} (hP : IsIdempotentElem P) (z : ℂ) :
    NormedSpace.exp (z • P) = 1 + (Complex.exp z - 1) • P := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • P)
  have h2 : HasSum (fun n : ℕ => ((n.factorial⁻¹ : ℂ) * z ^ n) • P +
      (if n = 0 then 1 - P else 0)) (Complex.exp z • P + (1 - P)) := by
    refine HasSum.add ?_ (hasSum_ite_eq 0 (1 - P))
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z
    simp only [smul_eq_mul] at h
    rw [Complex.exp_eq_exp_ℂ]
    exact h.smul_const P
  have heq : (fun n : ℕ => (n.factorial⁻¹ : ℂ) • (z • P) ^ n) = fun n : ℕ =>
      ((n.factorial⁻¹ : ℂ) * z ^ n) • P + (if n = 0 then 1 - P else 0) := by
    funext n
    rcases n with _ | n
    · simp
    · simp [smul_pow, hP.pow_succ_eq, smul_smul]
  rw [heq] at h1
  rw [h1.unique h2, sub_smul, one_smul]
  abel

omit [NormOneClass A] in
/-- The evolution over one time step of the generator `(π / 2) (1 - V)` of an involution `V` is
`V`. -/
theorem stepExp_halfPi_of_mul_self_eq_one {V : A} (hV : V * V = 1) :
    stepExp (((Real.pi / 2 : ℝ) : ℂ) • (1 - V)) 1 = V := by
  have hP : IsIdempotentElem ((1 / 2 : ℂ) • (1 - V)) := by
    simp only [IsIdempotentElem, smul_mul_smul_comm, sub_mul, mul_sub, hV, one_mul, mul_one]
    module
  rw [stepExp, smul_smul, show -((1 : ℝ) : ℂ) * Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
      (-(Real.pi * Complex.I)) * (1 / 2 : ℂ) by push_cast; ring, ← smul_smul,
    exp_smul_of_isIdempotentElem hP, Complex.exp_neg, Complex.exp_pi_mul_I, smul_smul]
  norm_num

omit [NormOneClass A] in
/-- The evolution over one time step of `θ Z` for an involution `Z`:
`e ^ (-i θ) (1 + Z) / 2 + e ^ (i θ) (1 - Z) / 2`. -/
theorem stepExp_smul_of_mul_self_eq_one {Z : A} (hZ : Z * Z = 1) (θ : ℝ) :
    stepExp ((θ : ℂ) • Z) 1 = Complex.exp (-(θ * Complex.I)) • ((1 / 2 : ℂ) • (1 + Z)) +
      Complex.exp (θ * Complex.I) • ((1 / 2 : ℂ) • (1 - Z)) := by
  set P := (1 / 2 : ℂ) • (1 + Z)
  set R := (1 / 2 : ℂ) • (1 - Z)
  have hPR : P * R = 0 := by
    simp only [P, R, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hZ]
    module
  have hRP : R * P = 0 := by
    simp only [P, R, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hZ]
    module
  have hP : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    simp only [P, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hZ]
    module
  have hR : IsIdempotentElem R := by
    rw [IsIdempotentElem]
    simp only [R, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hZ]
    module
  have hZPR : (-((1 : ℝ) : ℂ) * Complex.I) • ((θ : ℂ) • Z) =
      (-(θ * Complex.I)) • P + (θ * Complex.I) • R := by
    simp only [P, R]
    push_cast
    module
  have hc : Commute P R := by rw [Commute, SemiconjBy, hPR, hRP]
  have h1 : (1 : A) = P + R := by simp only [P, R]; module
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  clear_value P R
  rw [stepExp, hZPR, NormedSpace.exp_add_of_commute ((hc.smul_right _).smul_left _),
    exp_smul_of_isIdempotentElem hP, exp_smul_of_isIdempotentElem hR]
  simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, hPR, smul_zero, add_zero]
  rw [h1]
  module

set_option linter.unusedSectionVars false in
/-- **The exponential of a multiple of an idempotent**:
`exp (-i Δ c P) = 1 + (e ^ (-i Δ c) - 1) P`. -/
theorem stepExp_smul_of_isIdempotentElem {P : A} (hP : IsIdempotentElem P) (c Δ : ℝ) :
    stepExp ((c : ℂ) • P) Δ = 1 + (Complex.exp (-(Δ * c) * Complex.I) - 1) • P := by
  rw [stepExp, smul_smul, exp_smul_of_isIdempotentElem hP]
  ring_nf

set_option linter.unusedSectionVars false in
/-- **An involution is the evolution over one time step of the generator**
`(π / 2) (1 - V)`. -/
theorem stepExp_of_mul_self_eq_one {V : A} (hV : V * V = 1) :
    stepExp (((Real.pi / 2 : ℝ) : ℂ) • (1 - V)) 1 = V :=
  stepExp_halfPi_of_mul_self_eq_one hV

end Banach

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Cell

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [CompleteSpace H] in
/-- `cellMat l` commutes with differences. -/
theorem cellMat_sub (l : L) (k k' : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l (k - k') = cellMat l k - cellMat l k' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ k', cellMat_add, cellMat_smul]
  module

omit [CompleteSpace H] in
/-- **The operator of a matrix on the states whose cell is clear**: if the column of `W` at the
clear cell is the family `K`, then `cellMat l W` acts on these states as the location operator of
`K`. -/
theorem cellMat_apply_of_clear (l : L) {W : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b x y, W (b, x) (false, y) = K b x y)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    cellMat l W Ψ = slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  ext p
  rw [cellMat_apply, slotOp_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_eq_zero fun y _ => by rw [hΨ _ (Function.update_self _ _ _), smul_zero], zero_add]
  simp [hK]

/-- **An involution on a cell and the qubits performs a location**: if the column of the
involution `V` at the clear cell is the family `K` of Kraus operators, the evolution over one
time step of `(π / 2) (1 - V)` is, on the states whose cell is clear, the location operator of
`K`. -/
theorem stepExp_cellMat_of_involution (l : L)
    {V : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hV : V * V = 1)
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (hK : ∀ b x y, V (b, x) (false, y) = K b x y)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    stepExp (cellMat l (((Real.pi / 2 : ℝ) : ℂ) • (1 - V)) : CoherentTower.Op (Cfg L Q) H) 1 Ψ =
      slotOp l K (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  have hVV : (cellMat l V : CoherentTower.Op (Cfg L Q) H) * cellMat l V = 1 := by
    rw [← cellMat_mul, hV, cellMat_one]
  rw [cellMat_smul, cellMat_sub, cellMat_one, stepExp_halfPi_of_mul_self_eq_one hVV]
  exact cellMat_apply_of_clear l K hK hΨ

end Cell

variable {Out : Type}

-- SKEL unit=g15.ham_instance size=L route=cases on the location and its flags (STower.skraus,
--   HTower.hkraus, CSSTower baseKraus at the zero fault). Unitary gates (wait, Hadamard, CNOT):
--   V = the gate on the qubits at both cell values. Measurement of q: the CNOT from q to the
--   cell; preparation of q: the swap of q and the cell; in the X basis conjugate by the Hadamard
--   of q. These V are Hermitian involutions with blocks local on the qubits of the location, and
--   stepExp_cellMat_of_involution applies with k = (π / 2) (1 - V). Phase gate and its adjoint:
--   k = ± (π / 4) times the diagonal sign matrix of q at both cell values, by
--   stepExp_smul_of_isIdempotentElem for the two diagonal projectors (they commute:
--   NormedSpace.exp_add_of_commute)
/-- **Every ideal location has a Hermitian generator**: a constant Hermitian matrix on the cell
and the qubits of the location whose evolution over one time step is, on the states whose cell is
clear, the ideal location written coherently into the cell. -/
theorem exists_ideal_generator (D : STower.Circuit Out) (x : D.L × CSSTower.Op D.Q) :
    ∃ k : Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ, k.IsHermitian ∧
      (∀ b b', IsLocalMat (opSupp x.2) (cellBlock k b b')) ∧
      ∀ Ψ : StateSp (Cfg D.L D.Q) H, (∀ p : Cfg D.L D.Q, p.1 x.1 = true → Ψ p = 0) →
        stepExp (cellMat x.1 k : CoherentTower.Op (Cfg D.L D.Q) H) 1 Ψ =
          slotOp x.1 (idealK D x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  sorry

-- SKEL unit=g15.ham_instance size=L route=steps = the length of the program, time l = the index
--   of l among the labels (sorted and never equal at two places, by D.nodup); k l constant, from
--   exists_ideal_generator at the location of l (timeOrderedExp_const for k_ideal). Two coupling
--   terms: at a time of the step j < length, the term a is g q at the a-th qubit q of the j-th
--   location (one qubit for prep, meas, wait; control and target for cnot) and 0 if there is
--   none or after the end; cloc j a = the label of the j-th location when that qubit exists and
--   none otherwise. Continuity on a step: s ↦ g q (j + s). The count at a label is at most 2
--   (only the pairs (j, a) with j its index)
/-- **Hamiltonian models exist** (non-vacuity of `QHam.HamModel`). For every nonempty circuit,
every bounded self-adjoint continuous Hamiltonian of the bath and every family of couplings of
the qubits to the bath of norm at most `η`, there is a Hamiltonian model with one location per
time step, this bath Hamiltonian, two coupling terms of norm at most `η`, at most two of them at
each location, in which during the step of a location the coupling is the sum of the couplings
of the qubits of this location. -/
theorem exists_hamModel (D : STower.Circuit Out) (hD : D.prog ≠ [])
    (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) (hBc : Continuous HB)
    (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hg : ∀ q s, IsSelfAdjoint (g q s))
    (hgm : ∀ q s, g q s ∈ qloc D.L H {q}) (hgc : ∀ q, Continuous (g q))
    {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel D H 1, M.steps = D.prog.length ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ (j : ℕ) (hj : j < D.prog.length), ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∑ a, M.hSB a (j + s) = ∑ q ∈ opSupp (D.prog[j]).2, g q (j + s) := by
  sorry

end QHam
