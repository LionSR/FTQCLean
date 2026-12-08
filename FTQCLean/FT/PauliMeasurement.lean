/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CatState
import FTQCLean.FT.GateTeleportation
import FTQCLean.FT.Transversal

/-!
# Measuring a Pauli operator with one ancilla and with a cat state

The naive circuit measuring a Pauli operator `P` prepares an ancilla in `|+⟩ = H |0⟩`, applies
`P` to the data controlled by the ancilla, applies `H` to the ancilla and measures it in the
computational basis. The outcome-`a` branch of the output is `½ (I + (−1)^a P) |ψ⟩`: the circuit
measures `P`. Shor's fault-tolerant variant replaces the ancilla qubit by an `n`-qubit cat state,
applies the factor `P_i` of `P = P₁ ⊗ ⋯ ⊗ P_n` controlled by the `i`-th cat qubit (a transversal
operation), applies `H^{⊗n}` to the cat qubits and measures them; the outcome-`b` branch is
`2^{−n/2} 2^{−1/2} (I + (−1)^{wt b} P) |ψ⟩`, so the parity of the outcomes is the eigenvalue of
`P`.

We prove both identities for an arbitrary ancilla state through one formula
(`FT.ancillaBranch_measure`), and then the effect of a single error on the cat state, as listed
in the notes: a `Z` error flips the outcome but leaves the state correct, an `X` error at qubit
`j` leaves the outcome correct but applies the single-qubit error `P_j` to the data, and a `Y`
error does both.

Registers. The joint state of data and ancilla is a function on pairs `(s, a)` of a data
configuration `s` and an ancilla configuration `a`; product states are `FT.tensorState ψ φ`, and
`FT.ancillaBranch Φ b` is the (unnormalized) data state `⟨b|Φ⟩` left after the ancilla outcome
`b`. An ancilla-controlled family of data operators `M a` is the block-diagonal matrix
`Matrix.blockDiagonal M`.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (the circuit `|Ψ_out⟩`, the
transversal measurement strategy with `|Φ_out⟩` and `⟨b|Φ_out⟩`, and cases (i)–(iii) for a
single error in the cat state).

## Main definitions

* `FT.tensorState`, `FT.ancillaBranch`: product states and branches.
* `FT.ctrlPow U a`: the data operator `⊗_i U_i^{a_i}` applied for the ancilla configuration `a`.

## Main statements

* `FT.ancillaBranch_measure`: the branch of `(1 ⊗ H) · ctrl(M) · (ψ ⊗ φ)` at outcome `b` is
  `∑_a H_{ba} φ_a M_a ψ`.
* `FT.oneAncilla_measurement`: the one-ancilla measurement identity.
* `FT.pauliProj_mul_self`, `FT.mul_pauliProj`: `½ (I ± P)` is the projection onto the
  `±1` eigenspace of an involution `P`.
* `FT.catMeasurement`: the cat-state measurement identity, for `|cat⟩` and `|cat⁻⟩`.
* `FT.catMeasurement_Z_error`, `FT.catMeasurement_X_error`, `FT.catMeasurement_Y_error`:
  cases (ii), (i) and (iii) of the notes.
-/

open Matrix Kronecker

namespace FT

/-! ### Product states, branches and the general identity -/

section General

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The product state `ψ ⊗ φ` of a data state `ψ` and an ancilla state `φ`. -/
def tensorState (ψ : m → ℂ) (φ : n → ℂ) : m × n → ℂ := fun p => ψ p.1 * φ p.2

/-- The data state `⟨b|Φ⟩` left in the joint state `Φ` when the ancilla is found in the basis
state `b` (unnormalized). -/
def ancillaBranch (Φ : m × n → ℂ) (b : n) : m → ℂ := fun s => Φ (s, b)

omit [DecidableEq m] [DecidableEq n] in
/-- A Kronecker product acts factorwise on product states. -/
theorem kronecker_mulVec_tensorState (A : Matrix m m ℂ) (B : Matrix n n ℂ) (ψ : m → ℂ)
    (φ : n → ℂ) : (A ⊗ₖ B) *ᵥ tensorState ψ φ = tensorState (A *ᵥ ψ) (B *ᵥ φ) := by
  funext p
  simp only [tensorState, mulVec, dotProduct, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The branch at the ancilla outcome `b` of the circuit that applies the ancilla-controlled
operators `M a` to the data and then `H` to the ancilla, on the input `ψ ⊗ φ`, is
`∑_a H_{b a} φ_a M_a ψ` (Trivedi, NAT3045 (2026), Part 3, §2.2: the computation of `|Ψ_out⟩`
and of `⟨b|Φ_out⟩`). -/
theorem ancillaBranch_measure (H : Matrix n n ℂ) (M : n → Matrix m m ℂ) (ψ : m → ℂ)
    (φ : n → ℂ) (b : n) :
    ancillaBranch (((1 ⊗ₖ H) * blockDiagonal M) *ᵥ tensorState ψ φ) b =
      ∑ a, (H b a * φ a) • (M a *ᵥ ψ) := by
  funext s
  simp only [ancillaBranch, ← mulVec_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct, kronecker_apply, blockDiagonal_apply, Fintype.sum_prod_type,
    one_apply, tensorState, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [Fintype.sum_eq_single s (fun x hx => by simp [Ne.symm hx])]
  simp only [ite_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- The projection `½ (I + ε P)` onto the `ε`-eigenspace of an involution `P`, `ε = ±1`, is
idempotent (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem pauliProj_mul_self {P : Matrix m m ℂ} (hP : P * P = 1) {ε : ℂ} (hε : ε * ε = 1) :
    ((2 : ℂ)⁻¹ • (1 + ε • P)) * ((2 : ℂ)⁻¹ • (1 + ε • P)) = (2 : ℂ)⁻¹ • (1 + ε • P) := by
  rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, hε, one_smul]
  module

/-- The range of `I + ε P` lies in the `ε`-eigenspace of the involution `P`: `P (I + ε P) =
ε (I + ε P)` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
theorem mul_pauliProj {P : Matrix m m ℂ} (hP : P * P = 1) {ε : ℂ} (hε : ε * ε = 1) :
    P * (1 + ε • P) = ε • (1 + ε • P) := by
  rw [mul_add, Matrix.mul_one, Matrix.mul_smul, hP, smul_add, smul_smul, hε, one_smul,
    add_comm]

end General

/-! ### The one-ancilla measurement -/

section OneAncilla

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **One-ancilla measurement of `P`.** Prepare the ancilla in `|0⟩`, apply `H` to it, apply
`P` controlled by it, apply `H` again and measure it: the branch at outcome `a` is
`½ (I + (−1)^a P) |ψ⟩` (Trivedi, NAT3045 (2026), Part 3, §2.2, the formula for `|Ψ_out⟩`). -/
theorem oneAncilla_measurement (P : Matrix m m ℂ) (ψ : m → ℂ) (a : F2) :
    ancillaBranch (((1 ⊗ₖ Qubit.hadamard) * blockDiagonal (fun c : F2 => P ^ c.val) *
        (1 ⊗ₖ Qubit.hadamard)) *ᵥ tensorState ψ GateTeleportation.ketZero) a =
      (2 : ℂ)⁻¹ • ((1 + (-1 : ℂ) ^ a.val • P) *ᵥ ψ) := by
  rw [← mulVec_mulVec, kronecker_mulVec_tensorState, one_mulVec,
    GateTeleportation.hadamard_mulVec_ketZero, ancillaBranch_measure,
    show ∀ f : F2 → m → ℂ, ∑ x, f x = f 0 + f 1 from fun f => Fin.sum_univ_two f]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [Qubit.hadamard, Matrix.smul_apply, of_apply, smul_eq_mul, GateTeleportation.ketPlus,
    add_mulVec, one_mulVec, smul_mulVec]
  rw [show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl, mul_zero, mul_one, pow_zero,
    pow_zero, pow_one, one_mulVec, mul_one]
  rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-1) ^ a.val * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
    (2⁻¹ * (-1) ^ a.val : ℂ) by rw [← h2]; ring, h2]
  module

end OneAncilla

/-! ### The cat-state measurement -/

section Cat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The data operator `⊗_i U_i^{a_i}` that the transversal controlled gates apply when the cat
qubits are in the configuration `a` (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
noncomputable def ctrlPow (U : ι → Matrix F2 F2 ℂ) (a : ι → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  piKron fun i => U i ^ (a i).val

/-- The sign `(−1)^x` of a bit. -/
private noncomputable def sgn (x : F2) : ℂ := (-1) ^ x.val

private theorem sgn_add (x y : F2) : sgn (x + y) = sgn x * sgn y := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;> simp [sgn, show (1 + 1 : F2) = 0 from rfl,
      show (1 : F2).val = 1 from rfl]

private theorem sgn_mul_val (x y : F2) : (-1 : ℂ) ^ (x.val * y.val) = sgn (x * y) := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
      simp [sgn, show (1 : F2).val = 1 from rfl]

omit [DecidableEq ι] in
private theorem prod_sgn (f : ι → F2) : ∏ i, sgn (f i) = sgn (∑ i, f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn_add]

omit [DecidableEq ι] in
/-- The parity of the outcome bits, as a sign, is `(−1)^{wt b}`. -/
theorem neg_one_pow_val_sum (b : ι → F2) :
    (-1 : ℂ) ^ (∑ i, b i).val = (-1) ^ hammingNorm b := by
  have h : (∑ i, b i) = ((hammingNorm b : ℕ) : F2) := by
    rw [hammingNorm, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (b i) with h | h <;> simp [h]
  rw [h, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- The entries of `H^{⊗n}`: `⟨b| H^{⊗n} |a⟩ = 2^{−n/2} (−1)^{b · a}`. -/
theorem transversalH_apply (b a : ι → F2) :
    Clifford.transversalH ι b a =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * (-1) ^ (b ⬝ᵥ a).val := by
  simp only [Clifford.transversalH, piKron_apply, Qubit.hadamard, Matrix.smul_apply, of_apply,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, sgn_mul_val]
  rw [prod_sgn]
  rfl

omit [DecidableEq ι] in
/-- The operator for the all-zero configuration is the identity. -/
@[simp] theorem ctrlPow_zero (U : ι → Matrix F2 F2 ℂ) : ctrlPow U 0 = 1 := by
  simp [ctrlPow]

omit [DecidableEq ι] in
/-- The operator for the all-one configuration is `P = ⊗_i U_i`. -/
@[simp] theorem ctrlPow_one (U : ι → Matrix F2 F2 ℂ) : ctrlPow U 1 = piKron U := by
  simp [ctrlPow, show (1 : F2).val = 1 from rfl]

/-- The cat-state circuit: transversal controlled gates from the cat qubits to the data, then
`H^{⊗n}` on the cat qubits (Trivedi, NAT3045 (2026), Part 3, §2.2). -/
noncomputable def catCircuit (U : ι → Matrix F2 F2 ℂ) :
    Matrix ((ι → F2) × (ι → F2)) ((ι → F2) × (ι → F2)) ℂ :=
  (1 ⊗ₖ Clifford.transversalH ι) * blockDiagonal (ctrlPow U)

/-- The branch at outcome `b` of the cat-state circuit, for an ancilla state supported on
`0⋯0` and `1⋯1`. -/
private theorem catCircuit_branch_of_support (U : ι → Matrix F2 F2 ℂ) (ψ : (ι → F2) → ℂ)
    {φ : (ι → F2) → ℂ} {e f : ι → F2} (hef : e ≠ f) (hφ : ∀ a, a ≠ e → a ≠ f → φ a = 0)
    (b : ι → F2) :
    ancillaBranch (catCircuit U *ᵥ tensorState ψ φ) b =
      (Clifford.transversalH ι b e * φ e) • (ctrlPow U e *ᵥ ψ) +
        (Clifford.transversalH ι b f * φ f) • (ctrlPow U f *ᵥ ψ) := by
  rw [catCircuit, ancillaBranch_measure, Finset.sum_eq_add e f hef
    (fun a _ ha => by rw [hφ a ha.1 ha.2, mul_zero, zero_smul]) (by simp) (by simp)]

/-- **Cat-state measurement of `P = ⊗_i U_i`.** With the ancilla in `|cat_σ⟩` (so `|cat⟩` for
`σ = 0`), the branch at outcome `b` is `2^{−n/2} 2^{−1/2} (I + (−1)^σ (−1)^{wt b} P) |ψ⟩`; for
`σ = 0` the parity of the outcome is the eigenvalue of `P` (Trivedi, NAT3045 (2026), Part 3,
§2.2, the formula for `⟨b|Φ_out⟩`). -/
theorem catMeasurement [Nonempty ι] (U : ι → Matrix F2 F2 ℂ) (ψ : (ι → F2) → ℂ) (σ : F2)
    (b : ι → F2) :
    ancillaBranch (catCircuit U *ᵥ tensorState ψ (catState ι σ)) b =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        ((1 + ((-1 : ℂ) ^ σ.val * (-1) ^ hammingNorm b) • piKron U) *ᵥ ψ) := by
  rw [catCircuit_branch_of_support U ψ (zero_ne_one : (0 : ι → F2) ≠ 1)
    (fun a h0 h1 => catState_apply_of_ne h0 h1), transversalH_apply, transversalH_apply,
    catState_apply_zero, catState_apply_one, ctrlPow_zero, ctrlPow_one, dotProduct_zero,
    show (0 : F2).val = 0 from rfl, pow_zero, mul_one, one_mulVec, add_mulVec, one_mulVec,
    smul_mulVec, smul_add, smul_smul]
  have h1 : (b ⬝ᵥ (1 : ι → F2)) = ∑ i, b i := by simp [dotProduct]
  rw [h1, neg_one_pow_val_sum]
  congr 2
  ring

/-- **Case (ii): a `Z` error on the cat state.** With the ancilla in `Z_j |cat⟩`, the branch at
outcome `b` is the correct post-measurement state for the opposite outcome,
`2^{−n/2} 2^{−1/2} (I − (−1)^{wt b} P) |ψ⟩`: the outcome is wrong, the state is correct
(Trivedi, NAT3045 (2026), Part 3, §2.2, case (ii)). -/
theorem catMeasurement_Z_error (U : ι → Matrix F2 F2 ℂ) (ψ : (ι → F2) → ℂ) (j : ι)
    (b : ι → F2) :
    ancillaBranch (catCircuit U *ᵥ tensorState ψ (Pauli.toMatrix (Pauli.Z j) *ᵥ catState ι 0))
        b =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
        ((1 + (-(-1 : ℂ) ^ hammingNorm b) • piKron U) *ᵥ ψ) := by
  have : Nonempty ι := ⟨j⟩
  rw [toMatrix_Z_mulVec_catState, zero_add, catMeasurement, show (1 : F2).val = 1 from rfl,
    pow_one, neg_one_mul]

/-- The operator for the configuration `e_j` is the single-qubit operator `U_j` at qubit `j`. -/
theorem ctrlPow_single (U : ι → Matrix F2 F2 ℂ) (j : ι) :
    ctrlPow U (Pi.single j 1) = Qubit.onSite j (U j) := by
  rw [ctrlPow, Qubit.onSite]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij; simp [show (1 : F2).val = 1 from rfl]
  · simp [hij]

/-- The operator for the configuration `1 + e_j` is `P U_j` when `U_j² = 1`. -/
theorem ctrlPow_one_add_single {U : ι → Matrix F2 F2 ℂ} {j : ι} (hU : U j * U j = 1) :
    ctrlPow U (1 + Pi.single j 1) = piKron U * Qubit.onSite j (U j) := by
  rw [ctrlPow, Qubit.onSite, piKron_mul]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij
    simp [hU, show (1 + 1 : F2) = 0 from rfl]
  · simp [hij, show (1 : F2).val = 1 from rfl]

/-- `U_j` at qubit `j` commutes with `P = ⊗_i U_i`. -/
theorem onSite_mul_piKron (U : ι → Matrix F2 F2 ℂ) (j : ι) :
    Qubit.onSite j (U j) * piKron U = piKron U * Qubit.onSite j (U j) := by
  rw [Qubit.onSite, piKron_mul, piKron_mul]
  congr 1
  funext i
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Case (i): an `X` error on the cat state.** With the ancilla in `X_j |cat⟩` and `U_j² = 1`,
the branch at outcome `b` is `± E` applied to the correct post-measurement state, where
`E = U_j` at qubit `j` is a single-qubit error: the outcome is correct, the state carries one
error (Trivedi, NAT3045 (2026), Part 3, §2.2, case (i)). -/
theorem catMeasurement_X_error {U : ι → Matrix F2 F2 ℂ} {j : ι} (hU : U j * U j = 1)
    (ψ : (ι → F2) → ℂ) (σ : F2) (b : ι → F2) :
    ancillaBranch (catCircuit U *ᵥ tensorState ψ (Pauli.toMatrix (Pauli.X j) *ᵥ catState ι σ))
        b =
      (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (-1) ^ (b j).val) •
        (Qubit.onSite j (U j) *ᵥ
          ((1 + ((-1 : ℂ) ^ σ.val * (-1) ^ hammingNorm b) • piKron U) *ᵥ ψ)) := by
  have : Nonempty ι := ⟨j⟩
  have hne : (Pi.single j 1 : ι → F2) ≠ 1 + Pi.single j 1 := by
    intro h
    have := congrArg (· + Pi.single j 1) h
    simp only [add_assoc, F2.vec_add_self, add_zero] at this
    exact zero_ne_one this
  have hval : ∀ a : ι → F2, (Pauli.toMatrix (Pauli.X j) *ᵥ catState ι σ) a =
      catState ι σ (a + Pi.single j 1) := fun a => Pauli.toMatrix_X_mulVec_apply j _ a
  rw [catCircuit_branch_of_support U ψ hne (fun a h0 h1 => by
      rw [hval]
      refine catState_apply_of_ne (fun h => h0 ?_) (fun h => h1 ?_)
      · have := congrArg (· + Pi.single j 1) h
        simpa [add_assoc, F2.vec_add_self] using this
      · have := congrArg (· + Pi.single j 1) h
        simpa [add_assoc, F2.vec_add_self] using this),
    hval, hval, F2.vec_add_self, add_assoc, F2.vec_add_self, add_zero, catState_apply_zero,
    catState_apply_one, ctrlPow_single, ctrlPow_one_add_single hU, transversalH_apply,
    transversalH_apply, dotProduct_add, dotProduct_single, mul_one]
  have h1 : (b ⬝ᵥ (1 : ι → F2)) = ∑ i, b i := by simp [dotProduct]
  have hsgn : (-1 : ℂ) ^ (∑ i, b i + b j).val =
      (-1) ^ hammingNorm b * (-1) ^ (b j).val := by
    rw [← neg_one_pow_val_sum]
    exact sgn_add _ _
  rw [h1, hsgn, ← onSite_mul_piKron, ← mulVec_mulVec, add_mulVec,
    one_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
  module

/-- **Case (iii): a `Y` error on the cat state.** With the ancilla in `Y_j |cat⟩` and
`U_j² = 1`, the branch at outcome `b` is a multiple of `E` applied to the post-measurement state
of the opposite outcome: both the outcome and the state are wrong (Trivedi, NAT3045 (2026),
Part 3, §2.2, case (iii)). -/
theorem catMeasurement_Y_error {U : ι → Matrix F2 F2 ℂ} {j : ι} (hU : U j * U j = 1)
    (ψ : (ι → F2) → ℂ) (b : ι → F2) :
    ancillaBranch (catCircuit U *ᵥ tensorState ψ (Pauli.toMatrix (Pauli.Y j) *ᵥ catState ι 0))
        b =
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (-1) ^ (b j).val) •
        (Qubit.onSite j (U j) *ᵥ ((1 + (-(-1 : ℂ) ^ hammingNorm b) • piKron U) *ᵥ ψ)) := by
  have hlin : tensorState ψ (Complex.I • (Pauli.toMatrix (Pauli.X j) *ᵥ catState ι (0 + 1))) =
      Complex.I • tensorState ψ (Pauli.toMatrix (Pauli.X j) *ᵥ catState ι (0 + 1)) := by
    funext p; simp [tensorState]; ring
  have hbr : ∀ Φ : (ι → F2) × (ι → F2) → ℂ, ancillaBranch (Complex.I • Φ) b =
      Complex.I • ancillaBranch Φ b := fun Φ => rfl
  rw [toMatrix_Y_mulVec_catState, hlin, mulVec_smul, hbr, catMeasurement_X_error hU,
    smul_smul, zero_add, show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul]
  congr 1
  ring

end Cat

end FT
