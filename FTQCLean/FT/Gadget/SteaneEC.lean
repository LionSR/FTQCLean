/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal

/-!
# Steane error correction for CSS codes

For a CSS code the syndrome can be extracted transversally. To read the bit flips, an ancilla
block is prepared in the encoded state `|+_L⟩ ∝ ∑_{c ∈ C_z} |c⟩`, a transversal CNOT is applied
from the data block to the ancilla block, and the ancilla is measured qubit by qubit in the
computational basis. Each data basis state `|x⟩` adds `x` to the ancilla, so an outcome is
`c + x` for a codeword `c` of `C_z`; when the data carries the bit flips `e_x` on a code state,
whose basis states lie in `C_z`, the outcome lies in `C_z + e_x`, and its classical syndrome is
the syndrome of `e_x`: classical decoding of the outcome gives the syndrome of the bit flips.
Phase flips are read in the same way with the ancilla `|0_L⟩ ∝ ∑_{c ∈ C_x} H^{⊗n} |c⟩` and the
roles of the two blocks exchanged; since transversal Hadamards reverse the transversal CNOT, this
reduces to the statement for bit flips (`FT.SteaneEC.mulVec_eq_of_ne_zero_of_phaseFlip`).
The circuit is transversal: a fault in it touches one qubit of each block.

The statement is made for any data state supported on `{x | H (x + e) = 0}` and any ancilla
state supported on `{c | H c = 0}`, with `H` a check matrix of the classical code: every outcome
`m` of the ancilla with nonzero amplitude has `H m = H e` (`FT.SteaneEC.mulVec_eq_of_ne_zero`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.4 (the circuit for measuring the
syndrome of a CSS code, `|+_L⟩ ∝ ∑_{c_z ∈ C_z} |c_z⟩`, "bit-flip errors translate to bit-flip
errors at the first measurement outcome").

## Main definitions

* `FT.SteaneEC.blockState`: the product state of a data block and an ancilla block.

## Main statements

* `FT.SteaneEC.transversalCNOT_mulVec_apply`: the transversal CNOT on a state.
* `FT.SteaneEC.mulVec_eq_of_ne_zero`: the outcomes of the ancilla carry the syndrome of the
  bit flips of the data.
* `FT.SteaneEC.transversalH_mul_transversalCNOTRev`: transversal Hadamards reverse the direction
  of the transversal CNOT.
* `FT.SteaneEC.mulVec_eq_of_ne_zero_of_phaseFlip`: with the ancilla `|0_L⟩`, the transversal
  CNOT from the ancilla to the data and a measurement of the ancilla in the `X` basis, the
  outcomes carry the syndrome of the phase flips of the data.
-/

open Matrix
open scoped Kronecker

namespace FT.SteaneEC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product state of the data block `false` in the state `χ` and the ancilla block `true`
in the state `φ`. -/
def blockState (χ φ : (ι → F2) → ℂ) : (Bool × ι → F2) → ℂ :=
  fun s => χ (fun i => s (false, i)) * φ (fun i => s (true, i))

/-- The transversal CNOT from the block `false` to the block `true`, as a permutation of basis
states: the amplitude of `s'` after it is the amplitude before it of `s'` with the block `false`
added to the block `true`. -/
theorem transversalCNOT_mulVec_apply (v : (Bool × ι → F2) → ℂ) (s' : Bool × ι → F2) :
    (Clifford.transversalCNOT ι *ᵥ v) s' =
      v (fun p => if p.1 then s' (true, p.2) + s' (false, p.2) else s' (false, p.2)) := by
  set f : (Bool × ι → F2) → Bool × ι → F2 :=
    fun s p => if p.1 then s (true, p.2) + s (false, p.2) else s (false, p.2) with hf
  have hinv : ∀ s, f (f s) = s := fun s => by
    funext p
    rcases p with ⟨b, i⟩
    cases b <;> simp [hf, add_assoc, CharTwo.add_self_eq_zero]
  have hiff : ∀ s, (s' = f s) ↔ (s = f s') := fun s =>
    ⟨fun h => by rw [h, hinv], fun h => by rw [h, hinv]⟩
  simp only [mulVec, dotProduct, Clifford.transversalCNOT, of_apply]
  change ∑ s, (if s' = f s then (1 : ℂ) else 0) * v s = v (f s')
  simp only [hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Steane syndrome extraction** (Trivedi, NAT3045 (2026), Part 3, §2.4). Let the data block
be in a state supported on `{x | H (x + e) = 0}` (a code state with the bit flips `e`) and the
ancilla block in a state supported on `{c | H c = 0}` (such as `|+_L⟩`). After the transversal
CNOT from the data to the ancilla, every ancilla outcome `m` with nonzero amplitude has the
classical syndrome `H m = H e` of the bit flips. -/
theorem mulVec_eq_of_ne_zero {ρ : Type*} (H : Matrix ρ ι F2) (e : ι → F2)
    {χ φ : (ι → F2) → ℂ} (hχ : ∀ x, χ x ≠ 0 → H *ᵥ (x + e) = 0)
    (hφ : ∀ c, φ c ≠ 0 → H *ᵥ c = 0) (s' : Bool × ι → F2)
    (hs' : (Clifford.transversalCNOT ι *ᵥ blockState χ φ) s' ≠ 0) :
    H *ᵥ (fun i => s' (true, i)) = H *ᵥ e := by
  rw [transversalCNOT_mulVec_apply, blockState] at hs'
  simp only [Bool.false_eq_true, ite_false, ite_true] at hs'
  have hx := hχ _ (left_ne_zero_of_mul hs')
  have hy := hφ _ (right_ne_zero_of_mul hs')
  have hsum : (fun i => s' (true, i)) =
      (fun i => s' (true, i) + s' (false, i)) + ((fun i => s' (false, i)) + e) + e := by
    funext i
    simp only [Pi.add_apply]
    ring_nf
    simp [CharTwo.two_eq_zero]
  rw [hsum, mulVec_add, mulVec_add, hx, hy, zero_add, zero_add]

/-! ### The phase-flip half -/

/-- The transversal CNOT from the block `true` (control) to the block `false` (target): the
amplitude of `s'` after it is the amplitude before it of `s'` with the block `true` added to the
block `false`. -/
def transversalCNOTRev : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Matrix.of fun s' s =>
    if s' = fun p => if p.1 then s (true, p.2) else s (false, p.2) + s (true, p.2) then 1 else 0

/-- The two blocks paired qubit by qubit: the state of qubit `i` of both blocks. -/
def pairEquiv : (Bool × ι → F2) ≃ (ι → F2 × F2) where
  toFun s i := (s (false, i), s (true, i))
  invFun t p := if p.1 then (t p.2).2 else (t p.2).1
  left_inv s := by
    funext p
    rcases p with ⟨b, i⟩
    cases b <;> rfl
  right_inv t := by
    funext i
    simp

/-- The CNOT on one pair of qubits, from the first to the second. -/
def cnotPair : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun a b => if a = (b.1, b.2 + b.1) then 1 else 0

/-- The CNOT on one pair of qubits, from the second to the first. -/
def cnotPairRev : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun a b => if a = (b.1 + b.2, b.2) then 1 else 0

omit [DecidableEq ι] in
private theorem of_ite_eq_piKronecker {F : (Bool × ι → F2) → Bool × ι → F2} {g : F2 × F2 → F2 × F2}
    (hF : ∀ s i, pairEquiv (F s) i = g (pairEquiv s i)) :
    (Matrix.of fun s' s => if s' = F s then (1 : ℂ) else 0) =
      (Matrix.piKronecker fun _ : ι => Matrix.of fun a b => if a = g b then (1 : ℂ) else 0
        ).submatrix pairEquiv pairEquiv := by
  ext s' s
  simp only [of_apply, submatrix_apply, Matrix.piKronecker_apply, Finset.prod_boole]
  congr 1
  apply propext
  rw [← (pairEquiv (ι := ι)).injective.eq_iff, funext_iff]
  simp [hF]

private theorem transversalCNOT_eq_piKronecker :
    Clifford.transversalCNOT ι = (Matrix.piKronecker fun _ : ι => cnotPair).submatrix
      pairEquiv pairEquiv :=
  of_ite_eq_piKronecker fun _ _ => rfl

omit [DecidableEq ι] in
private theorem transversalCNOTRev_eq_piKronecker :
    transversalCNOTRev (ι := ι) = (Matrix.piKronecker fun _ : ι => cnotPairRev).submatrix
      pairEquiv pairEquiv :=
  of_ite_eq_piKronecker fun _ _ => rfl

private theorem transversalH_eq_piKronecker :
    Clifford.transversalH (Bool × ι) = (Matrix.piKronecker fun _ : ι =>
      Qubit.hadamard ⊗ₖ Qubit.hadamard).submatrix pairEquiv pairEquiv := by
  ext s' s
  simp only [Clifford.transversalH, Matrix.piKronecker_apply, submatrix_apply, kroneckerMap_apply,
    Fintype.prod_prod_type, Fintype.prod_bool, pairEquiv, Equiv.coe_fn_mk,
    Finset.prod_mul_distrib]
  ring

private theorem hadamard_apply_of_eq_zero_left (b : F2) :
    Qubit.hadamard 0 b = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [Qubit.hadamard]

private theorem hadamard_apply_of_eq_zero_right (a : F2) :
    Qubit.hadamard a 0 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [Qubit.hadamard]

private theorem hadamard_one_one : Qubit.hadamard 1 1 = -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [Qubit.hadamard, ZMod.val_one]

/-- The Hadamard on both qubits of a pair exchanges the two directions of the CNOT. -/
private theorem hadamard_kron_mul_cnotPairRev :
    (Qubit.hadamard ⊗ₖ Qubit.hadamard) * cnotPairRev =
      cnotPair * (Qubit.hadamard ⊗ₖ Qubit.hadamard) := by
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp only [mul_apply, Fintype.sum_prod_type, F2.sum_univ_two, kroneckerMap_apply, cnotPair,
    cnotPairRev, of_apply]
  rcases F2.eq_zero_or_eq_one a' with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b' with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp +decide [hadamard_apply_of_eq_zero_left, hadamard_apply_of_eq_zero_right,
      hadamard_one_one]

/-- **Transversal Hadamards reverse the transversal CNOT**: `H^{⊗2n} CNOT_{true → false} =
CNOT_{false → true} H^{⊗2n}`. -/
theorem transversalH_mul_transversalCNOTRev :
    Clifford.transversalH (Bool × ι) * transversalCNOTRev =
      Clifford.transversalCNOT ι * Clifford.transversalH (Bool × ι) := by
  rw [transversalH_eq_piKronecker, transversalCNOTRev_eq_piKronecker,
    transversalCNOT_eq_piKronecker, submatrix_mul_equiv, submatrix_mul_equiv,
    Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    hadamard_kron_mul_cnotPairRev]

/-- Transversal Hadamards on both blocks of a product state act on each block. -/
theorem transversalH_mulVec_blockState (χ φ : (ι → F2) → ℂ) :
    Clifford.transversalH (Bool × ι) *ᵥ blockState χ φ =
      blockState (Clifford.transversalH ι *ᵥ χ) (Clifford.transversalH ι *ᵥ φ) := by
  funext s'
  let e : (ι → F2) × (ι → F2) ≃ (Bool × ι → F2) :=
    { toFun := fun xy p => if p.1 then xy.2 p.2 else xy.1 p.2
      invFun := fun s => (fun i => s (false, i), fun i => s (true, i))
      left_inv := fun xy => by simp
      right_inv := fun s => by
        funext p
        rcases p with ⟨b, i⟩
        cases b <;> rfl }
  simp only [mulVec, dotProduct, blockState, Clifford.transversalH, Matrix.piKronecker_apply]
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [e, Equiv.coe_fn_mk, Fintype.prod_prod_type, Fintype.prod_bool, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- **Steane syndrome extraction for phase flips** (Trivedi, NAT3045 (2026), Part 3, §2.4,
"phase-flip errors translate to bit-flip errors" at the second measurement). Let the data block
`false` be in a state `ψ` whose transversal Hadamard transform is supported on
`{x | H (x + e) = 0}` (a code state with the phase flips `e`, for `H` a check matrix of the
classical code `C_x`) and the ancilla block `true` in a state `φ` whose transform is supported on
`{c | H c = 0}` (such as `|0_L⟩ ∝ ∑_{c ∈ C_x} H^{⊗n} |c⟩`). Apply the transversal CNOT from the
ancilla to the data, then transversal Hadamards (on the ancilla this is the measurement in the
`X` basis; on the data it does not change the distribution of the ancilla outcomes). Every
ancilla outcome `m` with nonzero amplitude has the classical syndrome `H m = H e` of the phase
flips. -/
theorem mulVec_eq_of_ne_zero_of_phaseFlip {ρ : Type*} (H : Matrix ρ ι F2) (e : ι → F2)
    {ψ φ : (ι → F2) → ℂ} (hψ : ∀ x, (Clifford.transversalH ι *ᵥ ψ) x ≠ 0 → H *ᵥ (x + e) = 0)
    (hφ : ∀ c, (Clifford.transversalH ι *ᵥ φ) c ≠ 0 → H *ᵥ c = 0) (s' : Bool × ι → F2)
    (hs' : (Clifford.transversalH (Bool × ι) *ᵥ (transversalCNOTRev *ᵥ blockState ψ φ)) s' ≠ 0) :
    H *ᵥ (fun i => s' (true, i)) = H *ᵥ e := by
  rw [mulVec_mulVec, transversalH_mul_transversalCNOTRev, ← mulVec_mulVec,
    transversalH_mulVec_blockState] at hs'
  exact mulVec_eq_of_ne_zero H e hψ hφ s' hs'

end FT.SteaneEC
