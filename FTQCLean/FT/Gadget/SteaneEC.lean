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
roles of the two blocks exchanged, which after transversal Hadamards is the same statement.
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
-/

open Matrix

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

end FT.SteaneEC
