/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.InterleavedConcatenation

/-!
# Iterated interleaved concatenation of CSS codes

For a sequence of CSS codes `C 0, C 1, …` with logical bases, Yamasaki and Koashi's code `Q^{(L)}`
is obtained by interleaving `C (L - 1)` over `Q^{(L-1)}`, starting from a single qubit. Its
parameters are the products `[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Supplemental Information, Section "Concatenated code
constructed from a sequence of quantum Hamming codes" (eqs. `n_L`, `k_L`, and Theorem
`general_rate`, first statement).

## Main definitions

* `CSSCode.IterIndex Q L`: the index type `Q (L - 1) × ⋯ × Q 0 × 1`.
* `CSSCode.iterBits`: the logical bit strings of the iterated code.
* `CSSCode.iterate C b L`: the code `Q^{(L)}`.

## Main statements

* `CSSCode.isLogicalBasis_iterate`: the logical basis of `Q^{(L)}`.
* `CSSCode.card_iterIndex`, `CSSCode.numLogical_iterate`, `CSSCode.distGE_iterate`: the iterated
  code is `[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]`, for CSS codes.
-/

open Finset Matrix Module

namespace CSSCode

/-- The code on one qubit with no stabilizers: one logical qubit, the start of the iteration. -/
def unitCode : CSSCode Unit where
  C_X := ⊥
  C_Z := ⊥
  orth := bot_le

theorem numLogical_unitCode : unitCode.toStabCode.numLogical = 1 := by
  have h := unitCode.numLogical_toStabCode_add
  change _ + finrank F2 (⊥ : LinearCode F2 Unit) + finrank F2 (⊥ : LinearCode F2 Unit) = _ at h
  simpa using h

theorem distGE_unitCode : unitCode.toStabCode.DistGE 1 := by
  rw [distGE_toStabCode_iff]
  refine ⟨fun x _ hx => ?_, fun x _ hx => ?_⟩ <;>
  · rw [Nat.lt_one_iff, hammingNorm_eq_zero] at hx
    rw [hx]
    exact Submodule.zero_mem _

/-- The logical basis `X̄ = X`, `Z̄ = Z` of `unitCode`. -/
theorem isLogicalBasis_unitCode : unitCode.IsLogicalBasis (fun _ : Unit => 1) fun _ => 1 := by
  refine ⟨fun _ => LinearCode.mem_dual.2 fun x hx => ?_, fun _ => LinearCode.mem_dual.2
    fun x hx => ?_, fun _ => by simp [dotProduct],
    fun k k' h => absurd (Subsingleton.elim k k') h, ?_⟩
  · rw [(Submodule.mem_bot F2).1 hx, zero_dotProduct]
  · rw [(Submodule.mem_bot F2).1 hx, zero_dotProduct]
  · rw [numLogical_unitCode, Fintype.card_unit]

/-- The index type `Q (L - 1) × (Q (L - 2) × ⋯ × (Q 0 × 1))` of the qubits, or of the logical
qubits, of an iterated interleaved concatenation. -/
def IterIndex (Q : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | L + 1 => Q L × IterIndex Q L

namespace IterIndex

variable (Q : ℕ → Type)

instance fintype [∀ l, Fintype (Q l)] : ∀ L, Fintype (IterIndex Q L)
  | 0 => inferInstanceAs (Fintype Unit)
  | L + 1 =>
    letI := fintype L
    inferInstanceAs (Fintype (Q L × IterIndex Q L))

instance decidableEq [∀ l, DecidableEq (Q l)] : ∀ L, DecidableEq (IterIndex Q L)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | L + 1 =>
    letI := decidableEq L
    inferInstanceAs (DecidableEq (Q L × IterIndex Q L))

end IterIndex

variable {Q K : ℕ → Type} [∀ l, Fintype (Q l)] [∀ l, Fintype (K l)] [∀ l, DecidableEq (K l)]

/-- The logical bit strings of the iterated interleaved concatenation: those of level `L` are
placed in the copy given by the lower logical index and encoded row by row. -/
def iterBits (lx : ∀ l, K l → Q l → F2) : ∀ L, IterIndex K L → IterIndex Q L → F2
  | 0 => fun _ _ => 1
  | L + 1 => fun p : K L × IterIndex K L => encode (iterBits lx L) (placeColumn p.2 (lx L p.1))

/-- The iterated interleaved concatenation with its logical basis. -/
def iterateAux (C : ∀ l, CSSCode (Q l)) {lx lz : ∀ l, K l → Q l → F2}
    (b : ∀ l, (C l).IsLogicalBasis (lx l) (lz l)) :
    ∀ L, {D : CSSCode (IterIndex Q L) // D.IsLogicalBasis (iterBits lx L) (iterBits lz L)}
  | 0 => ⟨unitCode, isLogicalBasis_unitCode⟩
  | L + 1 => ⟨(C L).interleave (iterateAux C b L).val (iterateAux C b L).property,
      (b L).interleave (iterateAux C b L).property⟩

/-- The iterated interleaved concatenation `Q^{(L)}` of a sequence of codes: the code of level
`l + 1` is `C l`, so that `Q^{(L+1)}` is `C L` interleaved over `Q^{(L)}`, and `Q^{(0)}` is a
single qubit (Yamasaki–Koashi, arXiv:2207.08826v3, the recursive construction of `Q^{(L)}`
for `l = L, L - 1, …, 1`, and eqs. `n_L`, `k_L`). -/
def iterate (C : ∀ l, CSSCode (Q l)) {lx lz : ∀ l, K l → Q l → F2}
    (b : ∀ l, (C l).IsLogicalBasis (lx l) (lz l)) (L : ℕ) : CSSCode (IterIndex Q L) :=
  (iterateAux C b L).val

variable (C : ∀ l, CSSCode (Q l)) {lx lz : ∀ l, K l → Q l → F2}
  (b : ∀ l, (C l).IsLogicalBasis (lx l) (lz l))

/-- The logical basis of `Q^{(L)}`, indexed by `K (L - 1) × ⋯ × K 0 × 1`. -/
theorem isLogicalBasis_iterate (L : ℕ) :
    (iterate C b L).IsLogicalBasis (iterBits lx L) (iterBits lz L) :=
  (iterateAux C b L).property

omit [∀ l, Fintype (K l)] [∀ l, DecidableEq (K l)] in
variable (Q) in
/-- `Q^{(L)}` has `∏_{l=1}^{L} n_l` qubits, `n_{l+1}` being the length of `C l`
(Yamasaki–Koashi, arXiv:2207.08826v3, eq. `n_L`). -/
theorem card_iterIndex (L : ℕ) :
    Fintype.card (IterIndex Q L) = ∏ l ∈ range L, Fintype.card (Q l) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [prod_range_succ, ← ih, mul_comm]
    exact Fintype.card_prod _ _

/-- `Q^{(L)}` encodes `∏_{l=1}^{L} k_l` logical qubits, `k_{l+1}` being the number of logical
qubits of `C l` (Yamasaki–Koashi, arXiv:2207.08826v3, eq. `k_L`). -/
theorem numLogical_iterate (L : ℕ) :
    (iterate C b L).toStabCode.numLogical = ∏ l ∈ range L, (C l).toStabCode.numLogical := by
  induction L with
  | zero => exact numLogical_unitCode
  | succ L ih =>
    rw [prod_range_succ, ← ih, mul_comm]
    exact numLogical_interleave _ (iterateAux C b L).property

/-- **`Q^{(L)}` has distance at least `∏_{l=1}^{L} d_l`** when the code `C l` of level `l + 1` has
distance at least `d l` (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_rate`, first
statement, for CSS codes). -/
theorem distGE_iterate {d : ℕ → ℕ} (hd : ∀ l, (C l).toStabCode.DistGE (d l)) (L : ℕ) :
    (iterate C b L).toStabCode.DistGE (∏ l ∈ range L, d l) := by
  induction L with
  | zero => exact distGE_unitCode
  | succ L ih =>
    rw [prod_range_succ, mul_comm]
    exact distGE_interleave _ (iterateAux C b L).property (hd L) ih

end CSSCode
