/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import Mathlib.Analysis.Complex.Basic

/-!
# Nondestructive measurement of `Z̄` through an ancilla block

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §8.1 (toric.tex lines 1458–1462): "To
measure `Z̄` of a code block without destroying the encoded state, we can prepare an ancilla
block in the encoded state `|0̄⟩`, and perform a bitwise CNOT from the block to be measured into
the ancilla. Then we can measure the ancilla by the destructive procedure just described."

The statements are for any CSS code (the toric and planar codes in particular), in the
computational basis of the `Z` measurement. The ancilla `|0̄⟩` is the uniform superposition of
the `X`-stabilizer vectors `C_X` (unnormalized: its squared norm is `|C_X|`). The bitwise CNOT
`|u⟩|v⟩ ↦ |u⟩|u + v⟩` turns `ψ ⊗ |0̄⟩` into the state with amplitude `ψ u` at `(u, w)` when
`w - u ∈ C_X`, and `0` otherwise (`DKLPMeasurement.cnotAmp`). A logical `Z̄` is a vector `z̄`
orthogonal to `C_X`; its value on an outcome `w` is the parity `z̄ ⬝ᵥ w` along the cycle.

* `DKLPMeasurement.parity_eq_of_cnotAmp_ne_zero`: **the readout parity is the data parity.**
  Every ancilla outcome `w` that occurs together with the data word `u` has `z̄ ⬝ᵥ w = z̄ ⬝ᵥ u`.
* `DKLPMeasurement.sum_normSq_cnotAmp_parity`: **Born rule.** The probability of reading the
  parity `b` on the ancilla is the probability of `Z̄ = (-1)^b` on the data block (both sides
  scaled by the squared norm `|C_X|` of the ancilla).
* `DKLPMeasurement.post_parity`, `DKLPMeasurement.post_add_mem`,
  `DKLPMeasurement.post_ne_zero_imp`: **the block is not destroyed.** After the outcome `w`,
  the data block is in the state `u ↦ ψ u [u ∈ w + C_X]`: an eigenvector of `Z̄` with eigenvalue
  `(-1)^{z̄ ⬝ᵥ w}`, invariant under the `X` stabilizers when `ψ` is, and supported inside the
  support of `ψ` (so inside the code space of the `Z` checks when `ψ` is).
* `DKLPMeasurement.post_eq_self_of_parity`: if the data block is already a `Z̄` eigenstate
  supported on one coset of `C_X`, the measurement leaves it unchanged.

The noisy readout of the ancilla is the destructive procedure of the same section
(`ToricDestructiveReadout`, `FT/Counting/ToricCircuit/ReadoutThreshold.lean`), and the faults of the
two blocks combine through the transversal CNOT as in `prob_logicalFailure_le_combine`.
-/

open Finset

namespace DKLPMeasurement

variable {ι : Type*}

open Classical in
/-- The state after the bitwise CNOT from the data block `ψ` into the ancilla `|0̄⟩`
(DKLP §8.1): the amplitude at data word `u` and ancilla word `w` is `ψ u` when `w - u ∈ C`
(`C` the `X`-stabilizer vectors), `0` otherwise. -/
noncomputable def cnotAmp (C : Submodule F2 (ι → F2)) (ψ : (ι → F2) → ℂ) (u w : ι → F2) : ℂ :=
  if w - u ∈ C then ψ u else 0

/-- **The readout parity is the data parity** (DKLP §8.1): for `z̄` orthogonal to `C`, every
outcome `w` of the ancilla occurring with the data word `u` has `z̄ ⬝ᵥ w = z̄ ⬝ᵥ u`. -/
theorem parity_eq_of_cnotAmp_ne_zero [Fintype ι] {C : Submodule F2 (ι → F2)} {zbar : ι → F2}
    (hz : ∀ c ∈ C, zbar ⬝ᵥ c = 0) {ψ : (ι → F2) → ℂ} {u w : ι → F2}
    (h : cnotAmp C ψ u w ≠ 0) : zbar ⬝ᵥ w = zbar ⬝ᵥ u := by
  unfold cnotAmp at h
  split_ifs at h with hc
  · have := hz _ hc
    rw [dotProduct_sub, sub_eq_zero] at this
    exact this
  · exact absurd rfl h

/-- **Born rule for the readout parity** (DKLP §8.1): the probability that the parity of the
ancilla outcome along `z̄` is `b` equals `|C|` times the probability that the data block has
`z̄ ⬝ᵥ u = b`. -/
theorem sum_normSq_cnotAmp_parity [Fintype ι] [DecidableEq ι] {C : Submodule F2 (ι → F2)}
    {zbar : ι → F2}
    (hz : ∀ c ∈ C, zbar ⬝ᵥ c = 0) (ψ : (ι → F2) → ℂ) (b : F2) :
    ∑ u, ∑ w, (if zbar ⬝ᵥ w = b then Complex.normSq (cnotAmp C ψ u w) else 0) =
      Nat.card C * ∑ u, (if zbar ⬝ᵥ u = b then Complex.normSq (ψ u) else 0) := by
  classical
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  -- substitute `w = u + c`
  rw [Fintype.sum_equiv (Equiv.addLeft u).symm _
    (fun c => if c ∈ C then (if zbar ⬝ᵥ u = b then Complex.normSq (ψ u) else 0) else 0)
    (fun w => ?_)]
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · have e : (Equiv.addLeft u).symm w = w - u := by simp [sub_eq_neg_add]
    rw [e]
    unfold cnotAmp
    by_cases hc : w - u ∈ C
    · have := hz _ hc
      rw [dotProduct_sub, sub_eq_zero] at this
      simp [hc, this]
    · simp [hc]

open Classical in
/-- The data block after the ancilla outcome `w` (DKLP §8.1), unnormalized: `ψ u` on the coset
`w + C`, `0` elsewhere. -/
noncomputable def post (C : Submodule F2 (ι → F2)) (ψ : (ι → F2) → ℂ) (w : ι → F2) :
    (ι → F2) → ℂ :=
  fun u => cnotAmp C ψ u w

/-- **The data block is left in a `Z̄` eigenstate** (DKLP §8.1): after the outcome `w`, the data
block is supported on words with `z̄ ⬝ᵥ u = z̄ ⬝ᵥ w`, i.e. it is an eigenvector of `Z̄` with
eigenvalue `(-1)^{z̄ ⬝ᵥ w}`. -/
theorem post_parity [Fintype ι] {C : Submodule F2 (ι → F2)} {zbar : ι → F2}
    (hz : ∀ c ∈ C, zbar ⬝ᵥ c = 0) {ψ : (ι → F2) → ℂ} {w u : ι → F2}
    (h : post C ψ w u ≠ 0) : zbar ⬝ᵥ u = zbar ⬝ᵥ w :=
  (parity_eq_of_cnotAmp_ne_zero hz h).symm

open Classical in
/-- **The `X` stabilizers still fix the data block** (DKLP §8.1): if `ψ` is invariant under
the `X`-stabilizer vectors, so is the post-measurement data block. -/
theorem post_add_mem {C : Submodule F2 (ι → F2)} {ψ : (ι → F2) → ℂ}
    (hψ : ∀ u, ∀ c ∈ C, ψ (u + c) = ψ u) (w u : ι → F2) {c : ι → F2} (hc : c ∈ C) :
    post C ψ w (u + c) = post C ψ w u := by
  have : w - (u + c) ∈ C ↔ w - u ∈ C := by
    rw [show w - (u + c) = (w - u) - c by abel]
    exact ⟨fun h => by simpa using C.add_mem h hc, fun h => C.sub_mem h hc⟩
  simp only [post, cnotAmp, hψ u c hc]
  exact if_congr this rfl rfl

/-- **The data block stays in the support of `ψ`** (DKLP §8.1): in particular it satisfies
every `Z` check that `ψ` satisfies. -/
theorem post_ne_zero_imp {C : Submodule F2 (ι → F2)} {ψ : (ι → F2) → ℂ} {w u : ι → F2}
    (h : post C ψ w u ≠ 0) : ψ u ≠ 0 := by
  simp only [post, cnotAmp] at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

/-- **A logical basis state is not disturbed** (DKLP §8.1): if `ψ` is supported on the coset
`w + C`, the post-measurement data block after the outcome `w` is `ψ` itself. -/
theorem post_eq_self_of_parity {C : Submodule F2 (ι → F2)} {ψ : (ι → F2) → ℂ} {w : ι → F2}
    (hψ : ∀ u, ψ u ≠ 0 → w - u ∈ C) : post C ψ w = ψ := by
  funext u
  simp only [post, cnotAmp]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hψ u (Ne.symm hne))

/-- **Nondestructive `Z̄` measurement for a CSS code** (DKLP §8.1). For a CSS code `Q`, the
ancilla `|0̄⟩` the uniform superposition of `Q.C_X`, and a logical `Z̄` given by
`z̄ ∈ Q.C_X.dual`, the probability of reading the parity `b` on the ancilla after the bitwise
CNOT is `|C_X|` times the probability of `z̄ ⬝ᵥ u = b` on the data block. -/
theorem CSSCode.sum_normSq_parity [Fintype ι] [DecidableEq ι] (Q : CSSCode ι) {zbar : ι → F2}
    (hz : zbar ∈ Q.C_X.dual) (ψ : (ι → F2) → ℂ) (b : F2) :
    ∑ u, ∑ w, (if zbar ⬝ᵥ w = b then Complex.normSq (cnotAmp Q.C_X ψ u w) else 0) =
      Nat.card Q.C_X * ∑ u, (if zbar ⬝ᵥ u = b then Complex.normSq (ψ u) else 0) :=
  sum_normSq_cnotAmp_parity (fun c hc => by
    rw [dotProduct_comm]; exact LinearCode.mem_dual.1 hz c hc) ψ b

end DKLPMeasurement
