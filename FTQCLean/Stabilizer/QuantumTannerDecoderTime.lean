/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoder

/-!
# The quantum Tanner decoder takes a linear number of steps

Every step of the decoder of Leverrier–Zémor (`QuantumTanner.Step`) lowers the weight of the
running mismatch `Z + L.sum` by at least one (`QuantumTanner.Step.lt`). So a run of `n` steps from
a state `L₀` has `n ≤ |Z + L₀.sum|` (`QuantumTanner.run_length_le`). From the empty state the
number of steps is at most the weight of the mismatch, hence at most the block length `|G| Δ²`
(`QuantumTanner.run_length_le_blockLength`). On a noiseless syndrome it is at most `4 |e|`
(`QuantumTanner.run_length_le_four_mul`). Each step changes one local view, of size `Δ²`.

These theorems count flips only. The cost of finding the next flip, and so the linear running time
of the decoder, is not formalized.

The statements hold for any `Z`, so they apply to both sectors (the phase-flip decoder runs `Step`
on the dual local codes) and to noisy syndromes.

## Main results

* `QuantumTanner.run_length_le`.
* `QuantumTanner.run_length_le_blockLength`, `QuantumTanner.run_length_le_four_mul`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B} {Z : Sq A B → F2} {ε ρ : ℝ}

/-- **A run of `n` steps from `L₀` has `n ≤ |Z + L₀.sum|`.** -/
theorem run_length_le (hε : ε < 1) {n : ℕ} (f : ℕ → Lines CA CB)
    (hf : ∀ i < n, Step CA CB Z ε ρ (f i) (f (i + 1))) :
    n ≤ hammingNorm (Z + (f 0).sum) := by
  have key : ∀ i ≤ n, hammingNorm (Z + (f i).sum) + i ≤ hammingNorm (Z + (f 0).sum) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (hf i (by omega)).lt hε
      omega
  have := key n le_rfl
  omega

omit [Group G] [DecidableEq G] in
/-- A word on the qubits has weight at most the block length `|G| |A| |B|`. -/
theorem hammingNorm_le_card_sq (x : Sq A B → F2) :
    hammingNorm x ≤ Fintype.card G * A.card * B.card := by
  refine (card_le_univ _).trans (le_of_eq ?_)
  simp only [Sq, Fintype.card_prod, Fintype.card_coe, mul_assoc]

/-- **From the empty state, a run has at most `|G| |A| |B|` steps**: linear in the block
length. -/
theorem run_length_le_blockLength (hε : ε < 1) {n : ℕ} (f : ℕ → Lines CA CB)
    (h0 : f 0 = Lines.zero CA CB) (hf : ∀ i < n, Step CA CB Z ε ρ (f i) (f (i + 1))) :
    n ≤ Fintype.card G * A.card * B.card := by
  have := run_length_le hε f hf
  rw [h0, Lines.sum_zero, add_zero] at this
  exact this.trans (hammingNorm_le_card_sq Z)

/-- **On a noiseless syndrome, a run from the empty state has at most `4 |e|` steps.** -/
theorem run_length_le_four_mul (hε : ε < 1) (e : Sq A B → F2) {n : ℕ} (f : ℕ → Lines CA CB)
    (h0 : f 0 = Lines.zero CA CB)
    (hf : ∀ i < n, Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ (f i) (f (i + 1))) :
    n ≤ 4 * hammingNorm e := by
  have := run_length_le hε f hf
  rw [h0, Lines.sum_zero, add_zero] at this
  exact this.trans (hammingNorm_mismatch_le CA CB e)

end QuantumTanner
