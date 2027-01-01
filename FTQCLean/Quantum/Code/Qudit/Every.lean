/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Alphabet
import FTQCLean.Quantum.Code.HammingBound.Every
import FTQCLean.Quantum.Code.Qudit.Qutrit

/-!
# The quantum Hamming bound in every local dimension

Zhang–Chen (arXiv:2606.15558, Theorem 1, and arXiv:2606.22538v2,
including the qutrit ranges in eq. (8)). The result covers arbitrary
finite bases of the same cardinality. The local embedding also gives
a bound with a common dimension cap for unequal registers.
-/

open Module

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}

section Cyclic

variable [NeZero q] (Q : QCode (ι → ZMod q))

/-- **Quantum Hamming bound at arbitrary distance for all local
dimensions** (Zhang–Chen, arXiv:2606.15558, Theorem 1, and
arXiv:2606.22538v2). All exact subspace codes with dimension at least
two are included. -/
theorem quditHammingBound_all' (hq : 2 ≤ q) (δ : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod q) Q δ) :
    finrank ℂ Q * quditVolume q ((δ - 1) / 2) (Fintype.card ι) ≤ q ^ Fintype.card ι := by
  by_cases h4 : 4 ≤ q
  · exact Q.quditHammingBound_four' h4 δ hK hd
  rcases (show q = 2 ∨ q = 3 by omega) with rfl | rfl
  · exact Q.hamming_bound_qubit δ hK hd
  · exact Q.quditHammingBound_three' δ hK hd

/-- **Quantum Hamming bound for all qudit codes** with `K ≥ 2`,
including impure and nonadditive codes (Zhang–Chen, arXiv:2606.15558,
Theorem 1, and arXiv:2606.22538v2). -/
theorem quditHammingBound_all (hq : 2 ≤ q) (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod q) Q (2 * t + 1)) :
    finrank ℂ Q * quditVolume q t (Fintype.card ι) ≤ q ^ Fintype.card ι := by
  simpa only [show (2 * t + 1 - 1) / 2 = t by omega] using
    Q.quditHammingBound_all' hq _ hK hd

end Cyclic

variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- **Quantum Hamming bound with a common local dimension cap.**
Each site may have its own computational basis, with at most `q`
letters. In the uniform case this removes the coordinate choice from
the quantum Hamming bound. -/
theorem hamming_bound_of_card_le (Q : QCode (∀ i, X i)) (hq : 2 ≤ q)
    (hc : ∀ i, Fintype.card (X i) ≤ q) (δ : ℕ) (hK : 2 ≤ finrank ℂ Q) (hd : DistGE Q δ) :
    finrank ℂ Q * quditVolume q ((δ - 1) / 2) (Fintype.card ι) ≤ q ^ Fintype.card ι := by
  have : NeZero q := ⟨by omega⟩
  let e : ∀ i, X i ↪ ZMod q := fun i => Classical.choice
    (Function.Embedding.nonempty_of_card_le (by rw [ZMod.card]; exact hc i))
  rw [← finrank_embedAlphabet Q e] at hK ⊢
  exact (Q.embedAlphabet e).quditHammingBound_all' hq δ hK (hd.embedAlphabet e)

theorem HasParams.packing {K t : ℕ} {Q : QCode (∀ i, X i)} (h : HasParams Q K (2 * t + 1))
    (hq : 2 ≤ q) (hc : ∀ i, Fintype.card (X i) ≤ q) (hK : 2 ≤ K) :
    K * quditVolume q t (Fintype.card ι) ≤ q ^ Fintype.card ι := by
  simpa only [h.finrank_eq,show (2 * t + 1 - 1) / 2 = t by omega] using
    Q.hamming_bound_of_card_le hq hc _ (by rwa [h.finrank_eq]) h.distGE

end QCode
