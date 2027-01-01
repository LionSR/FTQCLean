/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Transversal.ReedMuller
import FTQCLean.FT.Tower.Magic.SlotCode

/-!
# The concatenated 15-bit code on which the `π/8` gate is transversal

The slots are the 15 nonzero vectors of `Fin 4 → ZMod 2`, the qubits of the `[[15, 1, 3]]` code
`QRM15`. The slot code `rm15Slot` is the punctured first-order Reed–Muller code
`R*(1, 4) = QRM15.C_Z^⊥`: its words of class `0` are the simplex code `QRM15.C_X`, of weights
`0` and `8`, and its words of class `1` are the translates `1 + x`, of weights `15` and `7`
(`QRM15.hammingNorm_mod_eight`, `QRM15.hammingNorm_one_add_mod_eight`). The class is the parity
`1 · c`, the codeword of class `1` is the all-ones word, and the weight of a codeword is
`7 · (1 · c)` modulo `8`. This is why applying the `π/8` gate on every slot acts on the classes
as a power of the `π/8` gate.

A word orthogonal to the codewords of class `0` is a word of the `[15, 11, 3]` Hamming code. The
decoder adds to the parity of the received word the bit "not in the Hamming code"; it is correct
whenever at most one slot is in error, so the bad sets are the pairs of slots, and their
enumerator at rate `x` is `105 x ^ 2`.

The powers `SlotCode.pow rm15Slot r` are the concatenated 15-bit codes, on `15 ^ r` slots, with
unit `7 ^ r` and bad sets of enumerator at most `(105 x) ^ (2 ^ r) / 105`.

These are the classical data for the non-Clifford slot measurements, each a member of the finite
universal set of Gottesman (`arXiv:1310.2984v3`, l.95), used in place of the concatenated-code
preparation of the ancilla of Section 6 (l.441–449).

## Main definitions

* `FTQCLean.Tower.rm15Slot`: the 15-bit slot code.

## Main statements

* `FTQCLean.Tower.enumerator_rm15Slot`: its bad sets have enumerator `105 x ^ 2`.
* `FTQCLean.Tower.card_rm15Slot_pow`, `FTQCLean.Tower.a_rm15Slot_pow`,
  `FTQCLean.Tower.enumerator_rm15Slot_pow_le`: the concatenated code has `15 ^ r` slots, unit
  `7 ^ r`, and bad sets of enumerator at most `(105 x) ^ (2 ^ r) / 105`.
* `FTQCLean.Tower.sum_not_avoiding_rm15Slot_pow_le`: a local stochastic random set of slots of
  rate `x` contains a bad set with probability at most `(105 x) ^ (2 ^ r) / 105`.
-/

open Finset Matrix

namespace FTQCLean.Tower

/-- The parity of a binary word is its weight modulo `2`. -/
private theorem one_dotProduct_eq {ι : Type} [Fintype ι] (c : ι → F2) :
    (1 : ι → F2) ⬝ᵥ c = (hammingNorm c : ZMod 2) := by
  rw [← sum_zmod_two_eq_hammingNorm]
  simp [dotProduct]

/-- The weight modulo `2` of a word, read from its weight modulo `8`. -/
private theorem natCast_zmod_two (n : ℕ) : (n : ZMod 2) = (((n % 8) % 2 : ℕ) : ZMod 2) := by
  rw [Nat.mod_mod_of_dvd n (by norm_num : 2 ∣ 8), ZMod.natCast_mod]

/-- **The 15-bit slot code** on which the `π/8` gate is transversal: the punctured first-order
Reed–Muller code `R*(1, 4) = QRM15.C_Z^⊥` on the 15 nonzero vectors of `Fin 4 → ZMod 2`, of class
the parity, with the all-ones word of class `1` and unit `7`; the decoder adds to the parity the
bit "not in the Hamming code", and the bad sets are the pairs of slots. -/
noncomputable def rm15Slot : SlotCode {x : Fin 4 → ZMod 2 // x ≠ 0} where
  code := puncturedReedMuller 1 4
  cls := 1
  one := 1
  one_mem := one_mem_puncturedReedMuller 1 4
  cls_one := by
    rw [one_dotProduct_eq]
    simp only [hammingNorm, Pi.one_apply]
    rw [filter_true_of_mem fun _ _ => one_ne_zero, card_univ, QRM15.card]
    rfl
  a := 7
  isUnit_a := by decide
  weight c hc := by
    rw [one_dotProduct_eq, natCast_zmod_two, ← ZMod.natCast_mod (hammingNorm c) 8]
    rcases mem_puncturedReedMuller_iff_mem_even_or_one_add.1 hc with hc | ⟨x, hx, rfl⟩
    · rw [QRM15.hammingNorm_mod_eight c hc]
      rfl
    · rw [QRM15.hammingNorm_one_add_mod_eight x hx]
      rfl
  dec v := by
    classical
    exact (1 ⬝ᵥ v) + if v ∈ binaryHammingCode (Fin 4) then 0 else 1
  mal := univ.powersetCard 2
  dec_add σ hσ e he := by
    classical
    have hσH : σ ∈ binaryHammingCode (Fin 4) := by
      rw [← QRM15.dual_C_X_eq_binaryHammingCode, LinearCode.mem_dual]
      intro c hc
      refine hσ c (mem_puncturedReedMuller_iff_mem_even_or_one_add.2 (Or.inl hc)) ?_
      rw [one_dotProduct_eq, natCast_zmod_two, QRM15.hammingNorm_mod_eight c hc]
      rfl
    have hw : hammingNorm e ≤ 1 := by
      by_contra h
      obtain ⟨t, ht, ht2⟩ := exists_subset_card_eq (s := univ.filter fun i => e i ≠ 0)
        (n := 2) (Nat.succ_le_of_lt (by simpa [hammingNorm] using h))
      exact he t (mem_powersetCard.2 ⟨subset_univ _, ht2⟩) ht
    rcases eq_zero_or_exists_eq_single_of_hammingNorm_le_one hw with h0 | ⟨i, b, rfl⟩
    · subst h0
      simp [hσH]
    · rcases F2.eq_zero_or_eq_one b with rfl | rfl
      · simp [hσH]
      · have hnot : σ + Pi.single i 1 ∉ binaryHammingCode (Fin 4) := by
          intro hmem
          have hs : Pi.single i (1 : ZMod 2) ∈ binaryHammingCode (Fin 4) := by
            simpa using (binaryHammingCode (Fin 4)).sub_mem hmem hσH
          rw [binaryHammingCode, LinearCode.mem_ofCheck, mulVec_single_one,
            col_binaryHammingMatrix] at hs
          exact i.property hs
        simp only [hnot, ↓reduceIte]
        rw [dotProduct_add, dotProduct_single, add_assoc, Pi.one_apply, mul_one, F2.add_self,
          add_zero]

/-- **The bad sets of the 15-bit slot code**: the `105` pairs of slots, of enumerator
`105 x ^ 2` at rate `x`. -/
theorem enumerator_rm15Slot (x : ℝ) : rm15Slot.mal.enumerator (fun _ => x) = 105 * x ^ 2 := by
  have h : ∀ f ∈ rm15Slot.mal, ∏ _i ∈ f, x = x ^ 2 := fun f hf => by
    rw [prod_const, (mem_powersetCard.1 hf).2]
  rw [BadFamily.enumerator, sum_congr rfl h, sum_const]
  change #(univ.powersetCard 2) • x ^ 2 = _
  rw [card_powersetCard, card_univ, QRM15.card, nsmul_eq_mul]
  norm_num [Nat.choose]

/-- **The concatenated 15-bit code has `15 ^ r` slots.** -/
theorem card_rm15Slot_pow (r : ℕ) :
    Fintype.card (Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0}) = 15 ^ r := by
  rw [Fintype.card_fun, QRM15.card, Fintype.card_fin]

/-- **The unit of the concatenated 15-bit code** is `7 ^ r`: the weight of a codeword of class
`1` is `7 ^ r` modulo `8`. -/
theorem a_rm15Slot_pow (r : ℕ) : (rm15Slot.pow r).a = 7 ^ r :=
  SlotCode.a_pow rm15Slot r

/-- **The bad sets of the concatenated 15-bit code** have enumerator at most
`(105 x) ^ (2 ^ r) / 105` at rate `x ≥ 0`. -/
theorem enumerator_rm15Slot_pow_le (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (rm15Slot.pow r).mal.enumerator (fun _ => x) ≤ (105 * x) ^ (2 ^ r) / 105 :=
  SlotCode.enumerator_pow_le rm15Slot (by norm_num) (fun y _ => (enumerator_rm15Slot y).le) r hx

/-- **A local stochastic random set of slots contains a bad set of the concatenated 15-bit code
with probability at most `(105 x) ^ (2 ^ r) / 105`** when its rate is `x ≥ 0`. -/
theorem sum_not_avoiding_rm15Slot_pow_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (r : ℕ) {J : Ω → Finset (Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0})}
    {x : ℝ} (hx : 0 ≤ x) (hJ : SmallSetFlip.IsLocalStochasticSet w J x) :
    ∑ ω with ¬ (rm15Slot.pow r).mal.Avoiding (J ω), w ω ≤ (105 * x) ^ (2 ^ r) / 105 :=
  (hJ.sum_not_avoiding_le hw0 _).trans (enumerator_rm15Slot_pow_le r hx)

end FTQCLean.Tower
