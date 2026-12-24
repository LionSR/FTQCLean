/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PrimePowerCodes
import FTQCLean.Stabilizer.FieldPropagation

/-!
# The quantum Hamming bound over `GF(q)`

A true `GF(q)` stabilizer code `[[n, k, 2t + 1]]_q` that is nondegenerate for errors of weight at
most `t` (no nonzero stabilizer element has weight at most `2t`) satisfies
`q^k ∑_{j ≤ t} (n choose j) (q² - 1)^j ≤ q^n` (`FieldStabCode.hamming_bound`,
`EvenFieldStabCode.hamming_bound`).

**Proof.** Fix a basis `b_1, …, b_r` of the stabilizer `V` over `GF(q)`, `r = n - k`, and send `v`
to its syndrome `(⟨b_i, v⟩)_i ∈ GF(q)^r`. Two vectors `v, w` of weight at most `t` with the same
syndrome differ by an element of `V^⊥` of weight at most `2t < 2t + 1`, which lies in `V` by the
distance condition and is therefore `0` by nondegeneracy. So the syndrome is injective on the
`∑_{j ≤ t} (n choose j)(q² - 1)^j` vectors of weight at most `t` (`Symp.card_weight_eq_of_field`).

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over finite
  fields*, IEEE Trans. Inf. Theory 52 (2006), Theorem 13 (for pure codes).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 7.2.
-/

open Finset Module

namespace Symp

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ι : Type*} [Fintype ι]

/-- **The quantum Hamming bound, symplectic form.** If every vector of `V^⊥` of weight at most
`2t` lies in `V` and no nonzero vector of `V` has weight at most `2t`, then the vectors of weight
at most `t` number at most `q ^ dim V`. -/
theorem hamming_bound (V : Submodule K (Symp ι K)) {t : ℕ}
    (hd : ∀ v ∈ dual V, weight v < 2 * t + 1 → v ∈ V)
    (hnd : ∀ v ∈ V, weight v ≤ 2 * t → v = 0) :
    ∑ j ∈ range (t + 1), (Fintype.card ι).choose j * (Fintype.card K ^ 2 - 1) ^ j ≤
      Fintype.card K ^ finrank K V := by
  classical
  set b := Module.finBasis K V
  let f : {v : Symp ι K // weight v < t + 1} → (Fin (finrank K V) → K) :=
    fun v i => form (b i : Symp ι K) v.val
  have hf : Function.Injective f := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ hvw
    have hvw' : v - w ∈ dual V := by
      rw [mem_dual]
      intro x hx
      have h0 : (form.flip (v - w)).domRestrict V = 0 := by
        refine b.ext fun i => ?_
        have := congrFun hvw i
        simp only [f] at this
        simp [LinearMap.domRestrict_apply, map_sub, this]
      have := LinearMap.congr_fun h0 ⟨x, hx⟩
      simpa [LinearMap.domRestrict_apply, LinearMap.flip_apply] using this
    have hwt : weight (v - w) ≤ 2 * t := by
      have h1 := weight_add_le v (-w)
      rw [weight_neg, ← sub_eq_add_neg] at h1
      omega
    have := hnd _ (hd _ hvw' (by omega)) hwt
    exact Subtype.ext (sub_eq_zero.1 this)
  have hcard : Nat.card {v : Symp ι K // weight v < t + 1} =
      ∑ j ∈ range (t + 1), (Fintype.card ι).choose j * (Fintype.card K ^ 2 - 1) ^ j := by
    rw [← sum_congr rfl fun j _ => card_weight_eq_of_field (K := K) (ι := ι) j]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← card_biUnion]
    · congr 1
      ext v
      simp
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [disjoint_filter]
      intro v _ h1 h2
      exact hij (h1.symm.trans h2)
  rw [← hcard, Nat.card_eq_fintype_card]
  calc Fintype.card {v : Symp ι K // weight v < t + 1}
      ≤ Fintype.card (Fin (finrank K V) → K) := Fintype.card_le_of_injective f hf
    _ = Fintype.card K ^ finrank K V := by rw [Fintype.card_fun, Fintype.card_fin]

end Symp

namespace FieldStabCode

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F] {ι : Type*} [Fintype ι]

/-- **The quantum Hamming bound for `GF(q)` stabilizer codes.** A true code with distance at
least `2t + 1` whose nonzero stabilizer elements have weight above `2t` satisfies
`(∑_{j ≤ t} (n choose j)(q² - 1)^j) q^k ≤ q^n`. -/
theorem hamming_bound (S : FieldStabCode p F ι) (hS : S.IsTrue) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hnd : ∀ v ∈ S.hat, v ≠ 0 → 2 * t < Symp.weight v) :
    (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * (Fintype.card F ^ 2 - 1) ^ j) *
      Fintype.card F ^ S.numLogicalF hS ≤ Fintype.card F ^ Fintype.card ι := by
  have h := Symp.hamming_bound (S.hatF hS) ((distGE_iff_good S hS).1 hd) fun v hv hw => by
    by_contra h0
    have := hnd v hv h0
    omega
  have h2 := S.rankF_add_numLogicalF hS
  rw [rankF] at h2
  calc _ ≤ Fintype.card F ^ finrank F (S.hatF hS) * Fintype.card F ^ S.numLogicalF hS :=
        Nat.mul_le_mul_right _ h
    _ = Fintype.card F ^ Fintype.card ι := by rw [← pow_add, h2]

end FieldStabCode

namespace EvenFieldStabCode

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {ι : Type*} [Fintype ι]

/-- **The quantum Hamming bound for `GF(2^m)` stabilizer codes.** -/
theorem hamming_bound (S : EvenFieldStabCode F ι) (hS : S.IsTrue) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (hnd : ∀ v ∈ S.hat, v ≠ 0 → 2 * t < Symp.weight v) :
    (∑ j ∈ range (t + 1), (Fintype.card ι).choose j * (Fintype.card F ^ 2 - 1) ^ j) *
      Fintype.card F ^ S.numLogicalF hS ≤ Fintype.card F ^ Fintype.card ι := by
  have h := Symp.hamming_bound (S.hatF hS) ((distGE_iff_good S hS).1 hd) fun v hv hw => by
    by_contra h0
    have := hnd v hv h0
    omega
  have h2 := S.rankF_add_numLogicalF hS
  rw [rankF] at h2
  calc _ ≤ Fintype.card F ^ finrank F (S.hatF hS) * Fintype.card F ^ S.numLogicalF hS :=
        Nat.mul_le_mul_right _ h
    _ = Fintype.card F ^ Fintype.card ι := by rw [← pow_add, h2]

end EvenFieldStabCode
