/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.TernaryGolay
import FTQCLean.Classical.Bounds.HammingAndGilbertVarshamov

/-!
# The ternary Golay code is perfect, and the quantum ternary Golay code `[[11, 1, 5]]_3`

* `CyclicCode.TernaryQR.golay_isPerfect`: the ternary Golay code `G` is a perfect code of
  packing radius `2`, so every word of `𝔽_3^{11}` is within distance `2` of a codeword.
* `CyclicCode.TernaryQR.exists_weight_five`: hence `G` has a word of weight `5`: one within
  distance `2` of a word of weight `3`. Its weight is not divisible by `3`, so its coordinate
  sum is nonzero and it lies outside `G^⊥`.
* `CyclicCode.TernaryQR.QuantumGolay.distance_eq`: the qutrit CSS code of `G^⊥ ⊆ G` encodes one
  qutrit with distance exactly `5`. The square-root bound behind
  `CyclicCode.QuditQR.exists_ternary_11` gives only `4`.

## References

* M. J. E. Golay, *Notes on digital coding*, Proc. IRE 37 (1949).
* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inf. Theory 52 (2006).
-/

open Polynomial Finset Module

namespace CyclicCode.TernaryQR

open QuditQR

attribute [local instance] fact_prime_eleven

variable {L : Type*} [Field L] [Algebra (ZMod 3) L] {α : L} {g : (ZMod 3)[X]}

theorem finrank_golay (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) :
    finrank (ZMod 3) (gen 11 g) = 6 := by
  rw [QuditQR.finrank_gen hα hg]
  have := QR.two_mul_card_Q (p := 11) (by norm_num)
  omega

/-- **The ternary Golay code is perfect.** -/
theorem golay_isPerfect (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) :
    ClassicalCode.IsPerfect (gen 11 g : Set (ZMod 11 → ZMod 3)) 2 := by
  refine ⟨(LinearCode.natCast_le_minDist_iff _).2 fun x hx hne =>
    golay_le_hammingNorm hα hg hx hne, ?_⟩
  have hcard : (gen 11 g : Set (ZMod 11 → ZMod 3)).ncard = 3 ^ 6 := by
    rw [← Nat.card_coe_set_eq, ← finrank_golay hα hg]
    have := Module.natCard_eq_pow_finrank (K := ZMod 3) (V := gen 11 g)
    rw [Nat.card_zmod] at this
    exact this
  rw [hcard]
  simp [hammingBallCard, sum_range_succ, Nat.choose]

/-- **A weight-`5` word of the ternary Golay code**, with nonzero coordinate sum. -/
theorem exists_weight_five (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) :
    ∃ c ∈ gen 11 g, hammingNorm c = 5 ∧ ∑ i, c i ≠ 0 := by
  have h := golay_isPerfect hα hg
  set y : ZMod 11 → ZMod 3 := Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1 with hydef
  have hy : hammingNorm y = 3 := by
    rw [hydef]
    decide
  obtain ⟨c, hc, hd⟩ := (ClassicalCode.isPerfect_iff_forall_exists h.1).1 h y
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hammingDist_zero_left, hy] at hd
    omega
  have hle : hammingNorm c ≤ 5 := by
    have := hammingDist_triangle c y 0
    rw [hammingDist_zero_right, hammingDist_zero_right, hy] at this
    omega
  have h5 := golay_le_hammingNorm hα hg hc hc0
  refine ⟨c, hc, by omega, fun hs => ?_⟩
  have := three_dvd_hammingNorm hα (by norm_num) hg (by norm_num) hc hs
  omega

namespace QuantumGolay

open QuditStabCode

/-- `11 ≡ 3 (mod 4)`. -/
theorem hp4 : 11 % 4 = 3 := by norm_num

/-- The quantum ternary Golay code: the qutrit CSS code of `G^⊥ ⊆ G`. -/
noncomputable abbrev code (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : QuditStabCode 3 (ZMod 11) :=
  ofCSS (QuditQR.dual_le_dual_dual hα hg hp4)

theorem numLogical_eq (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : (code hα hg).numLogical = 1 :=
  QuditQR.numLogical_eq hα hg hp4

theorem distGE (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : (code hα hg).DistGE 5 := by
  rw [distGE_ofCSS_iff, LinearCode.dual_dual]
  have key : ∀ x ∈ gen 11 g, hammingNorm x < 5 → x ∈ (gen 11 g).dual := by
    intro x hx hw
    by_cases h0 : x = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · have := golay_le_hammingNorm hα hg hx h0
      omega
  exact ⟨key, key⟩

theorem not_distGE (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : ¬ (code hα hg).DistGE 6 := by
  rw [distGE_ofCSS_iff, LinearCode.dual_dual]
  rintro ⟨h, -⟩
  obtain ⟨c, hc, hw, hs⟩ := exists_weight_five hα hg
  have hd := h c hc (by omega)
  have := (LinearCode.mem_dual.1 hd) 1 (QuditQR.one_mem hα hg)
  rw [one_dotProduct] at this
  exact hs this

/-- **The quantum ternary Golay code has distance `5`.** -/
theorem distance_eq (hα : IsPrimitiveRoot α 11)
    (hg : g.map (algebraMap (ZMod 3) L) = QR.qrPoly 11 α) : (code hα hg).distance = 5 := by
  have h5 : ((5 : ℕ) : ℕ∞) ≤ (code hα hg).distance := le_distance_iff.2 (distGE hα hg)
  have h6 : ¬ ((6 : ℕ) : ℕ∞) ≤ (code hα hg).distance := fun h =>
    not_distGE hα hg (le_distance_iff.1 h)
  generalize (code hα hg).distance = d at h5 h6
  induction d using ENat.recTopCoe with
  | top => exact absurd le_top h6
  | coe k =>
    norm_cast at h5 h6 ⊢
    omega

/-- **The quantum ternary Golay code** `[[11, 1, 5]]_3`. -/
theorem exists_quantumTernaryGolay :
    ∃ S : QuditStabCode 3 (ZMod 11), S.numLogical = 1 ∧ S.distance = 5 := by
  obtain ⟨α, hα⟩ := exists_primitive_root (ℓ := 3) (p := 11) (by norm_num)
  obtain ⟨g, hg⟩ := exists_lift (ℓ := 3) hα.pow_eq_one (by norm_num) ⟨5, rfl⟩
  exact ⟨code hα hg, numLogical_eq hα hg, distance_eq hα hg⟩

end QuantumGolay

end CyclicCode.TernaryQR
