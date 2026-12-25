/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.GolayDesign
import FTQCLean.Classical.Cyclic.QuditQR

/-!
# The quantum Golay code `[[23, 1, 7]]`

The binary Golay code `G = gen 23 g` (`CyclicCode.QR.exists_golay`) contains its dual, which is
its even-weight subcode (`CyclicCode.QuditQR.dual_le`, `mem_dual_of_sum_eq_zero`). The CSS code
built from `G^⊥ ⊆ G` in both the `X` and `Z` sectors is the quantum Golay code: it encodes one
qubit (`QuantumGolay.numLogical_eq`) and has distance exactly `7` (`QuantumGolay.distance_eq`).

* Lower bound: a logical operator is a word of `G` outside `G^⊥`, a nonzero word, so it has
  weight `≥ 7` (`CyclicCode.QR.golay_le_hammingNorm`). The square-root bound alone gives only
  `6`.
* Upper bound: some codeword of `G` has weight `7` and odd parity
  (`QuantumGolay.exists_weight_seven`). It comes from an octad of the extended Golay code
  through the parity coordinate, which exists because the octads form a Steiner system
  `S(5, 8, 24)` (`GolayDesign.steiner`).

## References

* A. R. Calderbank, E. M. Rains, P. W. Shor and N. J. A. Sloane, *Quantum error correction via
  codes over GF(4)*, IEEE Trans. Inf. Theory 44 (1998), §V.
* A. M. Steane, *Simple quantum error-correcting codes*, Phys. Rev. A 54 (1996).
-/

open Polynomial Finset Module

namespace CyclicCode.QuantumGolay

open QR QuditStabCode

variable {L : Type*} [Field L] [Algebra F2 L] {α : L} {g : F2[X]}

/-- Every word of the dual of the Golay code has even parity. -/
theorem sum_eq_zero_of_mem_dual (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) {x : ZMod 23 → F2}
    (hx : x ∈ (gen 23 g).dual) : ∑ i, x i = 0 := by
  have := (LinearCode.mem_dual.1 hx) 1 (QuditQR.one_mem hα hg)
  rwa [one_dotProduct] at this

/-- **A weight-`7` Golay codeword of odd parity**, from an octad through the parity
coordinate of the extended code. -/
theorem exists_weight_seven (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    ∃ c ∈ gen 23 g, hammingNorm c = 7 ∧ ∑ i, c i ≠ 0 := by
  obtain ⟨hk, hsd, h4, h8⟩ := extendedGolay_spec hα hg
  have h24 : Fintype.card (Option (ZMod 23)) = 24 := by simp
  obtain ⟨T, hTnone, hT⟩ : ∃ T : Finset (Option (ZMod 23)), none ∈ T ∧ #T = 5 :=
    ⟨{none, some 0, some 1, some 2, some 3}, by simp, by decide⟩
  obtain ⟨B, ⟨hB, hTB⟩, -⟩ := GolayDesign.steiner h24 hk hsd h4 h8 T hT
  simp only [GolayDesign.octads, mem_image, mem_filter, LinearCode.mem_words] at hB
  obtain ⟨x, ⟨hx, hw⟩, rfl⟩ := hB
  obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hx
  have hnone : ∑ i, c i ≠ 0 := by
    have := hTB hTnone
    simp only [GolayDesign.supp, mem_filter, mem_univ, true_and] at this
    exact this
  refine ⟨c, hc, ?_, hnone⟩
  rw [hammingNorm_extend, ite_eq_right hnone] at hw
  omega

/-- `23 ≡ 3 (mod 4)`. -/
theorem hp4 : 23 % 4 = 3 := by norm_num

/-- The quantum Golay code: the CSS code of `G^⊥ ⊆ G`. -/
noncomputable abbrev code (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) : QuditStabCode 2 (ZMod 23) :=
  ofCSS (QuditQR.dual_le_dual_dual hα hg hp4)

/-- The quantum Golay code encodes one qubit. -/
theorem numLogical_eq (hα : IsPrimitiveRoot α 23)
    (hg : g.map (algebraMap F2 L) = qrPoly 23 α) : (code hα hg).numLogical = 1 :=
  QuditQR.numLogical_eq hα hg hp4

/-- Distance at least `7`. -/
theorem distGE (hα : IsPrimitiveRoot α 23) (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    (code hα hg).DistGE 7 := by
  rw [distGE_ofCSS_iff, LinearCode.dual_dual]
  have key : ∀ x ∈ gen 23 g, hammingNorm x < 7 → x ∈ (gen 23 g).dual := by
    intro x hx hw
    by_cases h0 : x = 0
    · rw [h0]
      exact Submodule.zero_mem _
    · have := golay_le_hammingNorm hα hg hx h0
      omega
  exact ⟨key, key⟩

/-- Distance less than `8`: the odd weight-`7` codeword is a logical operator. -/
theorem not_distGE (hα : IsPrimitiveRoot α 23) (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    ¬ (code hα hg).DistGE 8 := by
  rw [distGE_ofCSS_iff, LinearCode.dual_dual]
  rintro ⟨h, -⟩
  obtain ⟨c, hc, hw, hs⟩ := exists_weight_seven hα hg
  exact hs (sum_eq_zero_of_mem_dual hα hg (h c hc (by omega)))

/-- **The quantum Golay code has distance `7`.** -/
theorem distance_eq (hα : IsPrimitiveRoot α 23) (hg : g.map (algebraMap F2 L) = qrPoly 23 α) :
    (code hα hg).distance = 7 := by
  have h7 : ((7 : ℕ) : ℕ∞) ≤ (code hα hg).distance := le_distance_iff.2 (distGE hα hg)
  have h8 : ¬ ((8 : ℕ) : ℕ∞) ≤ (code hα hg).distance := fun h =>
    not_distGE hα hg (le_distance_iff.1 h)
  generalize (code hα hg).distance = d at h7 h8
  induction d using ENat.recTopCoe with
  | top => exact absurd le_top h8
  | coe k =>
    norm_cast at h7 h8 ⊢
    omega

/-- **The quantum Golay code** `[[23, 1, 7]]`. -/
theorem exists_quantumGolay :
    ∃ S : QuditStabCode 2 (ZMod 23), S.numLogical = 1 ∧ S.distance = 7 := by
  obtain ⟨α, hα⟩ := QR.exists_primitive_root (p := 23) (by norm_num)
  have h2 : IsSquare (2 : ZMod 23) :=
    (ZMod.exists_sq_eq_two_iff (by norm_num)).2 (Or.inr (by norm_num))
  obtain ⟨g, hg⟩ := QR.exists_lift hα.pow_eq_one (by norm_num) h2
  exact ⟨code hα hg, numLogical_eq hα hg, distance_eq hα hg⟩

end CyclicCode.QuantumGolay
