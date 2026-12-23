/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PairSelect
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

/-!
# Weighted polynomial-code reports for disjoint-reserve selection

For the complementary code with dimension at most `m - 2`, the existing
weighted Fourier pairing supplies two syndrome rows, from `X` and `X^2`.
They ignore the clean codeword but distinguish all one-coordinate reports.
The result requires a report of the actual back-acting component in the
right basis, measured before destination coupling.
-/

open Matrix Polynomial

namespace FTQCLean.AharonovBenOr.FactoryPairSelect

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- Two rows of the weighted polynomial check, with the same weights
as the implemented Fourier conjugation. -/
noncomputable def recoveryPairSyndrome (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) : W →+ (ZMod p × ZMod p) :=
  twoMomentSyndrome α (fun i => (polynomialFourierWeights p α ha h₀ i : ZMod p) * α i)

/-- The two check rows both vanish on the complementary code.
The clean word in each report can differ. -/
theorem recoveryPairSyndrome_eq_zero_of_mem (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hn : 2 < Fintype.card I) {k : ℕ}
    (hk : k ≤ Fintype.card I - 2) {y : W} (hy : y ∈ reedSolomon α k) :
    recoveryPairSyndrome α ha h₀ y = 0 := by
  let c := polynomialFourierWeights p α ha h₀
  have ha' := (weightedAnnihilator_iff_reedSolomon α ha h₀ (d := 2) hn y).mpr
    (reedSolomon_mono α hk hy)
  have hX : α ∈ zeroLabelCode α h₀ 2 :=
    (mem_zeroLabelCode α h₀).mpr ⟨X, by simp, by simp, fun _ => by simp⟩
  have hXX : (fun i => α i ^ 2) ∈ zeroLabelCode α h₀ 2 :=
    (mem_zeroLabelCode α h₀).mpr ⟨X ^ 2, by simp, by simp, fun _ => by simp⟩
  have hA := ha' α hX
  have hB := ha' (fun i => α i ^ 2) hXX
  apply Prod.ext
  · change (∑ i, ((c i : ZMod p) * α i) * y i) = 0
    rw [← hA]
    apply Finset.sum_congr rfl
    intro i _
    change (↑(c i) * α i) * y i = α i * (↑(c i) * y i)
    ring
  · change (∑ i, ((c i : ZMod p) * α i) * y i * α i) = 0
    rw [← hB]
    apply Finset.sum_congr rfl
    intro i _
    change (↑(c i) * α i) * y i * α i = α i ^ 2 * (↑(c i) * y i)
    ring

/-- No nonzero two-site disturbance escapes both weighted reports. -/
theorem recoveryPairSyndrome_no_small_kernel (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {y : W} (hy : recoveryPairSyndrome α ha h₀ y = 0)
    (hw : hammingNorm y ≤ 2) : y = 0 :=
  kernel_two_sites_of_single_separation (recoveryPairSyndrome α ha h₀)
    (twoMoment_single_separation α _ ha
      (fun i => mul_ne_zero (Units.ne_zero (polynomialFourierWeights p α ha h₀ i)) (h₀ i)))
    hy hw

/-- Actual raw-format contract: equalities of reports are not required,
only that each raw word minus the corresponding physical kick lies in
the complementary code. The resulting selected kick is supported on at
most one site when the four charges total at most two. This theorem does
not supply the physical comparators or their fault behavior. -/
theorem recoveryPair_selectKick (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hn : 2 < Fintype.card I) {k : ℕ}
    (hk : k ≤ Fintype.card I - 2)
    (combine : I → ZMod p → ZMod p → ZMod p) (hz : ∀ i, combine i 0 0 = 0)
    (a b c d r₀ r₁ : W) {fa fb fc fd : ℕ}
    (hwa : hammingNorm a ≤ fa) (hwb : hammingNorm b ≤ fb)
    (hwc : hammingNorm c ≤ fc) (hwd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ 2)
    (hr₀ : r₀ - a ∈ reedSolomon α k) (hr₁ : r₁ - b ∈ reedSolomon α k) :
    hammingNorm (selectKick (recoveryPairSyndrome α ha h₀ r₀)
      (recoveryPairSyndrome α ha h₀ r₁) combine a b c d) ≤ 1 := by
  have hs₀ := recoveryPairSyndrome_eq_zero_of_mem α ha h₀ hn hk hr₀
  have hs₁ := recoveryPairSyndrome_eq_zero_of_mem α ha h₀ hn hk hr₁
  exact selectKick_two_faults_of_raw (recoveryPairSyndrome α ha h₀)
    (fun _ => recoveryPairSyndrome_no_small_kernel α ha h₀)
    combine hz a b c d r₀ r₁ hwa hwb hwc hwd budget (hs₀.trans hs₁.symm)

/-- The complementary dimension in the length-`3d+1` recovery
is `2d+1`. Two parity checks are available already at `d = 2`,
the first case where the radius-one alias can occur. -/
theorem complementary_selectKick (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {n : ℕ} (hm : Fintype.card I = 3 * n + 1) (hn : 2 ≤ n)
    (a b c d r₀ r₁ : W) {fa fb fc fd : ℕ}
    (hwa : hammingNorm a ≤ fa) (hwb : hammingNorm b ≤ fb)
    (hwc : hammingNorm c ≤ fc) (hwd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ 2)
    (hr₀ : r₀ - a ∈ reedSolomon α (2 * n + 1)) (hr₁ : r₁ - b ∈ reedSolomon α (2 * n + 1)) :
    hammingNorm (selectKick (recoveryPairSyndrome α ha h₀ r₀)
      (recoveryPairSyndrome α ha h₀ r₁) (fun _ x y => x + y) a b c d) ≤ 1 :=
  recoveryPair_selectKick α ha h₀ (by omega) (by omega) (fun _ x y => x + y)
    (fun _ => zero_add 0) a b c d r₀ r₁ hwa hwb hwc hwd budget hr₀ hr₁

end FTQCLean.AharonovBenOr.FactoryPairSelect
