/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Cumulative
import FTQCLean.Stabilizer.Hilbert.Recovery.FaultBand

/-!
# Joint moment of two residual fault counts

Allow an explanation of each syndrome by data faults and report
faults. Both counts may depend on the entire syndrome. There is no
probability model or independence assumption on the two counts.
Use the cut inequality for rectangles of radii twice, retaining
the full generating functions of the two Hamming spaces.
-/

open Matrix Finset ManyBody Pauli Real

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {S : StabCode ι} {G : κ → Pauli ι} {w : ℕ}

/-- Band acceptance as a sum of syndrome masses on the data alone. -/
theorem Pauli.sum_syndromeMass_eq (hH : ∀ i, (G i).IsHermitian)
    (L : Finset (κ → F2)) (φ : EuclideanSpace ℂ (ι → F2)) :
    ∑ s ∈ L, syndromeMass G φ s =
      ‖toEuclideanLin (syndromeBand G L).projMatrix φ‖ ^ 2 := by
  have he (Q : QCode (ι → F2)) :
      ‖toEuclideanLin Q.projMatrix φ‖ ^ 2 = (star φ.ofLp ⬝ᵥ (Q.projMatrix *ᵥ φ.ofLp)).re := by
    refine (re_star_dotProduct_self_eq_norm_sq (Q.projMatrix *ᵥ φ.ofLp)).symm.trans ?_
    rw [star_mulVec_dotProduct_mulVec, Submodule.conjTranspose_projMatrix,
      Submodule.projMatrix_mul_self]
    rfl
  simp only [syndromeMass_eq, he]
  rw [projMatrix_syndromeBand hH, sum_mulVec, dotProduct_sum, Complex.re_sum]

namespace StabCode

/-- A coherent window with both kinds of errors costs the product
of two local volumes. The center can be an inconsistent report. -/
theorem IsGeneratedBy.mul_faultBand_le [Fintype κ] [DecidableEq κ] (hG : S.IsGeneratedBy G)
    (hw : ∀ i, (G i).support.card ≤ w) (D : Finset ι) (φ : EuclideanSpace ℂ (ι → F2))
    (z : κ → F2) (a b : ℕ) :
    2 ^ S.cutEbits D *
        ‖toEuclideanLin (syndromeBand G (faultWindow G z a b)).projMatrix φ‖ ^ 2 ≤
      (hammingBallCard 2 (2 * S.cutEbits D) b : ℝ) *
        hammingBallCard 4 (min (Fintype.card ι) (w * (2 * S.cutEbits D))) a *
        (cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2) := by
  obtain ⟨J, hJ, h⟩ := hG.exists_syndromeMass_cut_bound D
  have hc := card_restrict_faultWindow hw J z a b
  rw [hJ] at hc
  rw [← sum_syndromeMass_eq hG.isHermitian]
  exact (h φ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end StabCode

variable [Fintype κ] [DecidableEq κ] {C : StabCode ι} {z : κ → F2}
  {a b : (κ → F2) → ℕ} {x y : ℝ}

omit [DecidableEq ι] in
theorem Pauli.faultWindow_mono {i i' j j' : ℕ} (hi : i ≤ i') (hj : j ≤ j') :
    faultWindow G z i j ⊆ faultWindow G z i' j' := by
  intro s hs
  obtain ⟨u, hu, e, he, rfl⟩ := mem_image₂.mp hs
  obtain ⟨P, hp, rfl⟩ := mem_errorSyndromes.mp he
  exact mem_image₂.mpr ⟨u, mem_energyWindow.mpr ((mem_energyWindow.mp hu).trans hj),
    _, mem_errorSyndromes.mpr ⟨P, hp.trans hi, rfl⟩, rfl⟩

namespace StabCode

private theorem cumulative (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (D : Finset ι)
    (φ : EuclideanSpace ℂ (ι → F2))
    (h : ∀ s, s ∈ faultWindow G z (a s) (b s)) (i j : ℕ) :
    ∑ s : κ → F2 with a s ≤ i ∧ b s ≤ j, (2 : ℝ) ^ C.cutEbits D * syndromeMass G φ s ≤
      hammingBallCard 2 (2 * C.cutEbits D) j *
        (hammingBallCard 4 (min (Fintype.card ι) (w * (2 * C.cutEbits D))) i *
          ((cutRank (X := fun _ => F2) D φ : ℝ) * ‖φ‖ ^ 2)) := by
  have he := hG.mul_faultBand_le hw D φ z i j
  rw [← sum_syndromeMass_eq hG.isHermitian, mul_assoc _ _ (_ * _)] at he
  rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ => syndromeMass_nonneg ..
  intro s hs
  obtain ⟨ha, hb⟩ := (mem_filter.mp hs).2
  exact faultWindow_mono ha hb (h s)

/-- **Cut moment with syndrome-dependent radii.** The two tilts
are arbitrary in the full unit interval, including zero. -/
theorem IsGeneratedBy.fault_moment (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (D : Finset ι)
    (φ : EuclideanSpace ℂ (ι → F2))
    (h : ∀ s, s ∈ faultWindow G z (a s) (b s))
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) :
    2 ^ C.cutEbits D * (∑ s, x ^ a s * y ^ b s * syndromeMass G φ s) ≤
      (1 + 3 * x) ^ min (Fintype.card ι) (w * (2 * C.cutEbits D)) *
        ((1 + y) ^ (2 * C.cutEbits D) * ((cutRank (X := fun _ => F2) D φ : ℝ) * ‖φ‖ ^ 2)) := by
  let e := C.cutEbits D
  let n := min (Fintype.card ι) (w * (2 * e))
  let μ (s : κ → F2) := (2 : ℝ) ^ e * syndromeMass G φ s
  let R := (cutRank (X := fun _ => F2) D φ : ℝ) * ‖φ‖ ^ 2
  have hb (i) : ∑ s : κ → F2 with a s ≤ i, y ^ b s * μ s ≤
      hammingBallCard 4 n i * ((1 + y) ^ (2 * e) * R) := by
    rw [mul_left_comm]
    have hh := sum_pow_mul_le_of_hammingBallCard (univ.filter (fun s => a s ≤ i)) b μ
      2 (2 * e) (Z := hammingBallCard 4 n i * R) (fun j => ?_) hy hy'
    · simpa only [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, one_mul] using hh
    rw [filter_filter]
    exact cumulative hG hw D φ h i j
  have ha := sum_pow_mul_le_of_hammingBallCard univ a (fun s => y ^ b s * μ s) 4 n hb hx hx'
  rw [show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num] at ha
  refine le_trans (le_of_eq ?_) ha
  rw [Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  unfold μ e
  ring

/-- Any syndrome reward bounded by the discounts of a valid
explanation is admissible. The explanation can be chosen separately
for each syndrome, after seeing all of its entries. -/
theorem IsGeneratedBy.weighted_fault_moment (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (D : Finset ι)
    (φ : EuclideanSpace ℂ (ι → F2)) {f : (κ → F2) → ℝ}
    (h : ∀ s, ∃ i j : ℕ, s ∈ faultWindow G z i j ∧ f s ≤ x ^ i * y ^ j)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (hqx : q * (1 + 3 * x) ^ (2 * w) * (1 + y) ^ 2 ≤ 2) :
    q ^ C.cutEbits D * (∑ s, f s * syndromeMass G φ s) ≤
      cutRank (X := fun _ => F2) D φ * ‖φ‖ ^ 2 := by
  choose a b hs he using h
  let e := C.cutEbits D
  let R := (cutRank (X := fun _ => F2) D φ : ℝ) * ‖φ‖ ^ 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hm := hG.fault_moment hw D φ hs hx hx' hy hy'
  have ht : (1 + 3 * x) ^ min (Fintype.card ι) (w * (2 * e)) ≤
      (1 + 3 * x) ^ (2 * w * e) :=
    pow_le_pow_right₀ (by linarith only [hx]) ((min_le_right ..).trans_eq (by ring))
  have hp := pow_le_pow_left₀ (by positivity) hqx e
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hp
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ e)
  rw [mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ hm) (pow_nonneg hq _)) ?_
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_right (he s) (syndromeMass_nonneg ..)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (1 + y) ^ (2 * e) * R)) (pow_nonneg hq _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp hR)
  ring

end StabCode
