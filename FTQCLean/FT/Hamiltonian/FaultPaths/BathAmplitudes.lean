/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.IndependentChannels
import FTQCLean.Quantum.Channel.Diamond.DiamondBounds

/-!
# Fault paths with a common environment

If all locations of a circuit interact with a common environment, which may have a memory, the noise
is not a product of channels. The output is a vector of the system and the environment, for every
record of the measurements, and it is the sum of the amplitudes of all fault paths. The amplitudes
of the fault paths that contain a set `S` have a sum of norm at most `p ^ #S`. This is the local
noise of P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, and of D. Aharonov,
A. Kitaev and J. Preskill, arXiv:quant-ph/0510231.

* `traceDistance_le_of_bad_part`: if the output is `ψ` times any state of the environment, up to a
  part of norm `ε`, the state of the system has trace distance at most `3 ε` to `ψ`.
* `traceDistance_le_of_amplitudes`: **if the amplitudes are locally bounded, and all fault paths
  outside an event with an expansion of weight `ε` restore `ψ`, the trace distance is at most
  `3 ε`.** The state of the environment may depend on the fault path and on the record.
-/

open Finset Matrix SignedNoise LocationChannels

namespace BathAmplitudes

variable {K N : Type} [Fintype K] [Fintype N]

/-- The squared norm of a family of vectors. -/
noncomputable def nsq (u : K → N → ℂ) : ℝ := ∑ k, (star (u k) ⬝ᵥ u k).re

theorem nsq_eq (u : K → N → ℂ) : nsq u = ∑ k, ∑ i, ‖u k i‖ ^ 2 := by
  unfold nsq dotProduct
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem nsq_nonneg (u : K → N → ℂ) : 0 ≤ nsq u := by rw [nsq_eq]; positivity

theorem nsq_smul (c : ℂ) (u : K → N → ℂ) : nsq (fun k => c • u k) = ‖c‖ ^ 2 * nsq u := by
  simp only [nsq_eq, Pi.smul_apply, norm_smul, mul_pow, mul_sum]

/-- The matrix elements of `P` between two families. -/
def pair (P : Matrix N N ℂ) (u w : K → N → ℂ) : ℂ := ∑ k, star (w k) ⬝ᵥ P *ᵥ u k

/-- A small second argument. -/
theorem norm_pair_le {P : Matrix N N ℂ} (hP : Contracts P) {u w : K → N → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hu : nsq u ≤ 1) (hw : nsq w ≤ ε ^ 2) : ‖pair P u w‖ ≤ ε := by
  have h1 : ∀ u w : K → N → ℂ, ‖pair P u w‖ ≤ (nsq u + nsq w) / 2 := fun u w => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hP (u k) (w k)).trans (le_of_eq ?_))
    rw [← sum_div, sum_add_distrib]; rfl
  rcases hε.eq_or_lt with rfl | hpos
  · -- then `w = 0`
    have h2 : nsq w = 0 := le_antisymm (by simpa using hw) (nsq_nonneg w)
    rw [nsq_eq] at h2
    have h3 : ∀ k, w k = 0 := fun k => funext fun i => by
      have h4 := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun i _ => sq_nonneg _).1 h2 k
        (mem_univ k)
      have h5 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 i (mem_univ i)
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
    simp [pair, h3]
  · have hne : (ε : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    have h2 : pair P u w = ε * pair P u (fun k => (ε : ℂ)⁻¹ • w k) := by
      unfold pair
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have h3 : star ((ε : ℂ)⁻¹) = (ε : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
      rw [star_smul, smul_dotProduct, h3, smul_eq_mul, mul_inv_cancel_left₀ hne]
    have h4 : nsq (fun k => (ε : ℂ)⁻¹ • w k) ≤ 1 := by
      rw [nsq_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hε, inv_pow]
      rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hw
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
    have := h1 u fun k => (ε : ℂ)⁻¹ • w k
    nlinarith

variable [DecidableEq N]

open scoped ComplexOrder MatrixOrder in
/-- **A small bad part.** The state with the vectors `v k = χ k • ψ + b k` has trace distance at
most `3 ε` to `ψ`, if `b` has norm at most `ε`. -/
theorem traceDistance_le_of_bad_part {ψ : N → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {v b : K → N → ℂ}
    {χ : K → ℂ} (hv : ∀ k, v k = χ k • ψ + b k) (h1 : ∑ k, star (v k) ⬝ᵥ v k = 1) {ε : ℝ}
    (hε : 0 ≤ ε) (hb : nsq b ≤ ε ^ 2) :
    traceDistance (vecMulVec ψ (star ψ)) (∑ k, vecMulVec (v k) (star (v k))) ≤ 3 * ε := by
  set ρ := ∑ k, vecMulVec (v k) (star (v k)) with hρdef
  have hpure : ∀ (P : Matrix N N ℂ) (φ : N → ℂ), (P * vecMulVec φ (star φ)).trace =
      star φ ⬝ᵥ P *ᵥ φ := by
    intro P φ
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hherm : ∀ φ : N → ℂ, (vecMulVec φ (star φ)).IsHermitian := fun φ =>
    (posSemidef_vecMulVec_self_star φ).isHermitian
  have hform : ∀ P : Matrix N N ℂ, (P * ρ).trace = pair P v v := by
    intro P
    rw [hρdef, Matrix.mul_sum, trace_sum]
    exact sum_congr rfl fun k _ => hpure P _
  have hρ : ρ.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hρdef, conjTranspose_sum]
    exact sum_congr rfl fun k _ => hherm _
  have hpos : ρ.PosSemidef := posSemidef_sum _ fun k _ => posSemidef_vecMulVec_self_star _
  have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ]
  have htr' : ρ.trace = 1 := by
    have := hform 1
    rw [Matrix.one_mul] at this
    rw [this]
    simpa [pair] using h1
  have ht := htr.trans htr'.symm
  -- the trivial bound
  rcases le_or_gt 1 ε with hbig | hsmall
  · refine (IndependentNoise.traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ) hpos
      ht).trans ?_
    rw [htr, Complex.one_re]; linarith
  -- the component orthogonal to `ψ`
  set α : K → ℂ := fun k => star ψ ⬝ᵥ v k with hα
  set w : K → N → ℂ := fun k => v k - α k • ψ with hw
  have horth : ∀ k, star ψ ⬝ᵥ w k = 0 := fun k => by
    rw [hw]; simp only [dotProduct_sub, dotProduct_smul, hψ, smul_eq_mul, mul_one, hα, sub_self]
  have horth' : ∀ k, star (w k) ⬝ᵥ ψ = 0 := fun k => by
    rw [star_dotProduct, horth, star_zero]
  have hvw : ∀ k, v k = α k • ψ + w k := fun k => by rw [hw]; simp
  have hbw : ∀ k, b k = (α k - χ k) • ψ + w k := fun k => by
    have h2 := hv k
    rw [hw]; simp only [sub_smul]; rw [h2]; abel
  -- Pythagoras
  have hpy : ∀ (β : ℂ) k, (star (β • ψ + w k) ⬝ᵥ (β • ψ + w k)).re =
      ‖β‖ ^ 2 + (star (w k) ⬝ᵥ w k).re := by
    intro β k
    rw [star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, horth, horth', hψ]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.add_re, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hwε : nsq w ≤ ε ^ 2 := by
    refine le_trans (sum_le_sum fun k _ => ?_) hb
    rw [hbw k, hpy]
    exact le_add_of_nonneg_left (by positivity)
  have hαw : ∑ k, ‖α k‖ ^ 2 + nsq w = 1 := by
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.one_re] at h2
    rw [← h2, nsq, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by rw [hvw k, hpy]
  have hαψ : nsq (fun k => α k • ψ) = ∑ k, ‖α k‖ ^ 2 := by
    unfold nsq
    refine sum_congr rfl fun k _ => ?_
    rw [star_smul, smul_dotProduct, dotProduct_smul, hψ, smul_eq_mul, smul_eq_mul, mul_one,
      Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hY := (hherm ψ).sub hρ
  set P := hY.posPartSupportProj
  have hP0 := hY.posPartSupportProj_posSemidef
  have hPc := contracts_of_effect (nonneg_iff_posSemidef.2 hP0) hY.posPartSupportProj_le_one
  rw [← (re_trace_posPart_eq_traceDistance (hherm ψ) hρ ht).1, ← hY.posPartSupportProj_mul_self,
    Matrix.mul_sub, trace_sub, hpure, hform, Complex.sub_re]
  set h := star ψ ⬝ᵥ P *ᵥ ψ with hh
  have hh0 : 0 ≤ h.re := (Complex.nonneg_iff.1 (hP0.dotProduct_mulVec_nonneg ψ)).1
  have hh1 : h.re ≤ 1 := by
    refine (Complex.re_le_norm h).trans ((hPc ψ ψ).trans (le_of_eq ?_))
    rw [hψ, Complex.one_re]; norm_num
  have hexp : (pair P v v).re = h.re * ∑ k, ‖α k‖ ^ 2 + 2 * (pair P (fun k => α k • ψ) w).re +
      (pair P w w).re := by
    unfold pair
    simp only [Complex.re_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h3 : star (α k • ψ) ⬝ᵥ P *ᵥ w k = star (star (w k) ⬝ᵥ P *ᵥ (α k • ψ)) := by
      rw [star_dotProduct, star_mulVec, hP0.isHermitian.eq, ← dotProduct_mulVec]
    have h4 : star (α k • ψ) ⬝ᵥ P *ᵥ (α k • ψ) = ((‖α k‖ ^ 2 : ℝ) : ℂ) * h := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, ← hh, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Complex.star_def, mul_comm _ (α k), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    rw [hvw k, star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h3, h4]
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.re_ofReal_mul]
    ring
  have hww : 0 ≤ (pair P w w).re := by
    unfold pair
    rw [Complex.re_sum]
    exact sum_nonneg fun k _ => (Complex.nonneg_iff.1 (hP0.dotProduct_mulVec_nonneg (w k))).1
  have hcross := norm_pair_le hPc hε (u := fun k => α k • ψ) (w := w)
    (by rw [hαψ]; linarith [nsq_nonneg w]) hwε
  have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hcross)).1
  have h6 := nsq_nonneg w
  rw [hexp]
  nlinarith

/-- **The threshold argument for amplitudes.** `y Φ k` is the amplitude of the fault path `Φ` for
the index `k`, a record together with a basis vector of the environment. If the amplitudes are
locally bounded with the rate `p`, the event `Bad` has an expansion of weight `ε`, and all other
fault paths give multiples of `ψ`, the state of the system has trace distance at most `3 ε` to
`ψ`. -/
theorem traceDistance_le_of_amplitudes {Loc : Type} [Fintype Loc] [DecidableEq Loc] {ψ : N → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) {y : Finset Loc → K → N → ℂ} {p ε : ℝ}
    (hy : ∀ S, nsq (fun k => ∑ Φ with S ⊆ Φ, y Φ k) ≤ (p ^ #S) ^ 2) (hp : 0 ≤ p)
    {Bad : Finset Loc → Prop} (hbad : Expands p Set.univ (fun Φ => ind (Bad Φ)) ε)
    (hgood : ∀ Φ, ¬ Bad Φ → ∀ k, ∃ c : ℂ, y Φ k = c • ψ)
    (h1 : ∑ k, star (∑ Φ, y Φ k) ⬝ᵥ ∑ Φ, y Φ k = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (∑ k, vecMulVec (∑ Φ, y Φ k) (star (∑ Φ, y Φ k))) ≤ 3 * ε := by
  classical
  -- the amplitudes as vectors with the euclidean norm
  let Y : Finset Loc → EuclideanSpace ℂ (K × N) := fun Φ => WithLp.toLp 2 fun q => y Φ q.1 q.2
  have hnorm : ∀ u : K → N → ℂ, ‖(WithLp.toLp 2 fun q : K × N => u q.1 q.2 :
      EuclideanSpace ℂ (K × N))‖ ^ 2 = nsq u := by
    intro u
    rw [EuclideanSpace.norm_sq_eq, nsq_eq, Fintype.sum_prod_type]
  have hsum : ∀ (s : Finset (Finset Loc)) (f : Finset Loc → ℝ), ∑ Φ ∈ s, f Φ • Y Φ =
      WithLp.toLp 2 fun q : K × N => (∑ Φ ∈ s, (f Φ : ℂ) • y Φ q.1) q.2 := by
    intro s f
    ext q
    simp [Y, Finset.sum_apply]
  have hloc : IsLocalBounded Y 1 p := by
    intro S
    have h2 := hsum (univ.filter (S ⊆ ·)) fun _ => 1
    simp only [one_smul, Complex.ofReal_one] at h2
    rw [h2, one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hnorm fun k => ∑ Φ with S ⊆ Φ, y Φ k]
    exact hy S
  have hε : 0 ≤ ε := by
    have := hbad.norm_sum_le hloc zero_le_one
    rw [one_mul] at this
    exact (norm_nonneg _).trans this
  have hb := hbad.norm_sum_le hloc zero_le_one
  rw [one_mul, hsum] at hb
  choose! c hc using hgood
  refine traceDistance_le_of_bad_part hψ (b := fun k => ∑ Φ, (ind (Bad Φ) : ℂ) • y Φ k)
    (χ := fun k => ∑ Φ with ¬ Bad Φ, c Φ k) (fun k => ?_) h1 hε ?_
  · rw [sum_smul, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases hB : Bad Φ
    · rw [ind_true hB]; simp [hB]
    · rw [ind_false hB]; simp [hB, ← hc Φ hB k]
  · rw [← hnorm]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2

end BathAmplitudes
