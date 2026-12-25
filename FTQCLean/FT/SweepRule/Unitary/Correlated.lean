/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SweepRule.Unitary.Hamiltonian

/-!
# Hamiltonian noise with an environment that is correlated with the data

`hamiltonian_threshold_correlated`: the theorem of `Hamiltonian.lean` for any pure state of data,
environment and reference system in which the data are encoded, with `4` in place of `3`.

The good fault sets act as `1 ⊗ W k` on the data and the environment (`exists_parts`). The `W k` are
nearly a complete family, by the case of product states. So the environment is changed, but the
state of the data and the reference system is not (`traceDistance_le_of_env`).
-/

open Finset Matrix SignedNoise LinkedSets BathFamilies BathAmplitudes PeriodAmplitudes PersistentEnv
  LocationChannels
open LocalDecoder.Sweep.Circuit (withBath)
open scoped Kronecker

namespace BathAmplitudes

variable {K N E : Type} [Fintype K] [Fintype N] [Fintype E]

theorem nsq_add_ge {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (u w : K → N → ℂ) :
    (1 - ε) * nsq u ≤ nsq (fun k => u k + w k) + (1 - ε) / ε * nsq w := by
  simp only [nsq_eq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
  have h2 : ‖u k i‖ ≤ ‖u k i + w k i‖ + ‖w k i‖ := by
    simpa using norm_sub_le (u k i + w k i) (w k i)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : (1 - ε) * (‖u k i + w k i‖ + ‖w k i‖) ^ 2 ≤
      ‖u k i + w k i‖ ^ 2 + (1 - ε) / ε * ‖w k i‖ ^ 2 := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ h0]
    nlinarith [sq_nonneg (ε * ‖u k i + w k i‖ - (1 - ε) * ‖w k i‖)]
  exact (mul_le_mul_of_nonneg_left h3 (by linarith)).trans h4

theorem sum_eq_one_of_nsq {v : K → N → ℂ} (h : nsq v = 1) : ∑ q, star (v q) ⬝ᵥ v q = 1 := by
  refine Complex.ext (by rw [Complex.re_sum]; exact h) ?_
  rw [Complex.im_sum, Complex.one_im]
  refine sum_eq_zero fun q _ => ?_
  simp [dotProduct, Complex.mul_im, mul_comm]

/-- **The lower bound for the `W k`**, from the output `u` for a product state `ψ ⊗ a`. -/
theorem lower_of_product {W : K → Matrix E E ℂ} {ψ : N → ℂ} {a : E → ℂ} {u : K × E → N → ℂ}
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) (hψ : 0 < nsq fun _ : Unit => ψ)
    (hu : nsq u = nsq (fun _ : Unit => ψ) * (star a ⬝ᵥ a).re)
    (hb : nsq (fun q i => u q i - ψ i * (W q.1 *ᵥ a) q.2) ≤
      ε ^ 2 * (nsq (fun _ : Unit => ψ) * (star a ⬝ᵥ a).re)) :
    (1 - ε) ^ 2 * (star a ⬝ᵥ a).re ≤ nsq fun k => W k *ᵥ a := by
  have h2 : nsq (fun (q : K × E) i => ψ i * (W q.1 *ᵥ a) q.2) =
      nsq (fun _ : Unit => ψ) * nsq fun k => W k *ᵥ a := by
    simp only [nsq_eq, univ_unique, sum_singleton, Fintype.sum_prod_type, norm_mul, mul_pow,
      mul_sum, sum_mul]
  have h3 := nsq_add_ge h0 h1 u fun q i => ψ i * (W q.1 *ᵥ a) q.2 - u q i
  have h4 : nsq (fun q i => ψ i * (W q.1 *ᵥ a) q.2 - u q i) =
      nsq (fun q i => u q i - ψ i * (W q.1 *ᵥ a) q.2) := by
    simp only [nsq_eq, norm_sub_rev]
  have h5 : (fun q => u q + fun i => ψ i * (W q.1 *ᵥ a) q.2 - u q i) =
      fun q i => ψ i * (W q.1 *ᵥ a) q.2 := funext fun q => funext fun i => add_sub_cancel _ _
  rw [h4, h5, h2, hu] at h3
  have h6 := mul_le_mul_of_nonneg_left hb (div_nonneg (by linarith : 0 ≤ 1 - ε) h0.le)
  have h7 : (1 - ε) / ε * (ε ^ 2 * (nsq (fun _ : Unit => ψ) * (star a ⬝ᵥ a).re)) =
      (1 - ε) * ε * (nsq (fun _ : Unit => ψ) * (star a ⬝ᵥ a).re) := by field_simp
  refine le_of_mul_le_mul_left ?_ hψ
  linarith

/-- The amplitudes of an event with an expansion are small. -/
theorem nsq_bad_le {Loc : Type} [Fintype Loc] [DecidableEq Loc] {y : Finset Loc → K → N → ℂ}
    {p ε c : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hy : ∀ S, nsq (fun k => ∑ Φ with S ⊆ Φ, y Φ k) ≤ (c * p ^ #S) ^ 2) {Bad : Finset Loc → Prop}
    (hbad : Expands p Set.univ (fun Φ => ind (Bad Φ)) ε) :
    nsq (fun k => ∑ Φ, (ind (Bad Φ) : ℂ) • y Φ k) ≤ (c * ε) ^ 2 := by
  let Y : Finset Loc → EuclideanSpace ℂ (K × N) := fun Φ => WithLp.toLp 2 fun q => y Φ q.1 q.2
  have hsum : ∀ (s : Finset (Finset Loc)) (f : Finset Loc → ℝ), ‖∑ Φ ∈ s, f Φ • Y Φ‖ ^ 2 =
      nsq fun k => ∑ Φ ∈ s, (f Φ : ℂ) • y Φ k := fun s f => by
    rw [EuclideanSpace.norm_sq_eq, nsq_eq, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
    simp [Y, Finset.sum_apply]
  have hloc : IsLocalBounded Y c p := fun S => by
    have h2 := hsum (univ.filter (S ⊆ ·)) fun _ => 1
    simp only [one_smul, Complex.ofReal_one] at h2
    exact le_of_sq_le_sq (h2 ▸ hy S) (by positivity)
  rw [← hsum]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbad.norm_sum_le hloc hc) 2

open scoped ComplexOrder MatrixOrder in
/-- **A change of the environment only.** `Ψ` is a state of a system `N` and an environment `E`. The
output has the vectors `v (k, x)`, which are those of `1 ⊗ W k` up to a part of norm `ε`, and the
`W k` together shorten no vector by more than the factor `1 - ε`. Then the state of the system
changes by at most `4 ε`. -/
theorem traceDistance_le_of_env [DecidableEq N] {Ψ : E → N → ℂ} {W : K → Matrix E E ℂ}
    {v : K × E → N → ℂ} {ε : ℝ} (hε : 0 < ε) (hΨ : ∑ e, star (Ψ e) ⬝ᵥ Ψ e = 1)
    (hv : ∑ q, star (v q) ⬝ᵥ v q = 1)
    (hb : nsq (fun q i => v q i - (W q.1 *ᵥ fun e => Ψ e i) q.2) ≤ ε ^ 2)
    (hW : ε < 1 → ∀ a : E → ℂ, (1 - ε) ^ 2 * (star a ⬝ᵥ a).re ≤ nsq fun k => W k *ᵥ a) :
    traceDistance (∑ e, vecMulVec (Ψ e) (star (Ψ e))) (∑ q, vecMulVec (v q) (star (v q))) ≤
      4 * ε := by
  have hpos : ∀ {J : Type} [Fintype J] (u : J → N → ℂ),
      (∑ j, vecMulVec (u j) (star (u j))).PosSemidef := fun u =>
    posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _
  have htr : ∀ {J : Type} [Fintype J] (u : J → N → ℂ), ∑ j, star (u j) ⬝ᵥ u j = 1 →
      (∑ j, vecMulVec (u j) (star (u j))).trace = 1 := fun u h => by
    rw [trace_sum, ← h]
    exact sum_congr rfl fun j _ => by rw [trace_vecMulVec, dotProduct_comm]
  have ht := (htr Ψ hΨ).trans (htr v hv).symm
  rcases le_or_gt 1 ε with hbig | hsmall
  · refine (IndependentNoise.traceDistance_le_re_trace (hpos Ψ) (hpos v) ht).trans ?_
    rw [htr Ψ hΨ, Complex.one_re]
    linarith
  have hY := (hpos Ψ).isHermitian.sub (hpos v).isHermitian
  set P := hY.posPartSupportProj
  have hP0 := hY.posPartSupportProj_posSemidef
  have hPP : P * P = P := hY.posPartSupportProj_mul_posPartSupportProj
  have hPc := contracts_of_effect (nonneg_iff_posSemidef.2 hP0) hY.posPartSupportProj_le_one
  have hquad : ∀ u : N → ℂ, star (P *ᵥ u) ⬝ᵥ (P *ᵥ u) = star u ⬝ᵥ P *ᵥ u := fun u => by
    rw [star_mulVec, hP0.isHermitian.eq, ← dotProduct_mulVec, mulVec_mulVec, hPP]
  have hform : ∀ {J : Type} [Fintype J] (u : J → N → ℂ),
      (P * ∑ j, vecMulVec (u j) (star (u j))).trace.re = nsq fun j => P *ᵥ u j := fun u => by
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, hquad]
  have hcon : ∀ {J : Type} [Fintype J] (u : J → N → ℂ), nsq (fun j => P *ᵥ u j) ≤ nsq u :=
    fun u => sum_le_sum fun j _ => by
      rw [hquad]
      refine (Complex.re_le_norm _).trans ((hPc (u j) (u j)).trans (le_of_eq ?_))
      ring
  rw [← (re_trace_posPart_eq_traceDistance (hpos Ψ).isHermitian (hpos v).isHermitian ht).1,
    ← hY.posPartSupportProj_mul_self, Matrix.mul_sub, trace_sub, Complex.sub_re, hform, hform]
  set h := nsq fun e => P *ᵥ Ψ e with hh
  have hh1 : h ≤ 1 := (hcon Ψ).trans (le_of_eq (by rw [nsq, ← Complex.re_sum, hΨ, Complex.one_re]))
  have hh0 : 0 ≤ h := nsq_nonneg _
  -- the good part after the projection
  let u : K × E → N → ℂ := fun q i => (W q.1 *ᵥ fun e => (P *ᵥ Ψ e) i) q.2
  have h1 : (1 - ε) ^ 2 * h ≤ nsq u := by
    have h2 : nsq u = ∑ i, nsq fun k => W k *ᵥ fun e => (P *ᵥ Ψ e) i := by
      simp only [nsq_eq, Fintype.sum_prod_type, u]
      rw [sum_comm (s := (univ : Finset N))]
      exact sum_congr rfl fun k _ => sum_comm
    have h3 : h = ∑ i, (star (fun e => (P *ᵥ Ψ e) i) ⬝ᵥ fun e => (P *ᵥ Ψ e) i).re := by
      rw [hh, nsq]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      exact sum_comm
    rw [h2, h3, mul_sum]
    exact sum_le_sum fun i _ => hW hsmall _
  let b : K × E → N → ℂ := fun q i => v q i - (W q.1 *ᵥ fun e => Ψ e i) q.2
  have h2 : (fun q => u q + P *ᵥ b q) = fun q => P *ᵥ v q := by
    funext q i
    have h3 : u q i = (P *ᵥ fun i => (W q.1 *ᵥ fun e => Ψ e i) q.2) i := by
      simp only [u, mulVec, dotProduct, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [Pi.add_apply, h3, ← Pi.add_apply, ← mulVec_add]
    exact congrArg (fun w => (P *ᵥ w) i) (funext fun i => add_sub_cancel _ _)
  have h3 := nsq_add_ge hε hsmall u fun q => P *ᵥ b q
  rw [h2] at h3
  have h4 : (1 - ε) / ε * nsq (fun q => P *ᵥ b q) ≤ (1 - ε) * ε := by
    refine (mul_le_mul_of_nonneg_left ((hcon b).trans hb)
      (div_nonneg (by linarith) hε.le)).trans (le_of_eq ?_)
    field_simp
  have h5 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - ε)
  nlinarith [mul_nonneg hε.le hh0, mul_nonneg (mul_nonneg hε.le hε.le) hh0,
    mul_nonneg hε.le (sub_nonneg.2 hh1), mul_nonneg (mul_nonneg (mul_nonneg hε.le hε.le) hh0)
      (by linarith : (0 : ℝ) ≤ 3 - ε), sq_nonneg ε]

end BathAmplitudes

namespace SweepRule.Unitary

variable {L T : ℕ} [NeZero L] {E : Type} [Fintype E] [DecidableEq E]

/-! ### Any clocked circuit -/

section Register

variable {ι D A : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Fintype A]
  {Q : CLoc T L → Finset ι}

omit [DecidableEq E] [DecidableEq D] in
/-- An operator that acts on product states as `V ⊗ W`. -/
theorem mulVec_of_product_of {M : Matrix (D × E) (D × E) ℂ} {V : Matrix D D ℂ} {W : Matrix E E ℂ}
    {code : Submodule ℂ (D → ℂ)}
    (h : ∀ ψ ∈ code, ∀ e : E → ℂ, M *ᵥ withBath ψ e = withBath (V *ᵥ ψ) (W *ᵥ e))
    {Ψ : D × E → ℂ} (hΨ : ∀ e, (fun y => Ψ (y, e)) ∈ code) :
    M *ᵥ Ψ = fun s => (W *ᵥ fun e => (V *ᵥ fun y => Ψ (y, e)) s.1) s.2 := by
  classical
  have h1 : Ψ = ∑ e, withBath (fun y => Ψ (y, e)) (Pi.single e 1) := funext fun ⟨y, x⟩ => by
    simp [Finset.sum_apply, withBath, Pi.single_apply]
  conv_lhs => rw [h1, mulVec_sum, sum_congr rfl fun e _ => h _ (hΨ e) _]
  funext s
  simp only [Finset.sum_apply, withBath, mulVec_single_one, Matrix.col_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [NeZero L] in
theorem linkedBound_nonneg_of {η : ℝ} (h : 0 ≤ η) : 0 ≤ linkedBound T L η := by
  have h1 : 0 < linkedRate := linkThreshold_pos (by norm_num)
  unfold linkedBound
  exact sub_nonneg.2 (Real.one_le_exp (by positivity))

omit [DecidableEq E] in
/-- The lower bound for the `W k` of `exists_parts`, from product states. -/
theorem lower_of_parts_of {V : Matrix D D ℂ} (hV1 : Vᴴ * V = 1) {code : Submodule ℂ (D → ℂ)}
    (hcode : ∃ ψ ∈ code, ψ ≠ 0) {J : Type} [Fintype J] {W : J → Matrix E E ℂ} {ε B : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hB : B ^ 2 ≤ ε ^ 2)
    {u : ((D × E) × Unit → ℂ) → J × E → D × Unit → ℂ}
    (hW : ∀ Ψ : (D × E) × Unit → ℂ, (∀ e r, (fun y => Ψ ((y, e), r)) ∈ code) →
      nsq (u Ψ) = (star Ψ ⬝ᵥ Ψ).re ∧ nsq (fun q p => u Ψ q p -
        (W q.1 *ᵥ fun e => (V *ᵥ fun y => Ψ ((y, e), p.2)) p.1) q.2) ≤ B ^ 2 * (star Ψ ⬝ᵥ Ψ).re)
    (a : E → ℂ) : (1 - ε) ^ 2 * (star a ⬝ᵥ a).re ≤ nsq fun k => W k *ᵥ a := by
  obtain ⟨ψ, hψ, hψ0⟩ := hcode
  obtain ⟨h4, h5⟩ := hW (fun q => ψ q.1.1 * a q.1.2) fun e _ => by
    have h : (fun y => ψ y * a e) = a e • ψ := funext fun y => mul_comm _ _
    exact h ▸ code.smul_mem (a e) hψ
  have hV : nsq (fun (_ : Unit) (p : D × Unit) => (V *ᵥ ψ) p.1) =
      nsq (fun (_ : Unit) (p : D × Unit) => ψ p.1) := by
    have h := dotProduct_isometry hV1 ψ ψ
    simpa [nsq, dotProduct, Fintype.sum_prod_type] using congrArg Complex.re h
  have h6 : (star (fun q : (D × E) × Unit => ψ q.1.1 * a q.1.2) ⬝ᵥ
      fun q => ψ q.1.1 * a q.1.2).re =
        nsq (fun (_ : Unit) (p : D × Unit) => (V *ᵥ ψ) p.1) * (star a ⬝ᵥ a).re := by
    rw [hV, ← nsq_unit, ← nsq_unit]
    simp only [nsq_eq, univ_unique, sum_singleton, Fintype.sum_prod_type, norm_mul, mul_pow,
      sum_mul_sum]
  have h8 : ∀ k x (y : D), (W k *ᵥ fun e => (V *ᵥ fun y => ψ y * a e) y) x =
      (V *ᵥ ψ) y * (W k *ᵥ a) x := fun k x y => by
    have h9 : (fun e => (V *ᵥ fun y => ψ y * a e) y) = (V *ᵥ ψ) y • a := funext fun e => by
      rw [show (fun y => ψ y * a e) = a e • ψ from funext fun y => mul_comm _ _, mulVec_smul]
      exact mul_comm _ _
    rw [h9, mulVec_smul]
    rfl
  rw [h6] at h4 h5
  simp only [h8] at h5
  refine lower_of_product hε0 hε1 ((nsq_nonneg _).lt_of_ne' fun h => hψ0 (funext fun y => ?_)) h4
    (h5.trans (mul_le_mul_of_nonneg_right hB (h4 ▸ nsq_nonneg _)))
  rw [hV] at h
  simp only [nsq_eq, univ_unique, sum_singleton, Fintype.sum_prod_type] at h
  simpa using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h y (mem_univ y)

namespace ClockedCircuit

variable [Zero A] (C : ClockedCircuit Q D A)

/-- The vectors of the output, for the outcomes `q.1` and the final environment `q.2`. -/
noncomputable def outVec (U : ℕ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ) {R : Type}
    (Ψ : (D × E) × R → ℂ) (q : (Fin (2 * (T + L) + 1 + 1) → A) × E) (p : D × R) : ℂ :=
  (C.env U (extZ q.1) (2 * (T + L) + 1 + 1) *ᵥ fun s => Ψ (s, p.2)) (p.1, q.2)

/-- The ideal action on the data. -/
def ideal {R : Type} (Ψ : (D × E) × R → ℂ) : (D × E) × R → ℂ :=
  fun s => (C.V *ᵥ fun y => Ψ ((y, s.1.2), s.2)) s.1.1

omit [Zero A] [DecidableEq E] [NeZero L] in
/-- The ideal action preserves the norm. -/
theorem sum_ideal {R : Type} [Fintype R] (Ψ : (D × E) × R → ℂ) :
    ∑ e, star (fun p : D × R => C.ideal Ψ ((p.1, e), p.2)) ⬝ᵥ
      (fun p => C.ideal Ψ ((p.1, e), p.2)) = star Ψ ⬝ᵥ Ψ := by
  have h1 : ∀ φ : D → ℂ, ∑ y, star ((C.V *ᵥ φ) y) * (C.V *ᵥ φ) y = ∑ y, star (φ y) * φ y :=
    fun φ => dotProduct_isometry C.isometry_V φ φ
  simp only [dotProduct, Pi.star_apply, ideal, Fintype.sum_prod_type_right (α₂ := R), h1]
  rw [sum_comm]
  exact sum_congr rfl fun r _ =>
    (Fintype.sum_prod_type_right fun s : D × E => star (Ψ (s, r)) * Ψ (s, r)).symm

/-- **The circuit is `V ⊗ W k` up to a small part**, on all states with encoded data. -/
theorem exists_parts {η : ℝ} (hη : η ≤ linkedRate)
    {U : ℕ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} (hη0 : 0 ≤ η)
    (hU : IsLocallyBoundedOn Q U η) : ∃ W : (Fin (2 * (T + L) + 1 + 1) → A) → Matrix E E ℂ,
      ∀ (R : Type) [Fintype R] (Ψ : (D × E) × R → ℂ),
        (∀ e r, (fun y => Ψ ((y, e), r)) ∈ C.code) →
        nsq (C.outVec U Ψ) = (star Ψ ⬝ᵥ Ψ).re ∧
        nsq (fun q p => C.outVec U Ψ q p - (W q.1 *ᵥ fun e => C.ideal Ψ ((p.1, e), p.2)) q.2) ≤
          linkedBound T L η ^ 2 * (star Ψ ⬝ᵥ Ψ).re := by
  classical
  obtain ⟨K, hK⟩ := C.exists_amplitudes hU
  have hV : ∀ Φ k, ∃ V : Matrix E E ℂ, ¬ LinkedFaults Φ → ∀ ψ ∈ C.code,
      ∀ e : E → ℂ, K Φ k *ᵥ withBath ψ e = withBath (C.V *ᵥ ψ) (V *ᵥ e) := fun Φ k => by
    by_cases h : LinkedFaults Φ
    · exact ⟨0, fun h' => absurd h h'⟩
    · have h5 := hK.mem Φ k
      rw [inter_univ] at h5
      obtain ⟨V, hV⟩ := exists_scalar_env_of C.isometry_V (C.restores Φ h · · _) h5
      exact ⟨V, fun _ => hV⟩
  choose V hV using hV
  refine ⟨fun k => ∑ Φ with ¬ LinkedFaults Φ, V Φ k, fun R _ Ψ hΨ => ?_⟩
  have hslice : (star Ψ ⬝ᵥ Ψ).re = ∑ r, (star (fun s => Ψ (s, r)) ⬝ᵥ fun s => Ψ (s, r)).re := by
    simp only [dotProduct, Complex.re_sum, Fintype.sum_prod_type_right, Pi.star_apply]
  have hpos : 0 ≤ (star Ψ ⬝ᵥ Ψ).re := by simpa [nsq] using nsq_nonneg fun _ : Unit => Ψ
  refine ⟨?_, ?_⟩
  · rw [hslice]
    exact (nsq_slices fun k r => C.env U (extZ k) _ *ᵥ fun s => Ψ (s, r)).trans
      (sum_congr rfl fun r _ => hK.preserves _)
  let y : Finset (CLoc T L) → (Fin (2 * (T + L) + 1 + 1) → A) × E →
    D × R → ℂ := fun Φ q p => (K Φ q.1 *ᵥ fun s => Ψ (s, p.2)) (p.1, q.2)
  have hy : ∀ Q, nsq (fun q => ∑ Φ with Q ⊆ Φ, y Φ q) ≤
      (√(star Ψ ⬝ᵥ Ψ).re * η ^ #Q) ^ 2 := fun Q => by
    have h1 : (fun q => ∑ Φ with Q ⊆ Φ, y Φ q) = fun q p =>
        ((∑ Φ with Q ⊆ Φ, K Φ q.1) *ᵥ fun s => Ψ (s, p.2)) (p.1, q.2) := funext fun q =>
      funext fun p => by rw [sum_mulVec, Finset.sum_apply, Finset.sum_apply]
    have hb := (hK.bounded Q (subset_univ Q)).2
    rw [powerset_univ] at hb
    rw [h1, nsq_slices fun k r => (∑ Φ with Q ⊆ Φ, K Φ k) *ᵥ fun s => Ψ (s, r), mul_pow,
      Real.sq_sqrt hpos, hslice, sum_mul]
    exact sum_le_sum fun r _ => (hb _).trans_eq (mul_comm _ _)
  obtain ⟨ε, hε, hexp⟩ := expands_linkedFaults (T := T) (L := L) hη0 hη
  have hε0 : 0 ≤ ε := by
    obtain ⟨ι, _, a, S, -, -, h⟩ := hexp
    exact (sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hη0 _)).trans h
  have h3 : (fun q p => C.outVec U Ψ q p -
      ((∑ Φ with ¬ LinkedFaults Φ, V Φ q.1) *ᵥ fun e => C.ideal Ψ ((p.1, e), p.2)) q.2) =
        fun q => ∑ Φ, (ind (LinkedFaults Φ) : ℂ) • y Φ q := funext fun q => funext fun p => by
    rw [outVec, ← hK.total, powerset_univ, sum_mulVec, sum_mulVec, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_apply, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun Φ _ => ?_
    by_cases h : LinkedFaults Φ
    · rw [ite_eq_right (not_not.2 h), sub_zero, ind_true h, Complex.ofReal_one, one_smul]
    · rw [ite_eq_left h, mulVec_of_product_of (hV Φ q.1 h) fun e => hΨ e p.2]
      simp [ind_false h, ideal]
  rw [h3]
  refine (nsq_bad_le (Real.sqrt_nonneg _) hη0 hy hexp).trans ?_
  rw [mul_pow, Real.sq_sqrt hpos, mul_comm]
  gcongr

/-- **A clocked circuit with locally bounded noise acts as the ideal one**, `V`, up to
`4 * linkedBound T L η` in the trace distance, on every unit vector `Ψ` of data, environment and
reference system with encoded data. -/
theorem threshold {η : ℝ} (hη : η ≤ linkedRate)
    {U : ℕ → Matrix ((ι → F2) × E) ((ι → F2) × E) ℂ} (hη0 : 0 ≤ η)
    (hU : IsLocallyBoundedOn Q U η) {R : Type} [Fintype R] [DecidableEq R] {Ψ : (D × E) × R → ℂ}
    (hΨ : ∀ e r, (fun y => Ψ ((y, e), r)) ∈ C.code) (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance
      (∑ e, vecMulVec (fun p : D × R => C.ideal Ψ ((p.1, e), p.2))
        (star fun p => C.ideal Ψ ((p.1, e), p.2)))
      (∑ q, vecMulVec (C.outVec U Ψ q) (star (C.outVec U Ψ q))) ≤ 4 * linkedBound T L η := by
  obtain ⟨W, hW⟩ := C.exists_parts hη hη0 hU
  have hB := linkedBound_nonneg_of (T := T) (L := L) hη0
  refine le_of_forall_pos_le_add fun d hd => ?_
  set ε := linkedBound T L η + d / 4 with hε
  have hε0 : 0 < ε := by linarith
  have hBε : linkedBound T L η ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hB (by linarith) 2
  obtain ⟨h2, h3⟩ := hW R Ψ hΨ
  rw [h1, Complex.one_re] at h2 h3
  rw [mul_one] at h3
  have h4 := (C.sum_ideal Ψ).trans h1
  have h5 := traceDistance_le_of_env (Ψ := fun e (p : D × R) => C.ideal Ψ ((p.1, e), p.2)) hε0
    h4 (sum_eq_one_of_nsq h2) (h3.trans hBε)
    fun hε1 a => lower_of_parts_of C.isometry_V C.exists_code hε0 hε1 hBε
      (fun Ψ hΨ => hW Unit Ψ hΨ) a
  refine le_trans h5 (le_of_eq ?_)
  rw [hε]
  ring

end ClockedCircuit

end Register

/-! ### One block -/

/-- **One block of `Circuit.lean`** as a clocked circuit. -/
noncomputable def oneBlock (hL : 8 ≤ L) :
    ClockedCircuit (qubits (T := T) (L := L)) (Dat L → F2) (Anc L → F2) where
  J _ := injLin.toMatrix'
  g := gateMat
  O k := (outLin k).toMatrix'
  V := 1
  code := codeSp L
  isometry_J _ := inj_isometry
  isometry_g := gateMat_isometry
  complete_O := out_complete
  isometry_V := by simp
  exists_code := exists_isCode L
  restores Φ hΦ P hP ks ψ hψ := by
    rw [one_mulVec, ← fullOp_eq_clockOp]
    exact exists_smul_of_harmless (not_not.1 fun h => hΦ (linked_of_not_harmless hL h)) hP ks hψ

omit [Fintype E] [DecidableEq E] in
theorem oneBlock_ideal (hL : 8 ≤ L) {R : Type} (Ψ : ((Dat L → F2) × E) × R → ℂ) :
    (oneBlock (T := T) hL).ideal Ψ = Ψ :=
  funext fun s => congrFun (one_mulVec _) s.1.1

theorem oneBlock_outVec (hL : 8 ≤ L)
    (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ) {R : Type}
    (Ψ : ((Dat L → F2) × E) × R → ℂ) (q : (Fin (2 * (T + L) + 1 + 1) → Anc L → F2) × E)
    (p : (Dat L → F2) × R) : (oneBlock hL).outVec U Ψ q p =
      (envFull U (ext q.1) (2 * (T + L) + 1 + 1) *ᵥ fun s => Ψ (s, p.2)) (p.1, q.2) := by
  rw [envFull, fullOp_eq_clockOp]
  rfl

omit [DecidableEq E] in
/-- An operator that acts on product states as `1 ⊗ V`. -/
theorem mulVec_of_product {M : Matrix ((Dat L → F2) × E) ((Dat L → F2) × E) ℂ} {V : Matrix E E ℂ}
    (h : ∀ ψ : Vec (Dat L), IsCode ψ → ∀ e : E → ℂ, M *ᵥ withBath ψ e = withBath ψ (V *ᵥ e))
    {Ψ : (Dat L → F2) × E → ℂ} (hΨ : ∀ e, IsCode fun y => Ψ (y, e)) :
    M *ᵥ Ψ = fun s => (V *ᵥ fun e => Ψ (s.1, e)) s.2 := by
  simpa only [one_mulVec] using mulVec_of_product_of (V := 1) (code := codeSp L)
    (fun ψ hψ e => by rw [one_mulVec]; exact h ψ hψ e) hΨ

/-- The vectors of the output, for the ancillas `q.1` and the final environment `q.2`. -/
noncomputable def outVec (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    {n : ℕ} {R : Type} (Ψ : ((Dat L → F2) × E) × R → ℂ) (q : (Fin n → Anc L → F2) × E)
    (p : (Dat L → F2) × R) : ℂ := (envFull U (ext q.1) n *ᵥ fun s => Ψ (s, p.2)) (p.1, q.2)

/-- **The circuit is `1 ⊗ W k` up to a small part**, on all states with encoded data. -/
theorem exists_parts (hL : 8 ≤ L) {η : ℝ} (hη : η ≤ linkedRate)
    {U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hη0 : 0 ≤ η) (hU : IsLocallyBounded T U η) :
    ∃ W : (Fin (2 * (T + L) + 1 + 1) → Anc L → F2) → Matrix E E ℂ,
      ∀ (R : Type) [Fintype R] (Ψ : ((Dat L → F2) × E) × R → ℂ),
        (∀ e r, IsCode fun y => Ψ ((y, e), r)) →
        nsq (outVec (n := 2 * (T + L) + 1 + 1) U Ψ) = (star Ψ ⬝ᵥ Ψ).re ∧
        nsq (fun q p => outVec U Ψ q p -
          (W q.1 *ᵥ fun e => Ψ ((p.1, e), p.2)) q.2) ≤
            linkedBound T L η ^ 2 * (star Ψ ⬝ᵥ Ψ).re := by
  obtain ⟨W, hW⟩ := (oneBlock (T := T) hL).exists_parts hη hη0 hU
  refine ⟨W, fun R _ Ψ hΨ => ?_⟩
  have h := hW R Ψ hΨ
  simp only [oneBlock_ideal] at h
  have h1 : (oneBlock (T := T) hL).outVec U Ψ = outVec U Ψ :=
    funext fun q => funext fun p => oneBlock_outVec hL U Ψ q p
  rwa [h1] at h

/-- The output as a sum over the ancillas and the final environment. -/
theorem output_eq_sum (U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ)
    {R : Type} [Fintype R] [DecidableEq R] (Ψ : ((Dat L → F2) × E) × R → ℂ) :
    output (∅ : Finset (CLoc T L)) (fun _ => U) Ψ = ∑ q, vecMulVec
      (outVec (n := 2 * (T + L) + 1 + 1) U Ψ q) (star (outVec U Ψ q)) := by
  have h4 : ∀ (M : Matrix ((Dat L → F2) × E) ((Dat L → F2) × E) ℂ) s r,
      ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ Ψ) (s, r) = (M *ᵥ fun s => Ψ (s, r)) s := fun M s r => by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type (α₂ := R), kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
      ite_true]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
  simp only [envCirc_eq, h4]
  rfl

omit [NeZero L] in
theorem linkedBound_nonneg {η : ℝ} (h : 0 ≤ η) : 0 ≤ linkedBound T L η := linkedBound_nonneg_of h

omit [DecidableEq E] in
/-- The lower bound for the `W k` of `exists_parts`, from product states. -/
theorem lower_of_parts {J : Type} [Fintype J] {W : J → Matrix E E ℂ} {ε B : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (hB : B ^ 2 ≤ ε ^ 2)
    {u : (((Dat L → F2) × E) × Unit → ℂ) → J × E → (Dat L → F2) × Unit → ℂ}
    (hW : ∀ Ψ : ((Dat L → F2) × E) × Unit → ℂ, (∀ e r, IsCode fun y => Ψ ((y, e), r)) →
      nsq (u Ψ) = (star Ψ ⬝ᵥ Ψ).re ∧ nsq (fun q p => u Ψ q p -
        (W q.1 *ᵥ fun e => Ψ ((p.1, e), p.2)) q.2) ≤ B ^ 2 * (star Ψ ⬝ᵥ Ψ).re) (a : E → ℂ) :
    (1 - ε) ^ 2 * (star a ⬝ᵥ a).re ≤ nsq fun k => W k *ᵥ a := by
  refine lower_of_parts_of (V := 1) (code := codeSp L) (by simp) (exists_isCode L) hε0 hε1 hB
    (u := u) (fun Ψ hΨ => ⟨(hW Ψ hΨ).1, ?_⟩) a
  simp only [one_mulVec]
  exact (hW Ψ hΨ).2

/-- **The memory with locally bounded noise**, for an environment that can be correlated with the
data. `Ψ` is any unit vector of data, environment and reference system with encoded data. The noise
is used only through its amplitudes. -/
theorem threshold_of_locallyBounded (hL : 8 ≤ L) {η : ℝ} (hη : η ≤ linkedRate)
    {U : ℕ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hη0 : 0 ≤ η) (hU : IsLocallyBounded T U η) {R : Type} [Fintype R] [DecidableEq R]
    {Ψ : ((Dat L → F2) × E) × R → ℂ} (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r))
    (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (reduced Ψ) (output (∅ : Finset (CLoc T L)) (fun _ => U) Ψ) ≤
      4 * linkedBound T L η := by
  have h := (oneBlock (T := T) hL).threshold hη hη0 hU hΨ h1
  simp only [oneBlock_ideal] at h
  have h2 : (oneBlock (T := T) hL).outVec U Ψ = outVec U Ψ :=
    funext fun q => funext fun p => oneBlock_outVec hL U Ψ q p
  rw [h2] at h
  rw [output_eq_sum]
  exact h

/-- **`hamiltonian_threshold` for an environment that is correlated with the data.** The noise, the
circuit and the limits are those of `hamiltonian_threshold`, except that `Ψ` is any unit vector of
data, environment and reference system for which the data are encoded: all its components
`Ψ (·, e, r)` are in the code space. The three may be entangled in any way. The state of data and
reference system after the circuit has trace distance at most `4 * linkedBound T L η` from the one
before it. The discarded ancillas are still removed cleanly. -/
theorem hamiltonian_threshold_correlated (hL : 8 ≤ L) (hT : 0 < T) {η : ℝ} (hη : η ≤ linkedRate)
    {HB : ℕ → ℝ → Matrix E E ℂ}
    {H : CLoc T L → ℝ → Matrix ((Anc L ⊕ Dat L → F2) × E) ((Anc L ⊕ Dat L → F2) × E) ℂ}
    (hN : IsNoise HB H η) {R : Type} [Fintype R] [DecidableEq R]
    {Ψ : ((Dat L → F2) × E) × R → ℂ} (hΨ : ∀ e r, IsCode fun y => Ψ ((y, e), r))
    (h1 : star Ψ ⬝ᵥ Ψ = 1) :
    traceDistance (reduced Ψ) (output (∅ : Finset (CLoc T L)) (fun _ => evolution HB H) Ψ) ≤
      4 * linkedBound T L η := by
  have : Nonempty E := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    simp [dotProduct] at h1
  have : Nonempty (CLoc T L) := ⟨((⟨0, by omega⟩, 0), (0, ∅))⟩
  exact threshold_of_locallyBounded hL hη hN.nonneg (amplitudes_evolution hN) hΨ h1

end SweepRule.Unitary
