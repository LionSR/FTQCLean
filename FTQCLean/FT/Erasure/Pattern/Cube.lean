/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.SignedOverlap
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.EndpointVariation
import FTQCLean.Quantum.Channel.Recovery.ErasedTests
import FTQCLean.FT.Erasure.Capacity.PatternChannel

/-!
# The entanglement fidelity of a cube of erasures

Each vertex can specify an arbitrary loss set. It suffices to bound
the number of common survivors for pairs agreeing in at most t bits.
The encoder and decoder are arbitrary trace-preserving channels.
The cube governs the choice of erasures, with no tensor product
assumption about the code or the dependence of sites on those bits.

This combines the signed averaging method of Kondra et al.
(arXiv:2608.01308, Lemmas S1–S4) with the explicit Kraus overlap bound.
-/

open Finset Matrix Capacity ErasedTest Bonami SignedCube

namespace PatternLoss

variable {ι α k : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [Fintype k]

private def decoder (E : Finset ι) (D : KrausFamily (ι → Option α) k) :
    KrausFamily (Kept α E) k :=
  D.comp (KrausFamily.single (flagEmbed E))

private theorem decoder_tp (E : Finset ι) {D : KrausFamily (ι → Option α) k} (hD : D.IsTP) :
    (decoder E D).IsTP := by
  refine hD.comp ?_
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    conjTranspose_flagEmbed_mul_self]

private noncomputable def amps (E : Finset ι) (D : KrausFamily (ι → Option α) k)
    (V : Matrix (ι → α) k ℂ) : Matrix (Lost α E) (decoder E D).Index ℂ :=
  of fun x i => ((decoder E D).op i *
    ((KrausFamily.traceOut (X := fun _ : ι => α) E).op x * V)).trace

private noncomputable def test (E : Finset ι) (D : KrausFamily (ι → Option α) k)
    (V : Matrix (ι → α) k ℂ) : Matrix (ι → α) k ℂ :=
  lift E (decoder E D) (amps E D V)

private theorem pairing (E : Finset ι) (D : KrausFamily (ι → Option α) k)
    (V : Matrix (ι → α) k ℂ) :
    ∑ σ, ∑ r, (V σ r * star (test E D V σ r)).re = hsNormSq (amps E D V) := by
  rw [← Equiv.sum_comp (Register.cut (fun _ => α) E).symm, Fintype.sum_prod_type,
    hsNormSq]
  refine sum_congr rfl fun x _ => ?_
  let A := (KrausFamily.traceOut (X := fun _ : ι => α) E).op x * V
  have h (y : Kept α E) (r : k) :
      V ((Register.cut (fun _ => α) E).symm (x, y)) r = A y r := by
    simp [A, Matrix.mul_apply, KrausFamily.traceOut_op_apply]
  simp only [test, lift_cut, h, ← Complex.re_sum]
  rw [KrausFamily.bellAdjoint_pairing, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change (amps E D V x i * star (amps E D V x i)).re = _
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private noncomputable def score (E : Finset ι) (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) : ℝ :=
  ∑ a, hsNormSq (amps E D (U.op a))

private theorem score_nonneg (E : Finset ι) (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) : 0 ≤ score E U D :=
  sum_nonneg fun _ _ => hsNormSq_nonneg _

private theorem score_eq [DecidableEq k] (E : Finset ι) (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) :
    entFidelity (D.map ∘ₗ (flaggedErasure E).map ∘ₗ U.map) =
      score E U D / (Fintype.card k : ℝ) ^ 2 := by
  let T := KrausFamily.traceOut (X := fun _ : ι => α) E
  have hm : D.map ∘ₗ (flaggedErasure E).map ∘ₗ U.map = (decoder E D).map ∘ₗ (T.comp U).map :=
    LinearMap.ext fun ρ => by
      simp only [LinearMap.comp_apply, decoder, flaggedErasure, T, KrausFamily.map_comp]
  rw [hm, ApproxQEC.entFidelity_comp_eq]
  congr 1
  change ∑ p : (decoder E D).Index × Lost α E × U.Index,
    Complex.normSq (amps E D (U.op p.2.2) p.2.1 p.1) = _
  simp only [score, hsNormSq, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun i a => Complex.normSq (amps E D (U.op a) _ i))]
  rw [Finset.sum_comm]

section Coordinates

variable {I P : Type} [Fintype I] [Fintype P]

private noncomputable def coords (X : I → Matrix P k ℂ) (i : I × P × k × Bool) : ℝ :=
  if i.2.2.2 then (X i.1 i.2.1 i.2.2.1).re else (X i.1 i.2.1 i.2.2.1).im

private theorem coords_mul (X Y : I → Matrix P k ℂ) :
    ∑ i, coords X i * coords Y i = ∑ a, ∑ σ, ∑ r, (X a σ r * star (Y a σ r)).re := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, coords, Bool.false_eq_true,
    ↓reduceIte, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    mul_neg, sub_neg_eq_add]

private theorem coords_norm (X : I → Matrix P k ℂ) :
    ∑ i, coords X i ^ 2 = ∑ a, hsNormSq (X a) := by
  simp only [sq, coords_mul, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, hsNormSq]

private theorem coords_bound (X Y : I → Matrix P k ℂ) :
    |∑ i, coords X i * coords Y i| ≤ ((∑ a, hsNormSq (X a)) + ∑ a, hsNormSq (Y a)) / 2 := by
  rw [← coords_norm, ← coords_norm, ← sum_add_distrib, Finset.sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_le]
  constructor
  · nlinarith only [sq_nonneg (coords X i + coords Y i)]
  nlinarith only [sq_nonneg (coords X i - coords Y i)]

end Coordinates

variable {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

private noncomputable def vec (U : KrausFamily k (ι → α))
    (D : KrausFamily (ι → Option α) k) (E : Finset ι) :=
  coords fun a => test E D (U.op a)

private theorem test_bound (U : KrausFamily k (ι → α)) (hD : D.IsTP) (E : Finset ι) :
    ∑ a, hsNormSq (test E D (U.op a)) ≤ Fintype.card k * score E U D := by
  rw [score, Finset.mul_sum]
  exact sum_le_sum fun a _ => hsNormSq_lift_le E (decoder_tp E hD) (amps E D (U.op a))

private theorem pair_bound (U : KrausFamily k (ι → α)) (hD : D.IsTP) (E F : Finset ι) :
    |∑ i, vec U D E i * vec U D F i| ≤
      min (Fintype.card k : ℝ) ((Fintype.card α : ℝ) ^ #(E ∪ F)ᶜ) *
        ((score E U D + score F U D) / 2) := by
  rw [min_mul_of_nonneg _ _ (div_nonneg (add_nonneg (score_nonneg _ _ _) (score_nonneg _ _ _))
    (by norm_num))]
  refine le_min ?_ ?_
  · refine (coords_bound _ _).trans ?_
    rw [← mul_div_assoc, mul_add]
    exact div_le_div_of_nonneg_right (add_le_add (test_bound U hD E) (test_bound U hD F))
      (by norm_num)
  rw [vec, vec, coords_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun a _ => overlap_le E F (decoder_tp E hD) (decoder_tp F hD)
    (amps E D (U.op a)) (amps F D (U.op a))).trans_eq ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib]
  rfl

/-- **Normalized fidelity tests.** For each loss pattern E, the
entanglement fidelity is a scalar product with a fixed unit vector.
The norm squared of the test is bounded by its score. The pairwise
overlap costs at most the dimension of the common survivors divided
by the logical dimension, capped at one, times the mean score. -/
theorem fidelity_tests [DecidableEq k] [Nonempty k] (hU : U.IsTP) (hD : D.IsTP) :
    let P (E : Finset ι) := entFidelity (D.map ∘ₗ (flaggedErasure E).map ∘ₗ U.map)
    ∃ (I : Type) (_ : Fintype I) (v : I → ℝ) (u : Finset ι → I → ℝ),
      (∑ i, v i ^ 2) = 1 ∧ (∀ E, ∑ i, v i * u E i = P E) ∧
      (∀ E, ∑ i, u E i ^ 2 ≤ P E) ∧
      ∀ E F, |∑ i, u E i * u F i| ≤
        min (Fintype.card k : ℝ) ((Fintype.card α : ℝ) ^ #(E ∪ F)ᶜ) / Fintype.card k *
          ((P E + P F) / 2) := by
  let M := (Fintype.card k : ℝ)
  have hm : 0 < M := by unfold M; positivity
  have h₁ : Real.sqrt M * (M * Real.sqrt M) = M ^ 2 := by
    rw [mul_left_comm, Real.mul_self_sqrt hm.le, sq]
  have h₂ : (M * Real.sqrt M) ^ 2 = M ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hm.le]
  refine ⟨U.Index × (ι → α) × k × Bool, inferInstance, fun i => coords U.op i / Real.sqrt M,
    fun E i => vec U D E i / (M * Real.sqrt M), ?_, ?_, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, coords_norm, sum_hsNormSq_op hU, Real.sq_sqrt hm.le]
    exact div_self hm.ne'
  · intro E
    simp only [div_mul_div_comm, h₁, ← Finset.sum_div, vec, coords_mul, score_eq]
    exact congrArg (· / M ^ 2) (sum_congr rfl fun a _ => pairing E D (U.op a))
  · intro E
    simp only [div_pow, ← Finset.sum_div, h₂, vec, coords_norm, score_eq]
    exact (div_le_div_of_nonneg_right (test_bound U hD E) (by positivity)).trans_eq
      (by change M * _ / (M ^ 2 * M) = _ / M ^ 2; field_simp)
  intro E F
  simp only [div_mul_div_comm, ← Finset.sum_div, ← sq (M * Real.sqrt M), h₂, abs_div,
    abs_of_pos (show 0 < M ^ 2 * M by positivity), score_eq]
  refine (div_le_div_of_nonneg_right (pair_bound U hD E F) (by positivity)).trans_eq ?_
  change _ / (M ^ 2 * M) = _ * (score E U D / M ^ 2 + score F U D / M ^ 2) / (M * 2)
  field_simp

/-- **Fidelity bound from common survivors.** For every pair of cube
vertices agreeing at most t times, suppose the shared dimension divided
by the logical dimension, capped at one, is at most B. Then the mean
entanglement fidelity is at most the spectral error plus B times the
total absolute weight of the signed average. -/
theorem fidelity_cube_le [DecidableEq k] [Nonempty k] {n t : ℕ} (ht : t ≤ n)
    (hU : U.IsTP) (hD : D.IsTP) (loss : (Fin n → Bool) → Finset ι) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x z, wt z ≤ t → min (Fintype.card k : ℝ)
      ((Fintype.card α : ℝ) ^ #(loss x ∪ loss (opposite x z))ᶜ) ≤ Fintype.card k * B) :
    ∑ x, entFidelity (D.map ∘ₗ (flaggedErasure (loss x)).map ∘ₗ U.map) ≤
      2 ^ n * (SignedCube.error n t + B * ∑ z, |coeff n t z|) := by
  obtain ⟨I, _, v, u, hv, hs, hu, hc⟩ := fidelity_tests hU hD
  have hk : 0 < (Fintype.card k : ℝ) := by positivity
  let P := fun x => entFidelity (D.map ∘ₗ (flaggedErasure (loss x)).map ∘ₗ U.map)
  have hp (x) : 0 ≤ P x := (sum_nonneg fun i _ => sq_nonneg _).trans (hu (loss x))
  have hh := score_sum_le ht hp v (fun x => u (loss x)) zero_le_one hB hv.le
    (fun x => hs (loss x)) (fun x => by rw [one_mul]; exact hu (loss x))
    (fun x z hz => (hc _ _).trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hk).2 (by rw [mul_comm B]; exact h x z hz))
      (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num))))
  simpa only [P, mul_one, one_mul] using hh

open Real

variable [DecidableEq k]

theorem pointwise_le_one (hU : U.IsTP) (hD : D.IsTP) (E : Finset ι) :
    entFidelity (D.map ∘ₗ (flaggedErasure E).map ∘ₗ U.map) ≤ 1 := by
  let T := KrausFamily.traceOut (X := fun _ : ι => α) E
  have hm : D.map ∘ₗ (flaggedErasure E).map ∘ₗ U.map =
      ((decoder E D).comp (T.comp U)).map :=
    LinearMap.ext fun ρ => by
      simp only [LinearMap.comp_apply, decoder, flaggedErasure, T, KrausFamily.map_comp]
  rw [hm]
  exact entFidelity_map_le_one ((decoder_tp E hD).comp ((KrausFamily.isTP_traceOut E).comp hU))

/-- The fidelity cap for an arbitrary normalized erasure law. -/
theorem fidelity_le_one {Ω : Type} [Fintype Ω] (loss : Ω → Finset ι) {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x = 1) (hU : U.IsTP) (hD : D.IsTP) :
    fidelity loss w U D ≤ 1 := by
  rw [fidelity_eq loss hw]
  exact (sum_le_sum fun x _ => mul_le_of_le_one_right (hw x)
    (pointwise_le_one hU hD (loss x))).trans_eq hm

/-- **Linear cost in the number of agreements.** If all near-antipodal
pairs have at most C common survivors, a slack of 3t sites covers the
entire signed weight. Applying the fidelity cap first allows an arbitrary
Laplace parameter η between zero and the log alphabet size. -/
theorem fidelity_cube_exp [Nonempty k] {n t : ℕ} (ht : t ≤ n)
    (hU : U.IsTP) (hD : D.IsTP) (loss : (Fin n → Bool) → Finset ι)
    {C K η : ℝ} (hd : 2 ≤ Fintype.card α)
    (hc : ∀ x z, wt z ≤ t → (#(loss x ∪ loss (opposite x z))ᶜ : ℝ) ≤ C)
    (hK : K * log (Fintype.card α) ≤ log (Fintype.card k)) (hη : 0 ≤ η)
    (hη' : η ≤ log (Fintype.card α)) :
    ∑ x, entFidelity (D.map ∘ₗ (flaggedErasure (loss x)).map ∘ₗ U.map) ≤
      2 ^ n * (SignedCube.error n t + exp (η * (C + 3 * t - K))) := by
  rcases le_total 0 (C + 3 * t - K) with h | h
  · refine (sum_le_sum fun x _ => pointwise_le_one hU hD (loss x)).trans ?_
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ((one_le_exp_iff.2 (mul_nonneg hη h)).trans
      (le_add_of_nonneg_left (exp_pos _).le)) (by positivity)
  let d := (Fintype.card α : ℝ)
  let M := (Fintype.card k : ℝ)
  have hd' : (2 : ℝ) ≤ d := by unfold d; exact_mod_cast hd
  have hd₀ : 0 < d := by linarith
  have hM : 0 < M := by unfold M; positivity
  have hdim (x z) (hz : wt z ≤ t) : min M (d ^ #(loss x ∪ loss (opposite x z))ᶜ) ≤
      M * exp ((C - K) * log d) := by
    refine (min_le_right _ _).trans ?_
    rw [← exp_log (pow_pos hd₀ _), ← exp_log hM, ← exp_add, log_pow]
    change K * log d ≤ log M at hK
    exact exp_le_exp.2 (by
      linarith only [hK, mul_le_mul_of_nonneg_right (hc x z hz) (hη.trans hη')])
  have hm : ∑ z, |coeff n t z| ≤ exp ((3 * (t : ℝ)) * log d) := by
    rw [show 3 * (t : ℝ) = ((3 * t : ℕ) : ℝ) by norm_cast, exp_natCast_mul, exp_log hd₀, pow_mul]
    exact (sum_abs_le ht).trans (pow_le_pow_left₀ (by norm_num)
      ((by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hd' 3)) t)
  refine (fidelity_cube_le ht hU hD loss (exp_pos _).le hdim).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_)) (by positivity))
  rw [← exp_add]
  exact exp_le_exp.2 (by linarith only [mul_le_mul_of_nonpos_right hη' h])

end PatternLoss
