/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SignedOverlap
import FTQCLean.Quantum.Channel.ErasedTests
import FTQCLean.FT.Erasure.PatternChannel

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
  have hk : 0 < (Fintype.card k : ℝ) := by positivity
  have h₁ (x) : ∑ i, coords U.op i * vec U D (loss x) i = score (loss x) U D := by
    rw [vec, coords_mul]
    exact sum_congr rfl fun a _ => pairing (loss x) D (U.op a)
  have h₂ (x) : ∑ i, vec U D (loss x) i ^ 2 ≤ Fintype.card k * score (loss x) U D := by
    rw [vec, coords_norm]
    exact test_bound U hD _
  have h₃ := score_sum_le ht (fun x => score_nonneg (loss x) U D) (coords U.op)
    (fun x => vec U D (loss x)) hk.le (mul_nonneg hk.le hB)
    (le_of_eq ((coords_norm _).trans (sum_hsNormSq_op hU))) h₁ h₂
    (fun x z hz => (pair_bound U hD (loss x) (loss (opposite x z))).trans
      (mul_le_mul_of_nonneg_right (h x z hz) (div_nonneg (add_nonneg
        (score_nonneg _ _ _) (score_nonneg _ _ _)) (by norm_num))))
  simp_rw [score_eq, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact h₃.trans_eq (by ring)

end PatternLoss
