/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Exponent
import FTQCLean.FT.Erasure.Pattern.ChangeOfLaw

/-!
# How sharp is the transition for sliding loss windows?

In the pairing regime the rate is R = 2(1−p)^w−1. We compare codes
on the two sides of R by changing the trigger probability by order
1/w times the rate shift. The cost in log probability has order n/w
times the squared shift if wp stays bounded away from zero.

The shift includes a free parameter ε to control performance in the
comparison experiment. This is useful even for codes operating at R.
-/

open Finset Real PatternLoss

namespace HazardLoss.Line

variable {n w k : ℕ} {p q δ ε : ℝ}

/-- At rate R − ε a stabilizer code attains error exp(−4ε² n/(9w))
or better. No lower bound on n/w is needed. -/
theorem exists_error_le (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) (hε : 0 ≤ ε)
    (hk : (k : ℝ) ≤ (2 * (1 - p) ^ w - 1 - ε) * n) :
    ∃ (S : StabCode (Fin n)) (_ : S.numLogical = k) (U : Encoder S.codeSpace (Fin (2 ^ k)))
      (D : KrausFamily (Fin n → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ 1 - fidelity (lost (window n w)) (faultWeight (fun _ => p))
        (KrausFamily.single U.toMatrix) D ≤ exp (-(4 * ε ^ 2 * n) / (9 * w)) := by
  have hb := reads (window n w) hw fun j => (card_window j).le
  have hk' : k ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have hq : (1 - p) ^ w ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp') (sub_le_self _ hp)
    exact Nat.cast_le.1 (hk.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)))
  obtain ⟨S, hkS, U, D, hd, hf⟩ := hb.exists_error_le_exp (fun _ => hp) (fun _ => hp')
    hk' (show 0 ≤ ε * n by positivity)
    (by rw [Fintype.card_fin, expected_card]; linarith only [hk, (boundary n w hp hp').2])
  refine ⟨S, hkS, U, D, hd, hf.trans_eq ?_⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  congr 1
  field_simp

private theorem rate_shift (hw : 0 < w) (hq : 0 ≤ q) (h : q ≤ p) (ha : 2 * w * p ≤ 1) :
    2 * (1 - p) ^ w - 1 + w * (p - q) ≤ 2 * (1 - q) ^ w - 1 := by
  have hp := hq.trans h
  have hp' := (rates hw hp ha).lt
  have hx : 0 ≤ p - q := sub_nonneg.2 h
  have hq' : 0 ≤ 1 - p := sub_nonneg.2 hp'.le
  have hs : 1 ≤ 2 * (1 - p) ^ w := by
    have hl := one_add_mul_le_pow (show -2 ≤ -p by linarith) w
    rw [← sub_eq_add_neg] at hl
    linarith only [ha, hl]
  have hh : (1 - p) ^ w * (1 + w * (p - q)) ≤ (1 - q) ^ w := by
    refine (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (show -2 ≤ p - q by linarith) w)
      (pow_nonneg hq' w)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [mul_nonneg hp hx]) _
  linarith only [hh, mul_le_mul_of_nonneg_right hs
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) w) hx)]

variable {α K : Type} [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]
  {U : KrausFamily K (Fin n → α)} {D : KrausFamily (Fin n → Option α) K}

private theorem change (hw : 0 < w) (hp : 0 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hU : U.IsTP) (hD : D.IsTP) :
    let F (s : ℝ) := fidelity (lost (window n w)) (faultWeight (fun _ => s)) U D
    let T := n * (q - p) ^ 2 / (p * (1 - p))
    F q ^ 2 * exp (-T) ≤ F p ∧ (1 - F q) ^ 2 * exp (-T) ≤ 1 - F p := by
  refine change_of_law _ (fun _ => hp.le) (fun _ => hp'.le) (fun _ => hq)
    (fun _ => hq') (fun _ => Or.inr ⟨hp, hp'⟩) ?_ hU hD
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show n + 1 - w ≤ n by omega)) (sq_nonneg _))
      (mul_nonneg hp.le (sub_nonneg.2 hp'.le))

/-- **Success above capacity.** At a rate up to R + δ use a code
designed for probability p − (δ+ε)/w. The result lower bounds the
fidelity under the original channel, for the same stabilizer code. -/
theorem exists_fidelity_ge (hw : 0 < w) (hp : 0 < p) (ha : 2 * w * p ≤ 1)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hs : δ + ε ≤ w * p)
    (hk : (k : ℝ) ≤ (2 * (1 - p) ^ w - 1 + δ) * n) :
    ∃ (S : StabCode (Fin n)) (_ : S.numLogical = k) (U : Encoder S.codeSpace (Fin (2 ^ k)))
      (D : KrausFamily (Fin n → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ (1 - exp (-(4 * ε ^ 2 * n) / (9 * w))) ^ 2 *
        exp (-(n * ((δ + ε) / w) ^ 2 / (p * (1 - p)))) ≤
          fidelity (lost (window n w)) (faultWeight (fun _ => p))
            (KrausFamily.single U.toMatrix) D := by
  let q := p - (δ + ε) / w
  have hp' := (rates hw hp.le ha).lt
  have hq : 0 ≤ q := sub_nonneg.2 ((div_le_iff₀ (by positivity)).2 (by rwa [mul_comm]))
  have hq' : q ≤ p := sub_le_self _ (by positivity)
  have he : (w : ℝ) * (p - q) = δ + ε := by unfold q; field_simp; ring
  have ht : 2 * (1 - p) ^ w - 1 + δ ≤ 2 * (1 - q) ^ w - 1 - ε := by
    linarith only [he, rate_shift hw hq hq' ha]
  obtain ⟨S, hkS, U, D, hd, hf⟩ := exists_error_le hw hq (hq'.trans hp'.le) hε
    (hk.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  have hU : (KrausFamily.single U.toMatrix).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, U.isometry]
  have hc := (change hw hp hp' hq (hq'.trans hp'.le) hU hd).1
  rw [show q - p = -((δ + ε) / w) by unfold q; ring, neg_sq] at hc
  refine ⟨S, hkS, U, D, hd, le_trans ?_ hc⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (sub_nonneg.2 (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (by positivity)) (by positivity)))) (sub_le_comm.1 hf) 2) (exp_pos _).le

/-- **Failure below capacity.** At rate at least R − δ, even arbitrary
encoders and decoders incur this error. The comparison law adds a second
independent layer, so the argument also works at 2wp = 1 for w > 1,
where increasing p leaves the pairing regime. -/
theorem error_ge [Nonempty K] (hw : 0 < w) (hp : 0 < p) (ha : 2 * w * p ≤ 1)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hR : 0 < 2 * (1 - p) ^ w - 1)
    (hs : 2 * (δ + ε) ≤ 2 * (1 - p) ^ w - 1)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    (hK : (2 * (1 - p) ^ w - 1 - δ) * n * log (Fintype.card α) ≤ log (Fintype.card K)) :
    let R := 2 * (1 - p) ^ w - 1
    max 0 (1 - 2 * exp (-ε ^ 2 * n / (360 * w))) ^ 2 *
      exp (-(n * (1 - p) * ((δ + ε) / (w * R)) ^ 2 / p)) ≤
        1 - fidelity (lost (window n w)) (faultWeight (fun _ => p)) U D := by
  let R := 2 * (1 - p) ^ w - 1
  change 0 < R at hR
  change 2 * (δ + ε) ≤ R at hs
  let v := (δ + ε) / (w * R)
  have hv : 0 ≤ v := by unfold v; positivity
  have he : R * (w * v) = δ + ε := by unfold v; field_simp
  have ha' : 2 * w * v ≤ 1 := by
    apply le_of_mul_le_mul_left _ hR
    linarith only [he, hs]
  have hv' := (rates hw hv ha').lt
  have hp' := (rates hw hp.le ha).lt
  have hε' : ε ≤ 1 := by
    have : R ≤ 1 := by
      unfold R
      linarith only [pow_le_one₀ (sub_nonneg.2 hp'.le) (sub_le_self _ hp.le) (n := w)]
    linarith
  let q := 1 - (1 - p) * (1 - v)
  have hq : 0 ≤ q :=
    sub_nonneg.2 ((mul_le_of_le_one_right (sub_nonneg.2 hp'.le)
      (sub_le_self _ hv)).trans (sub_le_self _ hp.le))
  have hq' : q ≤ 1 := sub_le_self _ (mul_nonneg (sub_nonneg.2 hp'.le) (sub_nonneg.2 hv'.le))
  have hl : R * (2 * (1 - v) ^ w - 1) + ε ≤ R - δ := by
    have ht := rate_shift hw (le_refl (0 : ℝ)) hv ha'
    rw [sub_zero, sub_zero, one_pow] at ht
    linarith only [he, mul_le_mul_of_nonneg_left ht hR.le]
  have hK' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
    (Nat.cast_nonneg (α := ℝ) n)) (log_nonneg
      (show (1 : ℝ) ≤ Fintype.card α by
        exact_mod_cast (show 1 ≤ Fintype.card α by omega)))).trans hK
  have hf := fidelity_le_excess_of_common hw hq hq'
    (fun N => commonBound_layers N hw hp.le hv ha ha') hU hD hd hε hε' hK'
  have hc := (change hw hp hp' hq hq' hU hD).2
  have ht : n * (q - p) ^ 2 / (p * (1 - p)) = n * (1 - p) * v ^ 2 / p := by
    rw [show q - p = (1 - p) * v by unfold q; ring]
    have := sub_pos.2 hp'
    field_simp
  rw [ht] at hc
  have hcap := PatternLoss.fidelity_le_one (lost (window n w))
    (faultWeight_nonneg (fun _ => hq) (fun _ => hq')) (sum_faultWeight _) hU hD
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _)
    (max_le (sub_nonneg.2 hcap) (sub_le_sub_left hf _)) 2) (exp_pos _).le) hc

end HazardLoss.Line
