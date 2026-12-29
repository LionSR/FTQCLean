/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ErrorProfile
import FTQCLean.Stabilizer.PeriodVolume
import FTQCLean.ForMathlib.Coding.BallGrowth

/-!
# How much can a coherent error ball gain?

The protected count at weight `q > 0` in a radius-`e` ball can exceed
the original count at weight `2*e+q`. Each additional pair costs an
independent stabilizer direction outside the short normalizer span
of the enlarged seed. A gain of `g` qubits and a total of `t` protected
qubits therefore require `2^g` full Pauli balls of length `t` to fit in
the physical Pauli ball.
-/

open Symp Module

namespace StabCode

variable {ι : Type*} [Fintype ι] {S T : StabCode ι} {e m q t : ℕ}

theorem shortNormalizer_anti (h : T.hat ≤ S.hat) (m : ℕ) :
    S.shortNormalizer m ≤ T.shortNormalizer m := by
  apply Submodule.span_mono
  rintro _ ⟨P, hp, hw, rfl⟩
  exact ⟨P, mem_normalizer_iff_toSymp.2
    (dual_le_dual h (mem_normalizer_iff_toSymp.1 hp)), hw, rfl⟩

/-- Only stabilizer directions outside the enlarged short-error
space can contribute a new protected pair. -/
theorem distanceQubits_le_add_of_hat_le (h : T.hat ≤ S.hat) (m : ℕ) :
    T.distanceQubits m +
      finrank F2 (S.hat ⊓ (T.hat ⊔ T.shortNormalizer m) : Submodule F2 (Symp ι F2)) ≤
      S.distanceQubits m + S.rank := by
  let W := T.hat ⊔ T.shortNormalizer m
  have hi : S.hat ⊔ S.shortNormalizer m ≤ S.hat ⊔ W :=
    sup_le_sup_left ((shortNormalizer_anti h m).trans le_sup_right) _
  have h₁ := ebitNum_mono (dual_le_dual hi)
  have h₂ := ebitNum_dual_add_finrank W
  have h₃ := ebitNum_dual_add_finrank (S.hat ⊔ W)
  have h₄ := ebitNum_mono (le_sup_right : W ≤ S.hat ⊔ W)
  have h₅ := Submodule.finrank_sup_add_finrank_inf_eq S.hat W
  change ebitNum (dual W) + finrank F2 (S.hat ⊓ W : Submodule F2 (Symp ι F2)) ≤
    ebitNum (dual (S.hat ⊔ S.shortNormalizer m)) + finrank F2 S.hat
  omega

theorem distanceQubits_sub_le_rank_sub (h : T.hat ≤ S.hat) (m : ℕ) :
    T.distanceQubits m - S.distanceQubits m ≤ S.rank - T.rank := by
  have h₁ := distanceQubits_le_add_of_hat_le h m
  have h₂ := Submodule.finrank_mono
    (le_inf h (le_sup_left : T.hat ≤ T.hat ⊔ T.shortNormalizer m))
  rw [rank] at h₁
  rw [rank, rank]
  omega

variable [DecidableEq ι]

/-- **Volume converse for the gain in protected qubits.** The count
`t` need only be a lower bound on the protected count of the ball. -/
theorem protected_ball_volume (hq : 0 < q) (h : (S.errorSpace e).Protects q (2 ^ t)) :
    2 ^ (t - S.distanceQubits (2 * e + q)) * hammingBallCard 4 t e ≤
      hammingBallCard 4 (Fintype.card ι) e := by
  let T := S.errorSeed {P | P.weight ≤ e}
  have ht : t ≤ T.distanceQubits (2 * e + q) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 ((protects_errorSpace_iff_seed hq).1 h)
  have hr := distanceQubits_sub_le_rank_sub (hat_mono (S.errorSeed_le {P | P.weight ≤ e}))
    (2 * e + q)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.sub_le_sub_right ht _).trans hr)) (hammingBallCard_mono_length 4 e ht)).trans
    (S.period_mul_protected_ball_le (Nat.le_add_right _ q))

/-- **Finite array-size bound.** At fixed positive radius `e`, gaining
`g` qubits costs at least `(t+1-e) * 2^(g/e)` sites when `t ≥ e`. -/
theorem protected_ball_length (hq : 0 < q) (h : (S.errorSpace e).Protects q (2 ^ t)) :
    2 ^ (t - S.distanceQubits (2 * e + q)) * (t + 1 - e) ^ e ≤ (Fintype.card ι) ^ e := by
  apply mul_pow_le_of_mul_ball_le _ (protected_ball_volume hq h)
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    ((protects_errorSpace_iff_seed hq).1 h)
  obtain ⟨A, ha, _⟩ := exists_information_sites
    ((S.errorSeed {P | P.weight ≤ e}).protectedPaulis (2 * e + q))
  exact ht.trans (ha.ge.trans (Finset.card_le_univ A))

end StabCode
