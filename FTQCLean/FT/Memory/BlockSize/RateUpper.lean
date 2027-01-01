/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.RateLower
import FTQCLean.FT.Memory.BlockSize.Collisions

/-!
# High-rate memories by weighting actual collisions

New finite result. The quantum GV construction pays for a ball at
twice the correctable radius. Here a single weighted average of the
logical collisions suffices. The block step for the large-error tail
falls from `2^(w+1)(w + ⌈log₂ w⌉ + 5)` to `2^w(w + ⌈log₂ w⌉ + 9)`.
The second term in the certificate covers the exceptional lower layers.
It costs no further leading factor near the high-rate noise threshold.
-/

open Real IsLocalStochastic.Count BernoulliShift

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]
  {block : J → B} {p ε : ℝ} {a w s L g : ℕ}

private theorem enumerator (hg : 1 < g) (hb : 67 * g ≤ 2 ^ L) (s : ℕ) :
    ((1 + 3 * (1 / (3 * (g : ℝ)))) ^ (g * s)) ^ 2 / 2 ^ (L * s) ≤
      (1 / (9 * (g : ℝ))) ^ s := by
  have h₁ : (1 + 3 * (1 / (3 * (g : ℝ)))) ^ g ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity)
      (show 1 + 3 * (1 / (3 * (g : ℝ))) ≤ exp (1 / (g : ℝ)) from
        le_trans (le_of_eq (by field_simp; ring)) (add_one_le_exp _)) _).trans ?_
    rw [← exp_natCast_mul,mul_one_div,div_self (by positivity)]
  have h₂ : exp 1 ^ 2 / 2 ^ L ≤ 1 / (9 * (g : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,one_mul]
    have he : exp 1 ^ 2 * 9 ≤ 67 := by
      have h := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
      linarith
    exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (by exact_mod_cast hb)
  rw [pow_mul,pow_mul,← pow_mul,mul_comm s,pow_mul,← div_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ 2)
      (by positivity)).trans h₂) _

/-- Exact check count and one code for the full range of fault rates.
The code selection is independent of the block assignment and noise law. -/
theorem collision_code (hg : 1 < g) (hL : L < g) (hs : 1 ≤ s) (hb : 67 * g ≤ 2 ^ L) :
    ∃ (S : StabCode (Fin (g * s))) (M : Fin S.rank → Pauli (Fin (g * s))),
      S.IsBasis M ∧ S.rank = L * s ∧ ∀ (block : J → B) (p : ℝ), 0 ≤ p → p ≤ 1 →
        Reliable S M block p (Fintype.card J * (sharp (g * s) (s + 1) p +
          max (√p / 3) (g * p) ^ s)) := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have h₁ : L * s < g * s := Nat.mul_lt_mul_of_pos_right hL hs
  have hk : g * s - L * s ≤ Fintype.card (Fin (g * s)) := by simp
  obtain ⟨S,hk',hc⟩ := exists_few_collisions hk
    (by positivity : (0 : ℝ) ≤ 1 / (3 * (g : ℝ))) ((div_le_one (by positivity)).mpr (by linarith))
  have hn := S.rank_add_numLogical
  rw [Fintype.card_fin] at hc hn
  rw [Nat.sub_sub_self h₁.le] at hc
  obtain ⟨M,hM⟩ := S.exists_isBasis
  refine ⟨S,M,hM,by omega,?_⟩
  intro block p hp hp'
  have h := reliable_of_collisions hM.isGeneratedBy block hp hp' (s := s)
    (by rw [Fintype.card_fin]; exact lt_mul_of_one_lt_left hs hg)
  rw [Fintype.card_fin] at h
  exact h.mono (mul_le_mul_of_nonneg_left
    (add_le_add_right (transfer_moment hg' hp (hc.trans (enumerator hg hb s))) _)
    (Nat.cast_nonneg _))

/-- Checks and physical sites per step of the collision certificate. -/
def upperBudget (w : ℕ) := price w + 9

def upperStep (a w : ℕ) := a * upperBudget w

theorem upperStep_ge (ha : 1 < a) (w : ℕ) : 2 ≤ upperStep a w :=
  ha.trans_le (le_mul_of_one_le_right (Nat.zero_le _) (by unfold upperBudget; omega))

theorem upperBudget_ok (hw : 4 ≤ w) (ha : a ≤ 2 ^ (w + 1)) :
    67 * upperStep a w ≤ 2 ^ upperBudget w := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) w
  have h' : Nat.clog 2 w ≤ w := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hnum : 67 * (2 * (w + Nat.clog 2 w + 9)) ≤ 2 ^ Nat.clog 2 w * 512 := by
    rcases hw.eq_or_lt with h4|h4
    · subst w; decide
    omega
  refine (Nat.mul_le_mul_left 67 (Nat.mul_le_mul_right (upperBudget w) ha)).trans ?_
  unfold upperBudget price
  rw [pow_succ,mul_assoc,mul_left_comm,add_assoc,pow_add,pow_add]
  exact Nat.mul_le_mul_left _ hnum

/-- **One step per potential error**, with an additional term to
pay for any logical ambiguities at small weights. -/
theorem collision_works (block : J → B) (hw : 4 ≤ w) (ha : 1 < a) (ha' : a ≤ 2 ^ (w + 1))
    (hs : 1 ≤ s)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : Fintype.card J * (sharp (upperStep a w * s) (s + 1) p +
      max (√p / 3) (upperStep a w * p) ^ s) ≤ ε) :
    AtDensity (upperStep a w * s) a block p ε := by
  have hg : 1 < upperStep a w := upperStep_ge ha w
  have hL : upperBudget w < upperStep a w :=
    lt_mul_of_one_lt_left (by unfold upperBudget; omega)
      ha
  obtain ⟨S,M,hM,hr,h⟩ := collision_code (J := J) (B := B) hg hL hs (upperBudget_ok hw ha')
  have hk := S.rank_add_numLogical
  have ht := Nat.mul_lt_mul_of_pos_right hL hs
  rw [Fintype.card_fin] at hk
  refine ⟨S,M,hM,by omega,?_,(h block p hp hp').mono he⟩
  rw [hr,upperStep]
  exact le_of_eq (by ring)

/-- The exponent per step, selecting the limiting term. -/
noncomputable def gain (g : ℕ) (p : ℝ) := min (margin g p) (-log (√p / 3))

theorem margin_le (hg : 1 < g) (hp : 0 < p) (ha : (g : ℝ) * p < 1) :
    margin g p ≤ -log (g * p) := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hgp : p < (g : ℝ)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity),mul_comm]
    exact ha
  have hs := sub_pos.mpr (inv_lt_one_of_one_lt₀ hg')
  have h := log_le_log hs (sub_le_sub_left hgp.le 1)
  rw [margin,divergence,mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity),
    log_inv,log_mul (by positivity) hp.ne']
  have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) g)
    (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr h))
  linarith

theorem gain_pos (hg : 1 < g) (hp : 0 < p) (hp' : p < (g : ℝ)⁻¹) :
    0 < gain g p := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hp₁ := hp'.trans (inv_lt_one_of_one_lt₀ hg')
  refine lt_min (margin_pos hg hp hp') (neg_pos.mpr (log_neg (by positivity) ?_))
  rw [div_lt_one (by norm_num),sqrt_lt' (by norm_num)]
  linarith

theorem collision_exp (hg : 1 < g) (hs : 1 ≤ s) (hp : 0 < p) (hp' : p < (g : ℝ)⁻¹) :
    sharp (g * s) (s + 1) p + max (√p / 3) (g * p) ^ s ≤ 2 * exp (-(s * gain g p)) := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have ha : (g : ℝ) * p < 1 := by
    rw [← one_div,lt_div_iff₀ (by positivity),mul_comm] at hp'
    exact hp'
  have hn : s + 1 ≤ g * s := lt_mul_of_one_lt_left hs hg
  have hb : (↑(g * s) : ℝ) * (g : ℝ)⁻¹ ≤ ↑(s + 1) := by
    rw [Nat.cast_mul,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_succ _
  rw [two_mul]
  apply add_le_add
  · refine (sharp_le_exp (by omega) hn hp hp'.le (inv_lt_one_of_one_lt₀ hg') hb).trans ?_
    rw [Nat.cast_mul,mul_comm (g : ℝ),mul_assoc,exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  rw [← mul_neg,exp_natCast_mul]
  refine pow_le_pow_left₀ (by positivity) (max_le ?_ ?_) _
  · rw [← log_le_iff_le_exp (by positivity)]
    exact le_neg.mpr (min_le_right _ _)
  rw [← log_le_iff_le_exp (by positivity)]
  exact le_neg.mpr ((min_le_left _ _).trans (margin_le hg hp ha))

/-- An explicit size with a rounding cost below one step. -/
noncomputable def collisionPlan (a w m : ℕ) (p ε : ℝ) :=
  upperStep a w * ⌈log (2 * m / ε) / gain (upperStep a w) p⌉₊

theorem collision_plan_works [Nonempty J] (block : J → B) (hw : 4 ≤ w)
    (ha : 1 < a) (ha' : a ≤ 2 ^ (w + 1))
    (hp : 0 < p) (hp' : p < (upperStep a w : ℝ)⁻¹) (he : 0 < ε) (he' : ε < 1) :
    AtDensity (collisionPlan a w (Fintype.card J) p ε) a block p ε := by
  let g := upperStep a w
  let m := (Fintype.card J : ℝ)
  let s := ⌈log (2 * m / ε) / gain g p⌉₊
  have hg : 1 < g := upperStep_ge ha w
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hm : 1 ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have hlog := log_pos ((one_lt_div he).mpr (by linarith : ε < 2 * m))
  have hd := gain_pos hg hp hp'
  have hs : 1 ≤ s := Nat.ceil_pos.mpr (div_pos hlog hd)
  refine collision_works block hw ha ha' hs hp.le (hp'.trans (inv_lt_one_of_one_lt₀ hg')).le ?_
  refine (mul_le_mul_of_nonneg_left (collision_exp hg hs hp hp') (Nat.cast_nonneg _)).trans ?_
  have hu : log (2 * m / ε) ≤ (s : ℝ) * gain g p :=
    (div_le_iff₀ hd).mp (Nat.le_ceil _)
  rw [Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm ε,
    ← div_le_iff₀ he,mul_comm _ 2]
  exact (log_le_iff_le_exp (by positivity)).mp hu

end StabCode.Memory
