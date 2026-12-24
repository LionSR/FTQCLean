/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitDistWord
import FTQCLean.FT.Generic.KitUnivDistill
import FTQCLean.FT.Universal.LinMeas

/-!
# The overhead of the tower of a kit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) and
Section 14.7.2: below the threshold the simulation of a circuit of `T` locations within `ε` has
`O(T polylog (T / ε))` locations. This file proves it for the tower of compiled circuits of any
fault-tolerant gadget table (`Kit.towerF`), hence for any code with one logical qubit correcting at
least one error: a level multiplies the number of locations by a constant `G`, and the error at the
level `l` is doubly exponentially small in `l`, so the level needed for the error `ε` is
`log log (T / ε)` and `G ^ l` is a power of `log (T / ε)`. The exponent and the constant depend on
the gadgets and on the rate.

## Main statements

* `Kit.exists_level_pow_le`: the choice of the level.
* `Kit.exists_level_statDist_le_and_card_le_polyBound`: **the overhead of the tower of a kit**.
* `Kit.exists_rl_polyBound`: the choice of the rounds of distillation and of the level together.
-/

open Finset

namespace HilbertMB

namespace Kit

open HilbertStrip MemTower FProg SteaneKit

/-- `log (2 + M)` is at least `1 / 2` for `M ≥ 0`. -/
theorem half_le_log_two_add {M : ℝ} (hM : 0 ≤ M) : 1 / 2 ≤ Real.log (2 + M) := by
  have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + M by linarith)
  linarith [Real.log_two_gt_d9]

/-- **The choice of the level** (Section 14.7.2): for a contraction ratio `θ < 1` and a growth
`G ≤ 2 ^ a` per level there is a constant `B` such that for every `M ≥ 0` there is a level `l` with
`M θ ^ (2 ^ l - 1) ≤ 1` and `G ^ l ≤ B log (2 + M) ^ a`. -/
theorem exists_level_pow_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) {G a : ℕ} (hG : G ≤ 2 ^ a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M : ℝ, 0 ≤ M →
      ∃ l : ℕ, M * θ ^ (2 ^ l - 1) ≤ 1 ∧ (G : ℝ) ^ l ≤ B * Real.log (2 + M) ^ a := by
  set θ' := max θ (1 / 2) with hθ'
  have h0' : 0 < θ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have h1' : θ' < 1 := max_lt h1 (by norm_num)
  set b := -Real.log θ' with hb
  have hb0 : 0 < b := neg_pos.mpr (Real.log_neg h0' h1')
  refine ⟨(2 * (2 + 1 / b)) ^ a, by positivity, fun M hM => ?_⟩
  set Λ := Real.log (2 + M) with hΛ
  have hΛh : 1 / 2 ≤ Λ := half_le_log_two_add hM
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := 1 + Λ / b) (y := 2)
    (by linarith [show 0 ≤ Λ / b by positivity]) one_lt_two
  refine ⟨n + 1, ?_, ?_⟩
  · have h2 : (1 : ℕ) ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have h3 : Λ ≤ b * ((2 ^ (n + 1) - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have := (div_le_iff₀' hb0).mp (show Λ / b ≤ 2 ^ (n + 1) - 1 by linarith)
      exact this
    calc M * θ ^ (2 ^ (n + 1) - 1) ≤ (2 + M) * θ' ^ (2 ^ (n + 1) - 1) := by
          gcongr
          · linarith
          · exact le_max_left _ _
      _ = Real.exp (Λ - b * ((2 ^ (n + 1) - 1 : ℕ) : ℝ)) := by
          rw [Real.exp_sub, hΛ, Real.exp_log (by linarith), mul_comm b, Real.exp_natCast_mul,
            div_eq_mul_inv, ← inv_pow, ← Real.exp_neg, hb, neg_neg, Real.exp_log h0']
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  · have h4 : (2 : ℝ) ^ (n + 1) ≤ 2 * (2 + 1 / b) * Λ := by
      have h5 : 1 + Λ / b ≤ (2 + 1 / b) * Λ := by
        have : (2 + 1 / b) * Λ = 2 * Λ + Λ / b := by ring
        linarith
      rw [pow_succ]
      nlinarith
    calc (G : ℝ) ^ (n + 1) ≤ ((2 : ℝ) ^ a) ^ (n + 1) := by
          gcongr
          exact_mod_cast hG
      _ = ((2 : ℝ) ^ (n + 1)) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 * (2 + 1 / b) * Λ) ^ a := by gcongr
      _ = _ := mul_pow _ _ _

/-- The sum of the powers of `t + 1` is at least that of the powers of `2`. -/
theorem two_pow_sub_one_le_sum {t : ℕ} (ht : 1 ≤ t) (l : ℕ) :
    2 ^ l - 1 ≤ ∑ j ∈ range l, (t + 1) ^ j := by
  have h : 2 ^ l - 1 = ∑ j ∈ range l, 2 ^ j := by
    rw [Nat.geomSum_eq le_rfl]
    simp
  rw [h]
  exact Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (by omega) j

section Tower

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type} [Fintype Out]
  [DecidableEq Out] {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] (K : Kit A A W Sc Rb)

/-- The growth of the number of locations of a level of the tower of a kit. -/
def growth : ℕ :=
  K.glen + K.amax * (K.ne + 2)

omit [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] in
/-- The rates below the threshold of a kit are less than `1`. -/
theorem lt_one_of_lt_fragThreshold {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : p < K.fragThreshold t) :
    p < 1 :=
  hp.trans_le (MalignantEnumerator.fixedThreshold_le_one (fun _ => K.exC_nonneg t) ht)

/-- **The error of the level `l` of the tower** in the form used for the overhead. -/
theorem statDist_towerF_le_two_pow {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {s : KSpec A Out} {p η : ℝ} {τ : Out → ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hs : s.FragTol fr (K.injRate t p) η τ)
    (l : ℕ) {I : Type} [Fintype I] (ν : AdvNoise (K.towerF s l).noisy I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out τ ≤ ((s.n + 2 : ℕ) : ℝ) * K.fragRatio t p ^ (2 ^ l - 1) + η := by
  refine (K.statDist_towerF_le hK hF ht hp0 hp hs l ν hν).trans ?_
  gcongr ?_ * ?_ + _
  have h0 := K.fragRatio_nonneg t hp0
  have h1 := (K.fragRatio_lt_one ht hp0 hp).le
  calc p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j
      ≤ 1 * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j := by
        gcongr
        exact (K.lt_one_of_lt_fragThreshold ht hp).le
    _ ≤ K.fragRatio t p ^ (2 ^ l - 1) := by
        rw [one_mul]
        exact pow_le_pow_of_le_one h0 h1 (two_pow_sub_one_le_sum ht l)

/-- **The overhead of the tower of a kit** (Gottesman, Theorem 10.4 with Section 14.7.2): for a
fault-tolerant kit for a code correcting `t ≥ 1` errors and a rate `p` below its threshold there
are a constant `B` and an exponent `a` such that every circuit of `N` locations that tolerates the
fragile faults of the kit up to the error `η` has, for every `ε > 0`, a level of its tower with
error at most `ε + η` and with at most `B N log (2 + N / ε) ^ a` locations. -/
theorem exists_level_statDist_le_and_card_le_polyBound {t : ℕ} {fr : A.Sh → Bool}
    (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ (s : KSpec A Out) {η : ℝ} {τ : Out → ℝ},
      s.FragTol fr (K.injRate t p) η τ → ∀ {ε : ℝ}, 0 < ε → ∃ l : ℕ,
        (∀ (I : Type) [Fintype I] (ν : AdvNoise (K.towerF s l).noisy I), (∀ L, ν.rate L ≤ p) →
          statDist ν.out τ ≤ ε + η) ∧
        (((K.towerF s l).n + 2 : ℕ) : ℝ) ≤ polyBound B a (s.n + 2) ε := by
  obtain ⟨B, hB, h⟩ := exists_level_pow_le (K.fragRatio_nonneg t hp0)
    (K.fragRatio_lt_one ht hp0 hp) (Nat.lt_two_pow_self (n := K.growth)).le
  refine ⟨B, K.growth, hB, fun s η τ hs ε hε => ?_⟩
  obtain ⟨l, h1, h2⟩ := h (((s.n + 2 : ℕ) : ℝ) / ε) (by positivity)
  refine ⟨l, fun I _ ν hν => ?_, ?_⟩
  · refine (K.statDist_towerF_le_two_pow hK hF ht hp0 hp hs l ν hν).trans ?_
    gcongr
    rwa [div_mul_eq_mul_div, div_le_one hε] at h1
  · calc (((K.towerF s l).n + 2 : ℕ) : ℝ) ≤ ((s.n + 2 : ℕ) : ℝ) * (K.growth : ℝ) ^ l := by
          exact_mod_cast K.card_towerF_le s l
      _ ≤ ((s.n + 2 : ℕ) : ℝ) * (B * Real.log (2 + ((s.n + 2 : ℕ) : ℝ) / ε) ^ K.growth) := by
          gcongr
      _ = _ := by rw [polyBound]; ring

end Tower

/-- **The choice of the rounds of distillation and of the level** (Section 14.7.2, eqs. (14.58) to
(14.60)): for an injection rate `x < 1 / 105`, a contraction ratio `θ < 1` and a growth `G` per
level there are a constant `B` and an exponent `a` such that for all `k ≤ T`, `T ≥ 1`, and every
`ε > 0` there are `r` and `l` with, for `ε < 1`, the error of `r` rounds and the error of the level
at most `ε / 2` for `10⁴ 15 ^ r T` locations, and with the size bound
`10⁴ 15 ^ r T G ^ l ≤ B T log (2 + T / ε) ^ a`. -/
theorem exists_rl_polyBound {x θ : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1) (h0 : 0 ≤ θ) (h1 : θ < 1)
    (G : ℕ) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ (k T : ℕ), k ≤ T → 0 < T → ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
      (ε < 1 → distErr k x r ≤ ε / 2 ∧ (linN r T : ℝ) * θ ^ (2 ^ l - 1) ≤ ε / 2) ∧
        (linN r T : ℝ) * (G : ℝ) ^ l ≤ polyBound B a T ε := by
  obtain ⟨B₁, hB₁, hr⟩ := exists_level_pow_le (θ := 105 * x) (by positivity) hx
    (G := 15) (a := 4) (by norm_num)
  obtain ⟨B₂, hB₂, hl⟩ := exists_level_pow_le h0 h1 (Nat.lt_two_pow_self (n := G)).le
  set C := 10000 * (B₁ * 6 ^ 4) with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨B₃, hB₃, hcomp⟩ := polyBound_comp_exp G hB₂ hC0
  refine ⟨B₃ + 10000 * 2 ^ (G + 4), G + 4, by positivity, fun k T hkT hT ε hε => ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hΛh : 1 / 2 ≤ Λ := half_le_log_two_add (by positivity)
  have hΛ0 : 0 < Λ := by linarith
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨0, 0, fun h => absurd h (not_lt.mpr hε1), ?_⟩
    have h2 : 1 ≤ 2 ^ (G + 4) * Λ ^ (G + 4) := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    unfold polyBound linN
    push_cast
    rw [pow_zero, mul_one, ← hΛ]
    calc 10000 * (T : ℝ) ≤ 10000 * T * (2 ^ (G + 4) * Λ ^ (G + 4)) :=
          le_mul_of_one_le_right (by positivity) h2
      _ ≤ B₃ * T * Λ ^ (G + 4) + 10000 * T * (2 ^ (G + 4) * Λ ^ (G + 4)) :=
          le_add_of_nonneg_left (by positivity)
      _ = _ := by ring
  -- the rounds
  obtain ⟨r, hr1, hr2⟩ := hr (16 * k / ε ^ 2) (by positivity)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : Real.log (2 + 16 * k / ε ^ 2) ≤ 6 * Λ := by
    have h2 : 2 + 16 * (k : ℝ) / ε ^ 2 ≤ 2 ^ 4 * (2 + T / ε) ^ 2 := by
      have hkT' : (k : ℝ) ≤ T := by exact_mod_cast hkT
      have h3 : 16 * (k : ℝ) / ε ^ 2 ≤ 16 * (T / ε) ^ 2 := by
        rw [div_pow, mul_div_assoc]
        have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
        gcongr
        nlinarith
      have h4 : 0 ≤ (T : ℝ) / ε := by positivity
      nlinarith
    calc _ ≤ Real.log (2 ^ 4 * (2 + T / ε) ^ 2) := Real.log_le_log (by positivity) h2
      _ = 4 * Real.log 2 + 2 * Λ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, ← hΛ]
          norm_num
      _ ≤ 6 * Λ := by
          have : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num)
            (by linarith [show 0 ≤ (T : ℝ) / ε by positivity])
          linarith
  have h15 : (15 : ℝ) ^ r ≤ B₁ * 6 ^ 4 * Λ ^ 4 := by
    rw [Nat.cast_ofNat] at hr2
    refine hr2.trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    exact Real.log_nonneg (by linarith [show 0 ≤ 16 * (k : ℝ) / ε ^ 2 by positivity])
  have hN : (linN r T : ℝ) ≤ polyBound C 4 T (ε / 2) := by
    unfold linN polyBound
    push_cast
    have h5 : Λ ≤ Real.log (2 + T / (ε / 2)) := Real.log_le_log (by positivity) (by
      gcongr
      linarith)
    calc 10000 * (15 : ℝ) ^ r * T ≤ 10000 * (B₁ * 6 ^ 4 * Λ ^ 4) * T := by gcongr
      _ = C * T * Λ ^ 4 := by rw [hC]; ring
      _ ≤ _ := by gcongr
  -- the level
  obtain ⟨l, hl1, hl2⟩ := hl ((linN r T : ℝ) / (ε / 2)) (by positivity)
  refine ⟨r, l, fun _ => ⟨?_, ?_⟩, ?_⟩
  · set X := (k : ℝ) * (105 ^ (2 ^ r - 1) * x ^ 2 ^ r) with hX
    have hX0 : 0 ≤ X := by positivity
    have h6 : X ≤ (ε / 4) ^ 2 := by
      have e1 : (x : ℝ) ^ 2 ^ r = x ^ (2 ^ r - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      have h7 : X ≤ k * (105 * x) ^ (2 ^ r - 1) := by
        rw [hX, e1, mul_pow, ← mul_assoc (105 ^ (2 ^ r - 1) : ℝ)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (by linarith)) hk0
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hr1
      nlinarith
    have h8 : √X ≤ ε / 4 := Real.sqrt_le_iff.mpr ⟨by linarith, h6⟩
    change √X + X / 2 ≤ ε / 2
    nlinarith
  · rwa [div_mul_eq_mul_div, div_le_one (by positivity)] at hl1
  · calc (linN r T : ℝ) * (G : ℝ) ^ l
        ≤ (linN r T : ℝ) * (B₂ * Real.log (2 + (linN r T : ℝ) / (ε / 2)) ^ G) := by gcongr
      _ = polyBound B₂ G (linN r T) (ε / 2) := by rw [polyBound]; ring
      _ ≤ polyBound B₃ (G + 4) T ε := hcomp T _ hT hε hN
      _ ≤ _ := by
          unfold polyBound
          gcongr
          exact le_add_of_nonneg_right (by positivity)

end Kit

end HilbertMB
