/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.DistWord
import FTQCLean.FT.Generic.Kit.UnivDistill
import FTQCLean.FT.Universal.Schedule.CircuitFamily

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
* `Kit.exists_rounds_distErr_le`: the choice of the number of rounds of distillation.
* `Kit.exists_family_level_kit`: the choice of one number for the words, the rounds of distillation
  and the level together.
* `Kit.exists_family_level_tower`: the same for an error that decreases exponentially in the level.
-/

open Finset Filter Topology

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

omit [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc] in
/-- The rate of the ordinary locations at the level `l` of a tower, in the form used for the
overhead. -/
theorem mul_fragRatio_pow_sum_le {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) (l : ℕ) :
    p * K.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j ≤ K.fragRatio t p ^ (2 ^ l - 1) := by
  have h0 := K.fragRatio_nonneg t hp0
  exact (mul_le_of_le_one_left (pow_nonneg h0 _) (K.lt_one_of_lt_fragThreshold ht hp).le).trans
    (pow_le_pow_of_le_one h0 (K.fragRatio_lt_one ht hp0 hp).le (two_pow_sub_one_le_sum ht l))

/-- **The error of the level `l` of the tower** in the form used for the overhead. -/
theorem statDist_towerF_le_two_pow {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {s : KSpec A Out} {p η : ℝ} {τ : Out → ℝ}
    (hp0 : 0 ≤ p) (hp : p < K.fragThreshold t) (hs : s.FragTol fr (K.injRate t p) η τ)
    (l : ℕ) {I : Type} [Fintype I] (ν : AdvNoise (K.towerF s l).noisy I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out τ ≤ ((s.n + 2 : ℕ) : ℝ) * K.fragRatio t p ^ (2 ^ l - 1) + η := by
  refine (K.statDist_towerF_le hK hF ht hp0 hp hs l ν hν).trans ?_
  gcongr
  exact K.mul_fragRatio_pow_sum_le ht hp0 hp l

/-- **The overhead of the tower of a kit** (Gottesman, Theorem 10.4 with Section 14.7.2): for a
fault-tolerant kit for a code correcting `t ≥ 1` errors and a rate `p` below its threshold there
are a constant `B` and an exponent `a` such that every circuit of `N` locations that tolerates the
fragile faults of the kit up to the error `η` has, for every `ε > 0`, a level of its tower with
error at most `ε + η` and with at most `B N log (2 + N / ε) ^ a` locations. -/
theorem exists_level_statDist_le_and_card_le_polyBound {t : ℕ} {fr : A.Sh → Bool}
    (hK : K.IsFTF t fr) (hF : K.FragLocal fr fr) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < K.fragThreshold t) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {Out : Type} [Fintype Out] [DecidableEq Out] (s : KSpec A Out)
      {η : ℝ} {τ : Out → ℝ}, s.FragTol fr (K.injRate t p) η τ → ∀ {ε : ℝ}, 0 < ε → ∃ l : ℕ,
        (∀ (I : Type) [Fintype I] (ν : AdvNoise (K.towerF s l).noisy I), (∀ L, ν.rate L ≤ p) →
          statDist ν.out τ ≤ ε + η) ∧
        (((K.towerF s l).n + 2 : ℕ) : ℝ) ≤ polyBound B a (s.n + 2) ε := by
  obtain ⟨B, hB, h⟩ := exists_level_pow_le (K.fragRatio_nonneg t hp0)
    (K.fragRatio_lt_one ht hp0 hp) (Nat.lt_two_pow_self (n := K.growth)).le
  refine ⟨B, K.growth, hB, fun {Out} _ _ s η τ hs ε hε => ?_⟩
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

/-- The error of distillation in terms of `q ≥ 105 x`. -/
theorem pow_two_pow_sub_one_mul_le {x q : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x ≤ q) (r : ℕ) :
    105 ^ (2 ^ r - 1) * x ^ 2 ^ r ≤ q ^ 2 ^ r :=
  calc 105 ^ (2 ^ r - 1) * x ^ 2 ^ r ≤ 105 ^ 2 ^ r * x ^ 2 ^ r := by
        gcongr
        · norm_num
        · exact Nat.sub_le _ _
    _ = (105 * x) ^ 2 ^ r := (mul_pow _ _ _).symm
    _ ≤ q ^ 2 ^ r := pow_le_pow_left₀ (by positivity) hx _

/-- **The choice of the number of rounds of distillation** (Theorem 10.4 with Section 14.7.2): for
an injection rate `x < 1 / 105` there is a constant `B` such that for all `k ≤ V`, `V ≥ 1`, and
`ε > 0` a number `r` of rounds with `15 ^ r ≤ B log (2 + V / ε) ^ 4` leaves the error `ε`. -/
theorem exists_rounds_distErr_le {x : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {k V : ℕ}, k ≤ V → 0 < V → ∀ {ε : ℝ}, 0 < ε → ∃ r : ℕ,
      (ε ≤ 1 → distErr k x r ≤ ε) ∧ (15 : ℝ) ^ r ≤ B * Real.log (2 + V / ε) ^ 4 := by
  obtain ⟨B, hB, h⟩ := exists_level_pow_le (by positivity) hx (G := 15) (a := 4) (by norm_num)
  refine ⟨B * 4 ^ 4, by positivity, fun {k V} hk hV {ε} hε => ?_⟩
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  obtain ⟨r, h1, h2⟩ := h (4 * V / ε ^ 2) (by positivity)
  refine ⟨r, fun hε1 => ?_, ?_⟩
  · set X : ℝ := k * (105 ^ (2 ^ r - 1) * x ^ 2 ^ r) with hX
    have hXε : X ≤ ε ^ 2 / 4 := by
      have h3 : X ≤ V * (105 * x) ^ (2 ^ r - 1) := by
        refine mul_le_mul (by exact_mod_cast hk) ((pow_two_pow_sub_one_mul_le hx0 le_rfl r).trans
          (pow_le_pow_of_le_one (by positivity) hx.le (Nat.sub_le _ _))) (by positivity)
          (by positivity)
      rw [div_mul_eq_mul_div, div_le_one (by positivity)] at h1
      linarith
    have h4 : √X ≤ ε / 2 := Real.sqrt_le_iff.2 ⟨by positivity, hXε.trans_eq (by ring)⟩
    unfold distErr
    rw [← hX]
    nlinarith
  · refine (h2.trans_eq rfl).trans ?_
    rw [mul_assoc, ← mul_pow]
    have hy : 0 ≤ (V : ℝ) / ε := by positivity
    have h5 : 4 * (V : ℝ) / ε ^ 2 ≤ 4 * (V / ε + (V / ε) ^ 2) := by
      have e : 4 * (V : ℝ) / ε ^ 2 = 4 * (V / ε * (1 / ε)) := by field_simp
      rw [e]
      rcases le_total ε 1 with hε1 | hε1
      · have : 1 / ε ≤ V / ε := div_le_div_of_nonneg_right hV1 hε.le
        nlinarith
      · have : 1 / ε ≤ 1 := by rwa [div_le_one hε]
        nlinarith [sq_nonneg ((V : ℝ) / ε)]
    gcongr
    · exact Real.log_nonneg (by linarith [show 0 ≤ 4 * (V : ℝ) / ε ^ 2 by positivity])
    calc Real.log (2 + 4 * V / ε ^ 2) ≤ Real.log ((2 + V / ε) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_nonneg hy 3, pow_nonneg hy 4, sq_nonneg ((V : ℝ) / ε)]
      _ = 4 * Real.log (2 + V / ε) := by rw [Real.log_pow]; norm_num

/-- **The choice of the member of the family of protocols** (Theorem 10.4 with Section 14.7.2,
eqs. (14.58) to (14.60)): for an injection rate `x < 1 / 105`, a contraction ratio `θ < 1` and a
growth `G` per level there are a constant `B` and an exponent `b` such that for every `T ≥ 1` and
`ε > 0` there is an `l₀ ≥ l₁` with the following properties for all sizes `W ≤ D (2 ^ l + 1) ^ 4 T`
of a word and `N = 10⁴ 15 ^ l W`. For every `l ≥ l₀` and `ε ≤ 1` the error `N C θ ^ (2 ^ l - 1)` of
the level `l`, the error of `l` rounds for `k ≤ W` magic states and the error `D T 2 ^ (- 2 ^ l)` of
the words are together at most `ε`; and `N G ^ l ≤ B T log (2 + T / ε) ^ b` for `l = l₀`. -/
theorem exists_family_level_kit {x θ C D : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1) (h0 : 0 ≤ θ)
    (h1 : θ < 1) (hC : 0 ≤ C) (hD : 1 ≤ D) (G l₁ : ℕ) :
    ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ {T : ℕ}, 0 < T → ∀ {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ, l₁ ≤ l₀ ∧
      (∀ l, l₀ ≤ l → ε ≤ 1 → ∀ {W k : ℕ}, k ≤ W → (W : ℝ) ≤ D * ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 * T →
        (linN l W : ℝ) * (C * θ ^ (2 ^ l - 1)) + distErr k x l + D * T * (1 / 2) ^ 2 ^ l ≤ ε) ∧
      ∀ {W : ℕ}, (W : ℝ) ≤ D * ((2 ^ l₀ : ℕ) + 1 : ℝ) ^ 4 * T →
        (linN l₀ W : ℝ) * (G : ℝ) ^ l₀ ≤ polyBound B b T ε := by
  set q := max (1 / 2) (max θ (105 * x)) with hq
  have hq2 : 1 / 2 ≤ q := le_max_left _ _
  have hqθ : θ ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hqx : 105 * x ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  have hq0 : 0 < q := by linarith
  have hD' : D ≤ 2 * (C + 1) * D := le_mul_of_one_le_left (by linarith) (by linarith)
  obtain ⟨B, hB, h⟩ := exists_family_level hq2 (max_lt (by norm_num) (max_lt h1 hx))
    (hD.trans hD') (G := G + 1) (Nat.succ_pos G)
    (Nat.lt_two_pow_self (n := 240 * (G + 1))).le l₁
  have hWD : ∀ {W l T : ℕ}, (W : ℝ) ≤ D * ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 * T →
      (W : ℝ) ≤ 2 * (C + 1) * D * ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 * T := fun h => h.trans (by gcongr)
  refine ⟨B, 240 * (G + 1), hB, fun {T} hT {ε} hε => ?_⟩
  obtain ⟨l₀, hl, h2, h3⟩ := h hT hε
  refine ⟨l₀, hl, fun l hl hε1 W k hk hW => ?_, fun hW => ?_⟩
  · refine le_trans ?_ (h2 l hl hε1 hk (hWD hW)
      (E := (linN l W : ℝ) * (C * θ ^ (2 ^ l - 1))) ?_
      (mul_le_mul_of_nonneg_left (pow_two_pow_sub_one_mul_le hx0 hqx l) (Nat.cast_nonneg k)))
    · exact add_le_add le_rfl (by gcongr)
    · have h4 : θ ^ (2 ^ l - 1) ≤ 2 * q ^ 2 ^ l := by
        have e : q ^ 2 ^ l = q ^ (2 ^ l - 1) * q := by
          rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
        rw [e]
        have := pow_le_pow_left₀ h0 hqθ (2 ^ l - 1)
        nlinarith [pow_pos hq0 (2 ^ l - 1)]
      have h5 : (linN l W : ℝ) ≤ (linN l W : ℝ) ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero _
      have h6 : C ≤ (C + 1) * D := by nlinarith
      calc (linN l W : ℝ) * (C * θ ^ (2 ^ l - 1))
          ≤ (linN l W : ℝ) ^ 2 * ((C + 1) * D * (2 * q ^ 2 ^ l)) := by gcongr
        _ = _ := by ring
  · refine le_trans ?_ (h3 (hWD hW))
    gcongr
    exact Nat.le_succ G

/-- **The choice of the member of the family for an error that decreases exponentially in the
level** (Theorem 10.4 with Section 14.3): for an injection rate `x < 1 / 105`, a rate `p ≤ 1` and
`D ≥ 1`, for every `T` and `ε > 0` there is an `L₀` such that for every `L ≥ L₀` the error
`N p / 2 ^ (L + 1)` of the level `L + 1`, the error of `r = log₂ (L + 1)` rounds of distillation and
the error `D T 2 ^ (- L)` of the words are together at most `ε`, for `N = 10⁴ 15 ^ r W` and all
`k ≤ W ≤ D (L + 1) ^ 4 T`. -/
theorem exists_family_level_tower {x p D : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1) (hp0 : 0 ≤ p)
    (hp : p ≤ 1) (hD : 1 ≤ D) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ {W k : ℕ}, k ≤ W → (W : ℝ) ≤ D * ((L : ℝ) + 1) ^ 4 * T →
      (linN (Nat.log 2 (L + 1)) W : ℝ) * (p / 2 ^ (L + 1)) + distErr k x (Nat.log 2 (L + 1)) +
        D * T * (1 / 2) ^ L ≤ ε := by
  set q := max (1 / 2) (105 * x) with hq
  have hq2 : 1 / 2 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := max_lt (by norm_num) hx
  set θ := √q with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.mpr hq0
  have hθ1 : θ < 1 := by rwa [hθ, Real.sqrt_lt' one_pos, one_pow]
  have hqθ : q = θ ^ 2 := (Real.sq_sqrt hq0.le).symm
  have hθ2 : 1 / 2 ≤ θ := by nlinarith
  -- the common bound of the errors
  set u : ℕ → ℝ := fun L => 10000 * D * T * (((L + 1 : ℕ) : ℝ) ^ 8 * θ ^ (L + 1)) with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 8
      (r := θ) (by rwa [abs_of_pos hθ0])).comp (tendsto_add_atTop_nat 1)).const_mul
        (10000 * D * T)
    rw [mul_zero] at h
    exact h
  have hv : Tendsto (fun L => u L + (√(u L) + u L / 2) + u L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L => √(u L)) atTop (𝓝 0) := by
      simpa using hu0.sqrt
    simpa using (hu0.add (h1.add (hu0.div_const 2))).add hu0
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (hv.eventually_le_const hε)
  refine ⟨L₀, fun L hL W k hk hW => le_trans ?_ (hL₀ L hL)⟩
  set r := Nat.log 2 (L + 1) with hr
  have hr1 : 2 ^ r ≤ L + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero L)
  have hr2 : L + 1 ≤ 2 * 2 ^ r := by
    have : L + 1 < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two (L + 1)
    rw [pow_succ] at this
    omega
  have hn : (1 : ℝ) ≤ (L : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h15 : (15 : ℝ) ^ r ≤ ((L : ℝ) + 1) ^ 4 := by
    have h1 : ((2 : ℝ) ^ r) ≤ (L : ℝ) + 1 := by exact_mod_cast hr1
    calc (15 : ℝ) ^ r ≤ (2 ^ 4) ^ r := by
          gcongr
          norm_num
      _ = (2 ^ r) ^ 4 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := by gcongr
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  refine add_le_add (add_le_add ?_ ?_) ?_
  · have h2 : p / 2 ^ (L + 1) ≤ θ ^ (L + 1) := by
      calc p / 2 ^ (L + 1) ≤ 1 / 2 ^ (L + 1) := by gcongr
        _ = (1 / 2) ^ (L + 1) := by rw [div_pow, one_pow]
        _ ≤ _ := by gcongr
    unfold linN
    push_cast
    calc 10000 * (15 : ℝ) ^ r * W * (p / 2 ^ (L + 1))
        ≤ 10000 * ((L : ℝ) + 1) ^ 4 * (D * ((L : ℝ) + 1) ^ 4 * T) * θ ^ (L + 1) := by gcongr
      _ = u L := by
        rw [hu]
        push_cast
        ring
  · have h3 : (k : ℝ) * (105 ^ (2 ^ r - 1) * x ^ 2 ^ r) ≤ u L := by
      have h4 : q ^ 2 ^ r ≤ θ ^ (L + 1) := by
        rw [hqθ, ← pow_mul]
        exact pow_le_pow_of_le_one hθ0.le hθ1.le hr2
      have h5 : (k : ℝ) ≤ D * ((L : ℝ) + 1) ^ 4 * T := le_trans (by exact_mod_cast hk) hW
      have h6 : ((L : ℝ) + 1) ^ 4 ≤ 10000 * ((L : ℝ) + 1) ^ 8 :=
        (pow_le_pow_right₀ hn (by norm_num)).trans (le_mul_of_one_le_left (by positivity)
          (by norm_num))
      calc (k : ℝ) * (105 ^ (2 ^ r - 1) * x ^ 2 ^ r)
          ≤ D * ((L : ℝ) + 1) ^ 4 * T * θ ^ (L + 1) := by
            gcongr
            exact (pow_two_pow_sub_one_mul_le hx0 (le_max_right _ _) r).trans h4
        _ ≤ D * (10000 * ((L : ℝ) + 1) ^ 8) * T * θ ^ (L + 1) := by gcongr
        _ = u L := by
          rw [hu]
          push_cast
          ring
    unfold distErr
    gcongr
  · calc D * T * (1 / 2) ^ L = D * T * (2 * (1 / 2) ^ (L + 1)) := by
          rw [pow_succ]
          ring
      _ ≤ D * T * (10000 * ((L : ℝ) + 1) ^ 8 * θ ^ (L + 1)) := by
          have h7 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 8 := one_le_pow₀ hn
          gcongr
          linarith
      _ = u L := by
          rw [hu]
          push_cast
          ring

end Kit

end HilbertMB
