/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Routed.Rates
import FTQCLean.FT.Universal.Schedule.LinBook

/-!
# One number for the family of fault-tolerant protocols

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 10.4: the
fault-tolerant protocols form a family `F_l` indexed by one number `l`, which does not depend on the
ideal circuit, the accuracy or the error rate. A protocol of this library has three data: the
Clifford + `T` words of the gates, the number `r` of rounds of distillation and the level of the
code. The protocol `F_l` has the words of accuracy `2 ^ (- 2 ^ l)`, `r = l` rounds and the level
`l`: the three errors decrease doubly exponentially, and the three factors of the size are powers of
constants, `16 ^ l` for the words, `15 ^ l` for the rounds and `G ^ l` for the levels.

## Main statements

* `FProg.exists_family_level`: for the accuracy `ε` of a circuit of `T` locations there is an `l₀`
  such that all `F_l`, `l ≥ l₀`, have error at most `ε`, and `F_(l₀)` has `O(T polylog (T / ε))`
  locations.
* `FProg.exists_family_level_errL`: the same for the concatenated Steane code with wait locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.4 and Section 14.7.2.
-/

open Finset Filter Topology

namespace HilbertMB

namespace MemTower

namespace FProg

/-- A power `57600 ^ l` is bounded by a constant times `θ ^ (- 2 ^ l)` for `θ < 1`. -/
theorem exists_pow_mul_pow_two_pow_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : ℕ, (57600 : ℝ) ^ l * θ ^ 2 ^ l ≤ C := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 16
    (r := θ) (by rwa [abs_of_nonneg h0])).bddAbove_range
  refine ⟨max C 1, le_max_right _ _, fun l => le_trans ?_ ((hC ⟨2 ^ l, rfl⟩).trans
    (le_max_left _ _))⟩
  push_cast
  rw [← pow_mul, mul_comm l, pow_mul]
  gcongr
  norm_num

/-- **The choice of the member of the family** (Section 14.7.2, for one number `l`). Let
`1 / 2 ≤ q < 1`, `D ≥ 1` and `240 G ≤ 2 ^ a`. There is a constant `K` such that for every `T ≥ 1`
and `ε > 0` there is an `l₀`, which may be taken to be at least a given `l₁`, with the following
properties for every size `W ≤ D (2 ^ l + 1) ^ 4 T` of a word and `N = 10⁴ 15 ^ l W`: for every
`l ≥ l₀` and `ε ≤ 1` an error `D N ^ 2 q ^ (2 ^ l)` of the level `l`, the error `√X + X / 2` of
magic states with `X ≤ k q ^ (2 ^ l)`, `k ≤ W`, and an error `D T 2 ^ (- 2 ^ l)` of the words are
together at most `ε`; and `N G ^ l ≤ K T log (2 + T / ε) ^ a` for `l = l₀`. -/
theorem exists_family_level {q D : ℝ} (hq : 1 / 2 ≤ q) (hq1 : q < 1) (hD : 1 ≤ D) {G a : ℕ}
    (hG : 1 ≤ G) (ha : 240 * G ≤ 2 ^ a) (l₁ : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : ℕ}, 0 < T → ∀ {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ, l₁ ≤ l₀ ∧
      (∀ l, l₀ ≤ l → ε ≤ 1 → ∀ {W k : ℕ}, k ≤ W → (W : ℝ) ≤ D * ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 * T →
        ∀ {E X : ℝ}, E ≤ D * (linN l W : ℝ) ^ 2 * q ^ 2 ^ l → X ≤ k * q ^ 2 ^ l →
          E + (√X + X / 2) + D * T * (1 / 2) ^ 2 ^ l ≤ ε) ∧
      ∀ {W : ℕ}, (W : ℝ) ≤ D * ((2 ^ l₀ : ℕ) + 1 : ℝ) ^ 4 * T →
        (linN l₀ W : ℝ) * (G : ℝ) ^ l₀ ≤ polyBound K a T ε := by
  have hq0 : 0 < q := by linarith
  set θ := √q with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.mpr hq0
  have hθ1 : θ < 1 := by rwa [hθ, Real.sqrt_lt' one_pos, one_pow]
  have hθq : ∀ l : ℕ, q ^ 2 ^ l = θ ^ 2 ^ l * θ ^ 2 ^ l := fun l => by
    rw [← mul_pow, hθ, Real.mul_self_sqrt hq0.le]
  obtain ⟨C, hC1, hC⟩ := exists_pow_mul_pow_two_pow_le hθ0.le hθ1
  set M := 16 * D * (160000 * D) ^ 2 * C with hM
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ D * (160000 * D) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by linarith))
    calc (1 : ℝ) ≤ 16 * (D * (160000 * D) ^ 2) * C :=
          one_le_mul_of_one_le_of_one_le (by linarith) hC1
      _ = M := by rw [hM]; ring
  have hlM := Real.log_nonneg hM1
  set b := -Real.log θ with hb
  have hb0 : 0 < b := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  set F : ℝ := 240 * (G : ℝ) with hF
  have hG1 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hF1 : 1 ≤ F := by linarith
  have hFa : F ≤ 2 ^ a := by
    rw [hF]
    exact_mod_cast ha
  set E₀ := (2 * Real.log M + 2) / b + 2 with hE₀
  have hE₀0 : 0 ≤ (2 * Real.log M + 2) / b := by positivity
  refine ⟨160000 * D * (F * E₀ ^ a * F ^ l₁), by positivity, fun {T} hT {ε} hε => ?_⟩
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hu : 0 < (T : ℝ) / ε := by positivity
  have hΛh : 1 / 2 ≤ Λ := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ 2 + T / ε by linarith)
    linarith [Real.log_two_gt_d9]
  obtain ⟨n, hn1, hn2⟩ := exists_pow_two_pow_le_pow (δ := ε ^ 2 / (M * T ^ 2)) (x := E₀ * Λ)
    hθ0 hθ1 (by positivity) hF1 hFa (by rw [hE₀]; nlinarith [mul_nonneg hE₀0 (by linarith : 0 ≤ Λ)])
    (by
      have h1 : Real.log (ε ^ 2 / (M * T ^ 2)) = -Real.log (M * (T / ε) ^ 2) := by
        rw [← Real.log_inv]
        congr 1
        field_simp
      have h2 : Real.log (M * (T / ε) ^ 2) ≤ (2 * Real.log M + 2) * Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        have h3 : Real.log (T / ε) ≤ Λ := Real.log_le_log hu (by linarith)
        push_cast
        nlinarith
      rw [h1, show Real.log θ = -b by rw [hb, neg_neg], neg_div_neg_eq, div_le_iff₀ hb0]
      calc _ ≤ (2 * Real.log M + 2) * Λ := h2
        _ ≤ (2 * Real.log M + 2) * Λ + 2 * Λ * b := le_add_of_nonneg_right (by positivity)
        _ = E₀ * Λ * b := by rw [hE₀]; field_simp)
  -- the size of a word and of its program
  have hW : ∀ (l : ℕ) {W : ℕ}, (W : ℝ) ≤ D * ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 * T →
      (linN l W : ℝ) ≤ 160000 * D * 240 ^ l * T := by
    intro l W h
    have h1 : ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 ≤ 16 * 16 ^ l := by
      have h2 : ((2 ^ l : ℕ) + 1 : ℝ) ≤ 2 * 2 ^ l := by
        push_cast
        linarith [one_le_pow₀ (n := l) (one_le_two (α := ℝ))]
      calc _ ≤ (2 * 2 ^ l : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
        _ = 16 * 16 ^ l := by
          rw [mul_pow, ← pow_mul, mul_comm l, pow_mul]
          norm_num
    unfold linN
    push_cast
    calc 10000 * (15 : ℝ) ^ l * W ≤ 10000 * 15 ^ l * (D * (16 * 16 ^ l) * T) := by
          gcongr
          exact h.trans (by gcongr)
      _ = 160000 * D * (15 * 16) ^ l * T := by rw [mul_pow]; ring
      _ = _ := by norm_num
  refine ⟨max n l₁, le_max_right _ _, fun l hl hε1 W k hk hWl E X hE hX => ?_, fun {W} hWl => ?_⟩
  · set P := θ ^ 2 ^ l with hP
    have hP0 : 0 < P := by positivity
    set N : ℝ := ((linN l W : ℕ) : ℝ) with hN
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    set M₁ := 160000 * D * 240 ^ l * T with hM₁
    have hM₁1 : 1 ≤ M₁ := by
      have h1 : (1 : ℝ) ≤ 160000 * D := by linarith
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num))) hT1
    have hNM : N ≤ M₁ := hW l hWl
    -- the common bound of the errors
    have hY : D * M₁ ^ 2 * q ^ 2 ^ l ≤ ε ^ 2 / 16 := by
      have h1 : P ≤ ε ^ 2 / (M * T ^ 2) := le_trans (pow_le_pow_of_le_one hθ0.le hθ1.le
        (Nat.pow_le_pow_right two_pos ((le_max_left _ _).trans hl))) hn1
      rw [le_div_iff₀ (by positivity)] at h1
      calc D * M₁ ^ 2 * q ^ 2 ^ l
          = D * (160000 * D) ^ 2 * T ^ 2 * P * ((240 ^ l) ^ 2 * P) := by
            rw [hθq, hM₁]
            ring
        _ = D * (160000 * D) ^ 2 * T ^ 2 * P * (57600 ^ l * P) := by
            rw [← pow_mul, mul_comm l, pow_mul]
            norm_num
        _ ≤ D * (160000 * D) ^ 2 * T ^ 2 * P * C := by
            gcongr
            exact hC l
        _ = P * (M * T ^ 2) / 16 := by
            rw [hM]
            ring
        _ ≤ ε ^ 2 / 16 := by linarith
    have hq2 : 0 < q ^ 2 ^ l := by positivity
    have hY1 : M₁ * q ^ 2 ^ l ≤ ε ^ 2 / 16 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hq2.le) hY
      nlinarith
    have hE' : E ≤ ε ^ 2 / 16 := hE.trans (le_trans (by gcongr) hY)
    have hkN : (k : ℝ) ≤ N := by
      have h1 : k ≤ linN l W := by
        refine hk.trans ?_
        unfold linN
        exact Nat.le_mul_of_pos_left _ (by positivity)
      exact Nat.cast_le.mpr h1
    have hX' : X ≤ ε ^ 2 / 16 :=
      hX.trans (le_trans (mul_le_mul_of_nonneg_right (hkN.trans hNM) hq2.le) hY1)
    have hw : D * T * (1 / 2) ^ 2 ^ l ≤ ε ^ 2 / 16 := by
      refine le_trans ?_ hY1
      gcongr
      have h1 : (1 : ℝ) ≤ 240 ^ l := one_le_pow₀ (by norm_num)
      calc D * T ≤ 160000 * (D * T) * 240 ^ l := by nlinarith [mul_pos (by linarith : 0 < D) hT0]
        _ = M₁ := by rw [hM₁]; ring
    have h2 := sqrt_add_half_le hε hε1 hX'
    have h3 : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε1 two_ne_zero
    linarith
  · have h1 : F ^ max n l₁ ≤ F * (E₀ * Λ) ^ a * F ^ l₁ := by
      calc F ^ max n l₁ ≤ F ^ (n + l₁) :=
            pow_le_pow_right₀ hF1 (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
        _ = F ^ n * F ^ l₁ := pow_add _ _ _
        _ ≤ _ := by gcongr
    calc (linN (max n l₁) W : ℝ) * (G : ℝ) ^ max n l₁
        ≤ 160000 * D * 240 ^ max n l₁ * T * (G : ℝ) ^ max n l₁ := by
          gcongr
          exact hW _ hWl
      _ = 160000 * D * F ^ max n l₁ * T := by rw [hF, mul_pow]; ring
      _ ≤ 160000 * D * (F * (E₀ * Λ) ^ a * F ^ l₁) * T := by gcongr
      _ = _ := by rw [polyBound, mul_pow, ← hΛ]; ring

/-- **The member of the family for the concatenated Steane code with wait locations** (Theorem
10.4): the error `errL p l l k N` of `l` rounds of distillation at the level `l` and the error
`D T 2 ^ (- 2 ^ l)` of the words, and the size of the protocol, for words of size
`W ≤ D (2 ^ l + 1) ^ 4 T`. -/
theorem exists_family_level_errL {D : ℝ} (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T : ℕ}, 0 < T → ∀ {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
      (∀ l, l₀ ≤ l → ε ≤ 1 → ∀ {p : ℝ}, 0 ≤ p → p < wThreshold → ∀ {W k : ℕ}, k ≤ W →
        (W : ℝ) ≤ D * ((2 ^ l : ℕ) + 1 : ℝ) ^ 4 * T →
          errL p l l k (linN l W) + D * T * (1 / 2) ^ 2 ^ l ≤ ε) ∧
      ∀ {W : ℕ}, (W : ℝ) ≤ D * ((2 ^ l₀ : ℕ) + 1 : ℝ) ^ 4 * T →
        (1836 * 459) ^ l₀ * (linN l₀ W : ℝ) ≤ polyBound K 28 T ε := by
  obtain ⟨K, hK, h⟩ := exists_family_level (q := 1 / 2) le_rfl (by norm_num) hD
    (G := 1836 * 459) (a := 28) (by norm_num) (by norm_num) 0
  refine ⟨K, hK, fun {T} hT {ε} hε => ?_⟩
  obtain ⟨l₀, -, h1, h2⟩ := h hT hε
  refine ⟨l₀, fun l hl hε1 p hp0 hp W k hk hW => ?_, fun hW => ?_⟩
  · have hc := wC_mul_le_half hp
    have hC := wC_eq
    refine h1 l hl hε1 hk hW ?_ ?_
    · have h3 : 1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l ≤ (1 / 2) ^ 2 ^ l := by
        refine (mul_le_of_le_one_left (by positivity) ?_).trans
          (pow_le_pow_left₀ (by positivity) hc _)
        rw [hC]
        norm_num
      calc _ ≤ (linN l W : ℝ) ^ 2 * (1 / 2) ^ 2 ^ l := by gcongr
        _ ≤ D * (linN l W : ℝ) ^ 2 * (1 / 2) ^ 2 ^ l := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) hD
    · gcongr
      have h4 : 105 * ((wInj : ℝ) * p) ≤ 1 / 2 := by
        rw [hC] at hc
        have : (wInj : ℝ) = 73443 := by norm_num [wInj]
        rw [this]
        linarith
      calc 105 ^ (2 ^ l - 1) * ((wInj : ℝ) * p) ^ 2 ^ l
          ≤ 105 ^ 2 ^ l * ((wInj : ℝ) * p) ^ 2 ^ l := by
            gcongr
            · norm_num
            · exact Nat.sub_le _ _
        _ = (105 * ((wInj : ℝ) * p)) ^ 2 ^ l := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h4 _
  · have h3 := h2 hW
    rwa [mul_comm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h3

end FProg

end MemTower

end HilbertMB
