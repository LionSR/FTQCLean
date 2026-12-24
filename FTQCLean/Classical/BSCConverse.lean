/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.BSCRandomLinear

/-!
# The strong converse for the binary symmetric channel

No code of rate above `1 - h₂(p)`, linear or not, with any decoder, succeeds on the binary
symmetric channel with non-vanishing probability. With `BSC.exists_linear_code` this pins the
capacity of the binary symmetric channel at `1 - h₂(p)`.

**Likely patterns.** The flip pattern `E` has probability `p^{|E|} (1 - p)^{N - |E|}`
(`BSC.weight_eq`), which for `p ≤ 1/2` is at most `p^r (1 - p)^{N - r}` once `|E| ≥ r`
(`BSC.weight_le`).

**Disjoint decoding regions.** For an encoder `f` and a decoder `g`, the pairs `(m, E)` with
`g (f m + e_E) = m` are told apart by the received word, so there are at most `2^N` of them
(`BSC.card_success_le`). Hence the total success probability over all messages is at most
`|M| Pr[|E| < r] + 2^N p^r (1 - p)^{N - r}` (`BSC.sum_success_le`).

**Rates.** With `r ≈ (p - γ) N`, `p^r (1 - p)^{N - r} ≤ exp (-N h(p) + γ N log ((1 - p) / p))`
(`BSC.log_pow_mul_pow`), so for `R log 2 + h(p) > log 2` and `|M| ≥ 2^{R N}` the average success
probability tends to `0` (`BSC.success_le`).

## References

* J. Wolfowitz, *The coding of messages subject to chance errors*, Illinois J. Math. 1 (1957).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.9.
-/

open Finset BEC

namespace BSC

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
/-- The probability of a flip pattern depends only on its weight. -/
theorem weight_eq (p : ℝ) (E : P → Bool) :
    weight p E = p ^ erased E * (1 - p) ^ (Fintype.card P - erased E) := by
  classical
  rw [weight, prod_ite, prod_const, prod_const]
  have h := card_filter_add_card_filter_not (s := (univ : Finset P)) (fun x => E x = true)
  rw [card_univ] at h
  have he : #(univ.filter fun x => E x = true) = erased E := rfl
  rw [he]
  congr 2
  omega

omit [DecidableEq P] in
/-- For `p ≤ 1/2`, a flip pattern of weight at least `r` has probability at most
`p^r (1 - p)^{N - r}`. -/
theorem weight_le {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1 / 2) {r : ℕ} {E : P → Bool}
    (hE : r ≤ erased E) :
    weight p E ≤ p ^ r * (1 - p) ^ (Fintype.card P - r) := by
  rw [weight_eq]
  have hN := erased_le E
  have h1p : 0 < 1 - p := by linarith
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hE
  have hsplit : Fintype.card P - r = (Fintype.card P - erased E) + d := by omega
  rw [hsplit, hd, pow_add, pow_add, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 r)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1p.le _)
  exact pow_le_pow_left₀ h0 (by linarith) d

/-- **Disjoint decoding regions**: at most `2^N` pairs `(m, E)` are decoded correctly. -/
theorem card_success_le {M : Type*} [Fintype M] [DecidableEq M] (f : M → P → F2)
    (g : (P → F2) → M) :
    #{x : M × (P → Bool) | g (f x.1 + flip x.2) = x.1} ≤ 2 ^ Fintype.card P := by
  classical
  have hinj : Set.InjOn (fun x : M × (P → Bool) => f x.1 + flip x.2)
      ({x : M × (P → Bool) | g (f x.1 + flip x.2) = x.1} : Finset _) := by
    rintro ⟨m, E⟩ hx ⟨m', E'⟩ hx' h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    simp only at h
    have hm : m = m' := by rw [← hx, ← hx', h]
    subst hm
    have hfl : flip E = flip E' := add_left_cancel h
    have hE : E = E' := by
      funext i
      have := congrFun hfl i
      simp only [flip] at this
      cases hEi : E i <;> cases hE'i : E' i <;> simp_all
    rw [hE]
  rw [← card_image_of_injOn hinj]
  calc _ ≤ #(univ : Finset (P → F2)) := card_le_univ _
    _ = 2 ^ Fintype.card P := by rw [card_univ, Fintype.card_fun, ZMod.card]

/-- **The converse bound.** For `p ≤ 1/2` and any encoder `f` and decoder `g`, the success
probabilities summed over all messages are at most
`|M| Pr[|E| < r] + 2^N p^r (1 - p)^{N - r}`. -/
theorem sum_success_le {p : ℝ} (h0 : 0 ≤ p) (hp : p ≤ 1 / 2) {M : Type*} [Fintype M]
    [DecidableEq M] (f : M → P → F2) (g : (P → F2) → M) (r : ℕ) :
    ∑ m : M, ∑ E : P → Bool, weight p E * (if g (f m + flip E) = m then 1 else 0) ≤
      Fintype.card M * ∑ E : P → Bool, weight p E * (if erased E < r then 1 else 0) +
        2 ^ Fintype.card P * (p ^ r * (1 - p) ^ (Fintype.card P - r)) := by
  have h1 : (1 : ℝ) - p ≥ 0 := by linarith
  set B := p ^ r * (1 - p) ^ (Fintype.card P - r)
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ m E, weight p E * (if g (f m + flip E) = m then (1 : ℝ) else 0) ≤
      weight p E * (if erased E < r then 1 else 0) +
        B * (if g (f m + flip E) = m then 1 else 0) := by
    intro m E
    by_cases hE : erased E < r
    · have : 0 ≤ B * (if g (f m + flip E) = m then (1 : ℝ) else 0) := by
        split_ifs <;> simp [hB]
      have h' : weight p E * (if g (f m + flip E) = m then (1 : ℝ) else 0) ≤ weight p E := by
        have := weight_nonneg h0 (by linarith) E
        split_ifs <;> simp [this]
      simp only [hE, ite_true, mul_one]
      linarith
    · simp only [hE, ite_false, mul_zero, zero_add]
      refine mul_le_mul_of_nonneg_right (weight_le h0 hp (not_lt.1 hE)) ?_
      split_ifs <;> norm_num
  calc ∑ m : M, ∑ E : P → Bool, weight p E * (if g (f m + flip E) = m then 1 else 0)
      ≤ ∑ m : M, ∑ E : P → Bool, (weight p E * (if erased E < r then 1 else 0) +
          B * (if g (f m + flip E) = m then 1 else 0)) :=
        sum_le_sum fun m _ => sum_le_sum fun E _ => hterm m E
    _ = Fintype.card M * ∑ E : P → Bool, weight p E * (if erased E < r then 1 else 0) +
          B * #{x : M × (P → Bool) | g (f x.1 + flip x.2) = x.1} := by
        simp_rw [sum_add_distrib, ← mul_sum]
        rw [sum_const, card_univ, nsmul_eq_mul, ← sum_product', sum_boole]
        simp
    _ ≤ _ := by
        rw [mul_comm (2 ^ Fintype.card P : ℝ)]
        gcongr
        exact_mod_cast card_success_le f g

/-- `p^r (1 - p)^{N - r} = exp (-N h(p) + (p N - r) log ((1 - p) / p))`. -/
theorem log_pow_mul_pow {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {r N : ℕ} (hr : r ≤ N) :
    p ^ r * (1 - p) ^ (N - r) = Real.exp (-(N * Real.binEntropy p) +
      (p * N - r) * (Real.log (1 - p) - Real.log p)) := by
  have hq : 0 < 1 - p := by linarith
  have e1 : p ^ r = Real.exp (r * Real.log p) := by rw [Real.exp_natCast_mul, Real.exp_log hp0]
  have e2 : (1 - p) ^ (N - r) = Real.exp (((N - r : ℕ) : ℝ) * Real.log (1 - p)) := by
    rw [Real.exp_natCast_mul, Real.exp_log hq]
  rw [e1, e2, ← Real.exp_add, Nat.cast_sub hr]
  congr 1
  simp only [Real.binEntropy, Real.log_inv]
  ring

/-- **The strong converse for the BSC.** For `0 < p < 1/2` and a rate `R` with
`R log 2 + h(p) > log 2` (that is, `R > 1 - h₂(p)`), the average success probability of any code
with at least `2^{R N}` messages and any decoder tends to `0`. -/
theorem success_le {p R η : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hR : Real.log 2 < R * Real.log 2 + Real.binEntropy p) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N ≥ N0, ∀ (M : Type) [Fintype M] [DecidableEq M],
      (2 : ℝ) ^ (R * N) ≤ Fintype.card M → ∀ (f : M → Fin N → F2) (g : (Fin N → F2) → M),
        (∑ m : M, ∑ E : Fin N → Bool, weight p E * (if g (f m + flip E) = m then 1 else 0)) /
          Fintype.card M ≤ η := by
  set c := R * Real.log 2 + Real.binEntropy p - Real.log 2 with hc
  have hcpos : 0 < c := by linarith
  have hp1 : p < 1 - p := by linarith
  have hLpos : 0 < Real.log (1 - p) - Real.log p := by
    have := Real.log_lt_log hp0 hp1
    linarith
  set γ := min (p / 2) (c / (2 * (Real.log (1 - p) - Real.log p))) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγp : γ ≤ p / 2 := min_le_left _ _
  have hγL : γ * (Real.log (1 - p) - Real.log p) ≤ c / 2 := by
    have := min_le_right (p / 2) (c / (2 * (Real.log (1 - p) - Real.log p)))
    calc γ * (Real.log (1 - p) - Real.log p)
        ≤ c / (2 * (Real.log (1 - p) - Real.log p)) * (Real.log (1 - p) - Real.log p) :=
          mul_le_mul_of_nonneg_right this hLpos.le
      _ = c / 2 := by field_simp
  refine ⟨⌈4 / (c * η) + 1 / (2 * γ ^ 2 * η)⌉₊ + 1, fun N hN M _ _ hM f g => ?_⟩
  have hN1 : 4 / (c * η) + 1 / (2 * γ ^ 2 * η) < N := by
    have := Nat.le_ceil (4 / (c * η) + 1 / (2 * γ ^ 2 * η))
    have hN' : ((⌈4 / (c * η) + 1 / (2 * γ ^ 2 * η)⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at hN'
    linarith
  have hNa : 4 < c * η * N := by
    have : 0 ≤ 1 / (2 * γ ^ 2 * η) := by positivity
    have h' : 4 / (c * η) < N := by linarith
    rw [div_lt_iff₀ (by positivity)] at h'
    linarith
  have hNb : 1 < 2 * γ ^ 2 * η * N := by
    have : 0 ≤ 4 / (c * η) := by positivity
    have h' : 1 / (2 * γ ^ 2 * η) < N := by linarith
    rw [div_lt_iff₀ (by positivity)] at h'
    linarith
  have hNpos : (0 : ℝ) < N := by
    have : 0 ≤ 4 / (c * η) + 1 / (2 * γ ^ 2 * η) := by positivity
    linarith
  have hMpos : (0 : ℝ) < Fintype.card M := lt_of_lt_of_le (by positivity) hM
  have hpγ : 0 ≤ (p - γ) * N := mul_nonneg (by linarith) hNpos.le
  set r : ℕ := ⌈(p - γ) * N⌉₊
  have hr1 : (p - γ) * N ≤ r := Nat.le_ceil _
  have hr2 : (r : ℝ) < (p - γ) * N + 1 := Nat.ceil_lt_add_one hpγ
  have hrN : r ≤ N := Nat.ceil_le.2 (by nlinarith)
  have hs := sum_success_le hp0.le hp.le f g r
  rw [Fintype.card_fin] at hs
  rw [div_le_iff₀ hMpos]
  have h1 : ∑ E : Fin N → Bool, weight p E * (if erased E < r then 1 else 0) ≤ η / 2 := by
    have hcheb := prob_erased_le (P := Fin N) (ε := p) (t := (r : ℝ) - 1) hp0.le (by linarith)
      (by rw [Fintype.card_fin]; nlinarith)
    rw [Fintype.card_fin] at hcheb
    refine le_trans (sum_le_sum fun E _ => ?_) (hcheb.trans ?_)
    · refine mul_le_mul_of_nonneg_left ?_ (weight_nonneg hp0.le (by linarith) E)
      by_cases ha : erased E < r
      · have hb : (erased E : ℝ) ≤ r - 1 := by
          have : erased E + 1 ≤ r := ha
          have : ((erased E : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast this
          linarith
        simp [ha, hb]
      · simp only [ha, ite_false]
        split_ifs <;> norm_num
    · have hx : γ * N ≤ p * N - (r - 1) := by linarith
      have hpp : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hnum : 0 ≤ p * (1 - p) * N := by
        have : 0 ≤ 1 - p := by linarith
        positivity
      calc p * (1 - p) * N / (p * N - (r - 1)) ^ 2 ≤ p * (1 - p) * N / (γ * N) ^ 2 :=
            div_le_div_of_nonneg_left hnum (by positivity)
              (pow_le_pow_left₀ (by positivity) hx 2)
        _ ≤ η / 2 := by
            rw [div_le_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_right hpp hNpos.le,
              mul_lt_mul_of_pos_right hNb hNpos]
  have hexp : Real.exp (-(c * N) / 2) ≤ η / 2 := by
    have h1 : c * N / 2 + 1 ≤ Real.exp (c * N / 2) := Real.add_one_le_exp _
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div,
      div_le_iff₀ hη]
    linarith [mul_le_mul_of_nonneg_right h1 hη.le]
  have h2 : (2 : ℝ) ^ N * (p ^ r * (1 - p) ^ (N - r)) ≤ η / 2 * Fintype.card M := by
    rw [log_pow_mul_pow hp0 (by linarith) hrN]
    have h2N : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log two_pos]
    have hM' : Real.exp (R * N * Real.log 2) ≤ Fintype.card M := by
      rw [Real.rpow_def_of_pos two_pos] at hM
      rwa [show R * N * Real.log 2 = Real.log 2 * (R * N) by ring]
    rw [h2N, ← Real.exp_add]
    calc Real.exp (N * Real.log 2 + (-(N * Real.binEntropy p) +
          (p * N - r) * (Real.log (1 - p) - Real.log p)))
        ≤ Real.exp (-(c * N) / 2) * Real.exp (R * N * Real.log 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have ha : (p * N - r) * (Real.log (1 - p) - Real.log p) ≤
              γ * N * (Real.log (1 - p) - Real.log p) :=
            mul_le_mul_of_nonneg_right (by linarith) hLpos.le
          have hb : γ * N * (Real.log (1 - p) - Real.log p) ≤ c / 2 * N := by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right hγL hNpos.le
          have hcN : c * N = (R * Real.log 2 + Real.binEntropy p - Real.log 2) * N := by
            rw [hc]
          linarith
      _ ≤ η / 2 * Fintype.card M :=
          mul_le_mul hexp hM' (Real.exp_pos _).le (by positivity)
  linarith [mul_le_mul_of_nonneg_left h1 hMpos.le]

end BSC
