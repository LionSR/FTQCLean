/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Step
import FTQCLean.Quantum.Code.Qudit.Lloyd

/-!
# The chain in `s` for the qudit crude inequality

* `QuditChain.vol_mul_Bq_one`: the case `s = 1`, `V_t(n) B(1) ≤ L(1)²` for `c ≥ 2`,
  `n ≥ 4t + 1`.
* `QuditChain.fac`, `lloyd_succ_ge`: Corollary Λ of Lemma 3_c, `L(s+1) ≥ fac(s) L(s)`.
* `QuditChain.crude_of_steps`: if `B(s+1) ≤ fac(s)² B(s)` for every `1 ≤ s < 2t`, the crude
  inequality holds for every `1 ≤ s ≤ 2t` (`c ≥ 24`).

Source: `docs/research/quantum-hamming/qhb_qudit_uniform.md`, §§1–2.
-/

open Finset

namespace QuditChain

/-- A sequence growing by a factor `q > 1` sums to at most `q/(q−1)` times its last term. -/
theorem geom_le (v : ℕ → ℚ) (q : ℚ) (hq : 1 < q) (hv0 : ∀ k, 0 ≤ v k) (K : ℕ)
    (hv : ∀ k, k < K → q * v k ≤ v (k + 1)) :
    ∑ i ∈ range (K + 1), v i ≤ v K * (q / (q - 1)) := by
  have hq1 : 0 < q - 1 := by linarith
  have h1 : 1 ≤ q / (q - 1) := by rw [le_div_iff₀ hq1]; linarith
  induction K with
  | zero => simpa using le_mul_of_one_le_right (hv0 0) h1
  | succ K ih =>
    rw [sum_range_succ]
    have hK := ih fun k hk => hv k (by omega)
    have hstep := hv K (by omega)
    have e : v (K + 1) * (q / (q - 1)) = v (K + 1) / (q - 1) + v (K + 1) := by
      field_simp; ring
    rw [e]
    have : v K * (q / (q - 1)) ≤ v (K + 1) / (q - 1) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hq1]; linarith
    linarith

/-- The volume `V_t(n) = ∑_{i ≤ t} c^i C(n, i)`. -/
def vol (c t n : ℕ) : ℚ := ∑ i ∈ range (t + 1), (c : ℚ) ^ i * n.choose i

/-- `B(1) = (c + 1) ∑_{j < t} c^j C(n − 1, j)` for `t ≤ n`. -/
theorem Bq_one (c t n : ℕ) (hc : 1 ≤ c) (htn : t ≤ n) (hn : 1 ≤ n) :
    (QuditCrude.Bq c t n 1 : ℚ) = (c + 1) * ∑ j ∈ range t, (c : ℚ) ^ j * (n - 1).choose j := by
  rw [QuditCrude.Bq]
  push_cast
  rw [mul_sum, ← sum_range_add_sum_Ico _ (show t ≤ n - 1 + 1 by omega)]
  rw [sum_eq_zero (s := Ico t (n - 1 + 1)) fun j hj => by
    simp only [mem_Ico] at hj
    simp [sum_range_succ, show ¬ (1 + 0 + 2 * j ≤ 2 * t) by omega,
      show ¬ (1 + 1 + 2 * j ≤ 2 * t) by omega], add_zero]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    ite_eq_left (show 1 + 0 + 2 * j ≤ 2 * t by omega),
    ite_eq_left (show 1 + 1 + 2 * j ≤ 2 * t by omega)]
  rw [Nat.cast_sub hc]
  push_cast; ring

/-- **The case `s = 1`, with a constant.** `V_t(n) B(1) ≤ γ L(1)²` for `c ≥ 2`, `t ≥ 1`,
`n ≥ 4t + 1`, whenever `9c²(c+1) n t ≤ γ c (3c−1)² (n−t)²`. -/
theorem vol_mul_Bq_one_le (c t n : ℕ) (hc : 2 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (γ : ℚ)
    (hγ : 9 * (c : ℚ) ^ 2 * (c + 1) * n * t ≤ γ * (c * (3 * c - 1) ^ 2 * (n - t) ^ 2)) :
    vol c t n * QuditCrude.Bq c t n 1 ≤ γ * ((c : ℚ) ^ t * (n - 1).choose t) ^ 2 := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hq : (1 : ℚ) < 3 * c := by linarith
  set v : ℕ → ℚ := fun i => (c : ℚ) ^ i * n.choose i
  set v' : ℕ → ℚ := fun j => (c : ℚ) ^ j * (n - 1).choose j
  have hv : ∀ k, k < t → 3 * c * v k ≤ v (k + 1) := fun k hk => by
    have h := Nat.choose_succ_right_eq n k
    have h' : ((n.choose (k + 1) : ℕ) : ℚ) * (k + 1) = (n.choose k : ℕ) * ((n - k : ℕ) : ℚ) := by
      exact_mod_cast h
    have hnk : (3 : ℚ) * (k + 1) ≤ ((n - k : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega)]; have : (4 * k + 3 : ℚ) ≤ n := by exact_mod_cast (by omega)
      linarith
    simp only [v, pow_succ]
    have hc0 : (0 : ℚ) ≤ (c : ℚ) ^ k * c := by positivity
    have hb : (0 : ℚ) ≤ (n.choose k : ℕ) := by positivity
    have : 3 * ((n.choose k : ℕ) : ℚ) ≤ ((n.choose (k + 1) : ℕ) : ℚ) := by
      have hk1 : (0 : ℚ) < k + 1 := by positivity
      nlinarith
    nlinarith
  have hv' : ∀ k, k < t - 1 → 3 * c * v' k ≤ v' (k + 1) := fun k hk => by
    have h := Nat.choose_succ_right_eq (n - 1) k
    have h' : (((n - 1).choose (k + 1) : ℕ) : ℚ) * (k + 1) =
        ((n - 1).choose k : ℕ) * ((n - 1 - k : ℕ) : ℚ) := by exact_mod_cast h
    have hnk : (3 : ℚ) * (k + 1) ≤ ((n - 1 - k : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have : (4 * k + 4 : ℚ) ≤ n := by exact_mod_cast (by omega)
      push_cast; linarith
    simp only [v', pow_succ]
    have hc0 : (0 : ℚ) ≤ (c : ℚ) ^ k * c := by positivity
    have hb : (0 : ℚ) ≤ ((n - 1).choose k : ℕ) := by positivity
    have : 3 * (((n - 1).choose k : ℕ) : ℚ) ≤ (((n - 1).choose (k + 1) : ℕ) : ℚ) := by
      have hk1 : (0 : ℚ) < k + 1 := by positivity
      nlinarith
    nlinarith
  have hV := geom_le v (3 * c) hq (fun k => by positivity) t hv
  have hV' := geom_le v' (3 * c) hq (fun k => by positivity) (t - 1) hv'
  rw [show t - 1 + 1 = t by omega] at hV'
  rw [vol, Bq_one c t n (by omega) (by omega) (by omega)]
  -- binomial identities
  have b1 : ((n.choose t : ℕ) : ℚ) * (n - t) = n * ((n - 1).choose t : ℕ) := by
    have h := Nat.choose_mul_succ_eq (n - 1) t
    rw [show n - 1 + 1 = n by omega] at h
    have h' : (((n - 1).choose t : ℕ) : ℚ) * n = (n.choose t : ℕ) * ((n - t : ℕ) : ℚ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega)] at h'; linarith
  have b2 : (((n - 1).choose (t - 1) : ℕ) : ℚ) * (n - t) = t * ((n - 1).choose t : ℕ) := by
    have h := Nat.choose_succ_right_eq (n - 1) (t - 1)
    rw [show t - 1 + 1 = t by omega, show n - 1 - (t - 1) = n - t by omega] at h
    have h' : (((n - 1).choose t : ℕ) : ℚ) * (t : ℕ) =
        ((n - 1).choose (t - 1) : ℕ) * ((n - t : ℕ) : ℚ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega)] at h'; linarith
  set C1 := (((n - 1).choose t : ℕ) : ℚ)
  have hnt : (0 : ℚ) < n - t := by
    have : (t : ℚ) + 1 ≤ n := by exact_mod_cast (by omega : t + 1 ≤ n)
    linarith
  have E1 : v t * (n - t) = (c : ℚ) ^ t * n * C1 := by simp only [v]; rw [mul_assoc, b1]; ring
  have E2 : v' (t - 1) * (n - t) * c = (c : ℚ) ^ t * t * C1 := by
    simp only [v']
    rw [show (c : ℚ) ^ (t - 1) * (((n - 1).choose (t - 1) : ℕ) : ℚ) * (n - t) * c =
      ((c : ℚ) ^ (t - 1) * c) * ((((n - 1).choose (t - 1) : ℕ) : ℚ) * (n - t)) by ring, b2,
      ← pow_succ, Nat.sub_add_cancel ht]
    ring
  set Q := 3 * (c : ℚ) / (3 * c - 1)
  have hQ : 0 ≤ Q := by positivity
  have hS : (∑ i ∈ range (t + 1), v i) * ((c + 1) * ∑ j ∈ range t, v' j) ≤
      v t * Q * ((c + 1) * (v' (t - 1) * Q)) :=
    mul_le_mul hV (mul_le_mul_of_nonneg_left hV' (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun j _ => by positivity)) (by positivity)
  refine le_trans (le_of_eq ?_) (hS.trans ?_)
  · rfl
  -- clear denominators
  have hP : (0 : ℚ) < (n - t) ^ 2 * c * (3 * c - 1) ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hP
  have eL : v t * Q * ((c + 1) * (v' (t - 1) * Q)) * ((n - t) ^ 2 * c * (3 * c - 1) ^ 2) =
      (v t * (n - t)) * (v' (t - 1) * (n - t) * c) * (c + 1) * 9 * c ^ 2 := by
    simp only [Q]; field_simp; ring
  rw [eL, E1, E2]
  have hct : (0 : ℚ) ≤ (c : ℚ) ^ t * (c : ℚ) ^ t * C1 ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hγ hct]

/-- **The case `s = 1`.** `V_t(n) B(1) ≤ L(1)²` for `c ≥ 2`, `t ≥ 1` and `n ≥ 4t + 1`. -/
theorem vol_mul_Bq_one (c t n : ℕ) (hc : 2 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) :
    vol c t n * QuditCrude.Bq c t n 1 ≤ ((c : ℚ) ^ t * (n - 1).choose t) ^ 2 := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hkey : 9 * (c : ℚ) ^ 2 * (c + 1) * n * t ≤ 1 * (c * (3 * c - 1) ^ 2 * (n - t) ^ 2) := by
    have hn' : (4 : ℚ) * t + 1 ≤ n := by exact_mod_cast hn
    have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have h1 : 9 * (n : ℚ) * t ≤ 4 * (n - t) ^ 2 := by nlinarith
    have h2 : 4 * (c : ℚ) * (c + 1) ≤ (3 * c - 1) ^ 2 := by nlinarith
    have hnt0 : (0 : ℚ) ≤ n * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℚ) ≤ c * (c + 1)),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℚ) ≤ c * (n - t) ^ 2)]
  simpa using vol_mul_Bq_one_le c t n hc ht hn 1 hkey

/-- The factor `1 − (c+1) ū_s` of Lemma 3_c, `ū_s = 2t/(2cn − (2c+5)s + 5)`. -/
def fac (c t n s : ℕ) : ℚ := 1 - ((c : ℚ) + 1) * (2 * t) / (2 * c * n - (2 * c + 5) * s + 5)

theorem den_pos (c t n s : ℕ) (hc : 24 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : s ≤ 2 * t) :
    (0 : ℚ) < 2 * c * n - (2 * c + 5) * s + 5 := by
  have hc' : (24 : ℚ) ≤ c := by exact_mod_cast hc
  have hn' : (4 * t + 1 : ℚ) ≤ n := by exact_mod_cast hn
  have hs' : (s : ℚ) ≤ 2 * t := by exact_mod_cast hs
  nlinarith

theorem fac_nonneg (c t n s : ℕ) (hc : 24 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : s + 1 ≤ 2 * t) :
    0 ≤ fac c t n s := by
  have hD := den_pos c t n s hc hn (by omega)
  have hc' : (24 : ℚ) ≤ c := by exact_mod_cast hc
  have hn' : (4 * t + 1 : ℚ) ≤ n := by exact_mod_cast hn
  have hs' : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
  rw [fac, sub_nonneg, div_le_one hD]
  nlinarith

/-- One step of Corollary 3: `L(s+1) ≥ (1 − (c+1)ū_s) L(s)`. -/
theorem lloyd_succ_ge (c t n s : ℕ) (hc : 24 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n) (hs : 1 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) :
    fac c t n s * QuditLloyd.lloyd c t n s ≤ QuditLloyd.lloyd c t n (s + 1) := by
  have hsub := QuditLloyd.lloyd_sub_lloyd_succ c t n s ht hs (by omega)
  obtain ⟨-, hM⟩ := QuditLloyd.M_mul_le c t n s (by omega) ht hn hs (by omega)
  have hD := den_pos c t n s hc hn (by omega)
  set M := QuditLloyd.kpc c (n - 1 - s) (s - 1) (t - 1)
  have hsub' : (QuditLloyd.lloyd c t n s : ℚ) - QuditLloyd.lloyd c t n (s + 1) = (c + 1) * M := by
    exact_mod_cast hsub
  have hM' : (2 * (c : ℚ) * n - (2 * c + 5) * s + 5) * M ≤ 2 * t * QuditLloyd.lloyd c t n s := by
    exact_mod_cast hM
  have hM'' : (M : ℚ) ≤ 2 * t * QuditLloyd.lloyd c t n s / (2 * c * n - (2 * c + 5) * s + 5) := by
    rw [le_div_iff₀ hD]; linarith
  have e : fac c t n s * QuditLloyd.lloyd c t n s = QuditLloyd.lloyd c t n s - (c + 1) *
      (2 * t * QuditLloyd.lloyd c t n s / (2 * c * n - (2 * c + 5) * s + 5)) := by
    rw [fac]; field_simp
  rw [e]
  have hc1 : (0 : ℚ) ≤ c + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hM'' hc1]

/-- **The chain with any factors.** If `f s ≥ 0`, `f s L(s) ≤ L(s+1)` and `B(s+1) ≤ f(s)² B(s)`
for `1 ≤ s ≤ 2t − 1`, then `V_t(n) B(s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t` (`c ≥ 2`, `t ≥ 1`,
`n ≥ 4t + 1`): the chain of `qhb_qudit_uniform.md` §3. -/
theorem crude_of_factors (c t n : ℕ) (hc : 2 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n)
    (f : ℕ → ℚ) (hf0 : ∀ s, 1 ≤ s → s + 1 ≤ 2 * t → 0 ≤ f s)
    (hfL : ∀ s, 1 ≤ s → s + 1 ≤ 2 * t →
      f s * QuditLloyd.lloyd c t n s ≤ QuditLloyd.lloyd c t n (s + 1))
    (hstep : ∀ s, 1 ≤ s → s + 1 ≤ 2 * t →
      (QuditCrude.Bq c t n (s + 1) : ℚ) ≤ f s ^ 2 * QuditCrude.Bq c t n s)
    (s : ℕ) (hs : 1 ≤ s) (hs2 : s ≤ 2 * t) :
    vol c t n * QuditCrude.Bq c t n s ≤ (QuditLloyd.lloyd c t n s : ℚ) ^ 2 := by
  set L1 : ℚ := (c : ℚ) ^ t * (n - 1).choose t
  have hL1 : (QuditLloyd.lloyd c t n 1 : ℚ) = L1 := by
    rw [QuditLloyd.lloyd_one c t n (by omega)]; push_cast; rfl
  have hV0 : 0 ≤ vol c t n := sum_nonneg fun i _ => by positivity
  have key : ∀ s, 1 ≤ s → s ≤ 2 * t → ∃ Λ : ℚ, 0 ≤ Λ ∧ L1 * Λ ≤ QuditLloyd.lloyd c t n s ∧
      vol c t n * QuditCrude.Bq c t n s ≤ (L1 * Λ) ^ 2 := by
    intro s hs hs2
    induction s, hs using Nat.le_induction with
    | base => exact ⟨1, zero_le_one, by rw [mul_one, hL1],
        by rw [mul_one]; exact vol_mul_Bq_one c t n hc ht hn⟩
    | succ s hs ih =>
      obtain ⟨Λ, hΛ0, hΛL, hΛB⟩ := ih (by omega)
      have hf := hf0 s hs hs2
      have hL1p : 0 ≤ L1 := by positivity
      refine ⟨Λ * f s, mul_nonneg hΛ0 hf, ?_, ?_⟩
      · have := hfL s hs hs2
        nlinarith [mul_le_mul_of_nonneg_left hΛL hf]
      · have h1 := hstep s hs hs2
        have h2 := mul_le_mul_of_nonneg_left h1 hV0
        have h3 := mul_le_mul_of_nonneg_left hΛB (sq_nonneg (f s))
        nlinarith
  obtain ⟨Λ, hΛ0, hΛL, hΛB⟩ := key s hs hs2
  have h0 : 0 ≤ L1 * Λ := mul_nonneg (by positivity) hΛ0
  exact hΛB.trans (pow_le_pow_left₀ h0 hΛL 2)

/-- **The crude inequality from the step inequalities.** If `B(s+1) ≤ (1 − (c+1)ū_s)² B(s)` for
`1 ≤ s ≤ 2t − 1`, then `V_t(n) B(s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t` (`c ≥ 24`, `t ≥ 1`,
`n ≥ 4t + 1`): the chain of `qhb_qudit_uniform.md` §3. -/
theorem crude_of_steps (c t n : ℕ) (hc : 24 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n)
    (hstep : ∀ s, 1 ≤ s → s + 1 ≤ 2 * t →
      (QuditCrude.Bq c t n (s + 1) : ℚ) ≤ fac c t n s ^ 2 * QuditCrude.Bq c t n s)
    (s : ℕ) (hs : 1 ≤ s) (hs2 : s ≤ 2 * t) :
    vol c t n * QuditCrude.Bq c t n s ≤ (QuditLloyd.lloyd c t n s : ℚ) ^ 2 :=
  crude_of_factors c t n (by omega) ht hn (fac c t n) (fun s _ hs2 => fac_nonneg c t n s hc hn hs2)
    (fun s hs hs2 => lloyd_succ_ge c t n s hc ht hn hs hs2) hstep s hs hs2

/-! ### The factor with `β = 3`, for `c ≥ 15` -/

/-- The factor `1 − (c+1) ū_s` with `β = 3`: `ū_s = 2t/(2cn − (2c+6)s + 6)`. -/
def fac6 (c t n s : ℕ) : ℚ := 1 - ((c : ℚ) + 1) * (2 * t) / (2 * c * n - (2 * c + 6) * s + 6)

theorem den6_pos (c t n s : ℕ) (hc : 15 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : s ≤ 2 * t) :
    (0 : ℚ) < 2 * c * n - (2 * c + 6) * s + 6 := by
  have hc' : (15 : ℚ) ≤ c := by exact_mod_cast hc
  have hn' : (4 * t + 1 : ℚ) ≤ n := by exact_mod_cast hn
  have hs' : (s : ℚ) ≤ 2 * t := by exact_mod_cast hs
  nlinarith

theorem fac6_nonneg (c t n s : ℕ) (hc : 15 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : s + 1 ≤ 2 * t) :
    0 ≤ fac6 c t n s := by
  have hD := den6_pos c t n s hc hn (by omega)
  have hc' : (15 : ℚ) ≤ c := by exact_mod_cast hc
  have hn' : (4 * t + 1 : ℚ) ≤ n := by exact_mod_cast hn
  have hs' : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
  rw [fac6, sub_nonneg, div_le_one hD]
  nlinarith

theorem fac6_le_one (c t n s : ℕ) (hc : 15 ≤ c) (hn : 4 * t + 1 ≤ n) (hs : s ≤ 2 * t) :
    fac6 c t n s ≤ 1 := by
  have hD := den6_pos c t n s hc hn hs
  rw [fac6, sub_le_self_iff]; positivity

/-- One step of Corollary 3 with `β = 3`: `L(s+1) ≥ (1 − (c+1)ū_s) L(s)`. -/
theorem lloyd_succ_ge6 (c t n s : ℕ) (hc : 15 ≤ c) (ht : 1 ≤ t) (hn : 4 * t + 1 ≤ n)
    (hs : 1 ≤ s) (hs2 : s + 1 ≤ 2 * t) :
    fac6 c t n s * QuditLloyd.lloyd c t n s ≤ QuditLloyd.lloyd c t n (s + 1) := by
  have hsub := QuditLloyd.lloyd_sub_lloyd_succ c t n s ht hs (by omega)
  obtain ⟨-, hM⟩ := QuditLloyd.M_mul_le6 c t n s hc ht hn hs (by omega)
  have hD := den6_pos c t n s hc hn (by omega)
  set M := QuditLloyd.kpc c (n - 1 - s) (s - 1) (t - 1)
  have hsub' : (QuditLloyd.lloyd c t n s : ℚ) - QuditLloyd.lloyd c t n (s + 1) = (c + 1) * M := by
    exact_mod_cast hsub
  have hM' : (2 * (c : ℚ) * n - (2 * c + 6) * s + 6) * M ≤ 2 * t * QuditLloyd.lloyd c t n s := by
    exact_mod_cast hM
  have hM'' : (M : ℚ) ≤ 2 * t * QuditLloyd.lloyd c t n s / (2 * c * n - (2 * c + 6) * s + 6) := by
    rw [le_div_iff₀ hD]; linarith
  have e : fac6 c t n s * QuditLloyd.lloyd c t n s = QuditLloyd.lloyd c t n s - (c + 1) *
      (2 * t * QuditLloyd.lloyd c t n s / (2 * c * n - (2 * c + 6) * s + 6)) := by
    rw [fac6]; field_simp
  rw [e]
  have hc1 : (0 : ℚ) ≤ c + 1 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hM'' hc1]

end QuditChain
