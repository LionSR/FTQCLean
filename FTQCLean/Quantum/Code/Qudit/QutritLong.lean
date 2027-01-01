/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Cert4

/-!
# The qutrit quantum Hamming bound for long codes

The crude route at `c = 8` (qutrits, `d = 3`) on the range `84(n − 1) ≥ 373t` of Zhang–Chen
(arXiv:2606.22538v2, eq. (8)):

* `QuditLong.crude`: `V_t(n) B_8(t, n, s) ≤ L_t(s)²` for `t ≥ 1`, `373t + 84 ≤ 84n`,
  `1 ≤ s ≤ 2t`;
* `QCode.quditHammingBound_three_long`: every qutrit code `((n, K ≥ 2, 2t+1))₃` with
  `84(n − 1) ≥ 373t` has `K V_t(n) ≤ 3ⁿ`.

The proof follows `Cert4.lean` (`d = 4`), with three changes:
* Lemma 3_c with `β = 3` holds at `c = 8` from `n ≥ 1 + 373t/84` (`hyps8`), not from `4t + 1`;
* the step (S) fails at `s = 1`, so the chain starts from `V B(1) ≤ (3/5) L(1)²`
  (`QuditChain.vol_mul_Bq_one_le`) and its first step is `B(2) ≤ (5/3) fac(1)² B(1)`
  (`crude_of_factors_gamma`);
* the certificate is checked at `n₀(t) = ⌈1 + 373t/84⌉`, and every bound is monotone from there.

Survey of the margins: `docs/research/quantum-hamming/qhb/qutrit_long/survey.py`. Not covered: the
lengths `n < 1 + 373t/84`.
-/

open Finset QuditStep QuditChain QuditCert4

namespace QuditLong

/-! ### Lemma 3_c at `c = 8`, `β = 3`, from `n₀(t)` -/

/-- The hypotheses of Lemma 3_c with `β = 3` at `c = 8` for `373t + 84 ≤ 84n`. -/
theorem hyps8 (t n s : ℕ) (ht : 1 ≤ t) (hn : 373 * t + 84 ≤ 84 * n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    QuditLloyd.HB 6 8 (n - 1 - s) (s - 1) t + 2 * 8 * t = 2 * (8 : ℤ) * n - (2 * 8 + 6) * s + 6 ∧
      0 < QuditLloyd.HB 6 8 (n - 1 - s) (s - 1) t ∧
      2 * ((t : ℤ) - 1) * (2 * (8 : ℕ) + (6 : ℕ)) ≤
        ((6 : ℕ) - 2) * QuditLloyd.HB 6 8 (n - 1 - s) (s - 1) (t - 1) ∧
      t ≤ n - 1 - s + (s - 1) + 1 := by
  have hn4 : 4 * t + 1 ≤ n := by omega
  have e1 : ((n - 1 - s : ℕ) : ℤ) = n - 1 - s := by omega
  have e2 : ((s - 1 : ℕ) : ℤ) = s - 1 := by omega
  have e3 : ((t - 1 : ℕ) : ℤ) = t - 1 := by omega
  simp only [QuditLloyd.HB, e1, e2, e3]
  push_cast
  have hn' : (373 : ℤ) * t + 84 ≤ 84 * n := by exact_mod_cast hn
  have hst' : (s : ℤ) ≤ 2 * t := by exact_mod_cast hst
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  refine ⟨by ring, by nlinarith, by nlinarith, by omega⟩

/-- **Lemma 3_c at `c = 8`** (the ratio bound): `(16n − 22s + 6) M(s) ≤ 2t L_t(s)`. -/
theorem M_mul_le8 (t n s : ℕ) (ht : 1 ≤ t) (hn : 373 * t + 84 ≤ 84 * n) (hs : 1 ≤ s)
    (hst : s ≤ 2 * t) :
    (2 * (8 : ℤ) * n - (2 * 8 + 6) * s + 6) * QuditLloyd.kpc 8 (n - 1 - s) (s - 1) (t - 1) ≤
      2 * t * QuditLloyd.lloyd 8 t n s := by
  obtain ⟨he, h1, h2, h3⟩ := hyps8 t n s ht hn hs hst
  obtain ⟨hP, hP1, hr⟩ := QuditLloyd.kpc_ratioB 6 8 _ _ t (by norm_num) h1 h2 h3 t ht le_rfl
  rw [QuditLloyd.lloyd_eq_P 8 t n s ht hs (by omega), ← he]
  push_cast at hr ⊢
  nlinarith [hr]

theorem den8_pos (t n s : ℕ) (hn : 373 * t + 84 ≤ 84 * n) (hs : s ≤ 2 * t) :
    (0 : ℚ) < 2 * 8 * n - (2 * 8 + 6) * s + 6 := by
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  have hs' : (s : ℚ) ≤ 2 * t := by exact_mod_cast hs
  nlinarith

theorem fac8_nonneg (t n s : ℕ) (hn : 373 * t + 84 ≤ 84 * n) (hs : s + 1 ≤ 2 * t) :
    0 ≤ fac6 8 t n s := by
  have hD := den8_pos t n s hn (by omega)
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  have hs' : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
  rw [fac6, sub_nonneg, div_le_one (by push_cast; linarith)]
  push_cast; nlinarith

theorem fac8_le_one (t n s : ℕ) (hn : 373 * t + 84 ≤ 84 * n) (hs : s ≤ 2 * t) :
    fac6 8 t n s ≤ 1 := by
  have hD := den8_pos t n s hn hs
  rw [fac6, sub_le_self_iff]; push_cast at hD ⊢; positivity

/-- One step of Corollary 3 at `c = 8`: `L(s+1) ≥ fac(s) L(s)`. -/
theorem lloyd_succ_ge8 (t n s : ℕ) (ht : 1 ≤ t) (hn : 373 * t + 84 ≤ 84 * n) (hs : 1 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) :
    fac6 8 t n s * QuditLloyd.lloyd 8 t n s ≤ QuditLloyd.lloyd 8 t n (s + 1) := by
  have hsub := QuditLloyd.lloyd_sub_lloyd_succ 8 t n s ht hs (by omega)
  have hM := M_mul_le8 t n s ht hn hs (by omega)
  have hD := den8_pos t n s hn (by omega)
  set M := QuditLloyd.kpc 8 (n - 1 - s) (s - 1) (t - 1)
  have hsub' : (QuditLloyd.lloyd 8 t n s : ℚ) - QuditLloyd.lloyd 8 t n (s + 1) = (8 + 1) * M := by
    exact_mod_cast hsub
  have hM' : (2 * (8 : ℚ) * n - (2 * 8 + 6) * s + 6) * M ≤ 2 * t * QuditLloyd.lloyd 8 t n s := by
    exact_mod_cast hM
  have hM'' : (M : ℚ) ≤ 2 * t * QuditLloyd.lloyd 8 t n s / (2 * 8 * n - (2 * 8 + 6) * s + 6) := by
    rw [le_div_iff₀ hD]; linarith
  have e : fac6 8 t n s * QuditLloyd.lloyd 8 t n s = QuditLloyd.lloyd 8 t n s - (8 + 1) *
      (2 * t * QuditLloyd.lloyd 8 t n s / (2 * 8 * n - (2 * 8 + 6) * s + 6)) := by
    rw [fac6]; push_cast; field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hM'' (by norm_num : (0 : ℚ) ≤ 8 + 1)]

/-- `fac(s)` increases in `n`. -/
theorem fac8_mono (t m n s : ℕ) (hm : 373 * t + 84 ≤ 84 * m) (hmn : m ≤ n) (hs : s ≤ 2 * t) :
    fac6 8 t m s ≤ fac6 8 t n s := by
  have hD0 := den8_pos t m s hm hs
  have hD := den8_pos t n s (by omega) hs
  have hn' : (m : ℚ) ≤ n := by exact_mod_cast hmn
  rw [fac6, fac6, sub_le_sub_iff_left]
  push_cast at hD0 hD ⊢
  exact div_le_div_of_nonneg_left (by positivity) hD0 (by nlinarith)

theorem Aq_mono' (t m n s : ℕ) (hmn : m ≤ n) (hs : s + 1 ≤ 2 * t) :
    QuditCert.Aq t m s ≤ QuditCert.Aq t n s := by
  have hn' : (m : ℚ) ≤ n := by exact_mod_cast hmn
  have hd : (0 : ℚ) < 2 * t - s := by
    have : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs
    linarith
  rw [QuditCert.Aq, QuditCert.Aq]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-! ### The chain with a constant at `s = 1` -/

/-- **The chain with a constant.** If `V B(1) ≤ γ L(1)²` with `0 < γ ≤ 1`, `γ B(2) ≤ f(1)² B(1)`,
and `B(s+1) ≤ f(s)² B(s)` for `2 ≤ s ≤ 2t − 1`, with `0 ≤ f(s)` and `f(s) L(s) ≤ L(s+1)`, then
`V_t(n) B(s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t`. -/
theorem crude_of_factors_gamma (c t n : ℕ) (hc : 2 ≤ c) (γ : ℚ) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1)
    (hbase : vol c t n * QuditCrude.Bq c t n 1 ≤ γ * ((c : ℚ) ^ t * (n - 1).choose t) ^ 2)
    (f : ℕ → ℚ) (hf0 : ∀ s, 1 ≤ s → s + 1 ≤ 2 * t → 0 ≤ f s)
    (hfL : ∀ s, 1 ≤ s → s + 1 ≤ 2 * t →
      f s * QuditLloyd.lloyd c t n s ≤ QuditLloyd.lloyd c t n (s + 1))
    (hstep1 : γ * QuditCrude.Bq c t n 2 ≤ f 1 ^ 2 * QuditCrude.Bq c t n 1)
    (hstep : ∀ s, 2 ≤ s → s + 1 ≤ 2 * t →
      (QuditCrude.Bq c t n (s + 1) : ℚ) ≤ f s ^ 2 * QuditCrude.Bq c t n s)
    (hn : 1 ≤ n) (s : ℕ) (hs : 1 ≤ s) (hs2 : s ≤ 2 * t) :
    vol c t n * QuditCrude.Bq c t n s ≤ (QuditLloyd.lloyd c t n s : ℚ) ^ 2 := by
  set L1 : ℚ := (c : ℚ) ^ t * (n - 1).choose t
  have hL1 : (QuditLloyd.lloyd c t n 1 : ℚ) = L1 := by
    rw [QuditLloyd.lloyd_one c t n hn]; push_cast; rfl
  have hV0 : 0 ≤ vol c t n := sum_nonneg fun i _ => by positivity
  have hL1p : 0 ≤ L1 := by positivity
  have key : ∀ s, 2 ≤ s → s ≤ 2 * t → ∃ Λ : ℚ, 0 ≤ Λ ∧ L1 * Λ ≤ QuditLloyd.lloyd c t n s ∧
      vol c t n * QuditCrude.Bq c t n s ≤ (L1 * Λ) ^ 2 := by
    intro s hs hs2
    induction s, hs using Nat.le_induction with
    | base =>
      have hf := hf0 1 le_rfl hs2
      refine ⟨f 1, hf, ?_, ?_⟩
      · have := hfL 1 le_rfl hs2
        rw [hL1] at this; linarith
      · have h1 := mul_le_mul_of_nonneg_left hstep1 hV0
        have h2 := mul_le_mul_of_nonneg_left hbase (sq_nonneg (f 1))
        have : γ * (vol c t n * QuditCrude.Bq c t n 2) ≤ γ * (L1 * f 1) ^ 2 := by nlinarith
        exact le_of_mul_le_mul_left this hγ0
    | succ s hs ih =>
      obtain ⟨Λ, hΛ0, hΛL, hΛB⟩ := ih (by omega)
      have hf := hf0 s (by omega) hs2
      refine ⟨Λ * f s, mul_nonneg hΛ0 hf, ?_, ?_⟩
      · have := hfL s (by omega) hs2
        nlinarith [mul_le_mul_of_nonneg_left hΛL hf]
      · have h1 := hstep s hs hs2
        have h2 := mul_le_mul_of_nonneg_left h1 hV0
        have h3 := mul_le_mul_of_nonneg_left hΛB (sq_nonneg (f s))
        nlinarith
  rcases Nat.eq_or_lt_of_le hs with rfl | hs1
  · rw [hL1]; nlinarith [sq_nonneg L1]
  obtain ⟨Λ, hΛ0, hΛL, hΛB⟩ := key s hs1 hs2
  have h0 : 0 ≤ L1 * Λ := mul_nonneg hL1p hΛ0
  exact hΛB.trans (pow_le_pow_left₀ h0 hΛL 2)

/-! ### The condition (*) at `c = 8` and the step -/

/-- The condition (*) at `c = 8`, with `κ = 8A`. -/
def Good8 (ρ A θ : ℚ) : Prop :=
  0 ≤ ρ ∧ ρ ≤ 1 ∧ 1 < 8 * A ∧ 0 ≤ θ ∧ 9 * (1 - ρ) * (1 + θ) / (8 * A - 1) + (2 - ρ) * θ ≤ ρ

/-- The Boolean form of `Good8`. -/
def goodB8 (ρ A θ : ℚ) : Bool :=
  decide (0 ≤ ρ) && decide (ρ ≤ 1) && decide (1 < 8 * A) && decide (0 ≤ θ) &&
    decide (9 * (1 - ρ) * (1 + θ) / (8 * A - 1) + (2 - ρ) * θ ≤ ρ)

theorem good8_of_goodB8 {ρ A θ : ℚ} (h : goodB8 ρ A θ = true) : Good8 ρ A θ := by
  simp only [goodB8, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- (*) passes to larger `ρ ≤ 1` and `A`. -/
theorem good8_mono {ρ₀ ρ A₀ A θ : ℚ} (h : Good8 ρ₀ A₀ θ) (hρ : ρ₀ ≤ ρ) (hρ1 : ρ ≤ 1)
    (hA : A₀ ≤ A) : Good8 ρ A θ := by
  obtain ⟨h1, -, h3, h5, h8⟩ := h
  have hk0 : 0 < 8 * A₀ - 1 := by linarith
  refine ⟨by linarith, hρ1, by linarith, h5, ?_⟩
  have hfrac : (9 : ℚ) / (8 * A - 1) ≤ 9 / (8 * A₀ - 1) :=
    div_le_div_of_nonneg_left (by norm_num) hk0 (by linarith)
  have e1 : 9 * (1 - ρ) * (1 + θ) / (8 * A - 1) = 9 / (8 * A - 1) * ((1 - ρ) * (1 + θ)) := by
    ring
  have e0 : 9 * (1 - ρ₀) * (1 + θ) / (8 * A₀ - 1) = 9 / (8 * A₀ - 1) * ((1 - ρ₀) * (1 + θ)) := by
    ring
  rw [e0] at h8
  rw [e1]
  have hpos : (0 : ℚ) ≤ 9 / (8 * A - 1) := div_nonneg (by norm_num) (by linarith)
  have : (1 - ρ) * (1 + θ) ≤ (1 - ρ₀) * (1 + θ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  calc 9 / (8 * A - 1) * ((1 - ρ) * (1 + θ)) + (2 - ρ) * θ
      ≤ 9 / (8 * A₀ - 1) * ((1 - ρ₀) * (1 + θ)) + (2 - ρ₀) * θ :=
        add_le_add (le_trans (mul_le_mul_of_nonneg_left this hpos)
          (mul_le_mul_of_nonneg_right hfrac (by nlinarith)))
          (mul_le_mul_of_nonneg_right (by linarith) h5)
    _ ≤ ρ₀ := h8
    _ ≤ ρ := hρ

/-- **The step at `c = 8`.** If `μ r (2t − s + 1 − r) ≤ 2n − 2t − s − 1 + r` (so `μ r` bounds
`(a − j)/(j + 1)` for the source `r`), every neighbour sum of the loads is at most `θ`, and (*)
holds at `(ρ₀, A₀, θ)` with `ρ₀ ≤ ρ ≤ 1` and `A₀ ≤ A(n)`, then `B(s+1) ≤ ρ B(s)`. -/
theorem step8 (t n s : ℕ) (hs2 : s + 1 ≤ 2 * t) (hn2 : 2 * t + 1 ≤ n)
    (μ : ℕ → ℚ) (hμ0 : ∀ r, 0 ≤ μ r)
    (hμ : ∀ r, r + 1 ≤ s → r + 1 ≤ 2 * t - s →
      μ r * (2 * t - s + 1 - r) ≤ 2 * n - 2 * t - s - 1 + r)
    (θ ρ₀ A₀ ρ : ℚ)
    (hθ : ∀ k, (if k = 0 then 0 else ell 8 μ s (k - 1)) + ell 8 μ s (k + 1) ≤ θ)
    (hg : Good8 ρ₀ A₀ θ) (hρ : ρ₀ ≤ ρ) (hρ1 : ρ ≤ 1) (hA : A₀ ≤ QuditCert.Aq t n s) :
    (QuditCrude.Bq 8 t n (s + 1) : ℚ) ≤ ρ * QuditCrude.Bq 8 t n s := by
  obtain ⟨-, h2, h3, h5, h8⟩ := good8_mono hg hρ hρ1 hA
  have hd : (0 : ℚ) < 2 * t - s := by
    have : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
    linarith
  refine step_core 8 t n s (by norm_num) hs2 (by omega) _ θ (8 * QuditCert.Aq t n s) h2 h3
    ?_ (fun j hj => ?_) (by push_cast; norm_num; exact h8)
  · have := N_le_nb 8 (n - s - 1) s (2 * t - s - 1) (by norm_num) (by omega) μ hμ0
      (fun j r hjr hrs => ?_) θ hθ
    · rwa [show 2 * t - s - 1 + 1 = 2 * t - s by omega] at this
    have h := hμ r hrs (by omega)
    have e : ((n - s - 1 - j : ℕ) : ℚ) = n - s - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    have hr : (2 * (t : ℚ) + 1) = s + r + 2 * j + 2 := by
      have h' : ((2 * t + 1 : ℕ) : ℚ) = ((s + r + 2 * j + 2 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 2 * t + 1 = s + r + 2 * j + 2)
      push_cast at h'; linarith
    rw [e]
    have e3 : (2 * (t : ℚ) - s + 1 - r) = 2 * j + 2 := by linarith
    rw [e3] at h
    nlinarith
  · have e : ((n - s - 1 - j : ℕ) : ℚ) = n - s - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [e, QuditCert.Aq]
    have hj' : (2 : ℚ) * j + 2 ≤ 2 * t - s := by
      have h' : ((2 * j + 2 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hj
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
    push_cast
    rw [mul_assoc, div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ hd]
    nlinarith

/-! ### `n₀(t)` and the target factor -/

/-- `n₀(t) = ⌈(373t + 84)/84⌉`, the least `n` with `373t + 84 ≤ 84n`. -/
def n0 (t : ℕ) : ℕ := (373 * t + 167) / 84

theorem n0_spec (t : ℕ) : 373 * t + 84 ≤ 84 * n0 t := by unfold n0; omega

theorem n0_le (t n : ℕ) (hn : 373 * t + 84 ≤ 84 * n) : n0 t ≤ n := by unfold n0; omega

/-- The factor of the step at `s`: `fac(s)²` for `s ≥ 2`, and `min(1, (5/3) fac(1)²)` at
`s = 1` (the chain with `γ = 3/5`). -/
def rho8 (t n s : ℕ) : ℚ :=
  if s = 1 then min 1 (fac6 8 t n 1 ^ 2 * (5 / 3)) else fac6 8 t n s ^ 2

theorem rho8_le_one (t n s : ℕ) (hn : 373 * t + 84 ≤ 84 * n) (hs : s + 1 ≤ 2 * t) :
    rho8 t n s ≤ 1 := by
  unfold rho8
  split_ifs
  · exact min_le_left _ _
  · exact pow_le_one₀ (fac8_nonneg t n s hn hs) (fac8_le_one t n s hn (by omega))

theorem rho8_mono (t m n s : ℕ) (hm : 373 * t + 84 ≤ 84 * m) (hmn : m ≤ n) (hs : s + 1 ≤ 2 * t) :
    rho8 t m s ≤ rho8 t n s := by
  have h0 := fac8_nonneg t m s hm hs
  have h := pow_le_pow_left₀ h0 (fac8_mono t m n s hm hmn (by omega)) 2
  unfold rho8
  split_ifs with h1
  · subst h1
    exact min_le_min le_rfl (by nlinarith)
  · exact h

/-! ### `s = 1`, every `t` -/

/-- The step at `s = 1`: one load `2/7`, `ρ ≥ min(1, (5/3)(1 − 378/1492)²)`, `A ≥ 289/84`. -/
theorem step_one (t n : ℕ) (ht : 1 ≤ t) (hn : 373 * t + 84 ≤ 84 * n) :
    (QuditCrude.Bq 8 t n 2 : ℚ) ≤ rho8 t n 1 * QuditCrude.Bq 8 t n 1 := by
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
  have hf : 1 - 378 / 1492 ≤ fac6 8 t n 1 := by
    have hD : (0 : ℚ) < 2 * 8 * n - (2 * 8 + 6) * 1 + 6 := by nlinarith
    rw [fac6, sub_le_sub_iff_left]
    push_cast
    rw [div_le_div_iff₀ hD (by norm_num)]
    nlinarith
  have hA : (289 : ℚ) / 84 ≤ QuditCert.Aq t n 1 := by
    rw [QuditCert.Aq, div_le_div_iff₀ (by norm_num) (by push_cast; linarith)]
    push_cast; nlinarith
  have hθ : ∀ k, (if k = 0 then 0 else ell 8 (fun _ => 0) 1 (k - 1)) +
      ell 8 (fun _ => 0) 1 (k + 1) ≤ 2 / 7 := by
    intro k
    have e : ∀ r, ell 8 (fun _ => 0) 1 r = if r = 0 then 2 / 7 else 0 := fun r => by
      unfold ell Rlb
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · norm_num
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e, e]
    split_ifs <;> simp_all <;> norm_num
  have hg : Good8 (min 1 ((1 - 378 / 1492) ^ 2 * (5 / 3))) (289 / 84) (2 / 7) :=
    good8_of_goodB8 (by decide +kernel)
  refine step8 t n 1 (by omega) (by omega) (fun _ => 0) (fun _ => le_rfl) (fun r _ _ => ?_)
    _ _ _ _ hθ hg ?_ (rho8_le_one t n 1 hn (by omega)) hA
  · have : (r : ℚ) ≥ 0 := by positivity
    simp only [zero_mul]; push_cast; nlinarith
  · unfold rho8
    rw [ite_eq_left rfl]
    exact min_le_min le_rfl (by
      have h0 : (0 : ℚ) ≤ 1 - 378 / 1492 := by norm_num
      nlinarith [pow_le_pow_left₀ h0 hf 2])

/-! ### Region I: `t ≤ 30`, `2 ≤ s ≤ 2t − 1`, exact at `n₀(t)` -/

/-- Region I at `t = t' + 1`, `s = s' + 2`: with `μ = (2n₀ − 2t − s − 1)/(2t − s + 1)`, the
neighbour sums are at most `θ = thN/10⁴` and (*) holds at `n₀(t)`. -/
def chkI8 (t' : ℕ) : Bool :=
  (List.range (2 * t')).all fun s' =>
    let t := t' + 1
    let s := s' + 2
    let n := n0 t
    let P := thN 8 (2 * n - 2 * t - s - 1) (2 * t - s + 1) s
    thOK 8 (2 * n - 2 * t - s - 1) (2 * t - s + 1) s P (10 ^ 4) &&
      goodB8 (fac6 8 t n s ^ 2) (QuditCert.Aq t n s) ((P : ℚ) / 10 ^ 4)

theorem chkI8_0 : (List.range' 0 10).all chkI8 = true := by decide +kernel
theorem chkI8_1 : (List.range' 10 10).all chkI8 = true := by decide +kernel
theorem chkI8_2 : (List.range' 20 10).all chkI8 = true := by decide +kernel

theorem chkI8_all (t' : ℕ) (ht : t' < 30) : chkI8 t' = true := by
  have h : ∀ k < 3, (List.range' (10 * k) 10).all chkI8 = true := by
    intro k hk
    interval_cases k
    exacts [chkI8_0, chkI8_1, chkI8_2]
  exact List.all_eq_true.1 (h (t' / 10) (by omega)) t'
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)

/-- The step at `c = 8` for `t ≤ 30`, `s ≥ 2`. -/
theorem step_regionI (t n s : ℕ) (ht : 1 ≤ t) (htT : t ≤ 30) (hn : 373 * t + 84 ≤ 84 * n)
    (hs : 2 ≤ s) (hs2 : s + 1 ≤ 2 * t) :
    (QuditCrude.Bq 8 t n (s + 1) : ℚ) ≤ fac6 8 t n s ^ 2 * QuditCrude.Bq 8 t n s := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
  have h := chkI8_all t' (by omega)
  simp only [chkI8, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  obtain ⟨hth, hg⟩ := h s' (by omega)
  have hn0 := n0_spec (t' + 1)
  have hn0n := n0_le (t' + 1) n hn
  set m := n0 (t' + 1)
  set p := 2 * m - 2 * (t' + 1) - (s' + 2) - 1
  set q := 2 * (t' + 1) - (s' + 2) + 1
  have hq : 0 < q := by omega
  have hp : ((p : ℕ) : ℚ) = 2 * (m : ℚ) - 2 * ((t' + 1 : ℕ) : ℚ) - (s' + 2 : ℕ) - 1 := by
    simp only [p]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hq' : ((q : ℕ) : ℚ) = 2 * ((t' + 1 : ℕ) : ℚ) - (s' + 2 : ℕ) + 1 := by
    simp only [q]; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  refine step8 (t' + 1) n (s' + 2) hs2 (by omega) (fun _ => (p : ℚ) / q) (fun _ => by positivity)
    (fun r hr1 hr2 => ?_) _ _ _ _ (thOK_spec 8 p q _ _ _ (by norm_num) hq (by norm_num) hth)
    (good8_of_goodB8 hg) ?_ (pow_le_one₀ (fac8_nonneg _ n _ hn hs2) (fac8_le_one _ n _ hn
      (by omega))) (Aq_mono' _ _ n _ hn0n hs2)
  · have hq0 : (0 : ℚ) < q := by exact_mod_cast hq
    have hmn : (m : ℚ) ≤ n := by exact_mod_cast hn0n
    have hr : (r : ℚ) + 1 ≤ 2 * ((t' + 1 : ℕ) : ℚ) - (s' + 2 : ℕ) := by
      have h' : ((r + 1 : ℕ) : ℚ) ≤ ((2 * (t' + 1) - (s' + 2) : ℕ) : ℚ) := by exact_mod_cast hr2
      rw [Nat.cast_sub (by omega)] at h'; push_cast at h' ⊢; linarith
    have hp0 : (0 : ℚ) ≤ p := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hq0]
    rw [hp] at hp0 ⊢
    rw [hq']
    push_cast at hr hp0 ⊢
    nlinarith
  · exact pow_le_pow_left₀ (fac8_nonneg _ _ _ hn0 hs2) (fac8_mono _ _ n _ hn0 hn0n (by omega)) 2

/-! ### Region II: `t > 30`, `s ≥ 2`, 200 intervals of `x = s/t`, 25 cells of `y = r/s` -/

/-- The interval `[x₀, x₁] = [i/100, (i+1)/100]` of `x = s/t`. -/
def x0 (i : ℕ) : ℚ := i / 100
def x1 (i : ℕ) : ℚ := (i + 1) / 100
/-- Lower bounds on the interval: `fac`, `A`, and `μ = (14520 − 21i)/(4270 − 21i)`
(`= (K − x₀ + 1/30)/(2 − x₀ + 1/30)` with `K = 2·373/84 − 2 = 289/42`). -/
def fI (i : ℕ) : ℚ := 1 - 378 / (1492 - 462 * x1 i)
def AI (i : ℕ) : ℚ := (289 / 42 - x0 i) / (2 - x0 i)
def μIp (i : ℕ) : ℕ := 14520 - 21 * i
def μIq (i : ℕ) : ℕ := 4270 - 21 * i
def lo (i : ℕ) : ℕ := max 2 (3 * i / 10 + 1)
/-- The cell `k` of `y = r/s`, `[k/25, (k+1)/25]`, for `s ≥ 21`: a source `r` in it has
`(a − j)/(j + 1) ≥ (K − x₁(1 − y_a))/(2 − x₀(1 + y_a) + 1/30)` when that denominator is positive;
otherwise the cell has no source. -/
def μC (i k : ℕ) : ℚ :=
  if 0 < 2 - x0 i * (1 + k / 25) + 1 / 30 then
    (289 / 42 - x1 i * (1 - k / 25)) / (2 - x0 i * (1 + k / 25) + 1 / 30) else 1000
def μcell (i k : ℕ) : ℚ := max ((μIp i : ℚ) / μIq i) (μC i k)
/-- The lower bound on `R₁ + R₂` in the cell. -/
def Rcell (i k : ℕ) : ℚ :=
  7 / 2 * (1 - (k + 1) / 25) / ((k + 1) / 25 + 1 / 21) +
    16 / 7 * μcell i k * ((k / 25) / (1 - k / 25 + 1 / 21))
def lam (i : ℕ) : ℚ := ((List.range 25).map fun k => 1 / Rcell i k).foldl max 0
/-- `θ · 10⁴` on the interval. -/
def PI (i : ℕ) : ℕ :=
  max (((List.range' (lo i) (21 - lo i)).map fun s => thN 8 (μIp i) (μIq i) s).foldl max 0)
    ⌈2 * lam i * 10 ^ 4⌉₊

/-- Region II on the interval `i`. -/
def chkII8 (i : ℕ) : Bool :=
  decide (0 < 1492 - 462 * x1 i) && decide (0 ≤ fI i) &&
    (List.range 25).all (fun k => decide (0 < Rcell i k)) &&
    (List.range' (lo i) (21 - lo i)).all (fun s => thOK 8 (μIp i) (μIq i) s (PI i) (10 ^ 4)) &&
    goodB8 (fI i ^ 2) (AI i) ((PI i : ℚ) / 10 ^ 4)

theorem chkII8_0 : (List.range' 0 25).all chkII8 = true := by decide +kernel
theorem chkII8_1 : (List.range' 25 25).all chkII8 = true := by decide +kernel
theorem chkII8_2 : (List.range' 50 25).all chkII8 = true := by decide +kernel
theorem chkII8_3 : (List.range' 75 25).all chkII8 = true := by decide +kernel
theorem chkII8_4 : (List.range' 100 25).all chkII8 = true := by decide +kernel
theorem chkII8_5 : (List.range' 125 25).all chkII8 = true := by decide +kernel
theorem chkII8_6 : (List.range' 150 25).all chkII8 = true := by decide +kernel
theorem chkII8_7 : (List.range' 175 25).all chkII8 = true := by decide +kernel

theorem chkII8_all (i : ℕ) (hi : i < 200) : chkII8 i = true := by
  have h : ∀ k < 8, (List.range' (25 * k) 25).all chkII8 = true := by
    intro k hk
    interval_cases k
    exacts [chkII8_0, chkII8_1, chkII8_2, chkII8_3, chkII8_4, chkII8_5, chkII8_6, chkII8_7]
  exact List.all_eq_true.1 (h (i / 25) (by omega)) i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

theorem fI_le (i t n s : ℕ) (hn : 373 * t + 84 ≤ 84 * n) (hs2 : s + 1 ≤ 2 * t)
    (hD : 0 < 1492 - 462 * x1 i) (hx1 : (s : ℚ) ≤ x1 i * t) : fI i ≤ fac6 8 t n s := by
  have hD0 := den8_pos t n s hn (by omega)
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  rw [fI, fac6, sub_le_sub_iff_left]
  push_cast at hD0 ⊢
  rw [div_le_div_iff₀ hD0 hD]
  nlinarith

theorem AI_le (i t n s : ℕ) (hn : 373 * t + 84 ≤ 84 * n) (hs2 : s + 1 ≤ 2 * t)
    (hx0 : x0 i * t ≤ s) (hx02 : x0 i < 2) : AI i ≤ QuditCert.Aq t n s := by
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  have h2 : 289 / 42 * (t : ℚ) - s + 1 ≤ 2 * n - 2 * t - s - 1 := by linarith
  rw [AI, QuditCert.Aq, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℚ) ≤ 2 - x0 i)]

/-- `μI ≤ (a − j)/(j + 1)` for `t ≥ 30` and `x₀ t ≤ s`, in cross-multiplied form. -/
theorem μI_le (i t n s : ℕ) (hi : i < 200) (ht : 30 ≤ t) (hn : 373 * t + 84 ≤ 84 * n)
    (hx0 : x0 i * t ≤ s) (r : ℕ) (hr : r + 1 ≤ 2 * t - s) :
    (μIp i : ℚ) / μIq i * (2 * t - s + 1 - r) ≤ 2 * n - 2 * t - s - 1 + r := by
  have hq : (0 : ℚ) < μIq i := by unfold μIq; exact_mod_cast (by omega : 0 < 4270 - 21 * i)
  have ep : (μIp i : ℚ) = 14520 - 21 * i := by
    unfold μIp; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have eq : (μIq i : ℚ) = 4270 - 21 * i := by
    unfold μIq; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hr' : (r : ℚ) + 1 ≤ 2 * t - s := by
    have h' : ((r + 1 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hr
    rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
  have ht' : (30 : ℚ) ≤ t := by exact_mod_cast ht
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  have hx : (i : ℚ) * t ≤ 100 * s := by rw [x0] at hx0; linarith
  have hi' : (i : ℚ) ≤ 199 := by exact_mod_cast (by omega : i ≤ 199)
  have hr0 : (0 : ℚ) ≤ r := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hq, ep, eq]
  nlinarith

/-- The cell bound on the load: `Rlb ≥ Rcell` for `r < s`, `s ≥ 21`, `r` in cell `k`. -/
theorem Rcell_le (i s r k : ℕ) (hs : 21 ≤ s) (hr : r < s) (hk : k * s ≤ r * 25)
    (hk1 : r * 25 < (k + 1) * s) (μ : ℚ) (hμ : μcell i k ≤ μ) (hμ0 : 0 ≤ μcell i k) :
    Rcell i k ≤ Rlb 8 μ s r := by
  have hs' : (21 : ℚ) ≤ s := by exact_mod_cast hs
  have hr' : (r : ℚ) + 1 ≤ s := by exact_mod_cast hr
  have hk' : (k : ℚ) * s ≤ r * 25 := by exact_mod_cast hk
  have hk1' : (r : ℚ) * 25 < (k + 1) * s := by exact_mod_cast hk1
  have hkle : (k : ℚ) + 1 ≤ 25 := by
    have : k < 25 := by
      by_contra h; push Not at h
      have : 25 * s ≤ k * s := Nat.mul_le_mul_right s h
      omega
    exact_mod_cast this
  have hk0 : (0 : ℚ) ≤ k := by positivity
  rw [Rcell, Rlb]
  push_cast
  apply add_le_add
  · have e : ((s : ℚ) - r) * (8 - 1) / (2 * (r + 1)) = 7 / 2 * (((s : ℚ) - r) / (r + 1)) := by
      field_simp; ring
    rw [e, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℚ) ≤ 7 / 2)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have hya : (k : ℚ) / 25 / (1 - k / 25 + 1 / 21) ≤ r / (s - r + 1) := by
      rw [div_div, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    have e : 2 * (r : ℚ) * 8 * μ / ((8 - 1) * (s - r + 1)) = 16 / 7 * μ * (r / (s - r + 1)) := by
      field_simp; ring
    rw [e]
    have hy0 : (0 : ℚ) ≤ (k : ℚ) / 25 / (1 - k / 25 + 1 / 21) := div_nonneg (by positivity)
      (by nlinarith)
    calc 16 / 7 * μcell i k * ((k : ℚ) / 25 / (1 - k / 25 + 1 / 21))
        ≤ 16 / 7 * μ * ((k : ℚ) / 25 / (1 - k / 25 + 1 / 21)) := by gcongr
      _ ≤ 16 / 7 * μ * (r / (s - r + 1)) := by
        gcongr
        linarith

/-- The cell bound on `μ`: a source `r` in cell `k` has `(a − j)/(j + 1) ≥ μC`. -/
theorem μC_le (i t n s r k : ℕ) (ht : 30 ≤ t) (hn : 373 * t + 84 ≤ 84 * n) (hs2 : s + 1 ≤ 2 * t)
    (hx0 : x0 i * t ≤ s) (hx1 : (s : ℚ) ≤ x1 i * t) (hr : r + 1 ≤ 2 * t - s) (hrs : r < s)
    (hk : k * s ≤ r * 25) :
    μC i k * (2 * t - s + 1 - r) ≤ 2 * n - 2 * t - s - 1 + r := by
  unfold μC
  have hk25 : k < 25 := by
    by_contra h; push Not at h
    have : 25 * s ≤ k * s := Nat.mul_le_mul_right s h
    omega
  have hy1 : (k : ℚ) / 25 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hk25.le
  have ht' : (30 : ℚ) ≤ t := by exact_mod_cast ht
  have hn' : (373 * t + 84 : ℚ) ≤ 84 * n := by exact_mod_cast hn
  have hr' : (r : ℚ) + 1 ≤ 2 * t - s := by
    have h' : ((r + 1 : ℕ) : ℚ) ≤ ((2 * t - s : ℕ) : ℚ) := by exact_mod_cast hr
    rw [Nat.cast_sub (by omega)] at h'; push_cast at h'; linarith
  have hk' : (k : ℚ) / 25 * s ≤ r := by
    have : (k : ℚ) * s ≤ r * 25 := by exact_mod_cast hk
    linarith
  have hx00 : 0 ≤ x0 i := by unfold x0; positivity
  set ya : ℚ := k / 25
  have hya : 0 ≤ ya := by positivity
  have hF : 2 * (t : ℚ) - s + 1 - r ≤ t * (2 - x0 i * (1 + ya) + 1 / 30) := by
    nlinarith [mul_le_mul_of_nonneg_left hx0 hya]
  have hR : 289 / 42 * (t : ℚ) - s + 1 + r ≤ 2 * n - 2 * t - s - 1 + r := by linarith
  split_ifs with hden
  · rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hF0 : (0 : ℚ) < 2 * t - s + 1 - r := by linarith
    rcases le_or_gt 0 (289 / 42 - x1 i * (1 - ya)) with h6 | h6
    · have h1 : (289 / 42 - x1 i * (1 - ya)) * (2 * t - s + 1 - r) ≤
          (289 / 42 - x1 i * (1 - ya)) * (t * (2 - x0 i * (1 + ya) + 1 / 30)) :=
        mul_le_mul_of_nonneg_left hF h6
      have h2 : (289 / 42 - x1 i * (1 - ya)) * t ≤ 289 / 42 * t - s * (1 - ya) := by
        nlinarith [mul_le_mul_of_nonneg_right hx1 (by linarith : (0 : ℚ) ≤ 1 - ya)]
      have h3 : (289 / 42 * (t : ℚ) - s * (1 - ya)) ≤ 2 * n - 2 * t - s - 1 + r := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2 hden.le, mul_le_mul_of_nonneg_right h3 hden.le]
    · have : (0 : ℚ) ≤ 2 * n - 2 * t - s - 1 + r := by linarith
      nlinarith [mul_nonneg this hden.le]
  · exfalso
    push Not at hden
    have : (t : ℚ) * (2 - x0 i * (1 + ya) + 1 / 30) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hden
    linarith

/-- The step at `c = 8` for `t > 30`, `s ≥ 2`. -/
theorem step_regionII (t n s : ℕ) (ht : 30 < t) (hn : 373 * t + 84 ≤ 84 * n) (hs : 2 ≤ s)
    (hs2 : s + 1 ≤ 2 * t) :
    (QuditCrude.Bq 8 t n (s + 1) : ℚ) ≤ fac6 8 t n s ^ 2 * QuditCrude.Bq 8 t n s := by
  have ht0 : 0 < t := by omega
  set i := s * 100 / t with hidef
  have hiN : i < 200 := by rw [hidef, Nat.div_lt_iff_lt_mul ht0]; omega
  have hmod := Nat.div_add_mod (s * 100) t
  have hlt := Nat.mod_lt (s * 100) ht0
  rw [← hidef] at hmod
  have hx0' : ((t * i : ℕ) : ℚ) ≤ s * 100 := by exact_mod_cast (by omega : t * i ≤ s * 100)
  have hx1' : ((s * 100 : ℕ) : ℚ) ≤ (t * (i + 1) : ℕ) := by exact_mod_cast (by nlinarith)
  push_cast at hx0' hx1'
  have hx0 : x0 i * t ≤ s := by rw [x0]; nlinarith
  have hx1 : (s : ℚ) ≤ x1 i * t := by rw [x1]; nlinarith
  have hst : (s : ℚ) + 1 ≤ 2 * t := by exact_mod_cast hs2
  have ht' : (31 : ℚ) ≤ t := by exact_mod_cast ht
  have hx02 : x0 i < 2 := by nlinarith
  have hc := chkII8_all i hiN
  simp only [chkII8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_range'_1] at hc
  obtain ⟨⟨⟨⟨hD, hf0⟩, hR⟩, hth⟩, hg⟩ := hc
  have hfac := fI_le i t n s hn hs2 hD hx1
  have hρ : fI i ^ 2 ≤ fac6 8 t n s ^ 2 := pow_le_pow_left₀ hf0 hfac 2
  have hρ1 : fac6 8 t n s ^ 2 ≤ 1 :=
    pow_le_one₀ (fac8_nonneg t n s hn hs2) (fac8_le_one t n s hn (by omega))
  have hA := AI_le i t n s hn hs2 hx0 hx02
  have hq : 0 < μIq i := by unfold μIq; omega
  have hμI0 : (0 : ℚ) ≤ (μIp i : ℚ) / μIq i := by positivity
  rcases Nat.lt_or_ge s 21 with hs21 | hs21
  · -- small `s`: exact neighbour sums with the uniform `μ`
    have hlo : lo i ≤ s := by
      refine max_le hs (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by norm_num)).2 ?_))
      have hs' : (2 : ℚ) ≤ s := by exact_mod_cast hs
      have : (3 * i : ℚ) * t < 10 * s * t := by
        nlinarith [mul_le_mul_of_nonneg_left ht' (by positivity : (0 : ℚ) ≤ s)]
      have : (3 * i : ℚ) < 10 * s := lt_of_mul_lt_mul_right this (by positivity)
      have : 3 * i < 10 * s := by exact_mod_cast this
      omega
    have h1 := hth s ⟨hlo, by omega⟩
    exact step8 t n s hs2 (by omega) _ (fun _ => hμI0)
      (fun r _ hr2 => μI_le i t n s hiN (by omega) hn hx0 r hr2) _ _ _ _
      (thOK_spec 8 _ _ _ _ _ (by norm_num) hq (by norm_num) h1) (good8_of_goodB8 hg) hρ hρ1 hA
  · -- large `s`: the cells
    set μ : ℕ → ℚ := fun r => μcell i (r * 25 / s)
    have hμ0 : ∀ r, 0 ≤ μ r := fun r => hμI0.trans (le_max_left _ _)
    refine step8 t n s hs2 (by omega) μ hμ0 (fun r hr1 hr2 => ?_) _ _ _ _ (fun k => ?_)
      (good8_of_goodB8 hg) hρ hρ1 hA
    · simp only [μ, μcell]
      rcases le_total ((μIp i : ℚ) / μIq i) (μC i (r * 25 / s)) with h | h
      · rw [max_eq_right h]
        exact μC_le i t n s r _ (by omega) hn hs2 hx0 hx1 hr2 (by omega)
          (Nat.div_mul_le_self _ _)
      · rw [max_eq_left h]
        exact μI_le i t n s hiN (by omega) hn hx0 r hr2
    · have hl : ∀ r, ell 8 μ s r ≤ lam i := by
        intro r
        unfold ell
        split_ifs with hr
        · have hkr : r * 25 / s < 25 := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
          have hRc := hR _ hkr
          have hle := Rcell_le i s r (r * 25 / s) hs21 hr (Nat.div_mul_le_self _ _)
            (by have := Nat.lt_div_mul_add (a := r * 25) (show 0 < s by omega); linarith)
            (μ r) le_rfl (hμ0 r)
          calc 1 / Rlb 8 (μ r) s r ≤ 1 / Rcell i (r * 25 / s) :=
                one_div_le_one_div_of_le hRc hle
            _ ≤ lam i := le_foldl_max _ _ _ (Or.inl (List.mem_map.2 ⟨_, List.mem_range.2 hkr, rfl⟩))
        · exact le_foldl_max _ _ _ (Or.inr le_rfl)
      have h2 : 2 * lam i ≤ (PI i : ℚ) / 10 ^ 4 := by
        rw [le_div_iff₀ (by norm_num)]
        have := Nat.le_ceil (2 * lam i * 10 ^ 4)
        have h' : (⌈2 * lam i * 10 ^ 4⌉₊ : ℚ) ≤ PI i := by exact_mod_cast le_max_right _ _
        linarith
      have : (if k = 0 then 0 else ell 8 μ s (k - 1)) ≤ lam i := by
        split_ifs
        · exact le_foldl_max _ _ _ (Or.inr le_rfl)
        · exact hl _
      linarith [hl (k + 1)]

/-! ### The crude inequality at `c = 8` on the long range -/

/-- **The crude inequality at `c = 8`** (`d = 3`) on the long range: `V_t(n) B_8(t, n, s) ≤ L_t(s)²`
for `t ≥ 1`, `373t + 84 ≤ 84n` and `1 ≤ s ≤ 2t`. -/
theorem crude (t n : ℕ) (ht : 1 ≤ t) (hn : 373 * t + 84 ≤ 84 * n) (s : ℕ) (hs : 1 ≤ s)
    (hs2 : s ≤ 2 * t) :
    vol 8 t n * QuditCrude.Bq 8 t n s ≤ (QuditLloyd.lloyd 8 t n s : ℚ) ^ 2 := by
  have hn4 : 4 * t + 1 ≤ n := by omega
  have hbase := vol_mul_Bq_one_le 8 t n (by norm_num) ht hn4 (3 / 5) (by
    have hn' : (4 : ℚ) * t + 1 ≤ n := by exact_mod_cast hn4
    have ht' : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have h1 : 9 * (n : ℚ) * t ≤ 4 * (n - t) ^ 2 := by nlinarith
    push_cast
    nlinarith)
  refine crude_of_factors_gamma 8 t n (by norm_num) (3 / 5) (by norm_num) (by norm_num) hbase
    (fac6 8 t n) (fun s _ hs2 => fac8_nonneg t n s hn hs2)
    (fun s hs hs2 => lloyd_succ_ge8 t n s ht hn hs hs2) ?_ (fun s hs hs2 => ?_) (by omega) s hs hs2
  · have h := step_one t n ht hn
    have hB : (0 : ℚ) ≤ QuditCrude.Bq 8 t n 1 := by positivity
    have hr : rho8 t n 1 ≤ fac6 8 t n 1 ^ 2 * (5 / 3) := by
      unfold rho8; rw [ite_eq_left rfl]; exact min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hr hB]
  · rcases le_or_gt t 30 with htT | htT
    · exact step_regionI t n s ht htT hn hs hs2
    · exact step_regionII t n s htT hn hs hs2

end QuditLong

namespace QCode

open Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod 3))

/-- **The qutrit quantum Hamming bound for long codes** (the range `84(n − 1) ≥ 373t` of
Zhang–Chen, arXiv:2606.22538v2, eq. (8)): every qutrit code `((n, K, 2t+1))₃` with `K ≥ 2` and
`84(n − 1) ≥ 373t` has `K V_t(n) ≤ 3ⁿ`, `V_t(n) = ∑_{j ≤ t} 8^j C(n, j)`
(`QCode.quditVolume 3`). Degenerate codes are included. Only this range of lengths is covered;
the short range is `QCode.quditHammingBound_three_short`. The proof is the crude route of
`Cert4.lean` at `c = 8` (`QuditLong.crude`), not Zhang–Chen's own argument. -/
theorem quditHammingBound_three_long (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q (2 * t + 1))
    (hn : 373 * t ≤ 84 * (Fintype.card ι - 1)) :
    finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h := Submodule.finrank_le Q
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card] at h
    simpa [quditVolume] using h
  have hQ : Q ≠ ⊥ := by
    rintro rfl; simp at hK
  have hn' : 373 * t + 84 ≤ 84 * Fintype.card ι := by omega
  refine Q.quditHammingBound_of_crude t hQ hd fun s hs hs2 _ => ?_
  have h := QuditLong.crude t (Fintype.card ι) ht hn' s hs hs2
  have hv : (quditVolume 3 t (Fintype.card ι) : ℚ) = QuditChain.vol 8 t (Fintype.card ι) := by
    simp only [quditVolume, QuditChain.vol]; push_cast; rfl
  rw [← hv] at h
  exact_mod_cast h

end QCode
