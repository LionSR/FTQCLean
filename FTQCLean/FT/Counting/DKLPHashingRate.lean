/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HashingBound
import FTQCLean.Crypto.BB84Classical
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The CSS rate `1 - 2 H₂(p)` and its zero `p = 0.1100`

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §4.6 (toric.tex lines 685–692): "If
`X` errors and `Z` errors each occur with probability `p`, then it is known that CSS codes exist
with asymptotic rate `R = 1 - 2 H₂(p)` such that error recovery will succeed with probability
arbitrarily close to one. This rate hits zero when `p` has the value `p_c = .1100`."

## Main statements

* `DKLPHashing.xzDist`: the single-qubit law of independent `X` and `Z` flips, each of
  probability `p`; `DKLPHashing.entropy_xzDist`: its entropy is `2 h(p)`.
* `DKLPHashing.exists_cssCode_failure_le`: **finite length.** For check sets `R_X`, `R_Z`, some
  CSS code of the random ensemble of `BB84.cssCode` corrects (by typical-set decoding of each
  syndrome) all but a probability `2 n p (1 - p) / (t + 1 - p n)² + V(n, t) (2^{-|R_Z|} +
  2^{-|R_X|})` of the errors.
* `DKLPHashing.css_rate`: **the CSS rate** (DKLP §4.6): for `p ≤ 1/2`, every rate `R ≥ 0` with
  `R < 1 - 2 H₂(p)` and every `ε > 0`, for all large `n` some `[[n, k ≥ R n]]` CSS code recovers
  from independent `X` and `Z` flips of probability `p` with probability at least `1 - ε`.
* `DKLPHashing.stabilizer_rate`: the same rate for maximum-likelihood decoding of stabilizer
  codes, from `StabCode.hashing_bound`.
* `DKLPHashing.two_binEntropy_lt_log_two`, `DKLPHashing.log_two_lt_two_binEntropy`: **the zero.**
  `1 - 2 H₂(p) > 0` for `0 ≤ p ≤ 0.1100` and `< 0` for `0.1101 ≤ p ≤ 1/2`, so the rate vanishes
  at a point of `(0.1100, 0.1101)` (numerically `0.11003`), the printed `.1100`.

**Local fix (range of `p`):** the source leaves `p ≤ 1/2` implicit (for `p > 1/2` the rate
`1 - 2 H₂(p)` is positive again but typical-set decoding is meaningless); the hypothesis is
stated. Documented in `docs/paper-gaps/dklp_hashing_rate.tex`.
-/

open Finset

namespace DKLPHashing

/-- One bit flipped with probability `p` (DKLP §4.1, the independent `X` or `Z` flip). -/
noncomputable def bitDist (p : ℝ) (b : F2) : ℝ :=
  if b = 0 then 1 - p else p

/-- Independent `X` and `Z` flips, each with probability `p` (DKLP §4.1 and §4.6): the class
`(x, z)` has probability `P(x) P(z)`. -/
noncomputable def xzDist (p : ℝ) (a : F2 × F2) : ℝ :=
  bitDist p a.1 * bitDist p a.2

private theorem one_ne_zero_F2 : (1 : F2) ≠ 0 := by decide

/-- The law `xzDist p` sums to one (DKLP §4.6). -/
theorem sum_xzDist (p : ℝ) : ∑ a, xzDist p a = 1 := by
  simp only [xzDist, bitDist, Fintype.sum_prod_type, StabCode.sum_F2, one_ne_zero_F2,
    ↓reduceIte]
  ring

/-- The law `xzDist p` is nonnegative for `0 ≤ p ≤ 1` (DKLP §4.6). -/
theorem xzDist_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : F2 × F2) : 0 ≤ xzDist p a := by
  unfold xzDist bitDist
  split_ifs <;> nlinarith

/-- **The entropy of independent `X` and `Z` flips is `2 h(p)`** (DKLP §4.6, the `2 H₂(p)` of
the rate, in natural units). -/
theorem entropy_xzDist (p : ℝ) : IIDProb.entropy (xzDist p) = 2 * Real.binEntropy p := by
  simp only [IIDProb.entropy, xzDist, bitDist, Fintype.sum_prod_type, StabCode.sum_F2,
    one_ne_zero_F2, ↓reduceIte, Real.negMulLog_mul]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- **The rate `1 - 2 H₂(p)` for stabilizer codes** (DKLP §4.6, via the hashing bound
`StabCode.hashing_bound`): every `R ≥ 0` with `R log 2 + 2 h(p) < log 2` is achieved under
maximum-likelihood decoding. This is a stabilizer-code statement; the CSS statement is
`DKLPHashing.css_rate`. -/
theorem stabilizer_rate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy p < Real.log 2) :
    StabCode.IsAchievableRate (xzDist p) R := fun _ hε =>
  StabCode.hashing_bound (xzDist_nonneg hp0 hp1) (sum_xzDist p) hR0
    (by rwa [entropy_xzDist]) hε

/-! ### Atypical errors -/

section Atypical

variable {G : Type} [Fintype G] [DecidableEq G]

/-- **Chebyshev for one kind of flip.** Under `xzDist p`, the probability that a selected
coordinate (`X` or `Z` part) of the error has weight more than `t` is at most
`n p (1 - p) / (t + 1 - p n)²` when `p n < t + 1` (DKLP §4.6). -/
theorem sum_weight_gt_le (sel : F2 × F2 → F2) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : ∑ a, xzDist p a * (((sel a).val : ℝ) - p) = 0)
    (hvar : ∑ a, xzDist p a * (((sel a).val : ℝ) - p) ^ 2 = p * (1 - p)) {t : ℕ}
    (ht : p * Fintype.card G < t + 1) :
    ∑ f : G → F2 × F2,
        (if t < hammingNorm (fun i => sel (f i)) then ∏ i, xzDist p (f i) else 0) ≤
      Fintype.card G * (p * (1 - p)) / (t + 1 - p * Fintype.card G) ^ 2 := by
  set τ : ℝ := t + 1 - p * Fintype.card G with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have h := IIDProb.sum_filter_le_abs_sum_le (ι := G) (xzDist p)
    (fun a => ((sel a).val : ℝ) - p) (xzDist_nonneg hp0 hp1) (sum_xzDist p) hmean hτ0
  rw [hvar] at h
  rw [← sum_filter]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun f hf => ?_) fun f _ _ =>
    prod_nonneg fun i _ => xzDist_nonneg hp0 hp1 _) h
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  have hw : ((t + 1 : ℕ) : ℝ) ≤ hammingNorm (fun i => sel (f i)) := by exact_mod_cast hf
  have hw' : (hammingNorm (fun i => sel (f i)) : ℝ) = ∑ i, ((sel (f i)).val : ℝ) :=
    BB84.card_ne_zero_eq_sum _
  have hs : ∑ i, (((sel (f i)).val : ℝ) - p) =
      ∑ i, ((sel (f i)).val : ℝ) - p * Fintype.card G := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_comm]
  refine le_trans ?_ (le_abs_self _)
  rw [hs, ← hw']
  push_cast at hw
  linarith

/-- **Atypical errors are rare** (DKLP §4.6): under independent `X` and `Z` flips of
probability `p`, the errors with more than `t` flips of either kind have probability at most
`2 n p (1 - p) / (t + 1 - p n)²` when `p n < t + 1`. -/
theorem sum_not_isTypical_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t : ℕ}
    (ht : p * Fintype.card G < t + 1) :
    ∑ v : Symp G F2, (if BB84.IsTypical t v then 0 else StabCode.iidPauli (xzDist p) v) ≤
      2 * (Fintype.card G * (p * (1 - p)) / (t + 1 - p * Fintype.card G) ^ 2) := by
  have hX := sum_weight_gt_le (G := G) Prod.fst hp0 hp1
    (by simp only [xzDist, bitDist, Fintype.sum_prod_type, StabCode.sum_F2, one_ne_zero_F2,
      ↓reduceIte, ZMod.val_zero, ZMod.val_one]; push_cast; ring)
    (by simp only [xzDist, bitDist, Fintype.sum_prod_type, StabCode.sum_F2, one_ne_zero_F2,
      ↓reduceIte, ZMod.val_zero, ZMod.val_one]; push_cast; ring) ht
  have hZ := sum_weight_gt_le (G := G) Prod.snd hp0 hp1
    (by simp only [xzDist, bitDist, Fintype.sum_prod_type, StabCode.sum_F2, one_ne_zero_F2,
      ↓reduceIte, ZMod.val_zero, ZMod.val_one]; push_cast; ring)
    (by simp only [xzDist, bitDist, Fintype.sum_prod_type, StabCode.sum_F2, one_ne_zero_F2,
      ↓reduceIte, ZMod.val_zero, ZMod.val_one]; push_cast; ring) ht
  rw [← Equiv.sum_comp StabCode.sympEquivPi.symm] at ⊢
  rw [two_mul]
  refine le_trans ?_ (add_le_add hX hZ)
  rw [← sum_add_distrib]
  refine sum_le_sum fun f _ => ?_
  have hP : StabCode.iidPauli (xzDist p) (StabCode.sympEquivPi.symm f) = ∏ i, xzDist p (f i) := by
    rw [StabCode.iidPauli_eq, Equiv.apply_symm_apply]
  have hx : Symp.x (StabCode.sympEquivPi.symm f) = fun i => (f i).1 := rfl
  have hz : Symp.z (StabCode.sympEquivPi.symm f) = fun i => (f i).2 := rfl
  have h0 : 0 ≤ ∏ i, xzDist p (f i) := prod_nonneg fun i _ => xzDist_nonneg hp0 hp1 _
  simp only [BB84.IsTypical, hx, hz, hP]
  split_ifs with h1 h2 h3 <;> first | positivity | (exfalso; omega) | linarith

end Atypical

/-! ### The random CSS code -/

section Code

variable {G : Type} [Fintype G] [DecidableEq G]

open Classical in
/-- **Some code of the random CSS ensemble is good on average** (DKLP §4.6, with the random
CSS codes of `BB84.cssCode`). For every law `P` of the errors and every threshold `t`, some
code fails (typical-set decoding of the two syndromes does not recover the error) with
probability at most `P(atypical) + V(n, t) (2^{-|R_Z|} + 2^{-|R_X|})`. -/
theorem exists_code_failure_le (RX RZ : Finset G) (t : ℕ) (P : Symp G F2 → ℝ)
    (hP : ∀ v, 0 ≤ P v) (hP1 : ∑ v, P v = 1) :
    ∃ M : (Matrix G G F2)ˣ,
      ∑ v, (if BB84.Decodes M RX RZ t v then 0 else P v) ≤
        ∑ v, (if BB84.IsTypical t v then 0 else P v) +
          hammingBallCard 2 (Fintype.card G) t *
            (((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹) := by
  set c : ℝ := ((Fintype.card (Matrix G G F2)ˣ : ℕ) : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  set κ : ℝ := ((2 : ℝ) ^ #RZ)⁻¹ + ((2 : ℝ) ^ #RX)⁻¹
  set V : ℝ := ((hammingBallCard 2 (Fintype.card G) t : ℕ) : ℝ)
  set A : ℝ := ∑ v, (if BB84.IsTypical t v then 0 else P v)
  have hsum : ∑ M : (Matrix G G F2)ˣ,
      ∑ v, (if BB84.Decodes M RX RZ t v then 0 else P v) ≤
        ∑ _M : (Matrix G G F2)ˣ, (A + V * κ) := by
    rw [sum_comm, sum_const, card_univ, nsmul_eq_mul, ← hc]
    have hv : ∀ v, ∑ M : (Matrix G G F2)ˣ, (if BB84.Decodes M RX RZ t v then 0 else P v) ≤
        (if BB84.IsTypical t v then P v * (V * c * κ) else c * P v) := by
      intro v
      have he : ∑ M : (Matrix G G F2)ˣ, (if BB84.Decodes M RX RZ t v then 0 else P v) =
          (#{M : (Matrix G G F2)ˣ | ¬ BB84.Decodes M RX RZ t v} : ℝ) * P v := by
        rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
      rw [he]
      split_ifs with htyp
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (BB84.card_not_decodes_le RX RZ htyp) (hP v)
      · refine mul_le_mul_of_nonneg_right ?_ (hP v)
        rw [hc]
        exact_mod_cast card_le_univ _
    calc ∑ v, ∑ M : (Matrix G G F2)ˣ, (if BB84.Decodes M RX RZ t v then 0 else P v)
        ≤ ∑ v, (if BB84.IsTypical t v then P v * (V * c * κ) else c * P v) :=
          sum_le_sum fun v _ => hv v
      _ ≤ ∑ v, (P v * (V * c * κ) + c * (if BB84.IsTypical t v then 0 else P v)) := by
          refine sum_le_sum fun v _ => ?_
          have : 0 ≤ P v * (V * c * κ) := mul_nonneg (hP v) (by positivity)
          split_ifs <;> nlinarith [hP v]
      _ = c * (A + V * κ) := by
          rw [sum_add_distrib, ← sum_mul, hP1, ← mul_sum]
          ring
  obtain ⟨M, -, hM⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨M, hM⟩

end Code

/-! ### The rate -/

open Classical in
/-- **CSS codes achieve the rate `1 - 2 H₂(p)`** (DKLP §4.6, toric.tex lines 685–689; the
random-coding argument of Calderbank–Shor and Steane). Let `0 ≤ p ≤ 1/2` and `R ≥ 0` with
`R < 1 - 2 H₂(p)`, written `R log 2 + 2 h(p) < log 2` in natural units. For every `ε > 0` and
all large `n` there are a CSS code `[[n, k]]` with `k ≥ R n` and a decoding threshold `t` such
that, when `X` and `Z` errors each occur independently with probability `p` on every qubit,
typical-set decoding of the two syndromes recovers the error exactly with probability at least
`1 - ε`. -/
theorem css_rate {p R : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (hR0 : 0 ≤ R)
    (hR : R * Real.log 2 + 2 * Real.binEntropy p < Real.log 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N)) (h : Disjoint RX RZ)
      (M : (Matrix (Fin N) (Fin N) F2)ˣ),
        R * N ≤ (BB84.cssCode M RX RZ h).toStabCode.numLogical ∧
        ∑ v, (if BB84.Decodes M RX RZ t v then 0 else StabCode.iidPauli (xzDist p) v) ≤ ε := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev : ∀ᶠ x in nhds p, R * Real.log 2 + 2 * Real.binEntropy x < Real.log 2 :=
    ((Real.binEntropy_continuous.const_smul (2 : ℝ)).const_add (R * Real.log 2)
      |>.tendsto p).eventually (gt_mem_nhds (by simpa using hR))
  obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff.1 hev
  have hp2 : p < 1 / 2 := by
    by_contra hcon
    have hp' : p = 1 / 2 := le_antisymm hp (not_lt.1 hcon)
    rw [hp', show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv] at hR
    nlinarith
  set γ : ℝ := min (ρ / 2) (1 / 2 - p) with hγdef
  have hγ0 : 0 < γ := lt_min (by linarith) (by linarith)
  have hγ1 : p + γ ≤ 1 / 2 := by linarith [min_le_right (ρ / 2) (1 / 2 - p)]
  have hγR : R * Real.log 2 + 2 * Real.binEntropy (p + γ) < Real.log 2 := by
    refine hρev ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hγ0]
    linarith [min_le_left (ρ / 2) (1 / 2 - p)]
  set D : ℝ := Real.log 2 - R * Real.log 2 - 2 * Real.binEntropy (p + γ) with hDdef
  have hD : 0 < D := by linarith
  have hR1 : R < 1 := by
    have := Real.binEntropy_nonneg hp0 (by linarith : p ≤ 1)
    nlinarith
  have hlim : Filter.Tendsto (fun N : ℕ => 2 * (γ ^ 2)⁻¹ * (N : ℝ)⁻¹ +
      4 * Real.exp (-(D / 2 * N))) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * (γ ^ 2)⁻¹)
    have h2 := (BB84.tendsto_exp_neg_mul (c := D / 2) (by positivity)).const_mul 4
    simpa using h1.add h2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 ε hε)
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set t := ⌊(p + γ) * N⌋₊
  set r := ⌊(1 - R) * N / 2⌋₊
  have hr : (r : ℝ) ≤ (1 - R) * N / 2 := Nat.floor_le (by nlinarith)
  have hr' : (1 - R) * N / 2 < r + 1 := Nat.lt_floor_add_one _
  have h2r : 2 * r ≤ N := by
    have : (2 * r : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  obtain ⟨RX, RZ, hdisj, hRX, hRZ⟩ := BB84.exists_disjoint_card h2r
  have ht : (t : ℝ) ≤ (p + γ) * N := Nat.floor_le (by positivity)
  have ht' : (p + γ) * N < t + 1 := Nat.lt_floor_add_one _
  have h2t : 2 * t ≤ N := by
    have : (2 * t : ℝ) ≤ N := by nlinarith
    exact_mod_cast this
  obtain ⟨M, hM⟩ := exists_code_failure_le RX RZ t (StabCode.iidPauli (xzDist p))
    (StabCode.iidPauli_nonneg (xzDist_nonneg hp0 (by linarith))) (StabCode.sum_iidPauli
      (sum_xzDist p))
  refine ⟨t, RX, RZ, hdisj, M, ?_, ?_⟩
  · have hk := BB84.numLogical_cssCode_add_le M hdisj
    rw [Fintype.card_fin, hRX, hRZ] at hk
    have hk' : (N : ℝ) ≤ (BB84.cssCode M RX RZ hdisj).toStabCode.numLogical + r + r := by
      exact_mod_cast hk
    nlinarith
  refine hM.trans (le_trans ?_ (hN₁ N (le_of_max_le_left hN)).le)
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by rw [Fintype.card_fin]
  have hτ : γ * N < t + 1 - p * N := by linarith
  have hA := sum_not_isTypical_le (G := Fin N) hp0 (by linarith) (t := t)
    (by rw [hcard]; nlinarith)
  rw [hcard] at hA
  have hA' : 2 * (N * (p * (1 - p)) / (t + 1 - p * N) ^ 2) ≤ 2 * (γ ^ 2)⁻¹ * (N : ℝ)⁻¹ := by
    have hpp : p * (1 - p) ≤ 1 := by nlinarith
    have hγN : 0 < γ * N := by positivity
    have hsq : (γ * N) ^ 2 ≤ (t + 1 - p * N) ^ 2 := pow_le_pow_left₀ hγN.le hτ.le 2
    rw [show 2 * (γ ^ 2)⁻¹ * (N : ℝ)⁻¹ = 2 * (N * 1 / (γ * N) ^ 2) by field_simp]
    gcongr
  -- the coding term
  rw [Fintype.card_fin, hRX, hRZ]
  have hV : (hammingBallCard 2 N t : ℝ) ≤ Real.exp (N * Real.binEntropy (p + γ)) := by
    refine (BB84.hammingBallCard_two_le h2t).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    have htN : (t : ℝ) / N ≤ p + γ := by rw [div_le_iff₀ hNr]; exact ht
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨by positivity, htN.trans (by linarith)⟩
      ⟨by linarith, by linarith⟩ htN
  have h2pow : ((2 : ℝ) ^ r)⁻¹ = Real.exp (-(r * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hterm2 : (hammingBallCard 2 N t : ℝ) * (((2 : ℝ) ^ r)⁻¹ + ((2 : ℝ) ^ r)⁻¹) ≤
      4 * Real.exp (-(D / 2 * N)) := by
    rw [← two_mul, h2pow]
    calc (hammingBallCard 2 N t : ℝ) * (2 * Real.exp (-(r * Real.log 2)))
        ≤ Real.exp (N * Real.binEntropy (p + γ)) * (2 * Real.exp (-(r * Real.log 2))) :=
          mul_le_mul_of_nonneg_right hV (by positivity)
      _ = 2 * Real.exp (N * Real.binEntropy (p + γ) - r * Real.log 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
      _ ≤ 2 * Real.exp (Real.log 2 - D / 2 * N) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
          rw [hDdef]
          nlinarith
      _ = 4 * Real.exp (-(D / 2 * N)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num)]
          ring
  linarith

/-! ### The zero of the rate -/

/-- Upper bound on `-log (1 - x)` by `n` terms of its series and the tail (DKLP §4.6). -/
theorem neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    -Real.log (1 - x) ≤ (∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  linarith [(abs_le.1 h).1]

/-- Lower bound on `-log (1 - x)` by `n` terms of its series (DKLP §4.6). -/
theorem le_neg_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    (∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ -Real.log (1 - x) := by
  have h := Real.abs_log_sub_add_sum_range_le (by rwa [abs_of_nonneg hx0]) n
  rw [abs_of_nonneg hx0] at h
  linarith [(abs_le.1 h).2]

/-- `2 h(0.11) < log 2`: the rate `1 - 2 H₂(p)` is still positive at `p = 0.1100` (DKLP §4.6,
toric.tex lines 690–692). -/
theorem two_binEntropy_at_lt : 2 * Real.binEntropy (11 / 100) < Real.log 2 := by
  have e1 : Real.log (11 / 100) = Real.log (1 - 12 / 100) - 3 * Real.log 2 := by
    rw [show (11 / 100 : ℝ) = (1 - 12 / 100) / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have a1 := neg_log_one_sub_le (x := 12 / 100) (by norm_num) (by norm_num) 5
  have a2 := neg_log_one_sub_le (x := 11 / 100) (by norm_num) (by norm_num) 5
  simp only [sum_range_succ, sum_range_zero] at a1 a2
  norm_num at a1 a2
  have l2 := Real.log_two_gt_d9
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, e1]
  norm_num at a1 a2 ⊢
  linarith

/-- `log 2 < 2 h(0.1101)`: the rate `1 - 2 H₂(p)` is negative at `p = 0.1101` (DKLP §4.6). -/
theorem lt_two_binEntropy_at : Real.log 2 < 2 * Real.binEntropy (1101 / 10000) := by
  have e1 : Real.log (1101 / 10000) = Real.log (1 - 1192 / 10000) - 3 * Real.log 2 := by
    rw [show (1101 / 10000 : ℝ) = (1 - 1192 / 10000) / 2 ^ 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have a1 := le_neg_log_one_sub (x := 1192 / 10000) (by norm_num) (by norm_num) 5
  have a2 := le_neg_log_one_sub (x := 1101 / 10000) (by norm_num) (by norm_num) 5
  simp only [sum_range_succ, sum_range_zero] at a1 a2
  norm_num at a1 a2
  have l2 := Real.log_two_lt_d9
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog, e1]
  norm_num at a1 a2 ⊢
  linarith

/-- **The rate is positive up to `p = 0.1100`** (DKLP §4.6): for `0 ≤ p ≤ 0.11`,
`1 - 2 H₂(p) > 0`, that is `2 h(p) < log 2`. -/
theorem two_binEntropy_lt_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 11 / 100) :
    2 * Real.binEntropy p < Real.log 2 := by
  have hm := Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, by linarith⟩
    ⟨by norm_num, by norm_num⟩ hp
  linarith [two_binEntropy_at_lt]

/-- **The rate is negative from `p = 0.1101` to `1/2`** (DKLP §4.6): for
`0.1101 ≤ p ≤ 1/2`, `1 - 2 H₂(p) < 0`. With `two_binEntropy_lt_log_two`, the zero of the rate
on `[0, 1/2]` lies in `(0.1100, 0.1101)`: the printed `p_c = .1100`. -/
theorem log_two_lt_two_binEntropy {p : ℝ} (hp : 1101 / 10000 ≤ p) (hp1 : p ≤ 1 / 2) :
    Real.log 2 < 2 * Real.binEntropy p := by
  have hm := Real.binEntropy_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
    ⟨by linarith, by linarith⟩ hp
  linarith [lt_two_binEntropy_at]

open Classical in
/-- **The zero of the CSS rate** (DKLP §4.6, toric.tex lines 690–692, "This rate hits zero when
`p` has the value `p_c = .1100`"): the rate `1 - 2 H₂(p)` is positive on `[0, 0.1100]` and
negative on `[0.1101, 1/2]`, so CSS codes of positive rate exist for every `p ≤ 0.1100`. -/
theorem css_rate_pos {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 11 / 100) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (t : ℕ) (RX RZ : Finset (Fin N))
      (h : Disjoint RX RZ) (M : (Matrix (Fin N) (Fin N) F2)ˣ),
        R * N ≤ (BB84.cssCode M RX RZ h).toStabCode.numLogical ∧
        ∑ v, (if BB84.Decodes M RX RZ t v then 0 else StabCode.iidPauli (xzDist p) v) ≤ ε := by
  have h := two_binEntropy_lt_log_two hp0 hp
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set R := (Real.log 2 - 2 * Real.binEntropy p) / (2 * Real.log 2)
  have hR0 : 0 < R := div_pos (by linarith) (by positivity)
  have hR : R * Real.log 2 + 2 * Real.binEntropy p < Real.log 2 := by
    have : R * Real.log 2 = (Real.log 2 - 2 * Real.binEntropy p) / 2 := by
      simp only [R]; field_simp
    linarith
  exact ⟨R, hR0, css_rate hp0 (by linarith) hR0.le hR hε⟩

end DKLPHashing
