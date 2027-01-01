/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.RingWindow
import FTQCLean.FT.LocalDecoder.Lake.InfHBG

/-!
# Independent noise contains a slow coarsened pattern: the ring

The ring analogues of `LakeInf.prob_not_decoded`, `LakeInf.prob_not_decoded_ge`,
`LakeInf.prob_slow` and `LakeInf.mean_time_ge`, for Lake's decoder at `v = ∞` on the ring `ℤ_N`
(`LakeRing.step`). The proofs are those of the line, with `LakeRing.not_decoded_of_window` in place
of `LakeInf.not_decoded_of_window`. They need at least two windows: `2 W ≤ N`. The background
bound `LakeInf.hBG_of_background` is used unchanged: the background of a window evolves on the
line, by the ring decoupling.
-/

open Finset LakeInf

namespace LakeRing

variable {n : ℕ}

/-- Without anyons nothing is flipped. -/
theorem step_of_anyons_eq_empty {L : ℤ} {E : Finset ℤ} (h : anyons L E = ∅) : step L E = E := by
  have hf : flips L E = ∅ := by
    classical
    rw [eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_flips] at he
    rcases he.2 with ⟨ha, -⟩ | ⟨ha, -⟩ <;> simp [h] at ha
  simp [step, hf]

theorem anyons_iterate_eq_empty_of_le {L : ℤ} {E : Finset ℤ} {τ t : ℕ}
    (h : anyons L ((step L)^[τ] E) = ∅) (hle : τ ≤ t) : anyons L ((step L)^[t] E) = ∅ := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + τ := ⟨t - τ, by omega⟩
  rw [Function.iterate_add_apply]
  suffices ∀ u, (step L)^[u] ((step L)^[τ] E) = (step L)^[τ] E by rw [this]; exact h
  intro u
  induction u with
  | zero => rfl
  | succ u ih => rw [Function.iterate_succ_apply', ih, step_of_anyons_eq_empty h]

/-- **Under independent noise, the decoder is slow with probability at least
`Σ f_i (1 - ε) - Σ_{i<j} f_i f_j`**, where `f_i` is the probability that window `i` has the
coarsened pattern and empty zones, and `1 - ε` bounds the background event under the forced rates
(`hBG`). -/
theorem prob_not_decoded (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D T m : ℕ} {s : ℤ} (hmN : m * width n l R B ≤ N) (hN2 : 2 * width n l R B ≤ N)
    (hTK : T ≤ tau n K) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D + 1) (hD2 : s + 2 * T + 3 ≤ D + 1)
    (hB : s + 2 * T + 3 ≤ B + 1) (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [∀ i, DecidablePred (BGw (N := N) n K l R B T i s)]
    (hBG : ∀ i < m, 1 - ε ≤ ∑ Φ with BGw n K l R B T i s Φ,
      faultWeight (force (fun _ : Fin N => p) (Sw N n K l R B i) (Zw N n K l R B D i)) Φ) :
    ∑ i ∈ range m, (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p)) *
        (1 - ε) -
      ∑ j ∈ range m, ∑ i ∈ range j,
        ((∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p))) *
          ((∏ _x ∈ Sw N n K l R B j, p) * (∏ _x ∈ Zw N n K l R B D j, (1 - p))) ≤
      ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ := by
  classical
  set w := faultWeight (fun _ : Fin N => p)
  have hw : ∀ Φ, 0 ≤ w Φ := faultWeight_nonneg (fun _ => hp0) (fun _ => hp1)
  set F : ℕ → Finset (Fin N) → Prop := fun i Φ =>
    Sw N n K l R B i ⊆ Φ ∧ Disjoint (Zw N n K l R B D i) Φ
  set A : ℕ → Finset (Fin N) → Prop := fun i Φ => F i Φ ∧ BGw n K l R B T i s Φ
  set f : ℕ → ℝ := fun i => (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p))
  have hf0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg (prod_nonneg fun _ _ => hp0)
    (prod_nonneg fun _ _ => sub_nonneg.2 hp1)
  -- the events imply slowness
  have hmono : ∑ Φ with ∃ i < m, A i Φ, w Φ ≤
      ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅, w Φ := by
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) (fun Φ _ _ => hw Φ)
    simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
    obtain ⟨i, hi, ⟨hS, hZ⟩, hsl, hdec⟩ := hΦ
    have hN : (i + 1) * width n l R B ≤ N := (Nat.mul_le_mul_right _ hi).trans hmN
    exact not_decoded_of_window hn hK hKl hN hN2 hS hZ hsl hdec hTK hs0 hD1 hD2 hB hR ht
  -- one window
  have hone : ∀ i < m, f i * (1 - ε) ≤ ∑ Φ with A i Φ, w Φ := by
    intro i hi
    have := sum_faultWeight_forced_and (fun _ : Fin N => p) (disjoint_Sw_Zw (n := n) (K := K)
      (l := l) (R := R) (B := B) (D := D) (i := i)) (BGw n K l R B T i s)
    simp only [A, F]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hBG i hi) (hf0 i)
  -- two windows
  have htwo : ∀ j < m, ∀ i < j, ∑ Φ with A i Φ ∧ A j Φ, w Φ ≤ f i * f j := by
    intro j hj i hij
    have hSi := fun x (hx : x ∈ Sw N n K l R B i) => mem_window_of_Sw hn hK hKl.le hx
    have hSj := fun x (hx : x ∈ Sw N n K l R B j) => mem_window_of_Sw hn hK hKl.le hx
    have hZi := fun x (hx : x ∈ Zw N n K l R B D i) => mem_window_of_Zw hx
    have hZj := fun x (hx : x ∈ Zw N n K l R B D j) => mem_window_of_Zw hx
    have hne : i ≠ j := by omega
    have dSS := disjoint_windows hne hSi hSj
    have dZZ := disjoint_windows hne hZi hZj
    have dSZ : Disjoint (Sw N n K l R B i ∪ Sw N n K l R B j)
        (Zw N n K l R B D i ∪ Zw N n K l R B D j) := by
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      exact ⟨⟨disjoint_Sw_Zw, disjoint_windows hne hSi hZj⟩,
        ⟨disjoint_windows hne.symm hSj hZi, disjoint_Sw_Zw⟩⟩
    calc ∑ Φ with A i Φ ∧ A j Φ, w Φ
        ≤ ∑ Φ with (Sw N n K l R B i ∪ Sw N n K l R B j) ⊆ Φ ∧
            Disjoint (Zw N n K l R B D i ∪ Zw N n K l R B D j) Φ, w Φ := by
          refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) (fun Φ _ _ => hw Φ)
          simp only [mem_filter, mem_univ, true_and, A, F] at hΦ ⊢
          exact ⟨union_subset hΦ.1.1.1 hΦ.2.1.1, disjoint_union_left.2 ⟨hΦ.1.1.2, hΦ.2.1.2⟩⟩
      _ = f i * f j := by
          rw [sum_faultWeight_forced _ dSZ, prod_union dSS, prod_union dZZ]
          simp only [f]; ring
  have hbon := sum_exists_ge_bonferroni m A w hw
  calc ∑ i ∈ range m, f i * (1 - ε) - ∑ j ∈ range m, ∑ i ∈ range j, f i * f j
      ≤ ∑ i ∈ range m, (∑ Φ with A i Φ, w Φ) -
          ∑ j ∈ range m, ∑ i ∈ range j, ∑ Φ with A i Φ ∧ A j Φ, w Φ := by
        refine sub_le_sub (sum_le_sum fun i hi => hone i (mem_range.1 hi))
          (sum_le_sum fun j hj => sum_le_sum fun i hi => htwo j (mem_range.1 hj) i
            (mem_range.1 hi))
    _ ≤ ∑ Φ with ∃ i < m, A i Φ, w Φ := hbon
    _ ≤ _ := hmono


/-- **The decoder is slow with probability at least `1/4`** when the expected number `m f` of
windows holding the pattern lies in `[1/2, 1]` and the background event fails with probability at
most `1/4`. Here `f = p^{|coarse|} (1-p)^{|zone|}`. -/
theorem prob_not_decoded_ge (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D T m : ℕ} {s : ℤ} (hmN : m * width n l R B ≤ N) (hN2 : 2 * width n l R B ≤ N)
    (hTK : T ≤ tau n K) (hs0 : 0 ≤ s)
    (hD1 : (n : ℤ) ^ K + 2 * T + 3 ≤ D + 1) (hD2 : s + 2 * T + 3 ≤ D + 1)
    (hB : s + 2 * T + 3 ≤ B + 1) (hR : 4 * (n : ℤ) ^ l + 2 * T + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [∀ i, DecidablePred (BGw (N := N) n K l R B T i s)]
    (hBG : ∀ i < m, 1 - ε ≤ ∑ Φ with BGw n K l R B T i s Φ,
      faultWeight (force (fun _ : Fin N => p) (Sw N n K l R B i) (Zw N n K l R B D i)) Φ)
    (hε : ε ≤ 1 / 4)
    (hmf : 1 / 2 ≤ m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ∧
      m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ≤ 1) :
    1 / 4 ≤ ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ := by
  refine le_trans ?_ (prob_not_decoded hn hK hKl hmN hN2 hTK hs0 hD1 hD2 hB hR ht hp0 hp1 hBG)
  set f := p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card
  have hfi : ∀ i < m, (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p)) = f := by
    intro i hi
    have hN : (i + 1) * width n l R B ≤ N := (Nat.mul_le_mul_right _ hi).trans hmN
    rw [prod_const, prod_const, card_Sw hn hK hKl.le hN, card_Zw hN]
  have h1 : ∑ i ∈ range m, (∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p)) *
      (1 - ε) = m * f * (1 - ε) := by
    rw [sum_congr rfl fun i hi => by rw [hfi i (mem_range.1 hi)], sum_const, card_range,
      nsmul_eq_mul]
    ring
  have h2 : ∑ j ∈ range m, ∑ i ∈ range j,
      ((∏ _x ∈ Sw N n K l R B i, p) * (∏ _x ∈ Zw N n K l R B D i, (1 - p))) *
        ((∏ _x ∈ Sw N n K l R B j, p) * (∏ _x ∈ Zw N n K l R B D j, (1 - p))) =
      (∑ j ∈ range m, (j : ℝ)) * f ^ 2 := by
    rw [sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_congr rfl fun i hi => by
      rw [hfi i (by have := mem_range.1 hi; have := mem_range.1 hj; omega),
        hfi j (mem_range.1 hj)], sum_const, card_range, nsmul_eq_mul]
    ring
  have hgauss : ∀ m : ℕ, (∑ j ∈ range m, (j : ℝ)) * 2 = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
  rw [h1, h2]
  have hf0 : 0 ≤ f := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)
  set x := (m : ℝ) * f
  have hsum : (∑ j ∈ range m, (j : ℝ)) * f ^ 2 ≤ x ^ 2 / 2 := by
    have : (∑ j ∈ range m, (j : ℝ)) = (m : ℝ) * (m - 1) / 2 := by linarith [hgauss m]
    rw [this]
    nlinarith [sq_nonneg f, hf0]
  nlinarith [hmf.1, hmf.2]


open Classical in
/-- **Lake's decoder with instantaneous messages is slow on independent noise, on the ring**
(unconditional, explicit parameters): the ring analogue of `LakeInf.prob_slow`. -/
theorem prob_slow (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D m Q K' : ℕ} (hQ : 16 ≤ Q) (hmN : m * width n l R B ≤ N) (hN2 : 2 * width n l R B ≤ N)
    (hTK : 2 * Q ^ K' ≤ tau n K)
    (hD1 : (n : ℤ) ^ K + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hD2 : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hB : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ B + 1)
    (hR : 4 * (n : ℤ) ^ l + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) ≤ 1 / 4)
    (hmf : 1 / 2 ≤ m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ∧
      m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ≤ 1) :
    1 / 4 ≤ ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ := by
  refine prob_not_decoded_ge hn hK hKl hmN hN2 hTK (by positivity) hD1 hD2 hB hR ht hp0 hp1
    (ε := (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1))) (fun i _ => ?_) hε hmf
  exact hBG_of_background (n := n) (N := N) (K := K) (l := l) (R := R) (B := B) (D := D)
    (i := i) (K' := K') hQ hp0 hp1


/-- **Mean decoding time, explicit parameters**, in the form of
`LocalDecoderTorus.exists_log_le_mean_time`, on the ring: for every stopping time `τ` at which the
decoder has removed all anyons, the mean of `τ` under independent noise is at least `t / 4`. -/
theorem mean_time_ge (hn : 5 ≤ n) {K l : ℕ} (hK : 1 ≤ K) (hKl : K < l)
    {N R B D m Q K' : ℕ} (hQ : 16 ≤ Q) (hmN : m * width n l R B ≤ N) (hN2 : 2 * width n l R B ≤ N)
    (hTK : 2 * Q ^ K' ≤ tau n K)
    (hD1 : (n : ℤ) ^ K + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hD2 : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ D + 1)
    (hB : ((2 * (2 * Q ^ K' : ℕ) + 1 : ℕ) : ℤ) + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ B + 1)
    (hR : 4 * (n : ℤ) ^ l + 2 * (2 * Q ^ K' : ℕ) + 3 ≤ R + B)
    {t : ℕ} (ht : 4 * t + 2 * n ^ K + 8 ≤ n ^ l) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hε : (width n l R B : ℝ) * (13 * Q * p) ^ (2 ^ (K' + 1)) ≤ 1 / 4)
    (hmf : 1 / 2 ≤ m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ∧
      m * (p ^ (coarse n K l).card * (1 - p) ^ (zone n K l R B D 0).card) ≤ 1)
    (τ : Finset (Fin N) → ℕ) (hτ : ∀ Φ, anyons N ((step N)^[τ Φ] (emb Φ)) = ∅) :
    (t : ℝ) / 4 ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
  classical
  have hw : ∀ Φ, 0 ≤ faultWeight (fun _ : Fin N => p) Φ :=
    faultWeight_nonneg (fun _ => hp0) (fun _ => hp1)
  have hP := prob_slow hn hK hKl hQ hmN hN2 hTK hD1 hD2 hB hR ht hp0 hp1 hε hmf
  calc (t : ℝ) / 4 ≤ t * ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅,
        faultWeight (fun _ : Fin N => p) Φ := by
        have : (0 : ℝ) ≤ t := by positivity
        nlinarith
    _ = ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ * t := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ Φ with anyons N ((step N)^[t] (emb Φ)) ≠ ∅, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
        refine sum_le_sum fun Φ hΦ => mul_le_mul_of_nonneg_left ?_ (hw Φ)
        simp only [mem_filter, mem_univ, true_and] at hΦ
        by_contra hlt
        push Not at hlt
        have hle : τ Φ ≤ t := by exact_mod_cast hlt.le
        exact hΦ (anyons_iterate_eq_empty_of_le (hτ Φ) hle)
    _ ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ =>
          mul_nonneg (hw Φ) (Nat.cast_nonneg _)


end LakeRing
