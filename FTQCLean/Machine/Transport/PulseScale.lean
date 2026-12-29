/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.FeedbackCap
import FTQCLean.Machine.Transport.FeedbackLimit

/-!
# Balancing the global and local costs

A certificate at every dyadic scale trades the total number of CZ gates
against their parallel depth. The optimal side is of order the square
root of the mean number of gates per pulse times the relative distance.
No lower bound on the number of pulses or on the gate range is needed.
-/

open Real

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {f : Ω → δ ↪ A} {C : StabCode δ} {G : I → Pauli δ}
  {u B P t w d n : ℕ} {H : ℕ → ℕ} {y D T₂ : ℝ}

/-- Choose a single grid scale for simultaneous uniform and local
charges. The nontrivial regime already pays for the full local term. -/
theorem balance_large {a b y : ℝ} (hy : 0 < y) (hlarge : y < a)
    (h : 9 * a * b ≤ 2 * y ^ 2) :
    ∃ t : ℕ, a * ((2 : ℝ) ^ t)⁻¹ + b * 2 ^ t ≤ y ∧ 2 ^ t * y ≤ 3 * a := by
  have ha' := hy.trans hlarge
  have hv : 1 ≤ 3 * a / y := (le_div_iff₀ hy).mpr (by linarith)
  obtain ⟨t, hl, hu⟩ := exists_nat_pow_near hv (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hy] at hl
  rw [div_lt_iff₀ hy, pow_succ] at hu
  have hj := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)
  have he : a + b * (2 ^ t) ^ 2 ≤ y * 2 ^ t := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 9 * a)
    linarith only [hj, mul_le_mul_of_nonneg_right h (sq_nonneg ((2 : ℝ) ^ t))]
  refine ⟨t, ?_, hl⟩
  rw [← div_eq_mul_inv, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith only [he]

private theorem balance_scale {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 < y)
    (h : 9 * a * b ≤ 2 * y ^ 2) :
    ∃ t : ℕ, a * ((2 : ℝ) ^ t)⁻¹ + b * (2 ^ t - 1) ≤ y ∧
      (2 ^ t - 1) * y ≤ 3 * a := by
  by_cases hsmall : a ≤ y
  · exact ⟨0, by simp [hsmall], by simpa using ha⟩
  obtain ⟨t, ht, hs⟩ := balance_large hy (not_le.mp hsmall) h
  exact ⟨t, (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hb)).trans ht, by linarith⟩

/-- Multiplicative penalty for choosing the output after observing the history. -/
noncomputable def selection (params : Params) (D : ℝ) (B : ℕ) (y : ℝ) : ℝ :=
  1 + 384 * log 2 * (transportRange params D) ^ 2 * B ^ 2 / y

omit [Fintype A] [DecidableEq A] in
theorem scale_budget (hD : 0 ≤ D) (hd : 0 < d) (hy : 0 < y)
    (h : 1152 * (transportRange params D) ^ 2 * B * P * n ≤ y ^ 2 * d) :
    ∃ t : ℕ, centerFactor params D B t ≤ selection params D B y ∧
      ∀ σ : List (Op A), (σ.map czCount).sum ≤ B → (σ.map pulsing).sum ≤ P →
      4 * transportRange params D * weightedLaunches n d t σ ≤ y := by
  let J := transportRange params D
  let a := 8 * J * B
  let b := 32 * J * P * n / d
  have hJ : 0 ≤ J := range_nonneg _ hD
  have hs : 9 * a * b ≤ 2 * y ^ 2 := by
    unfold a b J
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [h]
  obtain ⟨t, hc, he⟩ := balance_scale (by unfold a; positivity) (by unfold b; positivity) hy hs
  have hl := dyadic_nonneg t
  refine ⟨t, ?_, ?_⟩
  · rw [centerFactor, selection]
    refine add_le_add le_rfl ((le_div_iff₀ hy).mpr ?_)
    have hh : 0 ≤ log 2 * J * B :=
      mul_nonneg (mul_nonneg (log_nonneg (by norm_num)) hJ) (Nat.cast_nonneg _)
    unfold a at he
    unfold J at *
    linarith only [mul_le_mul_of_nonneg_left he hh]
  intro σ hG hP
  unfold weightedLaunches
  change 4 * J * _ ≤ y
  refine le_trans ?_ hc
  unfold a b
  calc
    _ ≤ 4 * J * (2 * B * ((2 : ℝ) ^ t)⁻¹ + P * (8 * (2 ^ t - 1) * n / d)) := by gcongr
    _ = _ := by ring

/-- A cap on both gate count and pulse count, on accepted histories only. -/
def Bounded (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω)
    (ok : Ω → Prop) (B P : ℕ) : Prop :=
  ∀ ω σ R r, Path K c prog ω σ R r → ok ω →
    (σ.map czCount).sum ≤ B ∧ (σ.map pulsing).sum ≤ P

/-- **Joint adaptive gate and pulse converse.** The control law may
depend on the noisy measurement results and every dephasing flag.
The denominator controls the worst possible concentration of outputs,
even when there is no fixed final layout or fixed set of data atoms. -/
theorem gate_pulse_deficit (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk' : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hb : Bounded K c prog ok B P) (hy : 0 < y)
    (h : 1152 * (transportRange params D) ^ 2 * B * P * Fintype.card δ ≤ y ^ 2 * d) :
    let n := Fintype.card δ
    Deficit K c prog ok C f
      (((survivingDemand n C.numLogical d w 0 : ℝ) - y) / (4 * (1 + n / (d : ℝ))) -
        log (selection params D B y) / log 2) := by
  intro n
  obtain ⟨t, hs, hm⟩ := scale_budget (A := A) hD' (by omega) hy h
  have hdef := placement_deficit (f := f) (ok := ok) hl hk hu hH hD hD' hp hsep
    hd hd' hk' hG hw (fun ω σ R r hpath hok => (hb ω σ R r hpath hok).1)
      (fun ω σ R r hpath hok => (hm σ (hb ω σ R r hpath hok).1 (hb ω σ R r hpath hok).2))
  exact hdef.mono (sub_le_sub_left (div_le_div_of_nonneg_right
    (log_le_log (zero_lt_one.trans_le (centerFactor_ge params hD' B t)) hs)
    (log_nonneg (by norm_num))) _)

/-- **Specified final locations.** There is no selection charge, and
the deficit can use the actual check weight of sparse generators. -/
theorem layout_gate_pulse {pos : δ → Point} (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hpos : Layout K c prog ok f pos) (hb : Bounded K c prog ok B P) (hy : 0 < y)
    (h : 1152 * (transportRange params D) ^ 2 * B * P * Fintype.card δ ≤ y ^ 2 * d) :
    Deficit K c prog ok C f
      ((survivingDemand (Fintype.card δ) C.numLogical d w 0 - y) /
        max 4 (blockWidth (Fintype.card δ) d w : ℝ)) := by
  obtain ⟨t, _, hm⟩ := scale_budget (A := A) hD' (by omega) hy h
  exact layout_deficit hl hk hu hH hD hD' hp hsep hd hd' hG hw hpos
    (fun ω σ R r hpath hok => hm σ (hb ω σ R r hpath hok).1 (hb ω σ R r hpath hok).2)

end AtomArray.Transport.PhaseNoise.Feedback
