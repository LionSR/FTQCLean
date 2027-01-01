/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.Trajectory
import FTQCLean.Machine.Transport.CodeTests.RankScore
import FTQCLean.Machine.Transport.Spatial.CutSlack

/-!
# From a score on one ray to a spatial demand

A logarithmic penalty is paid once per coarse block. No rounding is
needed in that penalty or in the two-qubit charge. Only the final
crossing demand is integral.
-/

open Finset Real ManyBody

namespace AtomArray.Transport

variable {δ A : Type} [Fintype δ] [DecidableEq δ] [Fintype A] [DecidableEq A]
  {C : StabCode δ} {pos : δ → Point} {E : List Link}
  {z : (δ → F2) → ℂ} {d r β : ℕ} {η Y m X : ℝ}

/-- A spatial cost `X`, reduced by at most `m` bits per bit lost in the
score. `b` is a multiplier for an entangled seed or a list of tests. -/
def ScoreDemand (pos : δ → Point) (E : List Link) (d : ℕ) (X m b Y : ℝ) : Prop :=
  ∃ k : ℕ, CutDemand pos E d k ∧ exp ((X - k) / m * log 2) * Y ≤ b

/-- Coarsen light cells before charging a uniform approximation loss. -/
private theorem charge_coarse (hd : C.DistGE d) (hd' : 0 < d)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hc : ∀ U, C.cutEbits (sites pos U) * η ≤ a * crossings E U + t)
    {F : Finset (Finset Point)} (hf : Light pos d F univ) :
    C.numLogical * η ≤ a * (∑ U ∈ F, crossings E U : ℕ) +
      (max 1 (2 * Fintype.card δ / d) : ℕ) * t := by
  obtain ⟨G, hg, hn, he⟩ := hf.coarsen hd' E
  rw [card_univ] at hn
  have hk := C.numLogical_le_sum_cutEbits G _ hg.disjoint hg.cover
    (fun U hu => StabCode.isCorrectable_of_card_lt hd _ (hg.small U hu))
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hη).trans ?_
  rw [Nat.cast_sum, Finset.sum_mul]
  refine (sum_le_sum fun U _ => hc U).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) ha)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht)

private theorem crossings_empty (E : List Link) : crossings E ∅ = 0 := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    unfold crossings at *
    simp [crosses, ih]

private theorem from_linear (hη : 0 ≤ η) (hr : 1 ≤ r) (hm : 0 < m)
    (hp : ∀ t : ℝ, 0 ≤ t →
      (∀ U, C.cutEbits (sites pos U) * η ≤ r * log 2 * (crossings E U : ℝ) + t) →
      ∀ F, Light pos d F univ →
        X * (r * log 2) ≤ r * log 2 * (∑ U ∈ F, crossings E U : ℕ) + m * r * t)
    (hz : ∀ U, exp (C.cutEbits (sites pos U) * η) * Y ≤ 2 ^ (β + r * crossings E U)) :
    ScoreDemand pos E d X m (2 ^ β) Y := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hpow (n : ℕ) : (2 : ℝ) ^ n = exp (n * log 2) := by
    rw [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
  by_cases hY : 0 < Y
  · let t := β * log 2 - log Y
    have hc (U : Finset Point) : C.cutEbits (sites pos U) * η ≤
        r * log 2 * (crossings E U : ℝ) + t := by
      have hh := hz U
      rw [hpow, ← exp_log hY, ← exp_add, exp_le_exp,
        Nat.cast_add, Nat.cast_mul] at hh
      unfold t
      linarith only [hh]
    have ht : 0 ≤ t := by
      have hh := hc ∅
      rw [crossings_empty, Nat.cast_zero, mul_zero, zero_add] at hh
      exact le_trans (by positivity) hh
    let k := ⌈X - m * t / log 2⌉₊
    refine ⟨k, fun F hf => Nat.ceil_le.mpr ?_, ?_⟩
    · have h₁ := hp t ht hc F hf
      rw [sub_le_comm, le_div_iff₀ hl, ← mul_le_mul_iff_left₀ hr']
      linarith only [h₁]
    rw [hpow, ← exp_log hY, ← exp_add, exp_le_exp, ← le_sub_iff_add_le,
      div_mul_eq_mul_div, div_le_iff₀ hm]
    have h₀ : X - m * t / log 2 ≤ k := Nat.le_ceil _
    rw [sub_le_comm, le_div_iff₀ hl] at h₀
    unfold t at h₀
    linarith only [h₀]
  exact ⟨0, fun _ _ => Nat.zero_le _, (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    (not_lt.mp hY)).trans (by positivity)⟩

/-- **Continuous score-to-demand transfer.** The charge per crossing
is `r` bits. Thus the effective logical demand is `k η / (r log 2)`.
A pre-entangled resource of `β` bits multiplies the bound by `2 ^ β`. -/
theorem ScoreDemand.of_cut (hη : 0 ≤ η)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d)
    (hX : X * (r * log 2) ≤ C.numLogical * η)
    (hm : 0 < m) (hm' : ((max 1 (2 * Fintype.card δ / d) : ℕ) : ℝ) ≤ m * r)
    (hz : ∀ U, exp (C.cutEbits (sites pos U) * η) * Y ≤ 2 ^ (β + r * crossings E U)) :
    ScoreDemand pos E d X m (2 ^ β) Y := by
  refine from_linear hη hr hm ?_ hz
  intro t ht hc F hf
  refine hX.trans ?_
  refine (charge_coarse hd hd' (by positivity) ht hη hc hf).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' ht)

/-- Choose the number of groups before charging the logarithmic
score loss. More groups recover a larger fraction of the logical
demand. The competing penalty grows linearly with the group count. -/
theorem ScoreDemand.of_groups {J : Type} {G : J → Pauli δ} {w a : ℕ}
    (hη : 0 ≤ η) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (ha : 0 < a)
    (hX : X * (r * log 2) ≤ ((a : ℝ) - 2 * w) * C.numLogical * η / a)
    (hm : 0 < m) (hm' : a ≤ m * r)
    (hz : ∀ U, exp (C.cutEbits (sites pos U) * η) * Y ≤ 2 ^ (β + r * crossings E U)) :
    ScoreDemand pos E d X m (2 ^ β) Y := by
  refine from_linear hη hr hm ?_ hz
  intro t ht hc F hf
  obtain ⟨V, he, hb⟩ := hf.grouped E hd hG hw ha
  have hk : ((a : ℝ) - 2 * w) * C.numLogical ≤
      a * ∑ i, (C.cutEbits (sites pos (V i)) : ℝ) := by
    rw [← Nat.cast_sum]
    rcases le_total (2 * w) a with hw' | hw'
    · rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← Nat.cast_sub hw']
      exact_mod_cast he
    exact (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by exact_mod_cast hw')) (by positivity)).trans (by positivity)
  have hl : ((a : ℝ) - 2 * w) * C.numLogical * η / a ≤
      ∑ i, C.cutEbits (sites pos (V i)) * η := by
    rw [← Finset.sum_mul, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hk hη).trans_eq (by ring)
  refine (hX.trans hl).trans ((sum_le_sum fun i _ => hc (V i)).trans ?_)
  rw [sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb)
    (mul_nonneg (by positivity) (log_nonneg (by norm_num))))
      (mul_le_mul_of_nonneg_right hm' ht)

/-- **Bounded check weight removes the distance from the penalty.**
Four times the weight in merged groups suffices to retain half of
the logical demand. No degree or expansion condition occurs. -/
theorem ScoreDemand.of_weight {J : Type} {G : J → Pauli δ} {w : ℕ}
    (hη : 0 ≤ η) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : X * (r * log 2) ≤ C.numLogical * η / 2)
    (hm : 0 < m) (hm' : 4 * w ≤ m * r)
    (hz : ∀ U, exp (C.cutEbits (sites pos U) * η) * Y ≤ 2 ^ (β + r * crossings E U)) :
    ScoreDemand pos E d X m (2 ^ β) Y := by
  refine of_groups (a := 4 * w) hη hr hd hG hw (by positivity) (hX.trans_eq ?_)
    hm (by simpa using hm') hz
  push_cast
  field_simp
  ring

/-- The one-vector case. -/
theorem RankScore.demand (h : RankScore C z η Y) (hη : 0 ≤ η)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 0 < d)
    (hX : X * (r * log 2) ≤ C.numLogical * η)
    (hm : 0 < m) (hm' : ((max 1 (2 * Fintype.card δ / d) : ℕ) : ℝ) ≤ m * r)
    (hz : ∀ U, cutRank (sites pos U) z ≤ 2 ^ (β + r * crossings E U)) :
    ScoreDemand pos E d X m (2 ^ β) Y := by
  apply ScoreDemand.of_cut hη hr hd hd' hX hm hm'
  intro U
  refine (h.cut (sites pos U)).trans ?_
  exact_mod_cast hz U

/-- The same bound after adaptive selection of data carriers, local
feedforward and discarding all other atoms on a fixed run. -/
theorem Delivered.demand {params : Params} {c : Conf A} {σ : List (Op A)}
    {R : List (MaskedLayer A)} {tr : Trace (Machine params A)} {f : δ ↪ A}
    (h : Delivered r β σ R f z) (hr : 1 ≤ r)
    (ht : Schedule.run (Machine params A) c σ = some tr)
    (ha : Aligned params c σ R) (hY : RankScore C z η Y) (hη : 0 ≤ η)
    (hd : C.DistGE d) (hd' : 0 < d)
    (hX : X * (r * log 2) ≤ C.numLogical * η)
    (hm : 0 < m) (hm' : ((max 1 (2 * Fintype.card δ / d) : ℕ) : ℝ) ≤ m * r) :
    ScoreDemand (Conf.pos tr.finalConf ∘ f) (wireNetwork params c σ R) d X m (2 ^ β) Y :=
  hY.demand hη hr hd hd' hX hm hm' (h.rank_le hr ht ha)

end AtomArray.Transport
