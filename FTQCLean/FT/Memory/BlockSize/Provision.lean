/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Redundancy
import FTQCLean.FT.Noise.TailBounds.CountEntropy
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-rate block sizing with explicit constants

New finite construction. Set `L = w + ⌈log₂ w⌉ + 5` and `g = 2^(w+1) L`.
A block of `g s` sites can correct `s` errors at rate exactly `1−2⁻ʷ`.
For local-stochastic rate `0 < p < 1/g`, the number `s` can be selected
by a single division by binary relative entropy. This works for any
assignment of stages to blocks, including arbitrarily long sequences
with many independent logical registers. No statistical independence
between their faults is required.
-/

open Finset Real IsLocalStochastic.Count BernoulliShift

namespace StabCode.Memory

variable {ι κ J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {p ε : ℝ}
  {block : J → B} {n k s w L : ℕ}

/-- Relaxing an error budget preserves reliability. -/
theorem Reliable.mono (hr : Reliable S M block p ε) {δ : ℝ}
    (h : ε ≤ δ) : Reliable S M block p δ := by
  obtain ⟨Q,hQ⟩ := hr
  exact ⟨Q,fun u hu E hE => (hQ u hu E hE).trans h⟩

/-- Can one store at least `k` logical qubits per block in `n` sites
with the given per-run error guarantee? -/
def Stores (n k : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ k ≤ S.numLogical ∧ Reliable S M block p ε

/-- Is a nonempty memory possible with at most a `2⁻ʷ` check fraction? -/
def AtRate (n w : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ 1 ≤ S.numLogical ∧ S.rank * 2 ^ w ≤ n ∧ Reliable S M block p ε

/-- Necessary physical size per block. The decoder is unrestricted. -/
theorem AtRate.lower [Nonempty J] (h : AtRate n w block p ε)
    (hp : 0 < p) (hp' : p < 1) (he₀ : 0 < ε) (he : ε < 1 / 2) :
    (2 : ℝ)^w * price w * (log (Fintype.card J / (2 * ε)) / (-log p) - 1) ≤ n := by
  obtain ⟨S,M,hM,hk,hw,hr⟩ := h
  have hl := hr.log_cost hM.isGeneratedBy hk hp hp' he₀ he
    (w := w) (by simpa using hw)
  have h' : (price w : ℝ) * (log (Fintype.card J / (2 * ε)) / (-log p) - 1) ≤ S.rank := by
    rcases le_total (log (Fintype.card J / (2 * ε)) / (-log p) - 1) 0 with hh|hh
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh).trans (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hh).trans hl
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (2 : ℝ)^w)).trans ?_
  rw [mul_comm]
  exact_mod_cast hw

/-- Exact GV volume test and the exact count tail. -/
theorem stores_of_volume (block : J → B) (hk : k ≤ n) (hs : s < n)
    (hv : 2 ^ k * QCode.volume (2 * s) n ≤ 2 ^ n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : Fintype.card J * sharp n (s + 1) p ≤ ε) :
    Stores n k block p ε := by
  have h : 2 ^ k * ∑ j ∈ range (2 * s + 1), (Fintype.card (Fin n)).choose j * 3 ^ j ≤
      2 ^ Fintype.card (Fin n) := by
    simpa [QCode.volume, mul_comm] using hv
  obtain ⟨S,hk',hd⟩ := exists_distGE_of_gilbertVarshamov (by simpa) h
  obtain ⟨M,hM⟩ := S.exists_isBasis
  refine ⟨S,M,hM,hk'.ge,?_⟩
  have hr := reliable_of_distance hM.isGeneratedBy block hp hp'
    (show s + 1 ≤ Fintype.card (Fin n) by simpa) (hd.anti (by omega))
  exact hr.mono (by simpa using he)

/-- Physical sites per correctable error, given a budget of `L`
checks per unit of designed distance at check fraction `2⁻ʷ`. -/
def stride (w L : ℕ) := 2 ^ w * (2 * L)

/-- A convenient integer budget, allowing smaller verified values
via the more general construction below. -/
def budget (w : ℕ) := price w + 5

theorem budget_ok (hw : 4 ≤ w) : 9 * (2 ^ w * budget w) ≤ 2 ^ budget w := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) w
  have h' : Nat.clog 2 w ≤ w := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold budget price
  rw [add_assoc, pow_add, pow_add, mul_left_comm]
  exact Nat.mul_le_mul_left _ (by norm_num; omega)

private theorem gv_volume (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hb : 9 * (2 ^ w * L) ≤ 2 ^ L) :
    QCode.volume (2 * s) (stride w L * s) ≤ 2 ^ (2 * L * s) := by
  have h₀ : 1 ≤ 2 ^ w * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn : stride w L * s = 2 ^ w * L * (2 * s) := by unfold stride; ring
  have h₁ := Nat.mul_le_mul_right (2 * s) h₀
  rw [one_mul,← hn] at h₁
  have h₂ := QCode.quditVolume_upper (by decide : 2 ≤ 2) (by omega) h₁
  norm_num only [Nat.reducePow, Nat.reduceSub, Nat.cast_ofNat] at h₂
  have ht : (0 : ℝ) < ↑(2 * s) := by positivity
  have he : (↑(stride w L * s) : ℝ) / ↑(2 * s) = 2 ^ w * L := by
    rw [hn, Nat.cast_mul, mul_div_cancel_right₀ _ ht.ne', Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [he, ← mul_one ((↑(2 * s) : ℝ)), exp_natCast_mul, ← mul_pow] at h₂
  have ha : exp 1 * (3 * (2 ^ w * (L : ℝ))) ≤ 2 ^ L := by
    apply le_trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le (by positivity))
    rw [← mul_assoc,show (3 : ℝ) * 3 = 9 by norm_num]
    exact_mod_cast hb
  have h₃ := h₂.trans (pow_le_pow_left₀ (by positivity) ha _)
  rw [← pow_mul,show L * (2 * s) = 2 * L * s by ring] at h₃
  exact_mod_cast h₃

/-- A family meeting the required rate, without a length cutoff or
an asymptotic existence quantifier. -/
theorem atRate_of_sharp (block : J → B) (hw : 1 ≤ w) (hL : 1 ≤ L) (hs : 1 ≤ s)
    (hb : 9 * (2 ^ w * L) ≤ 2 ^ L) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : Fintype.card J * sharp (stride w L * s) (s + 1) p ≤ ε) :
    AtRate (stride w L * s) w block p ε := by
  let m := 2 * L * s
  let n := stride w L * s
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by unfold m; positivity)
  have hn : n = 2 ^ w * m := by unfold n stride m; ring
  have hn' : m < n := hn.symm ▸ lt_mul_of_one_lt_left hm (Nat.one_lt_pow (by omega) (by decide))
  have hv : 2 ^ (n - m) * QCode.volume (2 * s) n ≤ 2 ^ n := by
    refine (Nat.mul_le_mul_left _ (gv_volume hL hs hb)).trans_eq ?_
    change 2 ^ (n - m) * 2 ^ m = 2 ^ n
    rw [← pow_add,Nat.sub_add_cancel hn'.le]
  have hs' : s < n :=
    lt_of_le_of_lt (le_mul_of_one_le_left (Nat.zero_le s) (by omega : 1 ≤ 2 * L)) hn'
  obtain ⟨S,M,hM,hk,hr⟩ := stores_of_volume block (Nat.sub_le _ _) hs' hv hp hp' he
  have hrk := S.rank_add_numLogical
  rw [Fintype.card_fin] at hrk
  refine ⟨S,M,hM,by omega,?_,hr⟩
  change S.rank * 2 ^ w ≤ n
  apply le_trans _ hn.ge
  rw [mul_comm (2 ^ w)]
  exact Nat.mul_le_mul_right _ (by omega)

/-- A block step meeting the sufficient GV volume test. -/
def unitWidth (w : ℕ) := stride w (budget w)

theorem unitWidth_gt_one (w : ℕ) : 1 < unitWidth w := by
  have h : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hl : 5 ≤ budget w := Nat.le_add_left _ _
  exact lt_of_lt_of_le (by omega : 1 < 2 * budget w)
    (le_mul_of_one_le_left (Nat.zero_le _) h)

/-- Error exponent earned by one more step in block length. -/
noncomputable def margin (g : ℕ) (p : ℝ) := (g : ℝ) * divergence p (g : ℝ)⁻¹

variable {g : ℕ}

theorem margin_pos (hg : 1 < g) (hp : 0 < p) (hp' : p < (g : ℝ)⁻¹) :
    0 < margin g p := by
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hr := inv_lt_one_of_one_lt₀ hg'
  have h := sub_pos.mpr (hp'.trans hr)
  have h' := sub_pos.mpr hp'
  exact mul_pos (by positivity)
    (lt_of_lt_of_le (by positivity) (divergence_lower hp hp'.le hr))

noncomputable def steps (g m : ℕ) (p ε : ℝ) : ℕ :=
  ⌈log (m / ε) / margin g p⌉₊

theorem steps_spec {m : ℕ} (hm₀ : 1 ≤ m) (hg : 1 < g) (hp : 0 < p)
    (hp' : p < (g : ℝ)⁻¹) (he : 0 < ε) (he' : ε < 1) :
    let s := steps g m p ε
    1 ≤ s ∧ m * sharp (g * s) (s + 1) p ≤ ε := by
  intro s
  have hg' : (1 : ℝ) < g := by exact_mod_cast hg
  have hgr := inv_lt_one_of_one_lt₀ hg'
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm₀
  have hlog := log_pos ((one_lt_div he).mpr (he'.trans_le hm))
  have hd := margin_pos hg hp hp'
  have hs : 1 ≤ s := Nat.ceil_pos.mpr (div_pos hlog hd)
  refine ⟨hs, ?_⟩
  have hn : s + 1 ≤ g * s := lt_mul_of_one_lt_left hs hg
  have hb : (↑(g * s) : ℝ) * (g : ℝ)⁻¹ ≤ ↑(s + 1) := by
    rw [Nat.cast_mul,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]
    exact_mod_cast Nat.le_succ _
  refine (mul_le_mul_of_nonneg_left (sharp_le_exp (by omega) hn hp hp'.le hgr hb)
    (Nat.cast_nonneg _)).trans ?_
  have hu : log (m / ε) ≤ (s : ℝ) * margin g p :=
    (div_le_iff₀ hd).mp (Nat.le_ceil _)
  rw [Nat.cast_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  rw [mul_comm,← div_le_iff₀ he]
  rw [log_le_iff_le_exp (div_pos (zero_lt_one.trans_le hm) he)] at hu
  simpa only [margin,← mul_assoc,mul_comm (s : ℝ) (g : ℝ)] using hu

/-- Rounded sizing rule for `m` block-rounds and whole-register risk `ε`. -/
noncomputable def plan (w m : ℕ) (p ε : ℝ) : ℕ :=
  unitWidth w * steps (unitWidth w) m p ε

theorem plan_works [Nonempty J] (block : J → B) (hw : 4 ≤ w)
    (hp : 0 < p) (hp' : p < (unitWidth w : ℝ)⁻¹) (he : 0 < ε) (he' : ε < 1) :
    AtRate (plan w (Fintype.card J) p ε) w block p ε := by
  have h := steps_spec (m := Fintype.card J) Fintype.card_pos (unitWidth_gt_one w) hp hp' he he'
  have hg : (1 : ℝ) < unitWidth w := by exact_mod_cast unitWidth_gt_one w
  exact atRate_of_sharp block (by omega) (by unfold budget; omega) h.1 (budget_ok hw)
    hp.le (hp'.trans (inv_lt_one_of_one_lt₀ hg)).le h.2

/-- Rounding costs less than one further step of `unitWidth w` sites. -/
theorem plan_lt {m : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    (hp' : p < (unitWidth w : ℝ)⁻¹) (he : 0 < ε) (he' : ε < 1) :
    (plan w m p ε : ℝ) < unitWidth w * (log (m / ε) / margin (unitWidth w) p + 1) := by
  have hg := unitWidth_gt_one w
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := log_pos ((one_lt_div he).mpr (he'.trans_le hm'))
  rw [plan,Nat.cast_mul]
  exact mul_lt_mul_of_pos_left
    (Nat.ceil_lt_add_one (div_pos hlog (margin_pos hg hp hp')).le) (by positivity)

end StabCode.Memory
