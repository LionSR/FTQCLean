/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Provision
import FTQCLean.FT.Memory.CheckBudget.Layer
import FTQCLean.FT.Noise.TailBounds.CountStep
import FTQCLean.ForMathlib.Combinatorics.PermCount

/-!
# A high-rate threshold and a necessary block size

Write `r` for the number of checks, `w` for the number of bits in
the inverse check fraction, and `b = w + ⌊log₂ w⌋ − 2`. A layer of
weight `⌊r/b⌋+1` on sites free of stabilizers has at least twice
as many patterns as there are syndromes. This gives a necessary
noise threshold and a block-size law with a binary relative entropy
exponent. There is no assumption about check weights or decoding time.
-/

open Real IsLocalStochastic.Count

namespace StabCode.Memory

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B] [Nonempty J]
  {block : J → B} {p ε : ℝ} {a n w r k s : ℕ}

/-- A nonempty reliable block with at most one check per `a` sites.
This allows every integer denominator. -/
def AtDensity (n a : ℕ) (block : J → B) (p ε : ℝ) : Prop :=
  ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ 1 ≤ S.numLogical ∧ S.rank * a ≤ n ∧ Reliable S M block p ε

/-- Smallest block size at this density. As usual for `ℕ`, the empty
infimum is zero. Use `minimumBlock_spec` with a feasible design. -/
noncomputable def minimumBlock (a : ℕ) (block : J → B) (p ε : ℝ) :=
  sInf {n : ℕ | AtDensity n a block p ε}

omit [Nonempty J] in
theorem minimumBlock_spec (h : AtDensity n a block p ε) :
    AtDensity (minimumBlock a block p ε) a block p ε ∧ minimumBlock a block p ε ≤ n :=
  ⟨Nat.sInf_mem (s := {n | AtDensity n a block p ε}) ⟨_,h⟩,Nat.sInf_le h⟩

omit [Nonempty J] in
theorem Stores.atDensity (h : Stores n k block p ε) (hk : 1 ≤ k)
    (ha : (n - k) * a ≤ n) : AtDensity n a block p ε := by
  obtain ⟨S,M,hM,hk',hr⟩ := h
  have h₁ := S.rank_add_numLogical
  rw [Fintype.card_fin] at h₁
  exact ⟨S,M,hM,hk.trans hk',(Nat.mul_le_mul_right a (by omega)).trans ha,hr⟩

omit [Nonempty J] in
theorem atRate_iff : AtRate n w block p ε ↔ AtDensity n (2 ^ w) block p ε := Iff.rfl

/-- Number of checks per layer step in the converse. -/
def lowerBudget (w : ℕ) := w - 2 + Nat.log 2 w

/-- Available sites per layer step after excluding one qubit per pivot. -/
def lowerStep (a w : ℕ) := (a - 1) * lowerBudget w

theorem lowerBudget_bounds (hw : 4 ≤ w) :
    w ≤ lowerBudget w ∧ lowerBudget w ≤ price w ∧ price w ≤ lowerBudget w + 3 := by
  have h₁ := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2 ^ 2 ≤ w by omega)
  have h₂ := Nat.log_le_clog 2 w
  have h₃ := Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le
  unfold lowerBudget price
  omega

theorem lowerStep_bound (hw : 4 ≤ w) (ha : 2 ^ w ≤ a) : 2 * 2 ^ lowerBudget w ≤ lowerStep a w := by
  have hb := (lowerBudget_bounds hw).1
  have h : 2 ^ (w - 2) * 4 = 2 ^ w := by
    rw [show 4 = 2 ^ 2 by rfl,← pow_add,Nat.sub_add_cancel (by omega)]
  have h' : 1 ≤ 2 ^ (w - 2) := Nat.one_le_two_pow
  calc
    _ = 2 * 2 ^ (w - 2) * 2 ^ Nat.log 2 w := by rw [lowerBudget,pow_add,mul_assoc]
    _ ≤ (a - 1) * lowerBudget w := Nat.mul_le_mul (by omega)
      ((Nat.pow_log_le_self 2 (by omega : w ≠ 0)).trans hb)

theorem lowerStep_ge (hw : 4 ≤ w) (ha : 2 ^ w ≤ a) : 2 ≤ lowerStep a w :=
  le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (lowerStep_bound hw ha)

private theorem crowded (hw : 4 ≤ w) (ha : 2 ^ w ≤ a) (hs : 1 ≤ s)
    (hr : r < lowerBudget w * (s + 1)) (hk : lowerStep a w * s ≤ k) :
    s + 1 ≤ k ∧ 2 ^ (r + 1) ≤ k.choose (s + 1) := by
  have h₁ : 2 ^ lowerBudget w * (s + 1) ≤ k := by
    calc
      _ ≤ 2 ^ lowerBudget w * (2 * s) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 2 ^ lowerBudget w * s := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ (lowerStep_bound hw ha)).trans hk
  have h₂ : s + 1 ≤ k :=
    (le_mul_of_one_le_left (Nat.zero_le _) Nat.one_le_two_pow).trans h₁
  refine ⟨h₂,(Nat.pow_le_pow_right (by decide : 0 < 2) hr).trans ?_⟩
  have h₃ := Nat.choose_mul_pow_le_choose_mul_pow_of_le h₂ (s + 1)
  rw [Nat.choose_self,one_mul] at h₃
  rw [pow_mul]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (s + 1) ^ (s + 1) by positivity)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left h₁ _).trans h₃

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- Extract a large layer with a necessarily small failure probability
from *any* reliable high-rate memory. The hypothesis `2ε < mp` rules
out the trivial uncoded short-run solution. -/
theorem Reliable.crowded_layer (hrel : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hk : 1 ≤ S.numLogical) (hw : 4 ≤ w)
    (ha : 2 ^ w ≤ a) (hR : S.rank * a ≤ Fintype.card ι)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p) :
    ∃ s : ℕ, 1 ≤ s ∧ a * lowerBudget w * s ≤ Fintype.card ι ∧
      Fintype.card J * sharp (lowerStep a w * s) (s + 1) p ≤ 2 * ε := by
  have hd := hrel.distance hM hp hp' he (t := 1) (by rwa [pow_one])
  have hsize := high_rate hk hd (w := w) (by
    exact (Nat.mul_le_mul_left _ ha).trans hR)
  rw [one_mul] at hsize
  have hb := lowerBudget_bounds hw
  have hb' : 0 < lowerBudget w := by omega
  let s := S.rank / lowerBudget w
  have hs : 1 ≤ s := (Nat.le_div_iff_mul_le hb').mpr (by rw [one_mul]; omega)
  have hs' : lowerBudget w * s ≤ S.rank := Nat.mul_div_le _ _
  have hsy := S.rank_add_numLogical
  have hfree : lowerStep a w * s ≤ S.numLogical := by
    rw [lowerStep,mul_assoc]
    refine (Nat.mul_le_mul_left _ hs').trans ?_
    rw [Nat.sub_mul,one_mul,mul_comm]
    omega
  have hc := crowded hw ha hs (Nat.lt_mul_div_succ S.rank hb') hfree
  refine ⟨s,hs,?_,?_⟩
  · rw [mul_assoc,mul_comm]
    exact (Nat.mul_le_mul_right _ hs').trans hR
  have ht : s + 1 ≤ lowerStep a w * s :=
    (show s + 1 ≤ 2 * s by omega).trans (Nat.mul_le_mul_right _ (lowerStep_ge hw ha))
  exact (mul_le_mul_of_nonneg_left (sharp_mono hfree le_rfl ht hp hp') (Nat.cast_nonneg _)).trans
    (hrel.layer hM hp hp' he hc.1 hc.2)

/-- **Noise threshold converse.** High reliability imposes a rate
constraint independent of the block length. -/
theorem Reliable.crowded_threshold (h : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hk : 1 ≤ S.numLogical) (hw : 4 ≤ w)
    (ha : 2 ^ w ≤ a) (hR : S.rank * a ≤ Fintype.card ι)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p)
    (hm : 8 * ε < Fintype.card J) : (lowerStep a w : ℝ) * p < 1 := by
  by_contra! hf
  obtain ⟨s,hs,_,hl⟩ := h.crowded_layer hM hk hw ha hR hp hp' he hact
  have h' := (mul_le_mul_of_nonneg_left
    (sharp_grid_large (lowerStep_ge hw ha) hs hp hp' hf) (Nat.cast_nonneg _)).trans hl
  linarith only [h',hm]

theorem AtDensity.threshold (h : AtDensity n a block p ε) (hw : 4 ≤ w)
    (ha : 2 ^ w ≤ a) (hp : 0 ≤ p) (hp' : p ≤ 1) (he : ε < 1 / 2)
    (hact : 2 * ε < Fintype.card J * p) (hm : 8 * ε < Fintype.card J) :
    (lowerStep a w : ℝ) * p < 1 := by
  obtain ⟨S,M,hM,hk,hR,hrel⟩ := h
  exact hrel.crowded_threshold hM.isGeneratedBy hk hw ha (by simpa using hR)
    hp hp' he hact hm

/-- **Physical cost converse.** The leading denominator is the
optimally tilted binomial exponent. The two logarithmic corrections
do not depend on block length. -/
theorem AtDensity.entropy_cost (h : AtDensity n a block p ε) (hw : 4 ≤ w)
    (ha : 2 ^ w ≤ a)
    (hp : 0 < p) (hp' : p ≤ 1) (he₀ : 0 < ε) (he : ε < 1 / 2)
    (hact : 2 * ε < Fintype.card J * p) (hm : 8 * ε < Fintype.card J) :
    let g := lowerStep a w
    (a : ℝ) * lowerBudget w *
      ((log (Fintype.card J / ε) + 2 * log (g * p) - log 8) / margin g p) ≤ n := by
  intro g
  have hg : 2 ≤ g := lowerStep_ge hw ha
  have hgp₁ : (g : ℝ) * p < 1 := h.threshold hw ha hp.le hp' he hact hm
  have hgp : p < (g : ℝ)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity),mul_comm]
    exact hgp₁
  have hd := margin_pos (by omega : 1 < g) hp hgp
  obtain ⟨S,M,hM,hk,hR,hrel⟩ := h
  obtain ⟨s,hs,hn,hl⟩ := hrel.crowded_layer hM.isGeneratedBy hk hw ha
    (by simpa using hR) hp.le hp' he hact
  rw [Fintype.card_fin] at hn
  have h' := (mul_le_mul_of_nonneg_left (sharp_grid_lower hg hs hp hgp₁.le)
    (Nat.cast_nonneg _)).trans hl
  have hj : 0 < (Fintype.card J : ℝ) := by positivity
  have hlog := log_le_log (by positivity) h'
  rw [log_mul hj.ne' (by positivity),log_mul (by positivity) (by positivity),log_exp,
    log_div (by positivity) (by norm_num),log_pow,log_mul (by norm_num) he₀.ne'] at hlog
  have h8 : log 8 = log 4 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have hu : (log (Fintype.card J / ε) + 2 * log (g * p) - log 8) / margin g p ≤ s := by
    rw [div_le_iff₀ hd,log_div hj.ne' he₀.ne',margin]
    push_cast at hlog
    linarith only [h8,hlog]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (by exact_mod_cast hn)

end StabCode.Memory
