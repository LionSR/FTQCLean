/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.RateUpper
import FTQCLean.FT.Noise.Reports.BinaryRate

/-!
# Optimal check fraction at low local-stochastic noise

New inverse sizing theorem. Write `b = ⌊log₂(1/p)⌋ ≥ 16`. When the
whole-run guarantee forces correction of a single error, every nonempty
reliable block spends more than `p(b−5)` of its qubits on redundancy.
A check fraction at most `p(b+11)` suffices for arbitrary duration and
precision. In particular there is no multiplicative loss from dyadic
rounding, no extra `log log` factor, and no independence requirement.
-/

open Finset Real Filter Topology BinaryRate

namespace StabCode.Memory

variable {ι κ κ' J B : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [DecidableEq B] {S : StabCode ι} {M : κ → Pauli ι} {N : κ' → Pauli ι}
  {block : J → B} {p ε : ℝ} {b n : ℕ}

/-- Perfect syndrome records carry identical information for every
generating family, including families with redundant checks. -/
theorem Reliable.change_checks (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hN : S.IsGeneratedBy N) : Reliable S N block p ε := by
  classical
  obtain ⟨q,hq⟩ := CosetDecoding.exists_isMinWeightDecoder (sympSyndrome N) Symp.weight
  obtain ⟨Q,hQ⟩ := hr
  let R : Recovery ι κ' J B := fun σ => Q (fun j => sympSyndrome M (q (σ j)))
  have hh (e : Symp ι F2) : sympSyndrome M (q (sympSyndrome N e)) = sympSyndrome M e :=
    (hM.sympSyndrome_eq_iff _ _).mpr ((hN.sympSyndrome_eq_iff _ _).mp (hq e).1)
  refine ⟨R,fun w hw E hE => ?_⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw.nonneg _)) (hQ w hw E hE)
  intro U hU
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simpa only [Fails,R,hh] using (mem_filter.mp hU).2

private theorem quadratic (hb : 16 ≤ b) : 4 * (b + 11) ^ 2 < 2 ^ b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ 2]
    nlinarith

private theorem clog_range (hb : 16 ≤ b) :
    let w := b - Nat.clog 2 b
    4 ≤ w ∧ b - 4 ≤ lowerBudget w ∧ upperBudget (w + 1) ≤ b + 10 ∧
      2 ^ w * b ≤ 2 ^ b ∧ 2 ^ (b + 1) ≤ 2 ^ (w + 1 + 1) * b := by
  intro w
  let u := Nat.clog 2 b
  have hu : 2 ≤ u := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have h₁ : 2 ^ u < 2 * b := by
    have h := Nat.pow_lt_of_lt_clog (show u - 1 < Nat.clog 2 b from
      (by omega : u - 1 < u))
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ u),pow_succ']
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  have h₂ : 2 * u ≤ b := by
    rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2),mul_comm 2 u,pow_mul]
    have h := Nat.pow_le_pow_left h₁.le 2
    nlinarith only [h,quadratic hb,Nat.zero_le b]
  have hw : w = b - u := rfl
  have he : w + u = b := by omega
  have hw' : 4 ≤ w := by omega
  have hl : u - 2 ≤ Nat.log 2 w := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    have hx : 2 ^ (u - 2) * 4 = 2 ^ u := by
      rw [show 4 = 2 ^ 2 by rfl,← pow_add,Nat.sub_add_cancel hu]
    omega
  have h₃ : Nat.clog 2 (w + 1) ≤ u := Nat.clog_mono_right _ (by omega)
  refine ⟨hw',by unfold lowerBudget; omega,by unfold upperBudget price; omega,?_,?_⟩
  · have h := Nat.mul_le_mul_left (2 ^ w) (Nat.le_pow_clog (by decide : 1 < 2) b)
    change 2 ^ w * b ≤ 2 ^ w * 2 ^ u at h
    rwa [← pow_add,he] at h
  · have h := Nat.mul_le_mul_left (2 ^ w) h₁.le
    rw [← pow_add,he] at h
    rw [pow_succ 2 b,pow_succ 2 (w + 1),pow_succ 2 w]
    linarith

private theorem small_product (hb : 16 ≤ b) (hp : 0 < p) (hp' : p ≤ 1 / 2 ^ b) :
    4 * p * (b + (11 : ℝ)) ^ 2 < 1 := by
  have h : (4 : ℝ) * (b + (11 : ℝ)) ^ 2 < 2 ^ b := by exact_mod_cast quadratic hb
  have hu := (le_div_iff₀ (by positivity)).mp hp'
  linarith only [hu,mul_lt_mul_of_pos_left h hp]

variable [Nonempty J]

/-- A necessary check fraction for *each* code, irrespective of its
size, degeneracy or check weights. -/
theorem Reliable.check_fraction (hr : Reliable S M block p ε)
    (hM : S.IsGeneratedBy M) (hk : 1 ≤ S.numLogical) (hb : 16 ≤ b)
    (hp : 0 < p) (hp' : p ≤ 1 / 2 ^ b) (he : ε < 1 / 2)
    (hact : 2 * ε < Fintype.card J * p) :
    p * (b - (5 : ℝ)) * Fintype.card ι < S.rank := by
  by_contra! hbad
  have hb' : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have hq : p ≤ 1 / 4 :=
    hp'.trans (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ b)))
  have hm : 8 * ε < Fintype.card J := by
    linarith only [hact,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]
  let w := b - Nat.clog 2 b
  obtain ⟨hw,hl,_,h₂,_⟩ := clog_range hb
  let x := p * (b - (4 : ℝ))
  have hx : 0 < x := mul_pos hp (by linarith)
  let a := ⌈1 / x⌉₊ + 1
  have ha : 2 ^ w ≤ a := by
    apply Nat.le_succ_of_le
    refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Nat.le_ceil _))
    rw [le_div_iff₀ hx,Nat.cast_pow,Nat.cast_ofNat]
    have hh : (2 : ℝ)^w * b ≤ 2 ^ b := by exact_mod_cast h₂
    unfold x
    linarith only [mul_le_mul_of_nonneg_right hh hp.le,
      (le_div_iff₀ (by positivity)).mp hp',mul_pos (by positivity : (0 : ℝ) < 2 ^ w) hp]
  have hc : p * (b - (5 : ℝ)) * a ≤ 1 := by
    have hu : (a : ℝ) < 1 / x + 2 := by
      unfold a
      push_cast
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / x)]
    have h₁ := small_product hb hp hp'
    have h₃ : 2 * p * (b - 5 : ℝ) * (b - 4 : ℝ) ≤ 1 := by
      nlinarith only [h₁, hp, mul_pos hp (by positivity : (0 : ℝ) < b),
        mul_nonneg hp.le (sq_nonneg (b : ℝ))]
    refine (mul_le_mul_of_nonneg_left hu.le (mul_nonneg hp.le (by linarith))).trans ?_
    unfold x
    have h : 0 < (b : ℝ) - 4 := by linarith
    rw [mul_add,mul_one_div, mul_div_mul_left _ _ hp.ne', ← le_sub_iff_add_le,div_le_iff₀ h]
    linarith only [h₃]
  have hsize : S.rank * a ≤ Fintype.card ι := by
    have h := mul_le_mul_of_nonneg_right hbad (Nat.cast_nonneg (α := ℝ) a)
    rw [mul_right_comm] at h
    exact_mod_cast h.trans (mul_le_of_le_one_left (by positivity) hc)
  have hhigh : 1 ≤ (lowerStep a w : ℝ) * p := by
    have hh : (b : ℝ) - 4 ≤ lowerBudget w := by
      have hv : (↑(b - 4) : ℝ) ≤ lowerBudget w := by exact_mod_cast hl
      rwa [Nat.cast_sub (by omega : 4 ≤ b),Nat.cast_ofNat] at hv
    have h₁ : 1 ≤ (⌈1 / x⌉₊ : ℝ) * x := (div_le_iff₀ hx).mp (Nat.le_ceil _)
    rw [lowerStep,show a - 1 = ⌈1 / x⌉₊ by unfold a; omega,Nat.cast_mul,mul_assoc]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    unfold x
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hh hp.le
  have hh := hr.crowded_threshold hM hk hw ha hsize hp.le (by linarith) he hact hm
  exact hhigh.not_gt hh

/-- Sites per check, selected directly from the physical noise rate. -/
noncomputable def sitesPerCheck (b : ℕ) (p : ℝ) := ⌈1 / (p * (b + (11 : ℝ)))⌉₊

/-- Choose the number of sites for one block. This formula uses
only the physical rate, the binary precision of that rate, the
number of block-rounds and the whole-run error budget. -/
noncomputable def fractionPlan (b m : ℕ) (p ε : ℝ) :=
  collisionPlan (sitesPerCheck b p) (b - Nat.clog 2 b + 1) m p ε

private theorem density_spec (hb : 16 ≤ b) (hp : 0 < p)
    (hl : 1 / 2 ^ (b + 1) ≤ p) (hu : p ≤ 1 / 2 ^ b) :
    let w := b - Nat.clog 2 b + 1
    let a := sitesPerCheck b p
    4 ≤ w ∧ 1 < a ∧ a ≤ 2 ^ (w + 1) ∧ p < (upperStep a w : ℝ)⁻¹ ∧
      1 ≤ p * (b + (11 : ℝ)) * a := by
  intro w a
  obtain ⟨hw,_,hbudget,_,h₂⟩ := clog_range hb
  let x := p * (b + (11 : ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hb' : (16 : ℝ) ≤ b := by exact_mod_cast hb
  have hsmall := small_product hb hp hu
  have hx' : x < 1 := by
    unfold x
    nlinarith only [hsmall,hp,mul_pos hp (by positivity : (0 : ℝ) < b),
      mul_nonneg hp.le (sq_nonneg (b : ℝ))]
  have ha : 1 < a := by
    rw [show a = ⌈1 / x⌉₊ from rfl,Nat.lt_ceil,Nat.cast_one]
    exact (one_lt_div hx).mpr hx'
  have h₁ : (a : ℝ) * (p * (b + (10 : ℝ))) < 1 := by
    have ha' : (a : ℝ) < 1 / x + 1 := Nat.ceil_lt_add_one (by positivity)
    refine (mul_lt_mul_of_pos_right ha' (by positivity :
      (0 : ℝ) < p * (b + (10 : ℝ)))).trans ?_
    unfold x
    rw [add_mul,one_mul,one_div,inv_mul_eq_div,mul_div_mul_left _ _ hp.ne',
      ← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    nlinarith only [hsmall,hp,mul_pos hp (by positivity : (0 : ℝ) < b),
      mul_nonneg hp.le (sq_nonneg (b : ℝ))]
  refine ⟨by unfold w; omega,ha,?_,?_,?_⟩
  · rw [show a = ⌈1 / x⌉₊ from rfl,Nat.ceil_le,div_le_iff₀ hx,Nat.cast_pow,Nat.cast_ofNat]
    have h₂' : (2 : ℝ)^(b + 1) ≤ 2 ^ (w + 1) * b := by exact_mod_cast h₂
    have hm := (div_le_iff₀ (by positivity)).mp hl
    unfold x
    linarith only [hm,mul_le_mul_of_nonneg_left h₂' hp.le,
      mul_pos hp (by positivity : 0 < (2 : ℝ)^(w + 1))]
  · have hgp : 0 < (upperStep a w : ℝ) := by
      exact_mod_cast (show 0 < upperStep a w from lt_of_lt_of_le (by decide) (upperStep_ge ha w))
    have hb'' : (upperBudget w : ℝ) ≤ b + (10 : ℝ) := by exact_mod_cast hbudget
    rw [← one_div,lt_div_iff₀ hgp,upperStep,Nat.cast_mul,mul_left_comm]
    exact lt_of_le_of_lt (by gcongr) h₁
  · rw [mul_comm]
    exact (div_le_iff₀ hx).mp (Nat.le_ceil _)

/-- **Sufficient check fraction.** The advertised length works even
if accuracy and the number of stages grow arbitrarily quickly. -/
theorem fraction_plan_works (block : J → B) (hb : 16 ≤ b) (hp : 0 < p)
    (hl : 1 / 2 ^ (b + 1) ≤ p) (hu : p ≤ 1 / 2 ^ b) (he : 0 < ε) (he' : ε < 1) :
    let n := fractionPlan b (Fintype.card J) p ε
    ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
      S.IsBasis M ∧ 1 ≤ S.numLogical ∧ Reliable S M block p ε ∧
        (S.rank : ℝ) ≤ p * (b + (11 : ℝ)) * n := by
  intro n
  obtain ⟨hw,ha,ha',hgp,h₁⟩ := density_spec hb hp hl hu
  obtain ⟨S,M,hM,hk,hr,h⟩ := collision_plan_works block hw ha ha' hp hgp he he'
  refine ⟨S,M,hM,hk,h,?_⟩
  have h₂ : (S.rank : ℝ) * sitesPerCheck b p ≤ n := by exact_mod_cast hr
  have h₃ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) S.rank)
  rw [one_mul,mul_assoc,mul_comm (sitesPerCheck b p : ℝ)] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

/-- All redundant fractions attained by reliable nonempty blocks. -/
def fractions (block : J → B) (p ε : ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ 1 ≤ S.numLogical ∧ Reliable S M block p ε ∧ (S.rank : ℝ) / n = x}

/-- Optimal fraction, as an infimum over finite stabilizer blocks. -/
noncomputable def leastFraction (block : J → B) (p ε : ℝ) :=
  sInf (fractions block p ε)

/-- The best and worst endpoints differ by just `16p`. Both
endpoints use the same whole-run error criterion. -/
theorem fraction_bounds (block : J → B) (hb : 16 ≤ b) (hp : 0 < p)
    (hl : 1 / 2 ^ (b + 1) ≤ p) (hu : p ≤ 1 / 2 ^ b)
    (he : 0 < ε) (he' : ε < 1 / 2) (hact : 2 * ε < Fintype.card J * p) :
    p * (b - (5 : ℝ)) ≤ leastFraction block p ε ∧
      leastFraction block p ε ≤ p * (b + (11 : ℝ)) := by
  have hbnd : p * (b - (5 : ℝ)) ∈ lowerBounds (fractions block p ε) := by
    rintro x ⟨n,S,M,hM,hk,hr,rfl⟩
    have hn := S.rank_add_numLogical
    rw [Fintype.card_fin] at hn
    have hn' : 0 < n := by omega
    have h := hr.check_fraction hM.isGeneratedBy hk hb hp hu he' hact
    rw [Fintype.card_fin] at h
    exact (le_div_iff₀ (by positivity)).mpr h.le
  obtain ⟨S,M,hM,hk,hr,h⟩ := fraction_plan_works block hb hp hl hu he (by linarith)
  let n := fractionPlan b (Fintype.card J) p ε
  have hc : (S.rank : ℝ) / n ∈ fractions block p ε := ⟨n,S,M,hM,hk,hr,rfl⟩
  have hn : 0 < n := by
    have h' := S.rank_add_numLogical
    rw [Fintype.card_fin] at h'
    change S.rank + S.numLogical = n at h'
    omega
  exact ⟨le_csInf ⟨_,hc⟩ hbnd,(csInf_le ⟨_,hbnd⟩ hc).trans
    ((div_le_iff₀ (by positivity)).mpr h)⟩

/-- The check cost has the same leading constant as `p log₂(1/p)`.
The underlying stage and block types, the assignment, the noise and
the accuracy target may all vary. -/
theorem fraction_limit {α : Type*} {l : Filter α} {P E : α → ℝ}
    {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)] (schedule : ∀ i, I i → D i)
    (hp : Tendsto P l (𝓝[>] 0))
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i) :
    Tendsto (fun i => leastFraction (schedule i) (P i) (E i) / (P i * bits (P i)))
      l (𝓝 1) := by
  have ht := tendsto_bits hp
  have hlo : Tendsto (fun i => 1 - 6 / bits (P i)) l (𝓝 1) := by
    simpa using (ht.const_div_atTop 6).const_sub 1
  have hhi : Tendsto (fun i => 1 + 11 / bits (P i)) l (𝓝 1) := by
    simpa using (ht.const_div_atTop 11).const_add 1
  have h : ∀ᶠ i in l, 1 - 6 / bits (P i) ≤
      leastFraction (schedule i) (P i) (E i) / (P i * bits (P i)) ∧
      leastFraction (schedule i) (P i) (E i) / (P i * bits (P i)) ≤ 1 + 11 / bits (P i) := by
    filter_upwards [he,hp.eventually self_mem_nhdsWithin,ht.eventually (eventually_ge_atTop 16)]
      with i hi hp₀ hb
    change 0 < P i at hp₀
    have h₁ : 0 < bits (P i) := by linarith
    obtain ⟨hl,hu⟩ := floor_band hp₀ h₁.le
    have h₂ : 16 ≤ ⌊bits (P i)⌋₊ := Nat.le_floor (by simpa using hb)
    obtain ⟨h₃,h₄⟩ := fraction_bounds (schedule i) h₂ hp₀ hl hu hi.1 hi.2.1 hi.2.2
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    rw [sub_mul,add_mul,one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← mul_assoc,← mul_assoc,mul_div_cancel_right₀ _ h₁.ne',mul_div_cancel_right₀ _ h₁.ne']
    constructor
    · refine le_trans ?_ h₃
      linarith only [mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (bits (P i))) hp₀]
    refine h₄.trans ?_
    linarith only [mul_le_mul_of_nonneg_left (Nat.floor_le h₁.le) hp₀.le]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

end StabCode.Memory
