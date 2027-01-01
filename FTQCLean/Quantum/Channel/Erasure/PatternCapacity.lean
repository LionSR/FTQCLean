/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Coupled
import FTQCLean.FT.Erasure.Capacity.RandomFidelity

/-!
# Operational rates for a sequence of flagged erasure channels

A sequence specifies one joint law on all n physical flags at each n.
There is no stationarity or tensor-power hypothesis. Rates use the same
eventual block-length and entanglement-fidelity criterion as
Capacity.IsAchievableQRate. Both encoder and decoder may be arbitrary
trace-preserving quantum channels. Rates are in qubits per physical qubit.
-/

open Finset Filter Real
open scoped Topology

namespace PatternLoss

section Block

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  {loss : Ω → Finset ι} {w : Ω → ℝ}

/-- An M-dimensional code with entanglement error at most ε. -/
def CanTransmit (loss : Ω → Finset ι) (w : Ω → ℝ) (M : ℕ) (ε : ℝ) : Prop :=
  ∃ (enc : KrausFamily (Fin M) (ι → F2)) (dec : KrausFamily (ι → Option F2) (Fin M)),
    enc.IsTP ∧ dec.IsTP ∧ 1 - ε ≤ fidelity loss w enc dec

theorem CanTransmit.of_stabilizer {M : ℕ} {ε : ℝ} {S : StabCode ι}
    (U : Encoder S.codeSpace (Fin M)) {D : KrausFamily (ι → Option F2) (Fin M)}
    (hd : D.IsTP) (he : 1 - fidelity loss w (KrausFamily.single U.toMatrix) D ≤ ε) :
    CanTransmit loss w M ε := by
  refine ⟨_, D, ?_, hd, sub_le_comm.1 he⟩
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, U.isometry]

theorem CanTransmit.one (loss : Ω → Finset ι) (hw : ∀ a, 0 ≤ w a)
    (hs : ∑ a, w a = 1) {ε : ℝ} (hε : 0 ≤ ε) : CanTransmit loss w 1 ε := by
  obtain ⟨S, _, U, D, hd, hf⟩ := exists_fidelity_ge loss (Nat.zero_le _) hw
  have ha : 1 ≤ dyadicFidelity 0 := by simpa using inv_le_dyadicFidelity (le_refl 0)
  have hh : 1 ≤ ∑ a, w a * dyadicFidelity 0 := by rw [← sum_mul, hs, one_mul]; exact ha
  simp only [StabCode.erasureMoment, StabCode.logicalFraction, pow_zero, sub_self,
    mul_zero, zero_div] at hf
  exact CanTransmit.of_stabilizer U hd ((sub_nonpos.2 (hh.trans hf)).trans hε)

end Block

section Sequence

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
  {loss : ∀ n, Ω n → Finset (Fin n)} {w : ∀ n, Ω n → ℝ} {R ρ : ℝ}

/-- Eventual achievability at all sufficiently large block lengths. -/
def Achievable (loss : ∀ n, Ω n → Finset (Fin n)) (w : ∀ n, Ω n → ℝ) (R : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ M : ℕ, 0 < M ∧ R - ε ≤ logb 2 M / n ∧
    CanTransmit (loss n) (w n) M ε

/-- Expected fraction of erased sites. The value at zero is immaterial. -/
noncomputable def fraction (loss : ∀ n, Ω n → Finset (Fin n))
    (w : ∀ n, Ω n → ℝ) (n : ℕ) : ℝ :=
  (∑ a, w n a * (loss n a).card) / n

theorem Achievable.mono {R' : ℝ} (h : Achievable loss w R) (hr : R' ≤ R) :
    Achievable loss w R' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  obtain ⟨M, hm, hr', hc⟩ := hn
  exact ⟨M, hm, by linarith, hc⟩

/-- Rounding to whole logical qubits costs at most one qubit. The case
of a nonpositive target rate uses the one-dimensional code. -/
theorem achievable_of_codes (hw : ∀ n a, 0 ≤ w n a) (hs : ∀ n, ∑ a, w n a = 1)
    (hR : R ≤ 1)
    (h : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k ≤ n → (k : ℝ) ≤ (R - δ) * n →
      CanTransmit (loss n) (w n) (2 ^ k) δ) :
    Achievable loss w R := by
  intro ε hε
  by_cases hsmall : R ≤ ε
  · exact Eventually.of_forall fun n => ⟨1, by decide, by simpa using sub_nonpos.2 hsmall,
      CanTransmit.one (loss n) (hw n) (hs n) hε.le⟩
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [h _ hhalf, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2 / ε))] with n hc hn
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ hε] at hn
  let k := ⌊(R - ε / 2) * n⌋₊
  have hk : (k : ℝ) ≤ (R - ε / 2) * n := Nat.floor_le
    (mul_nonneg (by linarith) hn'.le)
  have hl : k ≤ n := Nat.cast_le (α := ℝ) |>.1
    (hk.trans (mul_le_of_le_one_left hn'.le (by linarith)))
  refine ⟨2 ^ k, by positivity, ?_, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one (by norm_num),
      mul_one, le_div_iff₀ hn']
    have := Nat.lt_floor_add_one ((R - ε / 2) * n)
    change _ < (k : ℝ) + 1 at this
    linarith
  · obtain ⟨enc, dec, he, hd, hf⟩ := hc k hl hk
    exact ⟨enc, dec, he, hd, by linarith⟩

theorem fraction_le_half {n : ℕ} (Q : ErasurePairing (loss n) (w n))
    (hs : ∑ a, w n a = 1) : fraction loss w n ≤ 1 / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fraction]
  rw [fraction, sum_siteRate, div_le_iff₀ (by positivity)]
  exact (sum_le_sum (s := univ) fun i _ => Q.siteRate_le_half hs i).trans_eq (by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_comm])

/-- As a code is required at every sufficiently large block length,
the dual bound need only hold on an unbounded subsequence. -/
theorem Achievable.le_of_frequent_commonBound (h : Achievable loss w R) (hw : ∀ n a, 0 ≤ w n a)
    (hs : ∀ n, ∑ a, w n a = 1) (hr : 0 ≤ ρ)
    (hq : ∃ᶠ n : ℕ in atTop, CommonBound (loss n) (w n) (ρ * n)) : R ≤ ρ := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  suffices R ≤ ρ * log 2 / log 2 by rwa [mul_div_cancel_right₀ _ hlog.ne'] at this
  refine Capacity.le_div_log_two_of_frequent_code_bound (mul_nonneg hr hlog.le) fun ε hε => ?_
  refine (hq.and_eventually (h ε hε)).mono ?_
  rintro n ⟨hq', M, hM, hrate, enc, dec, he, hd, hf⟩
  let : NeZero M := ⟨hM.ne'⟩
  refine ⟨M, hrate, _, hf, fun _ => ?_⟩
  have ht := hq'.log_le (hw n) (hs n) he hd
  rw [ZMod.card, Nat.cast_ofNat, mul_comm ρ, mul_assoc] at ht
  exact ht

/-- **Operational converse.** A dual bound on common survivors at
every sufficiently large n bounds unrestricted quantum encoders. -/
theorem Achievable.le_of_commonBound (h : Achievable loss w R) (hw : ∀ n a, 0 ≤ w n a)
    (hs : ∀ n, ∑ a, w n a = 1) {b : ℕ → ℝ}
    (hq : ∀ᶠ n : ℕ in atTop, CommonBound (loss n) (w n) (b n))
    (hρ : Tendsto (fun n => b n / n) atTop (𝓝 ρ)) : R ≤ ρ := by
  have hr : 0 ≤ ρ := ge_of_tendsto hρ
    (hq.mono fun n hq' => div_nonneg hq'.nonneg (Nat.cast_nonneg _))
  by_contra! hc
  let r := (R + ρ) / 2
  have hr₀ : 0 ≤ r := by unfold r; linarith
  have hlim : ∀ᶠ n : ℕ in atTop, b n / n < r :=
    hρ.eventually (gt_mem_nhds (by unfold r; linarith))
  suffices R ≤ r by unfold r at this; linarith
  refine h.le_of_frequent_commonBound hw hs hr₀ (Eventually.frequently ?_)
  filter_upwards [hq, hlim, eventually_gt_atTop 0] with n hq' hfrac hpos
  exact hq'.mono ((div_lt_iff₀ (by positivity)).1 hfrac).le

/-- In particular a disjoint self-coupling gives the mean-loss bound. -/
theorem Achievable.le_of_pairing (h : Achievable loss w R) (hw : ∀ n a, 0 ≤ w n a)
    (hs : ∀ n, ∑ a, w n a = 1)
    (hq : ∀ᶠ n : ℕ in atTop, Nonempty (ErasurePairing (loss n) (w n)))
    (hρ : Tendsto (fraction loss w) atTop (𝓝 ρ)) : R ≤ 1 - 2 * ρ := by
  refine h.le_of_commonBound hw hs
    (b := fun n => (n : ℝ) - 2 * ∑ a, w n a * (loss n a).card)
    (hq.mono fun n ⟨Q⟩ => by simpa only [Fintype.card_fin] using Q.commonBound (hs n)) ?_
  refine (tendsto_const_nhds.sub (hρ.const_mul 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [fraction, sub_div, div_self (by positivity : (n : ℝ) ≠ 0), mul_div_assoc]

end Sequence

end PatternLoss
