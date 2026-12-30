/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageSizing
import FTQCLean.FT.Counting.LeakageConverse

/-!
# Necessary and sufficient resources for a toric memory with leakage

For the local-stochastic model of `LeakageThresholdDefs`, compare the two
constructive upper bounds with the converse against every record-only Pauli
decoder. Both the lifetime scale of the admissible rate and the power of the
noise rate in the low-noise regime agree. The constants differ.

* `reliableAt_of_fits`: the computed side is sufficient.
* `ReliableAt.bits_le`: a necessary bit budget, including the dependence on time.
* `ReliableAt.wireCost_ge`: a quadratic lower bound on the wire count.
* `ReliableAt.leakage_lt`: a necessary inverse-lifetime rate.
* `failureMass_tendsto_zero_compressed`: exponentially many time blocks are
  possible even when the lifetime varies with the side.
-/

open Finset Filter

namespace Toric.Extraction.Leakage

variable {L T ℓ m k b u v : ℕ} {p pL ε : ℝ} {hL : 2 ≤ L}

open Classical in
/-- One record-only Pauli decoder guarantees failure at most `ε` on every
finite ensemble allowed by the model. -/
def ReliableAt (hL : 2 ≤ L) (T ℓ : ℕ) (p pL ε : ℝ) : Prop :=
  ∃ D : List (Anc L → F2) → Pauli (Edge L),
    ∀ (Ω : Type) [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
      (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → (∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω)) →
      IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL) →
      ∑ ω with RecordFailure hL (A ω) D, w ω ≤ ε

/-- The block decoder witnesses the sufficient side bound. -/
theorem reliableAt_of_fits (hℓ : 1 ≤ ℓ) (hp : 0 ≤ p) (hpL : 0 ≤ pL) (huv : u < v)
    (hq : 161850 * blockRate ℓ p pL ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + ℓ - 1) / ℓ) k L) : ReliableAt fit.1 T ℓ p pL (1 / 2 ^ k) := by
  refine ⟨fun rs => evolved (assignedRounds (Mechanism.estimate fit.1
    (blockFootprint (T := T) ℓ) rs)) 1, ?_⟩
  intro Ω _ A M w hw he hn
  exact block_failureMass_le_of_fits hℓ A M w hw he hp hpL hn huv hq fit

theorem ReliableAt.lower {q δ : ℝ} (h : ReliableAt hL T ℓ p pL ε)
    (hp : 0 ≤ p) (hq : q ≤ pL) (hard : HardEnsemble hL T ℓ q δ) : δ ≤ ε := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨Ω, inst, A, M, w, hw, he, hn, bad⟩ := hard
  exact (bad D).trans (hD Ω A M w hw he (hn.mono fun i => by cases i <;> assumption))

/-- **Necessary rate.** If `m = min ℓ T ≥ 1`, even a constant target strictly
below one half requires `pL < 1/(2m)`, regardless of the lattice side. -/
theorem ReliableAt.leakage_lt (h : ReliableAt hL T ℓ p pL ε)
    (hp : 0 ≤ p) (he : ε < 1 / 2) (hm : 1 ≤ m) (hmℓ : m ≤ ℓ) (hmT : m ≤ T) :
    pL < 1 / (2 * m) := by
  by_contra! hq
  have eq : 2 * (m : ℝ) * (1 / (2 * m)) = 1 := mul_one_div_cancel (by positivity)
  have bad := h.lower hp hq (exists_hard_ensemble hL hm hmT hmℓ (by positivity) eq.le)
  rw [eq, one_pow] at bad
  exact he.not_ge bad

/-- When the failure target is below one half, the saturation in the
spacetime converse can be removed. -/
theorem ReliableAt.spacetime_le (h : ReliableAt hL T ℓ p pL ε)
    (hp : 0 ≤ p) (hpL : 0 ≤ pL) (he : ε < 1 / 2) (hm : 1 ≤ m)
    (hmℓ : m + 1 ≤ ℓ) (hmT : m + 1 ≤ T) :
    (L : ℝ) * ((T - 1) / m : ℕ) * (2 * (m : ℝ) * pL) ^ ((L + 3) / 4) ≤ 2 * ε := by
  have hs : 2 * (m : ℝ) * pL ≤ 1 :=
    (le_div_iff₀' (by positivity)).mp (h.leakage_lt hp he hm (by omega) (by omega)).le
  have bad := h.lower hp le_rfl (exists_hard_ensemble_spacetime hL hm hmT hmℓ hpL hs)
  rcases min_le_iff.mp ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp bad) with h' | h'
  · linarith
  · linarith

/-- **Necessary bit budget.** For target `2⁻ᵏ`, take `b` such that the
effective leak rate `2 m pL` is at least `2⁻ᵇ`. Even the best decoder must
pay both for precision and for the number of possible rows and time windows. -/
theorem ReliableAt.bits_le (h : ReliableAt hL T ℓ p pL (1 / 2 ^ k))
    (hp : 0 ≤ p) (hpL : 0 ≤ pL) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmℓ : m + 1 ≤ ℓ) (hmT : m + 1 ≤ T) (hb : 1 / 2 ^ b ≤ 2 * (m : ℝ) * pL) :
    k + Nat.clog 2 (L * ((T - 1) / m)) ≤ b * ((L + 3) / 4) + 1 := by
  let d := (L + 3) / 4
  let W := L * ((T - 1) / m)
  have hk' : (1 : ℝ) / 2 ^ k < 1 / 2 := by
    have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have bound : (W : ℝ) * (1 / 2 ^ b) ^ d ≤ 2 * (1 / 2 ^ k) := by
    unfold W
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb d)
      (by positivity)).trans (h.spacetime_le hp hpL hk' hm hmℓ hmT)
  rw [one_div_pow, ← pow_mul, ← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), ← pow_succ'] at bound
  have hw : W * 2 ^ k ≤ 2 ^ (b * d + 1) := by exact_mod_cast bound
  have hW : 1 ≤ W := Nat.mul_pos (by omega) ((Nat.le_div_iff_mul_le hm).mpr (by omega))
  have hkd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ hW).trans hw)
  have : Nat.clog 2 W ≤ b * d + 1 - k := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ k)
    rw [← pow_add, Nat.sub_add_cancel hkd]
    exact hw
  change k + Nat.clog 2 W ≤ b * d + 1
  omega

/-- A lower bound on the side using only the inputs. Dropping the number of
rows from `bits_le` costs a logarithmic correction. -/
def sideLower (windows k b : ℕ) :=
  side ((k + Nat.clog 2 windows - 1 + b - 1) / b)

theorem ReliableAt.side_ge (h : ReliableAt hL T ℓ p pL (1 / 2 ^ k))
    (hp : 0 ≤ p) (hpL : 0 ≤ pL) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmℓ : m + 1 ≤ ℓ) (hmT : m + 1 ≤ T) (hb : 1 / 2 ^ b ≤ 2 * (m : ℝ) * pL)
    (hb1 : 1 ≤ b) : sideLower ((T - 1) / m) k b ≤ L := by
  have budget := h.bits_le hp hpL hk hm hmℓ hmT hb
  have := Nat.clog_mono_right 2 (Nat.le_mul_of_pos_left ((T - 1) / m) (by omega : 0 < L))
  have hceil : (k + Nat.clog 2 ((T - 1) / m) - 1 + b - 1) / b ≤ (L + 3) / 4 := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hb1, Nat.succ_mul, mul_comm _ b]
    omega
  unfold sideLower side
  omega

/-- **Necessary number of wires**, for the same four-layer toric circuit and
any record-only Pauli decoder. Compare with `wireCost_le`. -/
theorem ReliableAt.wireCost_ge (h : ReliableAt hL T ℓ p pL (1 / 2 ^ k))
    (hp : 0 ≤ p) (hpL : 0 ≤ pL) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmℓ : m + 1 ≤ ℓ) (hmT : m + 1 ≤ T) (hb : 1 / 2 ^ b ≤ 2 * (m : ℝ) * pL)
    (hb1 : 1 ≤ b) : 4 * sideLower ((T - 1) / m) k b ^ 2 ≤ Fintype.card (Wire L) := by
  rw [card_wire]
  gcongr
  exact h.side_ge hp hpL hk hm hmℓ hmT hb hb1

/-- Long lifetimes are automatically truncated at the duration of the run. -/
theorem footprint_min (ℓ T : ℕ) :
    footprint (L := L) (T := T) (min ℓ T) = footprint ℓ := by
  funext x
  rcases x with i | ⟨w,t⟩
  · rfl
  ext i
  simp only [footprint, mem_filter, mem_univ, true_and]
  have he : i.val.1.val < t.val + min ℓ T ↔ i.val.1.val < t.val + ℓ := by omega
  rw [he]

/-- Convenient uniform inverse-lifetime threshold for the original decoder.
The separate-rate condition `compressedRatio < 1` is more precise. -/
theorem compressedRatio_le_of_rate (hℓ : 1 ≤ ℓ) (hp : 0 ≤ p) (hpL : 0 ≤ pL)
    (h : max p pL ≤ 1 / (5000000 * ℓ)) : compressedRatio ℓ p pL ≤ 121 / 125 := by
  have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hx := (le_div_iff₀ (by positivity)).mp ((le_max_left _ _).trans h)
  have hy := (le_div_iff₀ (by positivity)).mp ((le_max_right _ _).trans h)
  refine (compressedRatio_le hp hpL ℓ).trans ?_
  unfold blockRate
  linarith [le_mul_of_one_le_left hp h1]

private theorem limit_of_bound {f r : ℕ → ℝ} {L M : ℕ → ℕ}
    (grow : Tendsto L atTop atTop)
    (hf : ∀ n, 0 ≤ f n) (hr : ∀ n, 0 ≤ r n)
    {ρ c s : ℝ} {a : ℕ} (hρ : ρ < 1) (bound : ∀ n, r n ≤ ρ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (slow : s * ρ < 1)
    (time : ∀ᶠ n in atTop, (M n : ℝ) ≤ c * (L n : ℝ) ^ a * s ^ ((L n + 3) / 4))
    (upper : ∀ n, f n ≤ (L n : ℝ) * M n / 100 * r n ^ ((L n + 3) / 4) / (1 - r n)) :
    Tendsto f atTop (nhds 0) := by
  let d n := (L n + 3) / 4
  have hd : Tendsto d atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [grow.eventually (eventually_ge_atTop (4 * k))] with n hn
    unfold d
    omega
  have hρ0 := (hr 0).trans (bound 0)
  have ht := ((tendsto_pow_const_mul_const_pow_of_lt_one (a + 1)
    (mul_nonneg hs hρ0) slow).comp hd).const_mul (c * 4 ^ (a + 1) / 100 / (1 - ρ))
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall hf) ?_ ht
  filter_upwards [time] with n hn
  have hL' : (L n : ℝ) ≤ 4 * d n := by
    exact_mod_cast (show L n ≤ 4 * d n by unfold d; omega)
  have hpos := sub_pos.mpr hρ
  have hr0 := hr n
  have hr' := bound n
  have hd' : 0 < 1 - r n := sub_pos.mpr (hr'.trans_lt hρ)
  change f n ≤ _ * ((d n : ℝ) ^ (a + 1) * (s * ρ) ^ d n)
  calc
    _ ≤ _ := upper n
    _ ≤ (4 * (d n : ℝ)) * (c * (4 * (d n : ℝ)) ^ a * s ^ d n) / 100 *
        ρ ^ d n / (1 - ρ) := by
      have htime : (M n : ℝ) ≤ c * (4 * (d n : ℝ)) ^ a * s ^ d n := hn.trans (by gcongr)
      gcongr
    _ = _ := by rw [mul_pow, mul_pow s, pow_succ, pow_succ]; ring

/-- **Memory for exponentially many lifetime-sized windows.** The side
tends to infinity. The lifetime, both rates and the noise distribution can
all vary with it. A polynomial times `s^⌈L/4⌉` time blocks is allowed whenever
`s ρ < 1` for a uniform upper bound `ρ < 1` on the ratio. -/
theorem failureMass_tendsto_zero_compressed {L T ℓ : ℕ → ℕ} (hL : ∀ n, 2 ≤ L n)
    (grow : Tendsto L atTop atTop) (hℓ : ∀ n, 1 ≤ ℓ n)
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (A : ∀ n, Ω n → FaultAssignment (L n) (T n))
    (M : ∀ n, Ω n → Finset (Mech (L n) (T n))) (w : ∀ n, Ω n → ℝ)
    (hw : ∀ n ω, 0 ≤ w n ω)
    (hexp : ∀ n ω, Mechanism.Explains (footprint (ℓ n)) (A n ω) (M n ω))
    {p pL : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hpL : ∀ n, 0 ≤ pL n)
    (noise : ∀ n, IsLocalStochastic (Mechanism.mechanismLaw (M n) (w n)) (rate (p n) (pL n)))
    {ρ c s : ℝ} {a : ℕ} (hρ : ρ < 1) (bound : ∀ n, compressedRatio (ℓ n) (p n) (pL n) ≤ ρ)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (slow : s * ρ < 1)
    (time : ∀ᶠ n in atTop, (((T n + ℓ n - 1) / ℓ n : ℕ) : ℝ) ≤
      c * (L n : ℝ) ^ a * s ^ ((L n + 3) / 4)) :
    Tendsto (fun n => Mechanism.failureMass (hL n) (footprint (ℓ n)) (A n) (w n))
      atTop (nhds 0) := by
  refine limit_of_bound grow (fun n => sum_nonneg fun ω _ => hw n ω)
    ?_ hρ bound hc hs slow time ?_
  · intro n
    have := hp n
    have := hpL n
    unfold compressedRatio blockRate
    positivity
  · exact fun n => failureMass_le_compressed (hL n) (hℓ n) (A n) (M n) (w n) (hw n)
      (hexp n) (hp n) (hpL n) (noise n) ((bound n).trans_lt hρ)

end Toric.Extraction.Leakage
