/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageCollapse
import FTQCLean.FT.Counting.LeakageResources
import FTQCLean.FT.Counting.LeakageFlagSizing

/-!
# Maximum leakage rate with independent starts

Compare two information sets at the same product mechanism law. A blind
decoder gets the ordinary record only. The informed decoder can additionally
use the full set of leakage starts. The upper bound on the rate applies
even with this much information, while the sufficient bound needs only
one bit per block. In both cases the decoder must work against every
Pauli labelling allowed by the footprints.

Both optimal rates are of order `1 / min ℓ T` when the side is sized for
the number of lifetime windows and the target accuracy. This is a statement
about rates of the physical mechanism law. The Pauli labels on affected
locations need not be independent.
-/

open Finset

namespace Toric.Extraction.Leakage

variable {L T m ℓ u v k : ℕ} {p ε : ℝ} {hL : 2 ≤ L} {f : Bool}

open Classical in
/-- A fixed decoder works for all label ensembles with independent leak
starts of rate `p` and no ordinary faults. -/
def Guarantees (hL : 2 ≤ L) (ℓ : ℕ) (p ε : ℝ)
    (D : Finset (Mech L T) → Idle.Decoder L) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) → (∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω)) →
    Mechanism.mechanismLaw M w = faultWeight (rate 0 p) →
    ∑ ω with RecordFailure hL (A ω) (D (M ω)), w ω ≤ ε

/-- If `f = false` the decoder only gets the record. If `f = true` it
also gets every mechanism. This choice changes no noise parameters. -/
def IndependentAt (hL : 2 ≤ L) (T ℓ : ℕ) (f : Bool) (p ε : ℝ) : Prop :=
  ∃ D : Finset (Mech L T) → Idle.Decoder L,
    Guarantees hL ℓ p ε (fun M => D (if f then M else ∅))

theorem pure_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset (Mech L T)) :
    0 ≤ faultWeight (rate 0 p) S :=
  faultWeight_nonneg (fun x => by cases x <;> simp [rate, hp])
    (fun x => by cases x <;> simp [rate, hp']) S

theorem independent_noise {Ω : Type*} [Fintype Ω] {M : Ω → Finset (Mech L T)}
    {w : Ω → ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h : Mechanism.mechanismLaw M w = faultWeight (rate 0 p)) :
    IsLocalStochastic (Mechanism.mechanismLaw M w) (rate 0 p) := by
  rw [h]
  exact isLocalStochastic_faultWeight (fun x => by cases x <;> simp [rate, hp])
    (fun x => by cases x <;> simp [rate, hp'])

theorem ReliableAt.independent (h : ReliableAt hL T ℓ 0 p ε) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : Bool) : IndependentAt hL T ℓ f p ε := by
  obtain ⟨D, hD⟩ := h
  exact ⟨fun _ => D, fun Ω _ A M w hw he hn => hD Ω A M w hw he (independent_noise hp hp' hn)⟩

theorem IndependentAt.informed (h : IndependentAt hL T ℓ f p ε) :
    IndependentAt hL T ℓ true p ε := by
  obtain ⟨D, hD⟩ := h
  exact ⟨fun M => D (if f then M else ∅), hD⟩

/-- **Coarse flags suffice** even if the optimization allows every
mechanism and its time as side information. -/
theorem independentAt_flags (hm : m = min ℓ T) (hm' : 1 ≤ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (huv : u < v) (hr : 805 * m * p ≤ (u : ℝ) / v)
    (fit : Flags.Fits u v ((T + m - 1) / m) k L) :
    IndependentAt fit.1 T ℓ true p (1 / 2 ^ k) := by
  refine ⟨fun M => Flags.recover fit.1 (Flags.flags hm' M), ?_⟩
  intro Ω _ A M w hw he hn
  exact Flags.failure_le_of_fits hm' A M w hw
    (fun ω => by rw [hm, footprint_min]; exact he ω) le_rfl hp
    (independent_noise hp hp' hn) huv ((Flags.ratio_pure_le hp m).trans hr) fit

/-- Record-only sufficient condition with the same effective lifetime. -/
theorem independentAt_blind (hm : m = min ℓ T) (hm' : 1 ≤ m)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (huv : u < v) (hr : 647400 * m * p ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + m - 1) / m) k L) :
    IndependentAt fit.1 T ℓ false p (1 / 2 ^ k) := by
  have h := reliableAt_of_fits hm' (p := 0) le_rfl hp huv (by unfold blockRate; linarith) fit
  obtain ⟨D, hD⟩ := h.independent hp hp' false
  refine ⟨D, ?_⟩
  intro Ω _ A M w hw he hn
  exact hD Ω A M w hw (fun ω => by rw [hm, footprint_min]; exact he ω) hn

/-- The reported or hidden mechanism list does not let the memory wait
past this lifetime. In particular the obstruction applies to every
choice of `L`. -/
theorem IndependentAt.survival (h : IndependentAt hL T ℓ f p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (heps : ε < 15 / 32) (hT : 1 ≤ T) :
    1 / 2 < (1 - p) ^ min ℓ T := by
  obtain ⟨D, hd⟩ := h.informed
  by_contra! hs
  have hm := min_le_right ℓ T
  have hu := hd (Idle.Sample L T) (Idle.assignment hm hT) Prod.fst (Idle.weight p)
    (Idle.weight_nonneg hp hp') (Idle.explains hm hT (min_le_left ℓ T)) (Idle.mechanism_law p)
  exact heps.not_ge ((Idle.failure_ge_half_erased hm hT hL D hp hp' hs).trans hu)

theorem IndependentAt.leakage_lt (h : IndependentAt hL T ℓ f p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (heps : ε < 15 / 32) (hT : 1 ≤ T) :
    (min ℓ T : ℕ) * p < Real.log 2 := by
  by_contra! hh
  exact (h.survival hp hp' heps hT).not_ge (Idle.survival_le hp' (by norm_num) hh)

/-- Supremum over leakage rates at which a decoder exists. -/
noncomputable def maxIndependentLeakage (hL : 2 ≤ L) (T ℓ : ℕ) (f : Bool) (ε : ℝ) : ℝ :=
  sSup {p | 0 ≤ p ∧ p ≤ 1 ∧ IndependentAt hL T ℓ f p ε}

theorem IndependentAt.rate_bounds (h : IndependentAt hL T ℓ f p ε)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (heps : ε < 15 / 32) (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ) :
    p ≤ maxIndependentLeakage hL T ℓ f ε ∧
      maxIndependentLeakage hL T ℓ f ε ≤ Real.log 2 / (min ℓ T : ℕ) := by
  have hm : (0 : ℝ) < (min ℓ T : ℕ) := by exact_mod_cast (show 0 < min ℓ T by omega)
  let S := {q | 0 ≤ q ∧ q ≤ 1 ∧ IndependentAt hL T ℓ f q ε}
  have mem : p ∈ S := ⟨hp, hp', h⟩
  have bound : ∀ q ∈ S, q ≤ Real.log 2 / (min ℓ T : ℕ) := by
    rintro q ⟨hq, hq', H⟩
    exact (le_div_iff₀' hm).mpr (H.leakage_lt hq hq' heps hT).le
  exact ⟨le_csSup ⟨_, fun q => bound q⟩ mem, csSup_le ⟨_, mem⟩ bound⟩

/-- **Inverse-lifetime scaling for the same independent law.** For
ratio `1/2` the constants in the sufficient rate are `1610` with flags
and `1294800` without. The converse applies to both. Each variant only
needs the side required by its own sizing test. -/
theorem maxIndependentLeakage_bounds (hT : 1 ≤ T) (hℓ : 1 ≤ ℓ)
    (hm : m = min ℓ T) (hk : 2 ≤ k) (hL : 2 ≤ L) (f : Bool)
    (fit : if f then Flags.Fits 1 2 ((T + m - 1) / m) k L else Fits 1 2 ((T + m - 1) / m) k L) :
    1 / ((if f then 1610 else 1294800) * (m : ℝ)) ≤ maxIndependentLeakage hL T ℓ f (1 / 2 ^ k) ∧
      maxIndependentLeakage hL T ℓ f (1 / 2 ^ k) ≤ Real.log 2 / m := by
  have hm' : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm'
  have hm0 : (0 : ℝ) < m := by linarith
  have heps : (1 : ℝ) / 2 ^ k < 15 / 32 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk]
  let a : ℝ := if f then 1610 else 1294800
  have ha : 1 ≤ a := by unfold a; split <;> norm_num
  have hp : 0 ≤ 1 / (a * m) := by positivity
  have hp' : 1 / (a * m) ≤ 1 := (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le
    ha hmR)
  have H : IndependentAt hL T ℓ f (1 / (a * m)) (1 / 2 ^ k) := by
    cases f <;> simp only [Bool.false_eq_true, ite_false, ite_true] at fit
    · refine independentAt_blind hm hm' hp hp' (by decide : 1 < 2) ?_ fit
      norm_num [a]
      field_simp
      norm_num
    · refine independentAt_flags hm hm' hp hp' (by decide : 1 < 2) ?_ fit
      norm_num [a]
      field_simp
      norm_num
  have hb := H.rate_bounds hp hp' heps hT hℓ
  rw [← hm] at hb
  exact hb

end Toric.Extraction.Leakage
