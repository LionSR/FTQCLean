/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageDecision
import FTQCLean.FT.Counting.LeakageBudget

/-!
# Necessary and sufficient tests for incomplete leakage reporting

Visible and hidden starts are independent layers. On each wire-round
the physical start is their union. Given a visible report the hidden
bit is redundant. A decoder gets the exact set of reports for the
converse, while the sufficient construction only uses their block ORs.
-/

open Finset

namespace Toric.Extraction.Leakage.Partial

variable {L T ℓ m k a b : ℕ} {v h ε : ℝ} {hL : 2 ≤ L}

open Classical in
/-- One decoder works for all labels on the active mechanisms.
The visible starts have rate `v` and hidden trials have rate `h`. -/
def Reliable (hL : 2 ≤ L) (T ℓ : ℕ) (v h ε : ℝ) : Prop :=
  ∃ D : Finset (Mech L T) → Idle.Decoder L,
    ∀ (Ω : Type) [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Bool × Mech L T))
      (w : Ω → ℝ), (∀ ω, 0 ≤ w ω) →
      (∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (active (M ω))) →
      Mechanism.mechanismLaw M w = faultWeight (rates 0 v h) →
      ∑ ω with RecordFailure hL (A ω) (D (erasureSet (M ω))), w ω ≤ ε

open Classical in
/-- The adversary can choose the label after both layers are drawn. -/
theorem reliable_iff (hL : 2 ≤ L) (T ℓ : ℕ)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    Reliable hL T ℓ v h ε ↔ ∃ D : Finset (Mech L T) → Idle.Decoder L,
      ∑ V, faultWeight (rate 0 v) V *
        ∑ H with Defeated hL ℓ (D V) (V ∪ H), faultWeight (rate 0 h) H ≤ ε := by
  refine exists_congr fun D => ?_
  rw [← separate_sum v h (fun V H => Defeated hL ℓ (D V) (V ∪ H))]
  exact worst_iff hL ℓ _ (product le_rfl zero_le_one hv hv' hh hh').nonneg
    active (fun S => D (erasureSet S))

/-- **The hidden layer must be correctable with no reports.**
Fixing one visible set of minimum conditional risk leaves a record-only
decoder. No assumption on the original decoder's dependence on the
reports is needed. -/
theorem Reliable.hidden (hr : Reliable hL T ℓ v h ε)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    IndependentAt hL T ℓ false h ε := by
  classical
  obtain ⟨D, hd⟩ := (reliable_iff hL T ℓ hv hv' hh hh').mp hr
  let R (V : Finset (Mech L T)) :=
    ∑ H with Defeated hL ℓ (D V) (V ∪ H), faultWeight (rate 0 h) H
  obtain ⟨U,_,hu⟩ := exists_min_image univ R univ_nonempty
  refine ⟨fun _ => D U, (guarantees_iff hL ℓ hh hh' _).mpr ?_⟩
  calc
    _ ≤ R U := sum_le_sum_of_subset_of_nonneg (fun H hH => mem_filter.mpr
      ⟨mem_univ H, Defeated.mono (mem_filter.mp hH).2 subset_union_right⟩)
        (fun H _ _ => pure_nonneg hh hh' H)
    _ = ∑ V, faultWeight (rate 0 v) V * R U := by rw [← sum_mul, sum_faultWeight, one_mul]
    _ ≤ _ := (sum_le_sum fun V hV =>
      mul_le_mul_of_nonneg_left (hu V hV) (pure_nonneg hv hv' V)).trans hd

/-- **The visible layer must be correctable with full reports.**
Even ignoring all hidden faults gives a necessary condition. -/
theorem Reliable.reported (hr : Reliable hL T ℓ v h ε)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    IndependentAt hL T ℓ true v ε := by
  classical
  obtain ⟨D, hd⟩ := (reliable_iff hL T ℓ hv hv' hh hh').mp hr
  refine ⟨D, (guarantees_iff hL ℓ hv hv' _).mpr ?_⟩
  simp only [↓reduceIte, sum_filter] at hd ⊢
  refine le_trans (sum_le_sum fun V _ => ?_) hd
  by_cases hV : Defeated hL ℓ (D V) V
  · have hall (H) : Defeated hL ℓ (D V) (V ∪ H) := hV.mono subset_union_left
    simp only [hall, hV, ite_true, sum_faultWeight, mul_one, le_refl]
  · rw [ite_eq_right hV]
    exact mul_nonneg (pure_nonneg hv hv' V) (sum_nonneg fun H _ => by
      split
      · exact pure_nonneg hh hh' H
      · exact le_rfl)

/-- A computable flag certificate suffices with any number of ordinary
zero-rate mechanisms included in the sample space. -/
theorem reliable_of_fits (hm : m = min ℓ T) (hm' : 1 ≤ m)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hab : a < b) (hr : ratio m 0 v h ≤ (a : ℝ) / b)
    (fit : Flags.Fits a b (windows T m) k L) :
    Reliable fit.1 T ℓ v h (1 / 2 ^ k) := by
  have hlt := hr.trans_lt ((div_lt_one (by exact_mod_cast
    (show 0 < b by omega) : (0 : ℝ) < b)).mpr (by exact_mod_cast hab))
  refine ⟨fun V => Flags.recover fit.1 (V.image (blockOf hm')), ?_⟩
  intro Ω _ A M w hw he hn
  refine (failure_le fit.1 hm' A M w hw ?_ le_rfl hv hh ?_ hlt).trans
    (fit.bound hab (ratio_nonneg hv) hr)
  · intro ω
    rw [hm, footprint_min]
    exact he ω
  · rw [hn]
    exact product le_rfl zero_le_one hv hv' hh hh'

/-- Both rates must pass their own finite-size test. -/
theorem Reliable.both (hr : Reliable hL T ℓ v h (1 / 2 ^ k))
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : m ≤ T) (hl : m ≤ ℓ) :
    (∀ b : ℕ, 1 / 2 ^ b ≤ m * v → demand T m k ≤ (b + 2) * exponent true L + 2) ∧
    (∀ b : ℕ, 1 / 2 ^ b ≤ m * h → demand T m k ≤ (b + 2) * exponent false L + 2) :=
  ⟨fun _ => (hr.reported hv hv' hh hh').bits_le hv hv' hk hm ht hl,
   fun _ => (hr.hidden hv hv' hh hh').bits_le hh hh' hk hm ht hl⟩

end Toric.Extraction.Leakage.Partial
