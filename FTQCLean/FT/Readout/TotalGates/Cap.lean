/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.EdgeTest
import FTQCLean.FT.Readout.TripartiteLatin.Reduced
import FTQCLean.FT.Readout.TripartiteLatin.Faster
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Window

/-!
# Minimum total gates under a resource cap

One definition covers a deadline, a hardware limit, a bound
on all resources simultaneously and any integer weighted sum.
Every competitor pays for its own register length. For the
numerical comparisons only, we measure excess relative to
`3k+s` when `s` is the cap per unit of weight.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

/-- Minimum total work with cost bounded by `c`.
Use `gatesAtCost_spec` with a feasible circuit. -/
noncomputable def gatesAtCost (k c : ℕ) (R : ℕ → ℕ → ℕ → ℕ) :=
  sInf {G | ∃ n A T, Direct n k A G T ∧ R (n - k) A T ≤ c}

/-- Residual relative to a register with exactly `s` spare sites. -/
noncomputable def capExcess (k s : ℕ) (R : ℕ → ℕ → ℕ → ℕ) (w : ℕ) :=
  gatesAtCost k (w * s) R - (3 * k + s)

variable {k c n A T F G s e ρ m : ℕ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}

theorem Direct.cost_gates_le (h : Direct n k A G T) (hr : R (n - k) A T ≤ c) :
    gatesAtCost k c R ≤ G :=
  Nat.sInf_le ⟨_, _, _, h, hr⟩

theorem gatesAtCost_spec (h : Direct n k A G T) (hr : R (n - k) A T ≤ c) :
    ∃ n A T, Direct n k A (gatesAtCost k c R) T ∧ R (n - k) A T ≤ c :=
  Nat.sInf_mem (s := {F | ∃ n A T, Direct n k A F T ∧ R (n - k) A T ≤ c})
    ⟨_, _, _, _, h, hr⟩

/-- The two optimizations give the same feasibility test
whenever both individual budgets are attainable. -/
theorem gatesAtCost_iff (h : Direct n k A F T) (hr : R (n - k) A T ≤ c)
    (hg : totalWork k ≤ G) :
    gatesAtCost k c R ≤ G ↔ resourceAtGates k G R ≤ c := by
  constructor
  · intro hl
    obtain ⟨_, _, _, hd, hu⟩ := gatesAtCost_spec h hr
    exact ((hd.mono le_rfl le_rfl hl le_rfl).total_resource_le _).trans hu
  intro hl
  obtain ⟨_, _, _, hd, hu⟩ := resourceAtGates_spec R hg
  exact hd.cost_gates_le (hu.le.trans hl)

namespace ResourceCost

variable (r : ResourceCost R w)
include r

theorem cap_upper (h : Direct (k + s) k s G s) : gatesAtCost k (w * s) R ≤ G :=
  h.cost_gates_le (by rw [Nat.add_sub_cancel_left]; exact r.same _)

variable (hw : 0 < w)
include hw

theorem cap_spec (h : Direct (k + s) k s G s) :
    ∃ n A T, Direct n k A (gatesAtCost k (w * s) R) T ∧ min T (min A (n - k)) ≤ s := by
  have hs : R (k + s - k) s s ≤ w * s := by rw [Nat.add_sub_cancel_left]; exact r.same _
  obtain ⟨_, _, _, hd, hu⟩ := gatesAtCost_spec h hs
  exact ⟨_, _, _, hd, Nat.le_of_mul_le_mul_left ((r.lower _ _ _).trans hu) hw⟩

theorem cap_price (hk : 65536 + 4200 * ρ ≤ k.sqrt)
    (h : Direct (k + (3 * k.sqrt + 1 - ρ)) k (3 * k.sqrt + 1 - ρ) G (3 * k.sqrt + 1 - ρ)) :
    let s := 3 * k.sqrt + 1 - ρ
    gatesAtCost k (w * s) R = 3 * k + s + capExcess k s R w ∧
    23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤ 3 * capExcess k s R w + 48 + 10 * ρ := by
  obtain ⟨_, _, _, hd, hu⟩ := r.cap_spec hw h
  have := hd.relaxed.total_peak_price hk hu
  unfold capExcess
  dsimp only
  omega

/-- At the tight deadline all three bounds on the optimum
transfer to the absolute gate count. -/
theorem tight_window (hk : 65536 ≤ k.sqrt) :
    Window k (capExcess k (3 * k.sqrt + 1) R w) := by
  have h := Direct.tight (k := k) hk (A := 3 * k.sqrt + 1) le_rfl (by omega)
  have hp := (r.cap_price hw (ρ := 0) hk h).2
  rw [show peakDemand k 0 = capDemand k 1 by simp [peakDemand, capDemand]] at hp
  refine ⟨hp, ?_, ?_⟩
  · have := r.cap_upper h
    unfold capExcess
    omega
  intro ht hq
  have := r.cap_upper (Direct.next_width ht hq (A := 3 * k.sqrt + 1) le_rfl (by omega))
  unfold capExcess
  omega

theorem fast_window (hk : 65536 * (m + 2) ≤ k.sqrt) :
    FastWindow k m (capExcess k (3 * k.sqrt - m) R w) := by
  have h := Direct.faster hk (A := 3 * k.sqrt - m) le_rfl (by omega)
  obtain ⟨_, _, _, hd, hu⟩ := r.cap_spec hw h
  have ht := peak_size (ρ := m + 1) hk
  have hp := hd.relaxed.total_peak_price (ρ := m + 1)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 4200 ≤ 5500)) _).trans ht)
    (by rw [Nat.add_sub_add_right]; exact hu)
  have he : peakDemand k (m + 1) = fastDemand k m := by unfold peakDemand fastDemand; ring
  rw [he, Nat.add_sub_add_right] at hp
  have := r.cap_upper h
  constructor <;> unfold capExcess <;> omega

/-- The smaller linear error is valid even if the competing
circuit shortens its register to pay for extra interactions. -/
theorem reduced_window (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    ReducedWindow k ρ (capExcess k (3 * k.sqrt + 1 - ρ) R w) := by
  have h := Direct.reduced hρ hk (A := 3 * k.sqrt + 1 - ρ) le_rfl (by omega)
  obtain ⟨_, _, _, hd, hu⟩ := r.cap_spec hw h
  obtain ⟨he, hh⟩ := hd.relaxed.total_peak_square
    (e := capExcess k (3 * k.sqrt + 1 - ρ) R w) (ρ := ρ) (by omega) hu
    (by unfold capExcess; omega)
  refine ⟨hρ, hk, he, hh, ?_⟩
  have := r.cap_upper h
  unfold capExcess
  omega

end ResourceCost

end PauliReadout
