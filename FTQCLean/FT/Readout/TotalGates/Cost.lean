/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PeakPrice
import FTQCLean.FT.Readout.TripartiteLatin.Resources
import FTQCLean.FT.Readout.TripartiteLatin.Optimal
import FTQCLean.Stabilizer.TotalGates.Minimum

/-!
# Minimizing the number of gates over all physical lengths

An absolute gate budget `G` does not change when the competing
circuit uses a different register. The unrestricted optimum is
`totalWork`. The tight circuit simultaneously minimizes depth,
controls and spare sites at its own absolute budget.
-/

open StabCode StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {n k A G T d D b u s w : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

/-- The basis extracted from a relaxed circuit fits the total budget. -/
theorem Relaxed.total_work (h : Relaxed n k A G T) : Work n k 3 G := by
  obtain ⟨S, M, _, _, _, _, hm, hk, hd, _, _, hg, _⟩ := h.basis
  exact ⟨S, M, hm, hd, hk, hg⟩

/-- The same absolute minimum applies to direct and relaxed gates. -/
theorem totalWork_iff :
    totalWork k ≤ G ↔ ∃ n A T, Direct n k A G T := by
  constructor
  · intro hg
    obtain ⟨n, hw⟩ := totalWork_spec k
    exact ⟨_, _, _, direct_of_work le_rfl (hw.mono le_rfl hg)⟩
  rintro ⟨_, _, _, h⟩
  exact h.work_bound.totalWork_le

theorem totalWork_relaxed_iff :
    totalWork k ≤ G ↔ ∃ n A T, Relaxed n k A G T := by
  constructor
  · intro hg
    obtain ⟨_, _, _, h⟩ := totalWork_iff.mp hg
    exact ⟨_, _, _, h.relaxed⟩
  rintro ⟨_, _, _, h⟩
  exact h.total_work.totalWork_le

private theorem Relaxed.total_profile (h : Relaxed n k A G T)
    (hg : G ≤ 3 * k + d) (hk : 0 < k) :
    ∃ e q L B z X, PairProfile k e q L B z X ∧ e + q ≤ d ∧ L ≤ min T (min A (n - k)) := by
  obtain ⟨S, M, hm, hl, hd, hw, ht⟩ := h.bounded_basis hk
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  obtain ⟨_, _, _, _, _, f, hv, hu⟩ := pair_profile (e := G - (n + 2 * k))
    hm.isGeneratedBy hd hl (hw.trans (by omega)) ht hk
  have := h.payload_bound
  exact ⟨_, _, _, _, _, _, f, by omega, hu⟩

theorem Relaxed.total_test (h : Relaxed n k A G T)
    (hg : G ≤ 3 * k + d) (p : TotalTest k d b u) :
    u < min T (min A (n - k)) := by
  obtain ⟨_, _, _, _, _, _, f, he, hl⟩ := h.total_profile hg
    (by have := Nat.sqrt_le_self k; have := p.size; omega)
  exact (f.test he p).trans_le hl

/-- First bound the length by the two-site test. Apply the
single-peak price at the resulting upper bound on the premium. -/
theorem Relaxed.total_peak (h : Relaxed n k A G T)
    (hg : G ≤ 3 * k + d) (p : TotalTest k d b u) {ρ : ℕ}
    (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (he : 3 * d + 48 + 10 * ρ <
      3 * (u + 1) + 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1) :
    3 * k.sqrt + 1 - ρ < min T (min A (n - k)) := by
  have := h.total_test hg p
  by_contra! hx
  have := h.peak_price hk hx
  omega

theorem Relaxed.total_loss (h : Relaxed n k A G T) (hg : G ≤ 3 * k + d)
    (hd : 3 * d ≤ 32 * k.sqrt + D) (ht : 8 * (D + 1038) ≤ k.sqrt) :
    5 * k.sqrt * (3 * k.sqrt - min T (min A (n - k))) ≤
      (4 * D + 1650) ^ 2 + 264 * k.sqrt := by
  obtain ⟨_, _, _, _, _, _, f, he, hl⟩ := h.total_profile hg
    (by have := Nat.sqrt_le_self k; omega)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hl _)).trans (f.loss he hd ht)

/-- The gate budget is the same for every competing length. -/
theorem Relaxed.tight_total (h : Relaxed n k A G T) (hg : G ≤ tightGates k)
    (hp : 60 ≤ k.sqrt.sqrt.sqrt) :
    3 * k.sqrt + 1 ≤ min T (min A (n - k)) := by
  have hn := h.total_work.tight_length hg hp
  have hr : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 12960000 ≤ k.sqrt := Nat.le_sqrt.mp hr
  by_contra! hl
  have := h.cap_lower (w := 0) (by omega) (by decide) (by omega)
  have := tight_separation hp
  unfold tightGates at hg
  omega

/-- Minimum resource cost under a common total gate count.
Use `totalWork k ≤ G` to ensure feasibility. -/
noncomputable def resourceAtGates (k G : ℕ) (R : ℕ → ℕ → ℕ → ℕ) :=
  sInf {u | ∃ n A T, Direct n k A G T ∧ R (n - k) A T ≤ u}

theorem Direct.total_resource_le (h : Direct n k A G T) (R : ℕ → ℕ → ℕ → ℕ) :
    resourceAtGates k G R ≤ R (n - k) A T :=
  Nat.sInf_le ⟨_, _, _, h, le_rfl⟩

theorem resourceAtGates_spec (R : ℕ → ℕ → ℕ → ℕ) (hg : totalWork k ≤ G) :
    ∃ n A T, Direct n k A G T ∧ R (n - k) A T = resourceAtGates k G R := by
  obtain ⟨_, _, _, h⟩ := totalWork_iff.mp hg
  obtain ⟨_, _, _, hd, hu⟩ := Nat.sInf_mem
    (s := {u | ∃ n A T, Direct n k A G T ∧ R (n - k) A T ≤ u})
    ⟨_, _, _, _, h, le_rfl⟩
  exact ⟨_, _, _, hd, hu.antisymm (hd.total_resource_le R)⟩

namespace ResourceCost

variable (r : ResourceCost R w)
include r

theorem total_upper (h : Direct (k + s) k s G s) :
    resourceAtGates k G R ≤ w * s := by
  have hh := h.total_resource_le R
  rw [Nat.add_sub_cancel_left] at hh
  exact hh.trans (r.same s)

theorem total_floor (hg : totalWork k ≤ G)
    (hl : ∀ {n A T}, Relaxed n k A G T → s ≤ min T (min A (n - k))) :
    w * s ≤ resourceAtGates k G R := by
  obtain ⟨_, _, _, hd, he⟩ := resourceAtGates_spec R hg
  exact ((Nat.mul_le_mul_left w (hl hd.relaxed)).trans (r.lower _ _ _)).trans_eq he

theorem total_interval (h : Direct (k + s) k s G s)
    (hl : ∀ {n A T}, Relaxed n k A G T → u ≤ min T (min A (n - k))) :
    resourceAtGates k G R ∈ Set.Icc (w * u) (w * s) :=
  ⟨r.total_floor h.work_bound.totalWork_le hl, r.total_upper h⟩

theorem total_match (h : Direct (k + s) k s G s)
    (hl : ∀ {n A T}, Relaxed n k A G T → s ≤ min T (min A (n - k))) :
    resourceAtGates k G R = w * s := by
  exact (r.total_upper h).antisymm (r.total_floor h.work_bound.totalWork_le hl)

/-- The tight circuit attains every weighted minimum at its total budget. -/
theorem tight_total (hp : 60 ≤ k.sqrt.sqrt.sqrt) :
    resourceAtGates k (tightGates k) R = w * (3 * k.sqrt + 1) := by
  have hr : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 12960000 ≤ k.sqrt := Nat.le_sqrt.mp hr
  apply r.total_match _ (fun h => h.tight_total le_rfl hp)
  exact (Direct.tight (k := k) (by omega) le_rfl (by omega)).mono le_rfl le_rfl
    (by unfold tightGates; omega) le_rfl

end ResourceCost

end PauliReadout
