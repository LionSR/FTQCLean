/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Concentration
import FTQCLean.Stabilizer.CheckCost.CornerParity.Reduction

/-!
# Space, depth and peak load under an absolute gate budget

The budget `3k+d` is independent of physical length. A circuit
can reduce the length to raise its premium, but doing so forces
a peak-load reduction. The two-site count controls that reduction
in terms of `3d-32⌊√k⌋` alone.
-/

open Finset Symp.Checks

namespace StabCode.Work

/-- Three times the budget above `3k + (32/3)⌊√k⌋`,
truncated to zero. -/
def totalSlack (k d : ℕ) := 3 * d - 32 * k.sqrt

/-- A numerical test that certifies a lower bound `u+1` on
each resource. The trial `b` bounds all excess away from the peak. -/
structure TotalTest (k d b u : ℕ) : Prop where
  size : 8 * (totalSlack k d + 1038) ≤ k.sqrt
  slope : 129 * (k.sqrt + 4 * b) ≤ 24 * (d + 3)
  square : 9 * (d + 3) ^ 2 + 129 * b ^ 2 + 2944 * d < 1024 * k + 6 * (d + 3) * b
  peak : u ^ 2 + b ^ 2 + 24 * d < 9 * k

variable {k e q L B z X d D b u n G : ℕ}

namespace PairProfile

variable (h : PairProfile k e q L B z X)
include h

theorem test_bounds (he : e + q ≤ d) (p : TotalTest k d b u) : B < b ∧ u < L := by
  obtain ⟨hb, _⟩ := h.concentrated he
    (show 3 * d ≤ 32 * k.sqrt + totalSlack k d by unfold totalSlack; omega) p.size
  have hh : B < b := by
    by_contra! hn
    have hx : 129 * ((B : ℤ) + b) ≤ 6 * (d + 3) := by have := p.slope; omega
    have hy : (b : ℤ) ≤ B := by exact_mod_cast hn
    linarith only [h.off_peak_total he, p.square, he, Nat.zero_le q,
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  refine ⟨hh, ?_⟩
  by_contra! hn
  linarith only [h.moment, p.peak, Nat.pow_le_pow_left hn 2,
    Nat.pow_le_pow_left hh.le 2, he, Nat.zero_le q]

theorem test (he : e + q ≤ d) (p : TotalTest k d b u) : u < L :=
  (h.test_bounds he p).2

theorem loss (he : e + q ≤ d) (hd : 3 * d ≤ 32 * k.sqrt + D)
    (ht : 8 * (D + 1038) ≤ k.sqrt) :
    5 * k.sqrt * (3 * k.sqrt - L) ≤ (4 * D + 1650) ^ 2 + 264 * k.sqrt := by
  obtain ⟨hb, _, hu⟩ := h.concentrated he hd ht
  have hl : 2 * k.sqrt ≤ L := by
    by_contra! hn
    nlinarith only [h.moment, hu, Nat.pow_le_pow_left hb 2, Nat.pow_le_pow_left hn.le 2,
      Nat.sqrt_le' k, Nat.mul_le_mul_right k.sqrt ht, ht, Nat.zero_le (D * k.sqrt), Nat.zero_le D]
  rcases le_total L (3 * k.sqrt) with ha | ha
  · have hh := Nat.sub_add_cancel ha
    nlinarith only [h.moment, Nat.pow_le_pow_left (h.off_peak_le he hd ht) 2, hu, Nat.sqrt_le' k,
      Nat.mul_le_mul_right (3 * k.sqrt - L) hl, congrArg (L * ·) hh, congrArg (k.sqrt * ·) hh]
  simp [Nat.sub_eq_zero_of_le ha]

end PairProfile

/-- Project after dropping fixed sites. Both the visible
dimension and the peak are bounded in the original presentation. -/
theorem pair_profile {κ : Type*} [Fintype κ] {S : StabCode (Fin n)}
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hg : ∑ j, (M j).weight ≤ n + 2 * k + e)
    (hp : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ u) (hx : 0 < k) :
    ∃ q L B z X, PairProfile k e q L B z X ∧ q ≤ n - k ∧ L ≤ u := by
  obtain ⟨m, Q, A, hn, _, ⟨ha, hd, hl, hw, ht⟩, hf⟩ := hm.fixed_free hd hk hg hp
  have hq := Q.rank_add_numLogical
  rw [Fintype.card_fin] at hq
  obtain ⟨p, q, L, z, h, hu, _, _, _, _, B, X, f⟩ :=
    core_peak_pairs ha.isGeneratedBy hd hl hw (fun i t h => (hf i t h).elim) (by omega)
  have := h.visible
  exact ⟨_, _, _, _, _, f, by omega, hu.trans (ht p)⟩

/-- A distance-three stabilizer basis of any length with
at most `G` interactions and site loads bounded by `U`. -/
def PeakWork (k G U : ℕ) : Prop :=
  ∃ (n : ℕ) (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
    S.IsBasis M ∧ k ≤ S.numLogical ∧ S.DistGE 3 ∧ ∑ j, (M j).weight ≤ G ∧
    ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ U

theorem peak_work (h : Work n k 3 G) : PeakWork k G (n - k) := by
  obtain ⟨S, M, hm, hd, hl, hw⟩ := h
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  exact ⟨n, S, M, hm, hl, hd, hw,
    fun _ => (card_le_univ _).trans ((Fintype.card_fin _).le.trans (by omega))⟩

variable {U : ℕ}

theorem PeakWork.total_profile (h : PeakWork k G U) (hg : G ≤ 3 * k + d) (hk : 0 < k) :
    ∃ e q L B z X, PairProfile k e q L B z X ∧ e + q ≤ d ∧ L ≤ U := by
  obtain ⟨n, S, M, hm, hl, hd, hw, ht⟩ := h
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have := (show Work n k 3 G from ⟨S, M, hm, hd, hl, hw⟩).lower
  obtain ⟨_, _, _, _, _, f, hq, hu⟩ := pair_profile (e := G - (n + 2 * k))
    hm.isGeneratedBy hd hl (hw.trans (by omega)) ht hk
  exact ⟨_, _, _, _, _, _, f, by omega, hu⟩

theorem PeakWork.total_loss (h : PeakWork k G U) (hg : G ≤ 3 * k + d)
    (hd : 3 * d ≤ 32 * k.sqrt + D) (ht : 8 * (D + 1038) ≤ k.sqrt) :
    5 * k.sqrt * (3 * k.sqrt - U) ≤ (4 * D + 1650) ^ 2 + 264 * k.sqrt := by
  obtain ⟨_, _, _, _, _, _, f, he, hl⟩ := h.total_profile hg
    (by have := Nat.sqrt_le_self k; omega)
  exact (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hl _)).trans (f.loss he hd ht)

/-- A lower bound on the length at fixed total work. -/
theorem total_length (h : Work n k 3 G) (hg : G ≤ 3 * k + d)
    (hd : 3 * d ≤ 32 * k.sqrt + D) (ht : 8 * (D + 1038) ≤ k.sqrt) :
    5 * k.sqrt * (3 * k.sqrt - (n - k)) ≤ (4 * D + 1650) ^ 2 + 264 * k.sqrt :=
  h.peak_work.total_loss hg hd ht

end StabCode.Work
