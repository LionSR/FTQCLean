/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Prices
import FTQCLean.FT.Readout.Bounds.DepthLower
import FTQCLean.Stabilizer.CheckCost.CornerParity.Reduction

/-!
# A simultaneous lower bound on three direct-readout resources

When the work coefficient approaches `23/3` the bottleneck comes
from a data qubit. Each row touching that qubit requires a
control wire, a check dimension in a basis and a clock tick.
Even arbitrary pipelining and free sign corrections cannot
reduce the three leading coefficients below three.
-/

open Finset StabCode.Work Symp.Checks

namespace PauliReadout

variable {n k A T e : ℕ}

/-- A common load cap, on a generating list of size exactly
the rank. This includes physical redundancy even if some of
the logical qubits are unused. -/
theorem Relaxed.bounded_basis {G : ℕ} (h : Relaxed n k A G T) (hk : 0 < k) :
    ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n)),
      S.IsBasis M ∧ k ≤ S.numLogical ∧ S.DistGE 3 ∧ ∑ j, (M j).weight ≤ G ∧
      ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ min T (min A (n - k)) := by
  obtain ⟨S, M, a, o, d, τ, hm, hl, hd, _, ha, hg, ht⟩ := h.basis
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have hw : S.rank ≤ A := by
    have hh := sum_le_sum (s := univ) fun j _ =>
      show 1 ≤ a j from Nat.zero_lt_of_lt (τ.link j ⟨0, by omega⟩).1.isLt
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hh
    exact hh.trans ha
  refine ⟨S, M, hm, hl, hd, hg, fun i => ?_⟩
  have hi : siteLoad (fun j => (M j).toSymp) i ≤ d := τ.capacities.2 i
  have hx : siteLoad (fun j => (M j).toSymp) i ≤ S.rank :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

/-- The peak load is bounded by all three resources at once.
The reduction handles duplicate rows and fixed qubits. -/
theorem Relaxed.profile (h : Relaxed n k A (n + 2 * k + e) T) (hk : 0 < k) :
    ∃ r q L B z, CoreProfile k e r q L B z ∧ L ≤ min T (min A (n - k)) := by
  obtain ⟨_, _, hm, hl, hd, hg, ht⟩ := h.bounded_basis hk
  obtain ⟨_, _, _, _, _, hf, hp, _⟩ :=
    hm.isGeneratedBy.limited_profile hd hl hg ht hk
  exact ⟨_, _, _, _, _, hf, hp⟩

/-- **Finite resource test.** All three quantities must exceed
the same lower threshold. The quadratic test is stronger for
very near-optimal work. -/
theorem Relaxed.near_optimum (h : Relaxed n k A (n + 2 * k + e) T)
    (hs : 11 * slack k e ≤ k.sqrt) :
    let u := min T (min A (n - k))
    3 * k.sqrt ≤ u + slack k e ∧
    9 * k ≤ u ^ 2 + 9 * slack k e ^ 2 + 24 * e ∧
    5 * k.sqrt * (3 * k.sqrt - u) ≤ 9 * slack k e ^ 2 + 24 * e := by
  intro u
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨r, q, L, B, z, hp, hu⟩ := h.profile hk
  change L ≤ u at hu
  obtain ⟨_, hb, hl, _⟩ := hp.rigidity hs
  have hm : 9 * k ≤ u ^ 2 + 9 * slack k e ^ 2 + 24 * e := by
    linarith only [hp.moment, Nat.pow_le_pow_left hu 2, Nat.pow_le_pow_left hb 2]
  refine ⟨by omega, hm, ?_⟩
  by_cases ht : u ≤ 3 * k.sqrt
  · have he : 2 * k.sqrt ≤ u := by omega
    have hx := Nat.sub_add_cancel ht
    have hh := Nat.mul_le_mul_right (3 * k.sqrt - u)
      (show 5 * k.sqrt ≤ 3 * k.sqrt + u by omega)
    linarith only [hh, congrArg (fun x => x * (3 * k.sqrt + u)) hx, hm, Nat.sqrt_le' k]
  rw [Nat.sub_eq_zero_of_le (by omega : 3 * k.sqrt ≤ u), mul_zero]
  omega

/-- A finite certificate for all three lower bounds. The
parameter `b` bounds off-peak work via the parity quadratic. -/
theorem Relaxed.resources_ge (h : Relaxed n k A (n + 2 * k + e) T) {b u : ℕ}
    (hd : (747 * (e + 3)) ^ 2 + 250 ^ 2 * 1564 * e < 250 ^ 2 * 529 * k)
    (hb : 9 * (e + 3) ^ 2 + 70 * b ^ 2 + 1564 * e < 529 * k + 6 * (e + 3) * b)
    (hu : (u - 1) ^ 2 + (b - 1) ^ 2 + 24 * e < 9 * k) :
    u ≤ T ∧ u ≤ A ∧ u ≤ n - k := by
  obtain ⟨_, _, L, B, _, hp, hl⟩ := h.profile (by omega)
  have he := hp.off_peak_lt hd hb
  have hx : u ≤ L := by
    by_contra! hh
    have ha := Nat.pow_le_pow_left (show L ≤ u - 1 by omega) 2
    have hc := Nat.pow_le_pow_left (show B ≤ b - 1 by omega) 2
    have := hp.moment
    omega
  omega

/-- A work gap of at most `c` times the fourth root forces
a depth shortfall of at most a constant, even with unlimited
controls. The same is true of controls and physical redundancy. -/
theorem Direct.constant_loss {c : ℕ} (h : Direct n k A (n + 2 * k + e) T)
    (hs : 11 * slack k e ≤ k.sqrt) (hc : slack k e ^ 2 ≤ c * k.sqrt) :
    15 * k.sqrt ≤ 5 * min T (min A (n - k)) + 9 * c + 192 := by
  rcases Nat.eq_zero_or_pos k.sqrt with ht | ht
  · rw [ht]; omega
  have he : e ≤ 8 * k.sqrt := by unfold slack at hs; omega
  have hh := (h.relaxed.near_optimum hs).2.2
  have hu := Nat.mul_le_mul_left k.sqrt
    (show 3 * k.sqrt ≤ 3 * k.sqrt - min T (min A (n - k)) + min T (min A (n - k)) by omega)
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith only [hh, hc, he, hu]

end PauliReadout
