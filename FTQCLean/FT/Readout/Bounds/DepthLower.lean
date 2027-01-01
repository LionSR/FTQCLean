/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.DirectPlan
import FTQCLean.Stabilizer.CheckCost.LatinSquare.PartialCost

/-!
# Lower bounds with arbitrary interleaving and arbitrary control widths

We charge only direct data gates and give the circuit free sign
corrections. A time cut charges for the gradual growth in the number
of copies of the measured bit. A second, discrete converse accounts
for whole numbers of controls when some groups are very small.
-/

open Finset

namespace PauliReadout

variable {n k A G T s q c u v : ℕ}

/-- Discard dependent measurements, with their whole schedules.
Allowing additional rows cannot defeat the converse. -/
theorem Relaxed.basis (h : Relaxed n k A G T) :
    ∃ (S : StabCode (Fin n)) (M : Fin S.rank → Pauli (Fin n))
      (a : Fin S.rank → ℕ) (o d : ℕ) (τ : Schedule M a d),
      S.IsBasis M ∧ k ≤ S.numLogical ∧ S.DistGE 3 ∧ τ.Pipelined o ∧
      ∑ j, a j ≤ A ∧ ∑ j, (M j).weight ≤ G ∧ o + d ≤ T := by
  obtain ⟨r, S, M, a, o, d, τ, hM, hk, hd, hτ, hA, hG, hT⟩ := h
  obtain ⟨e, he, hw⟩ := hM.exists_basis_embedding
  refine ⟨S, M ∘ e, a ∘ e, o, d, τ.restrict e, he, hk, hd, hτ.restrict e, ?_, hw.trans hG, hT⟩
  have hh := sum_le_univ_sum_of_nonneg (s := univ.image e) (fun j => Nat.zero_le (a j))
  rw [sum_image e.injective.injOn] at hh
  exact hh.trans hA

/-- The lower end of the entropy interval always leaves at least
`2n` direct gates once `s ≥ 16`. -/
theorem work_large (hs : 16 ≤ s) : 9 * s.sqrt + 12 ≤ 3 * s := by
  have : 4 ≤ s.sqrt := Nat.le_sqrt'.mpr hs
  nlinarith [Nat.sqrt_le' s]

/-- **Work and depth converse.** The first `q+1` ticks do fewer
than `2n` data gates under the hypothesis. This cut can be chosen
based on either the control budget or the data capacity. -/
theorem Relaxed.packed_cut (h : Relaxed n (n - (2 * s + 6)) A G T)
    (hs : 16 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 ^ s ≤ 16 * n)
    (hq : (2 * s + 6) * 2 ^ q < 2 * n) :
    3 * s * n ≤ 2 * G + (9 * s.sqrt + 8) * n ∧
    2 * q * min A n + 3 * s * n ≤ 2 * T * min A n + (9 * s.sqrt + 12) * n := by
  obtain ⟨S, M, a, o, d, τ, hM, hk, hd, hτ, hA, hG, hT⟩ := h.basis
  have hr := (StabCode.packed_rank hd hk hs hn hn').2
  have hh := hM.packed_cost hd hk hs hn hn'
  refine ⟨hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) _), ?_⟩
  let W := ∑ j, (M j).weight
  have hw : 2 * n ≤ W := by
    unfold W
    linarith [Nat.mul_le_mul_right n (work_large hs)]
  have hcut : W < 2 * n + (T - (q + 1)) * min A n := by
    have hu := hτ.cut q
    rw [Fintype.card_fin, Fintype.card_fin, min_comm] at hu
    exact hu.trans_lt (Nat.add_lt_add_of_lt_of_le
      ((Nat.mul_le_mul_right _ hr).trans_lt hq)
      (Nat.mul_le_mul (Nat.sub_le_sub_right hT _) (min_le_min_right _ hA)))
  have ht : q + 1 ≤ T := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le he.le, zero_mul, add_zero] at hcut
    omega
  have hx := congrArg (· * min A n) (Nat.sub_add_cancel ht)
  unfold W at hcut
  linarith [Nat.zero_le (min A n)]

theorem clog_small (hc : 0 < c) : 2 ^ Nat.clog 2 c < 2 * c := by
  by_cases h : c = 1
  · subst c
    decide
  have hu : 0 < Nat.clog 2 c := Nat.clog_pos (by decide) (by omega)
  have hh := Nat.pow_pred_clog_lt_self (b := 2) (show 1 < c by omega)
  rw [Nat.pred_eq_sub_one] at hh
  rw [← Nat.sub_add_cancel hu, pow_succ]
  exact (Nat.mul_lt_mul_of_pos_right hh (by decide : 0 < 2)).trans_eq (mul_comm _ _)

/-- A form using exactly the fanout height of the upper construction.
No equal-group hypothesis is made on the competing schedule. -/
theorem Relaxed.packed_lower (h : Relaxed n (n - (2 * s + 6)) A G T)
    (hs : 16 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 ^ s ≤ 16 * n)
    (hc : 0 < c) (ha : (2 * s + 6) * c ≤ n) :
    3 * s * n ≤ 2 * G + (9 * s.sqrt + 8) * n ∧
    2 * Nat.clog 2 c * min A n + 3 * s * n ≤
      2 * T * min A n + (9 * s.sqrt + 12) * n := by
  apply h.packed_cut hs hn hn'
  have hh := Nat.mul_lt_mul_of_pos_left (clog_small hc) (show 0 < 2 * s + 6 by omega)
  linarith

private theorem light_groups {r : ℕ} {a : Fin r → ℕ}
    (ha : ∑ j, a j ≤ A) (h : A + (c + 1) * u < (c + 1) * (r + 1)) :
    u ≤ #(univ.filter fun j => a j ≤ c) := by
  let U := univ.filter fun j => a j ≤ c
  have hh : ∑ _ ∈ Uᶜ, (c + 1) ≤ A := by
    refine le_trans (sum_le_sum (g := a) fun j hj => ?_) ((sum_le_univ_sum_of_nonneg
      (fun j => Nat.zero_le (a j))).trans ha)
    have hj' : ¬a j ≤ c := fun h' => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, h'⟩)
    omega
  rw [sum_const, smul_eq_mul, card_compl, Fintype.card_fin] at hh
  change u ≤ #U
  by_contra! he
  have hi := Nat.mul_le_mul_right (c + 1) (show r + 1 ≤ r - #U + u by omega)
  linarith

/-- **Discrete width converse.** If there must be `u` basis groups
of width at most `c`, their total load forces a depth of at least
`(3/4 - O(1/√u)) n/c`. This matters even if the average width is
much closer to `c+1` than to `c`. -/
theorem Relaxed.discrete_lower (h : Relaxed n (n - (2 * s + 6)) A G T)
    (hs : 16 ≤ s) (hn : 16 * s ^ 2 + 24 * s ≤ n) (hn' : 4 ^ s ≤ 16 * n)
    (hu : A + (c + 1) * (u + 1) < (c + 1) * (2 * s)) (hv : 13 * u ≤ v ^ 2) :
    3 * n * u ≤ 4 * u * T * c + (3 * v + 1) * n := by
  obtain ⟨S, M, a, o, d, τ, hM, hk, hd, _, hA, _, hT⟩ := h.basis
  have hr := (StabCode.packed_rank hd hk hs hn hn').1
  have hlow : A + (c + 1) * u < (c + 1) * (S.rank + 1) := by
    linarith [Nat.mul_le_mul_left (c + 1) hr]
  obtain ⟨U, hU, he⟩ := exists_subset_card_eq (light_groups hA hlow)
  have hh := hM.partial_cost hd hk hs hn hn' U (v := v) (by rwa [he])
  have hw : ∑ j ∈ U, (M j).weight ≤ u * (T * c) := by
    have hw := sum_le_card_nsmul U (fun j => (M j).weight) (T * c) fun j hj =>
      (τ.capacities.1 j).trans (Nat.mul_le_mul (show d ≤ T by omega) (mem_filter.mp (hU hj)).2)
    rwa [he, smul_eq_mul] at hw
  rw [he] at hh
  linarith

end PauliReadout
