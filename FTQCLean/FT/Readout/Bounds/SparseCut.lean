/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.DepthLower
import FTQCLean.Stabilizer.CheckCost.Incidence.SparseIncidence

/-!
# Joint space, time and gate converses with spare check rows

The incidence bound uses only the available redundancy. At a time
cut the work before the cut consumes copying opportunities. After
it, each additional active wire costs at least one preparation gate.
One may discard redundant measurements and save their entire clocks.
-/

open Finset StabCode

namespace PauliReadout

variable {n k A G T r u q : ℕ}

/-- The data and time cuts hold in the relaxed model, even if one
does not charge for copying or for correcting signs. -/
theorem Relaxed.sparse_cut (h : Relaxed n (n - r) A G T) (u q : ℕ) :
    3 * u * n ≤ G + allowance r u ∧
    3 * u * n ≤ r * 2 ^ q + (T - (q + 1)) * min A n + allowance r u := by
  obtain ⟨S, M, a, o, d, τ, hM, hk, hd, hτ, hA, hG, hT⟩ := h.basis
  have hr : S.rank ≤ r := by
    have := S.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  have hh := hM.isGeneratedBy.sparse_work hd hr u
  rw [Fintype.card_fin] at hh
  have hu := hτ.cut q
  rw [Fintype.card_fin, Fintype.card_fin, min_comm] at hu
  exact ⟨hh.trans (Nat.add_le_add_right hG _), hh.trans (Nat.add_le_add_right (hu.trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul (Nat.sub_le_sub_right hT _)
      (min_le_min_right _ hA)))) _)⟩

private theorem extra_copies {s : ℕ} (e : Fin s ↪ Fin r) {a : Fin r → ℕ} (ha : ∀ j, 0 < a j) :
    (∑ j, a (e j)) + r ≤ (∑ j, a j) + s := by
  have hh := sum_le_univ_sum_of_nonneg (s := univ.image e) (fun j => Nat.zero_le (a j - 1))
  rw [sum_image e.injective.injOn] at hh
  have h₁ := sum_congr (s₁ := univ) rfl fun j _ =>
    Nat.sub_add_cancel (show 1 ≤ a j from ha j)
  have h₂ := sum_congr (s₁ := univ) rfl fun j _ =>
    Nat.sub_add_cancel (show 1 ≤ a (e j) from ha (e j))
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h₁ h₂
  change _ = ∑ j, a j at h₁
  omega

/-- Charging CNOTs recovers the control lower bound in the gate
count, even with redundant measured rows. `B` counts controls on an
extracted basis. The bound on `G` applies to the whole circuit. -/
theorem Direct.sparse_cut (h : Direct n (n - r) A G T) (u q : ℕ) :
    ∃ B ≤ A, 3 * u * n ≤ r * 2 ^ q + (T - (q + 1)) * B + allowance r u ∧
      3 * u * n + B ≤ G + r + allowance r u := by
  obtain ⟨P, hk, ha, hg, ht⟩ := h
  have hr : P.S.rank ≤ r := by
    have := P.S.rank_add_numLogical
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨e, hb, hw⟩ := P.generates.exists_basis_embedding
  have h₁ := extra_copies e P.positive
  have hs : (∑ j, P.a (e j)) ≤ P.controls := by
    have hh := sum_le_univ_sum_of_nonneg (s := univ.image e) (fun j => Nat.zero_le (P.a j))
    rw [sum_image e.injective.injOn] at hh
    exact hh
  have hh := hb.isGeneratedBy.sparse_work P.distance hr u
  rw [Fintype.card_fin] at hh
  simp only [Function.comp_apply] at hh
  refine ⟨_, hs.trans ha, ?_, ?_⟩
  · have hu := (P.during.pipelined.restrict e).cut q
    simp only [Fintype.card_fin, zero_add, Function.comp_apply] at hu
    have ht' : P.t ≤ T := (Nat.le_add_right _ _).trans ht
    exact hh.trans (Nat.add_le_add_right (hu.trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul
        (Nat.sub_le_sub_right ht' _) (min_le_right _ _)))) _)
  have h₂ := P.gate_count
  unfold Plan.work Plan.controls at h₂
  omega

end PauliReadout
