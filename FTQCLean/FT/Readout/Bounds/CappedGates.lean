/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.FiniteBudget
import FTQCLean.Stabilizer.CheckCost.Corners.Converse

/-!
# Minimum direct work under a peak site constraint

The gate count charges the entire plan including copying and sign
correction. Upper bounds include a realization of all three caps
in one plan. The converse allows arbitrary controls.
-/

open Finset StabCode
open Symp.Checks (Layout unitCost)
open Symp.Checks.Corners (Price)

namespace PauliReadout

/-- Limit the two sides of the incidence matrix in a direct plan. -/
def Capped (n k A D w G T : ℕ) : Prop :=
  ∃ P : Plan n, k ≤ P.S.numLogical ∧ P.controls ≤ A ∧
    (∀ i, #(rows P.M i) ≤ D) ∧ (∀ j, (P.M j).weight ≤ w) ∧
    P.gates ≤ G ∧ P.depth ≤ T

/-- Minimum gates at given control and site budgets. -/
noncomputable def cappedGates (n k A D : ℕ) := sInf {G | ∃ w T, Capped n k A D w G T}

/-- Minimum check weight at a given site budget. -/
noncomputable def cappedWeight (n k D : ℕ) := sInf {w | Caps n k D w}

variable {n k A D w G T r a b : ℕ}

theorem Capped.direct (h : Capped n k A D w G T) : Direct n k A G T := by
  obtain ⟨P, hk, ha, _, _, hg, ht⟩ := h
  exact ⟨P, hk, ha, hg, ht⟩

theorem Capped.caps (h : Capped n k A D w G T) : Caps n k D w := by
  obtain ⟨P, hk, _, hi, hj, _, _⟩ := h
  exact ⟨_, P.S, P.M, P.generates, P.distance, hk, hi, hj⟩

theorem Capped.least (h : Capped n k A D w G T) :
    (∃ w' T', Capped n k A D w' (cappedGates n k A D) T') ∧ cappedGates n k A D ≤ G :=
  ⟨Nat.sInf_mem (s := {g | ∃ w' t, Capped n k A D w' g t}) ⟨_, _, _, h⟩,
    Nat.sInf_le ⟨_, _, h⟩⟩

/-- A one-control-per-row plan realizes exact total support
and preserves every incidence, including both peak constraints. -/
theorem Capped.diagonal {S : StabCode (Fin n)} {M : Fin r → Pauli (Fin n)}
    (hm : S.IsGeneratedBy M) (hd : S.DistGE 3) (hk : k ≤ S.numLogical) (ha : r ≤ A)
    (hi : ∀ i, #(rows M i) ≤ D) (hj : ∀ j, (M j).weight ≤ w) (hg : ∑ j, (M j).weight ≤ G) :
    Capped n k A D w G (n + r - 1) := by
  let τ := PauliReadout.diagonal M
  have hw (_j : Fin r) : 1 ≤ 2 ^ (0 : ℕ) := by decide
  have he := (diagonal_even M).delay 0
  let P : Plan n :=
    ⟨r, S, M, hm, hd, fun _ => 1, 0, 0 + (n + r - 1), 0, fun _ => by decide,
      hw, Nat.zero_le _, τ.delay 0, τ.delay_during hw, .inr ⟨he⟩⟩
  have hc : P.controls = r := by change ∑ _ : Fin r, (1 : ℕ) = r; simp
  refine ⟨P, hk, hc.le.trans ha, hi, hj, ?_, ?_⟩
  · have hh := P.gate_count
    rw [P.no_signs he, hc, add_zero] at hh
    have hz : P.r = r := rfl
    have hv : P.work ≤ G := hg
    omega
  change 0 + (n + r - 1) + 0 ≤ _
  omega

theorem of_layout (h : Layout n r D w G) (ha : r ≤ A) :
    Capped n (n - r) A D w G (n + r - 1) := by
  obtain ⟨S, M, hm, hd, _, hk, hi, hj, hg⟩ := h.realize
  exact Capped.diagonal hm hd hk ha hi hj hg

theorem Caps.weight_at (h : Caps n k D w) :
    Caps n k D (cappedWeight n k D) ∧ cappedWeight n k D ≤ w :=
  ⟨Nat.sInf_mem (s := {j | Caps n k D j}) ⟨_, h⟩, Nat.sInf_le h⟩

/-- The optimum gate cost respects a site cap even after selecting
a basis from a list minimizing row weight. -/
theorem Caps.capped (h : Caps n k D w) (ha : n - k ≤ A) :
    (∃ w' T', Capped n k A D w' (cappedGates n k A D) T') ∧
    cappedGates n k A D ≤ cappedWeight n k D * (n - k) := by
  obtain ⟨r, S, M, hM, hd, hk, hi, hj⟩ := h.weight_at.1
  obtain ⟨f, hf, _⟩ := hM.exists_basis_embedding
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have h₁ (i : Fin n) : #(rows (M ∘ f) i) ≤ D := by
    apply le_trans _ (hi i)
    rw [← card_map (f := f)]
    exact card_le_card fun j hj => by
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩
  have h₂ : ∑ j, (M (f j)).weight ≤ cappedWeight n k D * (n - k) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (show S.rank ≤ n - k by omega))
    rw [mul_comm]
    simpa only [card_univ, Fintype.card_fin, smul_eq_mul] using
      sum_le_card_nsmul univ (fun j => (M (f j)).weight) _ (fun j _ => hj (f j))
  exact (Capped.diagonal hf.isGeneratedBy hd hk (show S.rank ≤ A by omega)
    h₁ (fun j => hj (f j)) h₂).least

/-- Total work, including any fanout and sign processing, pays
the corner price. -/
theorem Capped.price (h : Capped n (n - r) A D w G T) (hp : Price D a b) :
    3 * (a + b) * (n - 2 * r) ≤ b * G := by
  obtain ⟨P, hk, _, hi, _, hg, _⟩ := h
  have hh := P.generates.capped_cost P.distance hp hi
  have hr := P.S.rank_add_numLogical
  rw [Fintype.card_fin] at hh hr
  have hw : ∑ j, (P.M j).weight ≤ G := by
    change P.work ≤ G
    unfold Plan.gates at hg
    omega
  exact (Nat.mul_le_mul_left _ (show n - 2 * r ≤ n - 2 * P.S.rank by omega)).trans
    (hh.trans (Nat.mul_le_mul_left _ hw))

theorem Caps.at_least_four (h : Caps n (n - r) D w) (hn : 4 * r < n) : 4 ≤ D := by
  by_contra! ht
  obtain ⟨m, S, M, hM, hd, hk, hi, _⟩ := h
  have hh := hM.three_cap hd (fun i => (hi i).trans (by omega))
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hh hr
  omega

end PauliReadout
