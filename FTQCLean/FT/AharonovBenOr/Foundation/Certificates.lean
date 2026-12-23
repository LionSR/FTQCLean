/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Select
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting Aharonov–Ben-Or rectangle certificates

A certificate chooses exactly `k+1` distinct children of every selected
internal node, with one certificate for each chosen child. This is the
finite family implicit in equations (10.1)–(10.3) of arXiv:quant-ph/9906129.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

theorem sumNat_eq_sum {n : Nat} (f : Fin n → Nat) : sumNat f = ∑ i, f i := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih => rw [sumNat, Fin.sum_univ_castSucc, ih]

theorem tally_eq_filter_card {n : Nat} (f : Fin n → Bool) :
    tally f = (univ.filter (fun i => f i = true)).card := by
  rw [← Nat.mul_one (tally f), ← sumNat_indicator, sumNat_eq_sum]
  simp [Finset.sum_boole]

/-- At each internal level the children of a certificate are indexed by
the actual chosen subset of the arity, not an ordered list. -/
def Certificate (m k : Nat) : Nat → Type
  | 0 => Unit
  | r + 1 => Σ s : ↥((univ : Finset (Fin m)).powersetCard (k + 1)),
      ↥s.val → Certificate m k r

namespace Certificate

noncomputable instance {m k : Nat} (r : Nat) : Fintype (Certificate m k r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih =>
      classical
      change Fintype (Σ s : ↥((univ : Finset (Fin m)).powersetCard (k + 1)),
        ↥s.val → Certificate m k r)
      exact inferInstance

theorem card_zero (m k : Nat) : Fintype.card (Certificate m k 0) = 1 := rfl

theorem card_succ (m k r : Nat) :
    Fintype.card (Certificate m k (r + 1)) =
      m.choose (k + 1) * (Fintype.card (Certificate m k r)) ^ (k + 1) := by
  classical
  change Fintype.card (Σ s : ↥((univ : Finset (Fin m)).powersetCard (k + 1)),
    ↥s.val → Certificate m k r) = _
  rw [Fintype.card_sigma]
  have h (s : ↥((univ : Finset (Fin m)).powersetCard (k + 1))) :
      Fintype.card (↥s.val → Certificate m k r) =
        Fintype.card (Certificate m k r) ^ (k + 1) := by
    have hs := (Finset.mem_powersetCard.mp s.property).2
    rw [Fintype.card_pi]
    simp [hs]
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_coe, Finset.card_powersetCard, Fintype.card_fin, Nat.cast_id]

/-- The mask of leaves certified to be faulty. -/
def mask {m k : Nat} : {r : Nat} → Certificate m k r → Labels m r
  | 0, _ => true
  | r + 1, ⟨s, c⟩ => fun i =>
      if h : i ∈ s.val then mask (c ⟨i, h⟩) else Labels.constant false r

theorem mask_bad {m k r : Nat} (c : Certificate m k r) :
    Labels.bad k c.mask = true := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨s, c⟩ := c
      have hs := (Finset.mem_powersetCard.mp s.property).2
      have hf : (fun i : Fin m => Labels.bad k (@mask m k (r + 1) (Sigma.mk s c) i)) =
          fun i => decide (i ∈ s.val) := by
        funext i
        by_cases hi : i ∈ s.val
        · simp [mask, hi, ih]
        · simp [mask, hi, show Labels.bad k (Labels.constant (m := m) false r) =
            false from Labels.sparse_empty]
      change decide (k < tally (fun i : Fin m =>
        Labels.bad k (@mask m k (r + 1) (Sigma.mk s c) i))) = true
      rw [hf, tally_eq_filter_card]
      simp [hs]

theorem mask_weight {m k r : Nat} (c : Certificate m k r) :
    Labels.weight c.mask = (k + 1) ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨s, c⟩ := c
      have hs := (Finset.mem_powersetCard.mp s.property).2
      have hf : (fun i : Fin m => Labels.weight (@mask m k (r + 1) (Sigma.mk s c) i)) =
          fun i => if decide (i ∈ s.val) then (k + 1) ^ r else 0 := by
        funext i
        by_cases hi : i ∈ s.val <;> simp [mask, hi, ih]
      change sumNat (fun i : Fin m => Labels.weight (@mask m k (r + 1) (Sigma.mk s c) i)) = _
      rw [hf, sumNat_indicator, tally_eq_filter_card, Nat.pow_succ']
      simp [hs]

/-- The finite certificate family covers every non-sparse rectangle. -/
theorem exists_contained {m k r : Nat} {x : Labels m r} (hx : Labels.bad k x = true) :
    ∃ c : Certificate m k r, Labels.Contained c.mask x := by
  induction r with
  | zero => exact ⟨(), fun _ => hx⟩
  | succ r ih =>
      classical
      let flags : Fin m → Bool := fun i => Labels.bad k (x i)
      let chosen := takeFlags (k + 1) flags
      let s := univ.filter (fun i => chosen i = true)
      have hk : k + 1 ≤ tally flags := of_decide_eq_true hx
      have hcard : s.card = k + 1 := by
        rw [← tally_eq_filter_card, tally_takeFlags, Nat.min_eq_left hk]
      have hmem : s ∈ (univ : Finset (Fin m)).powersetCard (k + 1) :=
        Finset.mem_powersetCard.mpr ⟨subset_univ _, hcard⟩
      have hs (i : ↥s) : ∃ c : Certificate m k r, Labels.Contained c.mask (x i) :=
        ih (takeFlags_imp flags i (Finset.mem_filter.mp i.property).2)
      choose f hf using hs
      refine ⟨⟨⟨s, hmem⟩, f⟩, fun i => ?_⟩
      change Labels.Contained (if h : i ∈ s then mask (f ⟨i, h⟩) else
        Labels.constant false r) (x i)
      split
      · exact hf _
      · exact Labels.contained_empty (x i)

theorem bad_iff_exists_contained {m k r : Nat} (x : Labels m r) :
    Labels.bad k x = true ↔ ∃ c : Certificate m k r, Labels.Contained c.mask x := by
  constructor
  · exact exists_contained
  · rintro ⟨c, hc⟩
    exact hc.bad_mono c.mask_bad

end Certificate
end FTQCLean.AharonovBenOr
