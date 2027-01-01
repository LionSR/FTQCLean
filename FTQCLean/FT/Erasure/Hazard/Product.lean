/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Product
import FTQCLean.FT.Erasure.Hazard.Overlapping
import FTQCLean.FT.Noise.Models.BlockMarginal

/-!
# Grouping overlapping erasure hazards

Partition the independent triggers into groups. The footprints of
different groups can overlap arbitrarily. A single group contributes
at most the size of the union of its footprints to the sensitivity
of the entire loss process.
-/

open Finset Real PatternLoss

namespace HazardLoss

variable {β ι α k : Type} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k] [Nonempty k]
    {m : ℕ} {H : β → Finset ι} {p : β → ℝ} {A b V ρ : ℝ}
    {U : KrausFamily k (ι → α)} {D : KrausFamily (ι → Option α) k}

/-- **Quadratic strong converse for overlapping footprints.**
The logical size is in units of one physical site. Each trigger belongs
to one group. All triggers and all of their effects are included. -/
theorem fidelity_le_groups (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (hb : CommonBound (lost H) (faultWeight p) b)
    (group : β → Fin m) (hA : 0 ≤ A)
    (hc : ∀ i, (#(lost H (univ.filter fun j => group j = i)) : ℝ) ≤ A)
    (hV : 0 ≤ V) (hv : m * A ^ 2 ≤ V ^ 2)
    (hU : U.IsTP) (hD : D.IsTP) (hd : 2 ≤ Fintype.card α)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hK : (b + V + 2 * ρ * (A + 6) * m) * log (Fintype.card α) ≤ log (Fintype.card k)) :
    fidelity (lost H) (faultWeight p) U D ≤ 9 / 2 * exp (-ρ ^ 2 * m / 2) := by
  let X (x : Fin m → Finset β) := lost H (univ.filter fun j => j ∈ x (group j))
  let w (x : Fin m → Finset β) := ∏ i, faultWeight p (x i)
  have hb' : CommonBound X w b := by
    intro f L hL hf
    exact (sum_faultWeight_groups p group (fun T => f (lost H T))).le.trans (hb f L hL hf)
  have hc' : BoundedChanges X (fun _ => A) := by
    intro i x a b
    refine le_trans ?_ (hc i)
    apply Nat.cast_le.2
    apply card_le_card
    intro u hu
    obtain ⟨hj, hn⟩ := mem_sdiff.1 hu
    obtain ⟨j, hm, hj⟩ := (mem_lost H).1 hj
    have he : group j = i := by
      by_contra h
      apply hn
      exact (mem_lost H).2 ⟨j, by simpa [h] using hm, hj⟩
    exact (mem_lost H).2 ⟨j, mem_filter.2 ⟨mem_univ _, he⟩, hj⟩
  have hw (x) : 0 ≤ w x := prod_nonneg fun i _ => faultWeight_nonneg hp hp' _
  have he : fidelity X w U D = fidelity (lost H) (faultWeight p) U D := by
    let f (T : Finset β) := Capacity.entFidelity
      (D.map ∘ₗ (Capacity.flaggedErasure (lost H T)).map ∘ₗ U.map)
    rw [fidelity_eq X hw, fidelity_eq (lost H) (faultWeight_nonneg hp hp')]
    exact sum_faultWeight_groups p group f
  rw [← he]
  exact hb'.fidelity_le_fraction (faultWeight_nonneg hp hp') (sum_faultWeight p)
    hA hc' hV hv hU hD hd hρ hρ' hK

end HazardLoss
