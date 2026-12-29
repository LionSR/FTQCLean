/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.PatternProduct
import FTQCLean.FT.Erasure.Hazard
import FTQCLean.FT.Noise.FaultWeightMarginal

/-!
# Grouping overlapping erasure hazards

Partition the independent triggers into groups. The footprints of
different groups can overlap arbitrarily. A single group contributes
at most the size of the union of its footprints to the sensitivity
of the entire loss process.
-/

open Finset Real PatternLoss

section Flags

variable {γ β : Type*} [Fintype γ] [DecidableEq γ] [Fintype β] [DecidableEq β]

private def flagRows : Finset (γ × β) ≃ (γ → Finset β) where
  toFun z i := univ.filter fun j => (i, j) ∈ z
  invFun x := univ.filter fun a => a.2 ∈ x a.1
  left_inv z := by ext ⟨i, j⟩; simp
  right_inv x := by ext i j; simp

/-- Select each flag from the independent copy indexed by its group.
The selected flags have the original product law. -/
theorem sum_faultWeight_groups (p : β → ℝ) (group : β → γ) (f : Finset β → ℝ) :
    ∑ x : γ → Finset β, (∏ i, faultWeight p (x i)) *
        f (univ.filter fun j => j ∈ x (group j)) =
      ∑ T, faultWeight p T * f T := by
  let e : β ↪ γ × β := ⟨fun j => (group j, j), fun _ _ h => congrArg Prod.snd h⟩
  let q (a : γ × β) := p a.2
  refine Eq.trans ?_ (sum_faultWeight_comp e q f)
  rw [← Equiv.sum_comp flagRows]
  refine sum_congr rfl fun z _ => ?_
  have he (j) : e j = (group j, j) := rfl
  simp [faultWeight_eq_prod, Fintype.prod_prod_type, flagRows, q, he]

end Flags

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
