/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Slot

/-!
# Joint cost of rejected physical attempts

For any preselected subset S of the three attempts, the chance that
every attempt in S rejects is at most (δ + 15u)^|S|, where δ is the
instruction budget of one candidate and u is a child-slot bound.
This uses disjoint physical addresses, even for correlated fault
marks. The output in an unselected attempt is unrestricted.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery Distillation

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r m k s n : ℕ} {N₀ p : ℝ}

namespace Plant

variable (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)

noncomputable def records (ω : Ω) := Draw.all (trials D C ω)

def Reject (c : Retry) (t : Draw.Observed (records D C)) : Prop :=
  Draw.observed (records D C) t c = none

theorem reject_cause (c : Retry) (t : Draw.Observed (records D C)) (h : Reject D C c t) :
    let ω := Draw.seed (records D C) t
    Node.Bad (D c) ω ∨ ∃ i, (C c i).Bad ω := by
  intro ω
  by_contra clear
  have each (j : Retry) :
      (trials D C ω j).Ensures (fun a => j = c → a ≠ none) := by
    intro u hu e
    subst j
    exact trial_present D C ω c clear u hu
  have present := Draw.ensures_all (P := fun j a => j = c → a ≠ none) each
  exact Draw.observed_good (records D C) t present c rfl h

variable [DecidableEq Loc]

noncomputable def rejectCost (N₀ p : ℝ) (K r : ℕ) : ℝ :=
  21774 * cost p (K + 2) + 15 *
    factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r

theorem reject_witness (sep : (step D C).Separated) (hp : 0 ≤ p) (small : p < threshold)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) (c : Retry) :
    Witnessed (path ∘ Draw.seed (records D C)) (fun _ => p) (block (D c) (C c))
      (Reject D C c) (rejectCost N₀ p K r) := by
  rw [Separated] at sep
  have kids := Witnessed.biUnion (fun _ => hp) univ fun i _ =>
    (C c i).witnessed (sep.1 c i) hp small hr
  have w := (Node.witnessed (D c) hp small).or (fun _ => hp) kids
  refine (observed_witness (Draw.seed (records D C)) w).mono subset_rfl ?_ ?_
  · intro t ht
    rcases reject_cause D C c t ht with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, mem_univ _, hi⟩
  · rw [sum_const, card_univ, QRM15.card, nsmul_eq_mul, rejectCost]
    norm_num

open scoped Classical in
theorem prob_reject [Fintype Ω] [Fintype Loc] {μ : Ω → ℝ}
    (sep : (step D C).Separated) (hp : 0 ≤ p) (small : p < threshold)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (S : Finset Retry) :
    ∑ t with ∀ c ∈ S, Reject D C c t, Draw.weightAt (records D C) μ t ≤
      rejectCost N₀ p K r ^ S.card := by
  have w := reject_witness D C sep hp small hr
  rw [Separated] at sep
  have all := Witnessed.biInter (fun _ => hp) S (R := fun c => block (D c) (C c))
    (fun i _ j _ ne => sep.2.2 i j ne) fun i _ => w i
  rw [prod_const] at all
  exact Witnessed.prob_le (Draw.weight_nonneg _ hμ) (by rwa [Draw.path_eq]) all

end Plant

end LatticeSurgery.Seam.Parallel.Register.Factory
