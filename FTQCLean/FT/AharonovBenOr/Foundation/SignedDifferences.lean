/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedDepth

/-!
# Exact mixed differences of an executed circuit

The set function is a measured output for every hybrid choice of
devices. Its coefficients are determined by the identity that the
sum over all subdraws of F equals the actual hybrid at F. Hence
summing all coefficients gives exactly the all-physical output.
No sign, trace or independence hypothesis is needed here.
-/

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

noncomputable section

variable {A V : Type} [DecidableEq A] [AddCommGroup V]

private theorem proper {F G : Finset A} (h : G ∈ F.powerset.erase F) : G ⊂ F :=
  (mem_powerset.mp (mem_erase.mp h).2).ssubset_of_ne (mem_erase.mp h).1

def coefficients (T : Finset A → V) (F : Finset A) : V :=
  T F - ∑ G ∈ (F.powerset.erase F).attach, coefficients T G.val
termination_by F.card
decreasing_by exact card_lt_card (proper G.property)

theorem coefficients_eq (T : Finset A → V) (F : Finset A) :
    coefficients T F = T F - ∑ G ∈ F.powerset.erase F, coefficients T G := by
  rw [coefficients, sum_attach]

theorem subdraws (T : Finset A → V) (F : Finset A) :
    ∑ G ∈ F.powerset, coefficients T G = T F := by
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : F ⊆ F)), coefficients_eq T F]
  abel

omit [DecidableEq A] in
theorem subdraw_unique (D E : Finset A → V) (F : Finset A)
    (h : ∀ S ⊆ F, ∑ G ∈ S.powerset, D G = ∑ G ∈ S.powerset, E G) :
    D F = E F := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have he := h F Subset.rfl
    have hm : F ∈ F.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ D hm, ← sum_erase_add _ E hm,
      sum_congr (s₂ := F.powerset.erase F) (g := E) rfl
        (fun G hG => ih G (proper hG) fun S hS => h S (hS.trans (proper hG).1))] at he
    exact add_left_cancel he

theorem coefficients_congr {F : Finset A} {T U : Finset A → V}
    (h : ∀ G ⊆ F, T G = U G) : coefficients T F = coefficients U F :=
  subdraw_unique _ _ _ fun S hS => by rw [subdraws, subdraws, h S hS]

theorem coefficients_empty (T : Finset A → V) : coefficients T ∅ = T ∅ := by
  simpa using subdraws T ∅

theorem coefficients_zero {T : Finset A → V} {F : Finset A} (hF : F.Nonempty)
    (h : ∀ G ⊆ F, T G = T ∅) : coefficients T F = 0 := by
  let E (G : Finset A) := if G = ∅ then T ∅ else 0
  have he : coefficients T F = E F := by
    refine subdraw_unique _ _ _ fun S hS => ?_
    rw [subdraws, h S hS]
    simp [E]
  simpa [E, hF.ne_empty] using he

/-- An insensitive coordinate contributes no term containing it. -/
theorem coefficients_idle (T : Finset A → V) (i : A) (hi : ∀ G, T G = T (G.erase i))
    {F : Finset A} (hF : i ∈ F) : coefficients T F = 0 := by
  let E (G : Finset A) := if i ∈ G then 0 else coefficients T G
  have he : coefficients T F = E F := by
    refine subdraw_unique _ _ _ fun S _ => ?_
    have hfilter : S.powerset.filter (fun G => i ∉ G) = (S.erase i).powerset := by
      ext G
      rw [mem_filter, mem_powerset, mem_powerset]
      exact ⟨fun h a ha => mem_erase.mpr ⟨fun he => h.2 (he ▸ ha), h.1 ha⟩,
        fun h => ⟨fun _ ha => (mem_erase.mp (h ha)).2,
          fun ha => (mem_erase.mp (h ha)).1 rfl⟩⟩
    rw [subdraws, hi S, ← subdraws T (S.erase i), ← hfilter, sum_filter]
    refine sum_congr rfl fun G _ => ?_
    simp only [E, ite_not]
  simpa [E, hF] using he

theorem coefficients_affine [Module ℝ V] (T U P N : Finset A → V) (δ : ℝ)
    (h : ∀ F, T F - U F = δ • (P F - N F)) (F : Finset A) :
    coefficients T F - coefficients U F = δ • (coefficients P F - coefficients N F) := by
  refine subdraw_unique (fun G => coefficients T G - coefficients U G)
    (fun G => δ • (coefficients P G - coefficients N G)) F fun S _ => ?_
  rw [sum_sub_distrib, ← smul_sum, sum_sub_distrib, subdraws, subdraws, subdraws, subdraws]
  exact h S

variable [Fintype A]

def inclusive (D : Finset A → V) (S : Finset A) : V := ∑ F with S ⊆ F, D F

theorem inclusive_empty (T : Finset A → V) :
    inclusive (coefficients T) ∅ = T univ := by
  simpa [inclusive] using subdraws T univ

end

end FTQCLean.AharonovBenOr.SignedClock
