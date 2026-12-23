/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryFactoryPairSelect

/-!
# Shared two-fault budget with corrupted factory reports or routing

A charged comparator/control fault may invalidate the raw certificate
or the routing decision. It also leaves at most one source charge.
A zero-preserving, coordinatewise combination of the remaining frame
components is then safe without inspecting the reported syndromes.

Only the disturbing component is bounded. An arbitrary physical
swap/output fault, mixing of encoded wavefunctions, and a comparator
that adds its own data kick are not zero-preserving routing by default.
-/

open Finset

namespace FTQCLean.AharonovBenOr.FactoryPairSelect

variable {F A : Type*} {I : Type} [Fintype F] [Fintype I] [DecidableEq A] [Zero A]

/-- Every disturbed output site is already disturbed in at least one
source: even adversarial choices made separately by coordinate cannot
exceed the total weight of the input frame components. -/
theorem localRouting_weight_le (combine : I → (F → A) → A)
    (hz : ∀ i, combine i 0 = 0) (e : F → I → A) :
    hammingNorm (fun i => combine i (fun j => e j i)) ≤ ∑ j, hammingNorm (e j) := by
  classical
  have hs : siteSet (fun i => combine i (fun j => e j i)) ⊆
      (Finset.univ : Finset F).biUnion (fun j => siteSet (e j)) := by
    intro i hi
    by_contra hn
    have hz' : (fun j => e j i) = 0 := by
      funext j
      by_contra hji
      exact hn (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, mem_siteSet.mpr hji⟩)
    exact (mem_siteSet.mp hi) (by rw [hz', hz])
  exact (Finset.card_le_card hs).trans Finset.card_biUnion_le

/-- A nonzero control charge replaces the need to trust the reports:
under a shared budget of two, there is at most one source charge left. -/
theorem localRouting_of_chargedControl (combine : I → (F → A) → A)
    (hz : ∀ i, combine i 0 = 0) (e : F → I → A) (charge : F → ℕ)
    (bounds : ∀ j, hammingNorm (e j) ≤ charge j) {control : ℕ} (faulty : 0 < control)
    (budget : (∑ j, charge j) + control ≤ 2) :
    hammingNorm (fun i => combine i (fun j => e j i)) ≤ 1 :=
  (localRouting_weight_le combine hz e).trans <|
    (Finset.sum_le_sum fun j _ => bounds j).trans (by omega)

section Complementary

variable [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Reports" => Bool × Bool

/-- The complementary selector still works when either the report
or the routing decision is arbitrary on a charged control fault.
With no such charge the raw-word and clean routing certificates apply.
The total budget counts control and all four sources together. -/
theorem complementary_selectKick_control (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {n : ℕ} (hm : Fintype.card I = 3 * n + 1) (hn : 2 ≤ n)
    (e : Reports → W) (charge : Reports → ℕ) {control : ℕ}
    (bounds : ∀ j, hammingNorm (e j) ≤ charge j)
    (budget : (∑ j, charge j) + control ≤ 2)
    (r₀ r₁ : W) (route : I → (Reports → ZMod p) → ZMod p) (hz : ∀ i, route i 0 = 0)
    (clean : control = 0 →
      r₀ - e (false, false) ∈ reedSolomon α (2 * n + 1) ∧
      r₁ - e (false, true) ∈ reedSolomon α (2 * n + 1) ∧
      (fun i => route i (fun j => e j i)) =
        selectKick (recoveryPairSyndrome α ha h₀ r₀) (recoveryPairSyndrome α ha h₀ r₁)
          (fun _ x y => x + y) (e (false, false)) (e (false, true))
          (e (true, false)) (e (true, true))) :
    hammingNorm (fun i => route i (fun j => e j i)) ≤ 1 := by
  by_cases h : control = 0
  · obtain ⟨hr₀, hr₁, hr⟩ := clean h
    rw [hr]
    have hb : charge (false, false) + charge (false, true) +
        charge (true, false) + charge (true, true) ≤ 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool] at budget
      omega
    exact complementary_selectKick α ha h₀ hm hn _ _ _ _ _ _
      (bounds _) (bounds _) (bounds _) (bounds _) hb hr₀ hr₁
  · exact localRouting_of_chargedControl route hz e charge bounds
      (Nat.pos_of_ne_zero h) budget

end Complementary

end FTQCLean.AharonovBenOr.FactoryPairSelect
