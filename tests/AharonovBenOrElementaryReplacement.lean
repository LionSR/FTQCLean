/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean

/-!
# Elementary swap integration, field conditions, and faulty uncomputation
-/

open Matrix
open FTQCLean.AharonovBenOr
open FTQCLean.AddressedFaultSupport
open ElementarySwap
open FlaggedCoupling (Grid Port)

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def word {p : ℕ} (f a b : ZMod p) : Grid (Fin 1) p := fun s =>
  match s.2 with
  | .data => a
  | .target => b
  | .reject => f

-- The actual eleven-elementary-gate schedule needs no odd-prime restriction.
example :
    schedulePerm 2 (cellSteps 2 (0 : Fin 1)) (withScratch 2 (word 1 0 1) 0) =
      withScratch 2 (word 1 1 0) 0 := by decide

example :
    schedulePerm 3 (cellSteps 3 (0 : Fin 1)) (withScratch 3 (word 0 0 1) 0) =
      withScratch 3 (word 0 0 1) 0 := by decide

example :
    schedulePerm 3 (cellSteps 3 (0 : Fin 1)) (withScratch 3 (word 1 0 1) 0) =
      withScratch 3 (word 1 1 0) 0 := by decide

-- A flag outside the binary subspace can leave nonzero scratch even with
-- all elementary gates ideal.
example :
    schedulePerm 3 (cellSteps 3 (0 : Fin 1)) (withScratch 3 (word 2 0 1) 0) (0, none) =
      1 := by decide

private def missedProduct : List (GateSpec (Site (Fin 1)) 3) :=
  (cellSteps 3 0).take 3 ++ (cellSteps 3 0).drop 4

-- The identity in place of the fourth gate omits a generalized Toffoli.
-- Its residual can leave dirty scratch even for a clean binary input.
example :
    schedulePerm 3 missedProduct (withScratch 3 (word 1 0 1) 0) (0, none) =
      2 := by decide

private abbrev I := Fin 2
private abbrev W := PairedReplacement.Word I 3
private abbrev In := PairedReplacement.Input Bool I 3

private def C : Set W := {0}
private def x : In := (((false, 0), 1), PairedReplacement.packProbe 3 0 0)
private def y : In := (((true, 0), 1), PairedReplacement.packProbe 3 1 0)

private theorem flags_differ :
    PairedReplacement.reject 3 C C x.2 = 0 ∧ PairedReplacement.reject 3 C C y.2 = 1 := by
  constructor
  · apply (PairedReplacement.reject_pack 3 C C 0 0).mpr
    exact ⟨PairedProbe.zip (0 : W) (0 : W), by simp [C], by simp⟩
  · apply PairedReplacement.reject_pack_far 3 C C 1 0
    rw [PairedProbe.near_iff_dist_of_unique C C 1 1 0 0 0 (by simp [C]) (by simp [C])
      (fun a ha _ => by simpa [C] using ha) (fun b hb _ => by simpa [C] using hb)]
    decide

-- The full elementary factory tail preserves an off-diagonal matrix
-- entry between different private flag sectors with a live reference.
example (ρ : Matrix In In ℂ) :
    PairedReplacement.reject 3 C C x.2 ≠ PairedReplacement.reject 3 C C y.2 ∧
    (KrausFamily.single (ElementaryReplacement.prepareAndReplace 3 Bool C C)).map ρ
      (ElementaryReplacement.appendScratch 3 (PairedReplacement.replaced 3 C C x))
      (ElementaryReplacement.appendScratch 3 (PairedReplacement.replaced 3 C C y)) = ρ x y :=
  ⟨by rw [flags_differ.1, flags_differ.2]; decide,
    ElementaryReplacement.prepareAndReplace_map_on_image 3 C C ρ x y⟩

private noncomputable def firstNegation : Gate (fun _ : Site I => ZMod 3) :=
  (GateSpec.negate ((0 : I), some .data) : GateSpec (Site I) 3).addressed 3

-- Replacing the first elementary location by identity in a two-cell
-- schedule produces a residual supported in the first cell only.
example :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : Site I => ZMod 3) (cell 0),
      eval ((addressedSteps 3 ([0, 1] : List I)).drop 1) =
        E * eval (addressedSteps 3 ([0, 1] : List I)) := by
  let gs := addressedSteps 3 ([0, 1] : List I)
  have hs : gs = [] ++ firstNegation :: gs.drop 1 := rfl
  obtain ⟨i, _, hi, E, hE, h⟩ := replace_one_elementary 3 [0, 1] [] (gs.drop 1)
    firstNegation hs 1 (one_mem _)
  have hi' : (0 : I) = i := (mem_cell i (0, some .data)).mp (hi (by
    change ((0 : I), some .data) ∈ ({((0 : I), some .data)} : Finset (Site I))
    exact Finset.mem_singleton_self _))
  subst i
  exact ⟨E, hE, by simpa [gs, eval] using h⟩

local instance : DecidableEq W := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I 3) := inferInstance
local instance : DecidableEq (PairedReplacement.Output Bool I 3) := inferInstance
local instance : DecidableEq (ElementaryReplacement.WithWork Bool I 3) := inferInstance

-- The published factory entry point replaces only the swap implementation.
example (α : I → ZMod 3) (hα₀ : ∀ i, α i ≠ 0) :
    ElementaryReplacement.publishedBranch 3 Bool α hα₀ 1 0 =
      Matrix.basisInclusion (ElementaryReplacement.appendScratch 3) *
        PairedReplacement.publishedBranch 3 Bool α hα₀ 1 0 :=
  ElementaryReplacement.publishedBranch_eq 3 α hα₀ 1 0
