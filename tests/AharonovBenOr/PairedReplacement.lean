/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.ProbeReplacement
/-!
# Shared-coordinate replacement over F₁₁

There are seven evaluations at the labels one through seven. The
two probes see the same degree-two zero-label and degree-four full
codes when only the second error's coordinate changes.
-/

open Matrix
open FTQCLean.AharonovBenOr
open PairedReplacement

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev I := Fin 7
private abbrev W := DitWord I 11

private def α : I → ZMod 11 := fun i => ((i.val + 1 : ℕ) : ZMod 11)
private theorem hα : Function.Injective α := by decide
private theorem hα₀ : ∀ i, α i ≠ 0 := by decide

private def e₀ : W := Pi.single 0 1
private def e₁ : W := Pi.single 1 1

private noncomputable def C : LinearCode (ZMod 11) I := zeroLabelCode α hα₀ 2
private noncomputable def D : LinearCode (ZMod 11) I := reedSolomon α 5

private theorem near_rule (u v : W) (hu : hammingDist 0 u ≤ 1) (hv : hammingDist 0 v ≤ 1) :
    PairedProbe.publishedNear α hα₀ 2 1 u v ↔
      hammingDist (PairedProbe.zip (0 : W) (0 : W)) (PairedProbe.zip u v) ≤ 1 :=
  PairedProbe.publishedNear_iff_decoded α hα hα₀ (by decide) C.zero_mem D.zero_mem hu hv

private theorem same_coordinate : PairedProbe.publishedNear α hα₀ 2 1 e₀ e₀ := by
  apply (near_rule e₀ e₀ (by decide) (by decide)).mpr
  decide

private theorem distinct_coordinates : ¬PairedProbe.publishedNear α hα₀ 2 1 e₀ e₁ := by
  rw [near_rule e₀ e₁ (by decide) (by decide)]
  decide

private theorem accept : reject 11 C D (packProbe 11 e₀ e₀) = 0 := by
  apply (reject_pack 11 (C : Set W) (D : Set W) e₀ e₀).mpr
  exact same_coordinate

private theorem rejectDistinct : reject 11 C D (packProbe 11 e₀ e₁) = 1 := by
  apply reject_pack_far 11 (C : Set W) (D : Set W) e₀ e₁
  exact distinct_coordinates

-- Each individual nearest codeword is zero in both regressions. Only
-- the union of the two edit supports changes the native replacement.
example :
    (replaced 11 C D ((((false, 0), 1), packProbe 11 e₀ e₀) :
      Input Bool I 11)).1.1 = ((false, 0), 1) := by
  rw [replaced_blocks, accept]
  decide

example :
    (replaced 11 C D ((((false, 0), 1), packProbe 11 e₀ e₁) :
      Input Bool I 11)).1.1 = ((false, 1), 0) := by
  rw [replaced_blocks, rejectDistinct]
  simp

private def a : Input Bool I 11 := (((false, 0), 1), packProbe 11 e₀ e₁)
private def b : Input Bool I 11 := (((true, 1), 0), packProbe 11 e₀ e₁)

-- The actual published all-reject branch retains reference coherence.
example (ρ : Matrix (Input Bool I 11) (Input Bool I 11) ℂ) :
    (KrausFamily.single (publishedBranch 11 Bool α hα₀ 2 1)).map ρ
      (replaced 11 C D a) (replaced 11 C D b) = ρ a b := by
  change (KrausFamily.single (replacementBranch 11 Bool C D 1)).map ρ
      (replaced 11 C D a) (replaced 11 C D b) = _
  rw [replacementBranch_map_on_image]
  change (if (fun _ : I => reject 11 C D (packProbe 11 e₀ e₁)) = 1 ∧
    (fun _ : I => reject 11 C D (packProbe 11 e₀ e₁)) = 1 then ρ a b else 0) = _
  simp [rejectDistinct, Pi.one_def]

-- The same rejected inputs have zero amplitude in the all-accept branch.
example (ρ : Matrix (Input Bool I 11) (Input Bool I 11) ℂ) :
    (KrausFamily.single (publishedBranch 11 Bool α hα₀ 2 0)).map ρ
      (replaced 11 C D a) (replaced 11 C D b) = 0 := by
  change (KrausFamily.single (replacementBranch 11 Bool C D 0)).map ρ
      (replaced 11 C D a) (replaced 11 C D b) = _
  rw [replacementBranch_map_on_image]
  change (if (fun _ : I => reject 11 C D (packProbe 11 e₀ e₁)) = 0 ∧
    (fun _ : I => reject 11 C D (packProbe 11 e₀ e₁)) = 0 then ρ a b else 0) = _
  have h : (fun _ : I => (1 : ZMod 11)) ≠ 0 := fun he =>
    one_ne_zero (congrFun he 0)
  simp [rejectDistinct, h]

-- Two independently selected radius-one witnesses need not fit a
-- shared budget when each probe has two possible decodings.
private def ambiguousCode : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
private def u : Fin 2 → Bool := ![false, true]
private def v : Fin 2 → Bool := ![true, false]
private def zeroWord : Fin 2 → Bool := ![false, false]
private def oneWord : Fin 2 → Bool := ![true, true]

example : PairedProbe.near ambiguousCode ambiguousCode 1 u v ∧
    hammingDist zeroWord u ≤ 1 ∧ hammingDist zeroWord v ≤ 1 ∧
      1 < hammingDist (PairedProbe.zip zeroWord zeroWord) (PairedProbe.zip u v) := by
  refine ⟨⟨PairedProbe.zip zeroWord oneWord, ?_, by decide⟩, by decide, by decide, by decide⟩
  rw [PairedProbe.zip_mem_pairedCode]
  simp [ambiguousCode, zeroWord, oneWord]
