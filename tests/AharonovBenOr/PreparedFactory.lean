/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FourthBlock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.HeadPreparation
/-!
# The wired five-block factory over F₇

The regressions check different preliminary outcomes, the full
mixed-reference branch, and a displacement inserted at a native SUM.
-/

open Matrix Polynomial
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.FactoryProbes
open FTQCLean.AharonovBenOr.PreparedFactory

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev Site := Fin 4
private abbrev W := DitWord Site 7
private abbrev Gate := FeedbackGate Site 7

private def α : W := fun i => ((i.val + 1 : ℕ) : ZMod 7)
private theorem hα : Function.Injective α := by decide
private theorem hα₀ : ∀ i, α i ≠ 0 := by decide
private theorem hlength : Fintype.card Site = 3 * 1 + 1 := rfl

private def info : Fin 1 ↪ Site :=
  ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

private noncomputable def C₂ := (zeroLabelCode α hα₀ 1).toAddSubgroup

private theorem zeroLabel_slope (x : W) (hx : x ∈ C₂) :
    ∃ a : ZMod 7, x = fun i => a * α i := by
  obtain ⟨f, hd, hz, he⟩ := (mem_zeroLabelCode α hα₀).mp hx
  have hf : f = C (f.coeff 1) * X := by
    have hf := f.as_sum_range_C_mul_X_pow' (show f.natDegree < 2 by omega)
    simpa [Finset.sum_range_succ, coeff_zero_eq_eval_zero, hz] using hf
  refine ⟨f.coeff 1, funext fun i => ?_⟩
  specialize he i
  conv at he => lhs; rw [hf]
  simpa using he.symm

private theorem far : ∀ x ∈ C₂, 1 < hammingDist x (1 : W) := by
  intro x hx
  obtain ⟨a, rfl⟩ := zeroLabel_slope x hx
  exact (show ∀ a : ZMod 7, 1 < hammingDist (fun i => a * α i) (1 : W) by decide) a

-- The same physical factory accepts after either preliminary outcome.
example : PrivateRejectionFlags.reject 7 (C₂ : Set W) 0 = 0 :=
  PrivateRejectionFlags.reject_of_near 7 _ 0 0 C₂.zero_mem (by decide)

example : PrivateRejectionFlags.reject 7 (C₂ : Set W) (1 : W) = 1 :=
  PrivateRejectionFlags.reject_of_far 7 _ _ far

example (w : W) (bank : PreBank Site 7) (h : probeProfile 7 C₂ 1 w bank ≠ 0) :
    PrivateRejectionFlags.flags 7 bank = 1 := by
  rw [profile_flags 7 C₂ 1 w bank h, PrivateRejectionFlags.reject_of_far 7 _ _ far]
  rfl

-- Clean input with arbitrary reference coherences. The entire output
-- matrix, including both banks and the swap scratch, stays live.
example (ρ : Matrix Bool Bool ℂ) :
    (KrausFamily.single (nativeFactoryBranch 7 Bool α hα hα₀ info 0 0)).map ρ =
      (KrausFamily.single (keptAmplitude 7 Bool α hα₀ 1 0)).map ρ := by
  simpa using nativeFactoryBranch_map 7 α hα hα₀ info hlength 0 0 ρ

-- Fourth-block shift triggers preliminary rejection but the final
-- replacement still retains the first block.
example :
    nativeFactoryBranch 7 Bool α hα hα₀ info (1 : W) 0 =
      keptAmplitude 7 Bool α hα₀ 1 (1 : W) := by
  simpa using nativeFactoryBranch_eq (R := Bool) 7 α hα hα₀ info hlength 1 0

example :
    nativeFactoryBranch 7 Bool α hα hα₀ info (1 : W) (1 : W) = 0 := by
  have h : (1 : W) ≠ 0 := by decide
  simpa [h] using nativeFactoryBranch_eq (R := Bool) 7 α hα hα₀ info hlength 1 1

private def fanout : Gate := .sum 0 1 (by decide)

-- A displacement on the control grows to two sites after one SUM.
example : FeedbackGate.schedulePerm [fanout] (![1, 0, 0, 0] : W) = ![1, 1, 0, 0] := by
  decide

-- Insert a displacement on one nominated output port of an arbitrary
-- actual fill SUM. The accepting matrix uses the transported suffix
-- shift; its unnormalized reference behavior is fixed by that matrix.
example (before after : List Gate) (g : Gate)
    (cut : ZeroLabelEncoder.schedule info (ZeroLabelEncoder.encode α hα hα₀ info) =
      before ++ g :: after) (i : Site) (hi : i ∈ g.ports) :
    factoryWithFourth 7 Bool α hα hα₀ info
      (faultedFourth 7 info before after g (Pi.single i 1)) 0 =
      keptAmplitude 7 Bool α hα₀ 1 (FeedbackGate.schedulePerm after (Pi.single i 1)) := by
  have h (j : Site) (hj : j ∉ g.ports) : (Pi.single i (1 : ZMod 7) : W) j = 0 := by
    have hne : j ≠ i := fun he => hj (he.symm ▸ hi)
    exact Pi.single_eq_of_ne hne _
  simpa using factory_fourth_sum_fault (R := Bool) 7 α hα hα₀ info hlength
    before after g cut (Pi.single i 1) h 0

private theorem fanout_mem :
    fanout ∈ ZeroLabelEncoder.schedule info (ZeroLabelEncoder.encode α hα hα₀ info) := by
  classical
  have hmem : α ∈ zeroLabelCode α hα₀ 1 :=
    (mem_zeroLabelCode α hα₀).mpr ⟨X, by simp, by simp, by simp⟩
  have hs : ZeroLabelEncoder.readSeeds info α = Pi.single 0 1 := by decide
  let L := ZeroLabelEncoder.encode α hα hα₀ info
  have hc : ZeroLabelEncoder.coeff L 0 1 = 2 := by
    rw [ZeroLabelEncoder.coeff, ← hs]
    exact congrFun (ZeroLabelEncoder.encode_readSeeds α hα hα₀ info hmem) 1
  let t : ZeroLabelEncoder.Outside info := ⟨1, by
    rintro ⟨j, hj⟩
    have h : (0 : Site) = 1 := hj
    contradiction⟩
  change fanout ∈ ZeroLabelEncoder.schedule info L
  rw [ZeroLabelEncoder.schedule, ZeroLabelEncoder.fillSchedule]
  apply List.mem_flatMap.mpr
  refine ⟨(0, t), Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
  change fanout ∈ List.replicate (ZeroLabelEncoder.coeff L 0 1).val fanout
  rw [hc]
  change fanout ∈ List.replicate 2 fanout
  simp

private def pairShift (c t : Site) : W := fun j => if j = c ∨ j = t then 1 else 0

private theorem far_pairShift (c t : Site) (h : c ≠ t) :
    ∀ x ∈ C₂, 1 < hammingDist x (pairShift c t) := by
  intro x hx
  obtain ⟨a, rfl⟩ := zeroLabel_slope x hx
  exact (show ∀ (a : ZMod 7) (c t : Site), c ≠ t →
      1 < hammingDist (fun i => a * α i) (pairShift c t) by decide) a c t h

-- One two-output displacement on a last physical fill SUM forces
-- preliminary rejection but the elementary final keep branch survives.
example : ∃ (before : List Gate) (g : Gate) (u : W),
    ZeroLabelEncoder.schedule info (ZeroLabelEncoder.encode α hα hα₀ info) = before ++ [g] ∧
    (∀ i ∉ g.ports, u i = 0) ∧
    PrivateRejectionFlags.reject 7 (C₂ : Set W) u = 1 ∧
    factoryWithFourth 7 Bool α hα hα₀ info (faultedFourth 7 info before [] g u) 0 =
      keptAmplitude 7 Bool α hα₀ 1 u := by
  let gs := ZeroLabelEncoder.schedule info (ZeroLabelEncoder.encode α hα hα₀ info)
  have hn : gs ≠ [] := fun h => by
    have hp : fanout ∈ gs := fanout_mem
    simp [h] at hp
  let g := gs.getLast hn
  let before := gs.dropLast
  have hcut : gs = before ++ [g] := (List.dropLast_concat_getLast hn).symm
  have hg : g ∈ gs := List.getLast_mem hn
  obtain ⟨c, t, hct, hgate⟩ := ZeroLabelEncoder.schedule_mem_sum info _ hg
  have hu (i : Site) (hi : i ∉ g.ports) : pairShift c t i = 0 := by
    have hne : i ≠ c ∧ i ≠ t := by
      simpa [hgate, FeedbackGate.ports] using hi
    simp [pairShift, hne]
  refine ⟨before, g, pairShift c t, hcut, hu, ?_, ?_⟩
  · exact PrivateRejectionFlags.reject_of_far 7 _ _ (far_pairShift c t hct)
  · simpa using factory_fourth_sum_fault (R := Bool) 7 α hα hα₀ info hlength
      before [] g hcut (pairShift c t) hu 0
