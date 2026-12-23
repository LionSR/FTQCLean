/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.FieldThreshold
import FTQCLean.FT.AharonovBenOr.Gates.Prime.UniversalPlacementGap

/-!
# Universal hardware, a phase obstruction, and the field threshold

The qubit checks include all two-qubit unitaries as one infinite
alphabet. The noisy test extracts the guarantee for an arbitrary
field target and arbitrary local replacements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PolynomialDensity TwoBlockSumBoundary.PolynomialFrame

local notation "Bits" => Ports.of Bool
local notation "Pair" => Matrix.unitaryGroup (Bool → Bool) ℂ

private theorem all_pairs : Universal (Set.univ : Set Pair) := by
  refine ⟨fun _ _ => Set.mem_univ _, fun u => subset_closure ?_⟩
  exact Subgroup.subset_closure (.inl (Set.mem_univ u))

example :
    Universal (placements (Bool ⊕ Unit) Unit (representatives (Set.univ : Set Pair))) ∧
    ¬Dense (Subgroup.closure (placements (Bool ⊕ Unit) Unit
      (representatives (Set.univ : Set Pair))) :
        Set (Matrix.unitaryGroup ((Bool ⊕ Unit) → Bool) ℂ)) :=
  ⟨all_pairs.representatives.extension (Equiv.refl _), placements_not_dense _ _ _⟩

private def hardware : Target.SetUp Bits :=
  ⟨false, Bits, Set.univ⟩

private theorem valid : hardware.Valid :=
  ⟨inferInstanceAs (Nontrivial Bool), inferInstanceAs (Nontrivial Bool), all_pairs⟩

example : ∃ w d : ℕ, 0 < w ∧ ∀ D : KrausFamily Bool Unit, D.IsTP →
    Program.Achieves (Target.alphabet hardware) (Layout.atom Bits) (Layout.nil Bits) w d D.map :=
  Target.compile_channel hardware _ _ valid

example (L : Alphabet Bits) (hl : L.Bounded 2) :
    ∃ w d : ℕ, 0 < w ∧ Script.Library L (Target.alphabet hardware) w d :=
  (Target.complete hardware valid).library hl

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

attribute [local instance] TwoBlockSumBoundary.PolynomialFrame.Thirteen.prime
attribute [local irreducible] SignedClock.limit

local notation "Q₁" => fieldPorts 17
local notation "Sites" => positionsOf (Fin 13)

local instance testHardware : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

example (T : Target.SetUp (fieldPorts 17)) (h : T.Valid) :
    ∃ q : ℝ, 0 < q ∧
      ∀ K : Alphabet (fieldPorts 17), K.Bounded b →
      ∀ (J : Type) (A B : Ports) [Nonempty A] [Nonempty B] (u : Net K J A B),
      u.Timed → ∀ ε : ℝ, 0 < ε →
      ∃ (r : ℕ) (I : Ports) (z : Net (Target.alphabet T) I (region Sites r A) (region Sites r B)),
        z.Numbered ∧ z.Timed ∧
        ∀ (a : Wire A Q₁) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q₁ → O),
        ∀ η : ℝ, 0 ≤ η → η < q →
        ∀ d : Hardware (Target.alphabet T) I, d.Close η →
        let x := Entrance.density (Entrance.repetition Sites r a)
        let p := z.noisy d x (f ∘ sourceDecoder.ballot r B)
        IsProbDist p ∧ statDist p (Entrance.expected u a f) ≤ ε := by
  obtain ⟨Y, hp, hh⟩ := universal_field T h
  obtain ⟨_, _, _, hs⟩ := hh b
  refine ⟨Y.threshold, hp, ?_⟩
  intro K hk J A B _ _ u ht ε he
  obtain ⟨r, I, z, hz⟩ := hs _ hk J A B u ht ε he
  exact ⟨r, I, z, hz.numbered, hz.timed, hz.robust⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
