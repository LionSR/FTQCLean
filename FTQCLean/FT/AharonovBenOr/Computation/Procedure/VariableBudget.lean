/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PadSupport

/-!
# Remembering an exact output allowance until the end of padding
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def rectangleSpace (c : Code Q S) (k n : ℕ) (Y : Space Q B A) : Space (words S Q) B A :=
  Submodule.span ℂ {M | ∃ (L : A → Act Q one S) (T : B → Act Q S one) (D : Act Q B A),
    (∀ i, Reads c k (L i)) ∧ (∀ i, T i ∈ sector c n) ∧ D ∈ Y ∧
    M = bank (fun i => outputBlock (T i)) * D * bank (fun i => inputBlock (L i))}

variable {c : Code Q S} {Y : Space Q B A}

theorem rectangleSpace.of_sent
    {M : Matrix (Wire B (words S Q)) (Wire A Q) ℂ} (hm : M ∈ (cut c n).sent Y)
    {L : A → Act Q one S} (hl : ∀ i, Reads c k (L i)) :
    M * bank (fun i => inputBlock (L i)) ∈ rectangleSpace c k n Y := by
  let V := rectangleSpace c k n Y
  refine Submodule.span_induction
    (p := fun T _ => T * bank (fun i => inputBlock (L i)) ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨R, G, hr, hg, rfl⟩
    choose T ht he using hr
    exact Submodule.subset_span ⟨L, T, G, hl, ht, hg, by rw [funext he]⟩
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.add_mul]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.smul_mul]
  exact V.smul_mem a hx

theorem rectangleSpace.remove (hn : n ≤ k) :
    rectangleSpace c k n Y ≤ (cut c k).through (Clean A) (Clean B) Y := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, T, D, hl, ht, hd, rfl⟩
  exact (cut c k).factor (Allows.clean fun i => ⟨_, hl i, rfl⟩)
    (Allows.clean fun i => ⟨_, sector_mono c hn (ht i), rfl⟩) hd

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
