/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Ready

/-!
# Finding a contributing branch after a selection

Support of an arbitrary coherent sum is bounded by the union of
the supports of the summands. We apply this twice without ever
assigning probabilities to individual summands.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

theorem contributing {X : Type} [AddCommGroup X] [Module ℂ X]
    {D : Set X} {M : X} (hm : M ∈ Submodule.span ℂ D) (f : X →ₗ[ℂ] ℂ)
    (hn : f M ≠ 0) : ∃ N ∈ D, f N ≠ 0 := by
  by_contra! h
  have ht : Submodule.span ℂ D ≤ LinearMap.ker f := Submodule.span_le.mpr h
  exact hn (ht hm)

def entryAfter (x : Wire B Q) (z : Wire C Q) (T : Act Q A C) : Act Q B A →ₗ[ℂ] ℂ where
  toFun M := (M * T) x z
  map_add' M N := by rw [Matrix.add_mul, Matrix.add_apply]
  map_smul' a M := by rw [Matrix.smul_mul]; rfl

def entryBefore (x : Wire C Q) (z : Wire A Q) (T : Act Q C B) : Act Q B A →ₗ[ℂ] ℂ where
  toFun M := (T * M) x z
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' a M := by rw [Matrix.mul_smul]; rfl

theorem contributing_pair {V : Space Q C B} {x : Wire C Q}
    (h : Populated (serial V U) x) :
    ∃ (M : Act Q C B) (N : Act Q B A) (z : Wire A Q),
      M ∈ V ∧ N ∈ U ∧ (M * N) x z ≠ 0 := by
  obtain ⟨M, hm, z, hn⟩ := h
  have he : entryAfter x z (1 : Act Q A A) M ≠ 0 := by
    change (M * (1 : Act Q A A)) x z ≠ 0
    rwa [Matrix.mul_one]
  obtain ⟨_, ⟨P, hp, T, ht, rfl⟩, hh⟩ := contributing hm _ he
  refine ⟨_, _, z, hp, ht, ?_⟩
  change (P * T * (1 : Act Q A A)) x z ≠ 0 at hh
  rwa [Matrix.mul_one] at hh

theorem populated_group {W : Space Q (grid B S) (grid A S)}
    {x : Wire (grid B S) Q} (hx : Populated W x) :
    Populated (grouping W) (collect B S Q x) := by
  obtain ⟨M, hm, z, hz⟩ := hx
  refine ⟨_, blocks_mem hm, collect A S Q z, ?_⟩
  simpa only [blocks, Matrix.submatrix_apply, Equiv.symm_apply_apply] using hz

theorem Populated.mono {W : Space Q B A} {x : Wire B Q}
    (hx : Populated U x) (h : U ≤ W) : Populated W x := by
  obtain ⟨M, hm, z, hz⟩ := hx
  exact ⟨M, h hm, z, hz⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
