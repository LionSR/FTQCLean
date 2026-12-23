/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Physical
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.TrailingWaits

/-!
# A common incoming radius and separate outgoing radii across one gate
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

def lanes (c : Code Q S) (k : ℕ) (w : B → ℕ) (Y : Space Q B A) :
    Space (words S Q) B A :=
  Submodule.span ℂ {M | ∃ (L : A → Act Q one S) (T : B → Act Q S one) (D : Act Q B A),
    (∀ i, Reads c k (L i)) ∧ (∀ i, T i ∈ sector c (w i)) ∧ D ∈ Y ∧
    M = bank (fun i => outputBlock (T i)) * D * bank (fun i => inputBlock (L i))}

variable {v w : B → ℕ} {Y : Space Q B A} {M : Act (words S Q) B A}

theorem lane_map {H : B → Act Q S S} (hm : M ∈ lanes c k v Y)
    (hh : ∀ i T, T ∈ sector c (v i) → H i * T ∈ sector c (w i)) :
    bank (Q := words S Q) (X := words S Q) H * M ∈ lanes c k w Y := by
  let V := lanes c k w Y
  refine Submodule.span_induction (p := fun N _ => bank (Q := words S Q)
    (X := words S Q) H * N ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stacked_apply]
    exact Submodule.subset_span
      ⟨L, fun i => H i * T i, F, hL, fun i => hh i _ (hT i), hF, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

theorem lane_le (hm : M ∈ lanes c k v Y) (h : ∀ i, v i ≤ w i) :
    M ∈ lanes c k w Y := by
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨L, T, F, hL, hT, hF, rfl⟩
  exact ⟨L, T, F, hL, fun i => sector_mono c (h i) (hT i), hF, rfl⟩

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
