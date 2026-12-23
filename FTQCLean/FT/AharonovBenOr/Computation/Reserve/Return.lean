/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Anchors

/-!
# The noiseless inverse gate after a disturbed forward gate
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

variable (h : Definition20 G W S q ℓ)

theorem back (g : W.letters) {M : Act (words S Q) W.arity W.arity}
    (hm : (run h g).act 0 M)
    {N : Matrix (Wire W.arity (words S Q)) (Wire W.arity Q) ℂ}
    {E : Act Q W.arity W.arity} (hn : N ∈ (cut h.code q).sent (ray E)) :
    ∃ z : ℂ, M * N = z • (encoded h.code W.arity * g.val.val * E) := by
  let V := Submodule.span ℂ
    ({encoded h.code W.arity * g.val.val * E} :
      Set (Matrix (Wire W.arity (words S Q)) (Wire W.arity Q) ℂ))
  suffices hh : M * N ∈ V from by
    obtain ⟨z, he⟩ := Submodule.mem_span_singleton.mp hh
    exact ⟨z, he.symm⟩
  refine Submodule.span_induction (p := fun K : Matrix (Wire W.arity (words S Q))
      (Wire W.arity Q) ℂ => fun _ => M * K ∈ V) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨R, Y, hr, hy, rfl⟩
    choose T ht he using hr
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨v, hv⟩ := restored h g hm ht (fun _ => le_rfl)
    rw [funext he, ← Matrix.mul_assoc, hv, ← hz, Matrix.smul_mul, Matrix.mul_smul]
    exact V.smul_mem _ (V.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
