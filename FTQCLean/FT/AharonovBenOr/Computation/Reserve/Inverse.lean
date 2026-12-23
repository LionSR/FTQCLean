/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Whole
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Return

/-!
# One fault across the inverse rectangle and the final wait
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

variable (h : Definition20 (alphabet W) W S q ℓ)

def undo (g : W.letters) : W.letters :=
  ⟨g.val⁻¹, h.universal.universal.inverse g.val g.property⟩

theorem undo_pair (g : W.letters) : (undo h g).val.val * g.val.val = 1 :=
  g.val.property.1

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem back_out {g : W.letters} {e : W.arity ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire W.arity (words S Q)) ℂ}
    (hm : (release W S e).act n M)
    {N : Matrix (Wire W.arity (words S Q)) (Wire W.arity Q) ℂ}
    (hn : N ∈ (cut h.code k).sent (ray (undo h g).val.val))
    (hb : n + k ≤ b) :
    M * N * g.val.val * insertWord e W.blank ∈ sector h.code b := by
  let V := sector h.code b
  refine Submodule.span_induction (p := fun K : Matrix (Wire W.arity (words S Q))
    (Wire W.arity Q) ℂ => fun _ => M * K * g.val.val * insertWord e W.blank ∈ V)
    ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨U, L, hu, hl, rfl⟩
    choose Y hy he using hu
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hl
    rw [← hz, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc _ (undo h g).val.val, undo_pair, Matrix.mul_one,
      Matrix.smul_mul, funext he]
    exact V.smul_mem z (eject W hm hy hb)
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    exact V.add_mem hx hy
  intro z x _ hx
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  exact V.smul_mem z hx

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
