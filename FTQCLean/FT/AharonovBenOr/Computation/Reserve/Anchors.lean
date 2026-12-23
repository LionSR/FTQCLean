/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Clean

/-!
# Successive channels on a logical column with a bounded error on each block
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

def ray (E : Act Q A A) : Space Q A A :=
  Submodule.span ℂ ({E} : Set (Act Q A A))

theorem ray_mem (E : Act Q A A) : E ∈ ray E :=
  Submodule.subset_span (Set.mem_singleton _)

theorem sent_exact {M : Matrix (Wire A (words S Q)) (Wire A Q) ℂ}
    {E : Act Q A A} (hz : ∃ z : ℂ, M = z • (encoded c A * E)) (k : ℕ) :
    M ∈ (cut c k).sent (ray E) := by
  obtain ⟨z, rfl⟩ := hz
  exact Submodule.smul_mem _ z
    (Submodule.subset_span ⟨fun _ => outputBlock c.embed, E,
      fun _ => ⟨_, sector_own c k, rfl⟩, ray_mem E, rfl⟩)

variable (h : Definition20 G W S q ℓ)

theorem restored (g : W.letters) {M : Act (words S Q) W.arity W.arity}
    (hm : (run h g).act 0 M) {T : W.arity → Act Q S one} {w : W.arity → ℕ}
    (ht : ∀ i, T i ∈ sector h.code (w i)) (hw : ∀ i, w i ≤ q) :
    ∃ z : ℂ, M * bank (fun i => outputBlock (T i)) =
      z • (encoded h.code W.arity * g.val.val) := by
  obtain ⟨L, z, hl, rfl⟩ := clean_run h g hm
  have ha : Allows Scalar (Clean W.arity)
      (fun i => inputBlock (L i) * outputBlock (T i)) :=
    .clean fun i => (cut h.code q).pair ⟨_, hl i, rfl⟩
      ⟨T i, sector_mono h.code (hw i) (ht i), rfl⟩
  obtain ⟨y, he⟩ := scalar_bank ha
  refine ⟨z * y, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, bank_mul, he, Matrix.mul_smul, Matrix.mul_one, mul_smul]

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
