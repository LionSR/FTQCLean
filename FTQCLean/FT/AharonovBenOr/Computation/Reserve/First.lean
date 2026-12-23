/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Projection

/-!
# The first rectangle keeps a logical read on an arbitrary incoming block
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

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]
    (h : Definition20 G W S q ℓ)

def first (e : W.arity ≃ Unit ⊕ D) (g : W.letters) :=
  (allocate h e).seq (run h g)

theorem first_clean {e : W.arity ≃ Unit ⊕ D} {g : W.letters}
    {M : Matrix (Wire W.arity (words S Q)) (Wire S Q) ℂ}
    (hm : (first h e g).act 0 M) :
    ∃ (L : Act Q one S), Reads h.code q L ∧
      M = encoded h.code W.arity * g.val.val * insertWord e W.blank * L := by
  obtain ⟨a, b, N, K, hab, hn, hk, rfl⟩ := Program.seq_act hm
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨Z, R, hz, hr, rfl⟩ := opening h hn (by simp)
  obtain ⟨L, v, hl, rfl⟩ := clean_run h g hk
  obtain ⟨z, he⟩ := sealed e L hl Z R (fun j => sector_mono _ (by simp) (hr j)) W.blank
  refine ⟨(v * z) • (L (e.symm (.inl ())) * Z), ?_, ?_⟩
  · intro T ht
    obtain ⟨u, hu⟩ := hl (e.symm (.inl ())) _ (hz.act ht (by omega))
    exact ⟨(v * z) * u, by rw [Matrix.smul_mul, Matrix.mul_assoc, hu, smul_smul]⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, he, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, mul_smul]

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
