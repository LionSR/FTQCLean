/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Inverse

/-!
# Correcting an early fault while keeping a range statement on every input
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
    [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S] {e : W.arity ≃ Unit ⊕ D}
    {g : W.letters} {F : Matrix (Wire W.arity (words S Q)) (Wire S Q) ℂ}
    {N : Act (words S Q) W.arity W.arity}
    {R : Matrix (Wire S Q) (Wire W.arity (words S Q)) ℂ}

theorem early_word (hl : 1 < ℓ) (hq : (k + 1) * ℓ ≤ q)
    (hn : n ≤ 1) (hf : (first h e g).act n F)
    (hu : (run h (undo h g)).act 0 N) (hr : (release W S e).act 0 R)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    ∃ z : ℂ, R * (N * F) * T = z • h.code.embed := by
  obtain ⟨Y, hy, he⟩ := forward h hl hq hn hf ht
  obtain ⟨z, hz⟩ := back h (undo h g) hu hy
  rw [Matrix.mul_assoc, undo_pair, Matrix.mul_one] at hz
  have hh : R * encoded h.code W.arity * insertWord e W.blank ∈ sector h.code 0 :=
    eject W hr (Y := fun _ => h.code.embed) (fun _ => sector_own _ 0) le_rfl
  obtain ⟨w, hw⟩ := sector_zero hh
  refine ⟨z * w, ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, he, ← Matrix.mul_assoc N, hz,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hw, smul_smul]

theorem early (hl : 1 < ℓ) (hq : (k + 1) * ℓ ≤ q)
    (hn : n ≤ 1) (hf : (first h e g).act n F)
    (hu : (run h (undo h g)).act 0 N) (hr : (release W S e).act 0 R) :
    ∃ L, Reads h.code k L ∧ R * (N * F) = h.code.embed * L := by
  obtain ⟨K, hK⟩ := whole W hr h.code
  obtain ⟨L, z, _, hN⟩ := clean_run h (undo h g) hu
  let V := (undo h g).val.val * bank (fun i => inputBlock (L i))
  have he : R * (N * F) = h.code.embed * (z • (K * (V * F))) := by
    rw [hN, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, ← Matrix.mul_assoc R, hK]
    simp only [V, Matrix.mul_assoc]
  refine ⟨_, reads_of_embed ?_, he⟩
  intro T ht
  rw [← he]
  exact early_word h hl hq hn hf hu hr ht

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
