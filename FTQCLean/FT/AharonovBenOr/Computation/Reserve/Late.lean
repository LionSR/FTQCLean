/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Early

/-!
# One new fault after a clean first rectangle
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

theorem late {a : ℕ} (hl : 1 < ℓ) (hq : ℓ ≤ q)
    (hn : a + b ≤ 1) (hf : (first h e g).act 0 F)
    (hu : (run h (undo h g)).act a N) (hr : (release W S e).act b R) :
    ∃ L T, Reads h.code ℓ L ∧ T ∈ sector h.code ((a + b) * ℓ) ∧ R * (N * F) = T * L := by
  obtain ⟨L, hL, rfl⟩ := first_clean h hf
  have ha : a * ℓ ≤ q := (Nat.mul_le_mul_right ℓ (show a ≤ 1 by omega)).trans
    (by simpa using hq)
  have hb : b + a * ℓ ≤ (a + b) * ℓ := by
    have := Nat.le_mul_of_pos_right b (show 0 < ℓ by omega)
    rw [Nat.add_mul]
    omega
  have ht := back_out h hr (disturbed_clean h hl ha hu) hb
  refine ⟨L, _, fun T hT => hL T (sector_mono _ hq hT), ht, ?_⟩
  simp only [Matrix.mul_assoc]

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
