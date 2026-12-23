/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Disruption

/-!
# One fault across the data wait, the work preparation and the first gate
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

theorem forward (hl : 1 < ℓ) (hq : (k + 1) * ℓ ≤ q)
    {e : W.arity ≃ Unit ⊕ D} {g : W.letters}
    {M : Matrix (Wire W.arity (words S Q)) (Wire S Q) ℂ}
    (hn : n ≤ 1) (hm : (first h e g).act n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    ∃ N ∈ (cut h.code q).sent (ray g.val.val), M * T = N * insertWord e W.blank := by
  obtain ⟨a, b, U, P, rfl, hu, hp, rfl⟩ := Program.seq_act hm
  have hh : k + 1 ≤ q := (Nat.le_mul_of_pos_right _ h.positive).trans hq
  have hb : a * ℓ ≤ q :=
    (Nat.mul_le_mul_right ℓ (show a ≤ 1 by omega)).trans
      (by rw [one_mul]; exact (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos k)).trans hq)
  obtain ⟨Y, w, hy, hw, he, hj⟩ := entering h hu hb ht
  rw [Matrix.mul_assoc, hj, ← Matrix.mul_assoc]
  refine ⟨_, ?_, rfl⟩
  by_cases hz : b = 0
  · subst b
    exact sent_exact (restored h g hp hy fun i =>
      (hw i).trans (max_le (by omega) hb)) _
  exact disturbed h hl hp hy (by rw [he (by omega)]; omega) hq le_rfl

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
