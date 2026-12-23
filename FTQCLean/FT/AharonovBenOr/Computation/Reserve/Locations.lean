/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Program
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.NoisyBlank

/-!
# Splitting the actual occurrences of the two outer layers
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

theorem allocate_act (h : Definition20 G W S q ℓ) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire A (words S Q)) (Wire S Q) ℂ} (hm : (allocate h e).act n M) :
    ∃ (a : ℕ) (b : D → ℕ) (L : Act Q S S) (R : D → Act Q S start),
      a + ∑ j, b j = n ∧ LimitedSites L a ∧ (∀ j, Branch h.prepare (b j) (R j)) ∧
        ∀ x y, M x y =
          L (x (e.symm (.inl ()))) y *
            ∏ j, R j (x (e.symm (.inr j))) ((LevelReduction.Layout.nil Q).unpack.symm ()) := by
  obtain ⟨_, hx, rfl⟩ := Program.route_act hm
  obtain ⟨a, k, L, N, rfl, hl, hn, rfl⟩ := Program.par_act hx
  obtain ⟨b, R, rfl, hb, rfl⟩ := (spreadOut (seed h) D).factors hn
  choose T ht he using hb
  refine ⟨a, b, L, T, rfl, wait_bound hl, ht, ?_⟩
  rw [funext he]
  intro x y
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKron_apply]
  rfl

theorem release_act (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act n M) :
    ∃ (a : ℕ) (L : Act Q S S) (R : D → Wire S Q → ℂ),
      a ≤ n ∧ LimitedSites L a ∧
        ∀ x y, M x y = L x (y (e.symm (.inl ()))) * ∏ j, R j (y (e.symm (.inr j))) := by
  obtain ⟨_, hx, rfl⟩ := Program.route_act hm
  obtain ⟨a, k, L, N, rfl, hl, hn, rfl⟩ := Program.par_act hx
  obtain ⟨b, R, rfl, _, rfl⟩ := (spreadOut (erase W S) D).factors hn
  refine ⟨a, L, fun j => R j (), Nat.le_add_right _ _, wait_bound hl, ?_⟩
  intro x y
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKron_apply]
  rfl

omit [Nonempty S] in
theorem blank_column {L : Act Q S start} {o : Q} (h : L ∈ blanks c o n) :
    ∃ T ∈ sector c n, L = T * loadWord (A := one) (fun _ => o) := by
  refine Submodule.span_induction (p := fun M _ =>
    ∃ T ∈ sector c n, M = T * loadWord (A := one) (fun _ => o))
    (fun _ hx => hx) ⟨0, Submodule.zero_mem _, by simp⟩ ?_ ?_ h
  · rintro _ _ _ _ ⟨T, ht, rfl⟩ ⟨U, hu, rfl⟩
    exact ⟨T + U, Submodule.add_mem _ ht hu, (Matrix.add_mul _ _ _).symm⟩
  rintro a _ _ ⟨T, ht, rfl⟩
  exact ⟨a • T, Submodule.smul_mem _ a ht, (Matrix.smul_mul _ _ _).symm⟩

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
