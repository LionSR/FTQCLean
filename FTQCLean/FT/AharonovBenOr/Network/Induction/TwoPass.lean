/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Recovery

/-!
# One of two paid corrections is clean

The first prefix can itself be faulty and receive an arbitrary state.
Only its action on correctable inputs is used in that case. The next
clean correction supplies the range restriction on the entire space.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {b : Boundary Q X} {U : Space Q B A} {V : Space X B A} {E : Mat X Q}

theorem noisy_pass {M : Act X B A} (hm : M ∈ b.full.through (Clean A) (Clean B) U)
    {T : Act X A A} (ht : T ∈ onBlocks (ContainsErrors b) A) :
    M * T ∈ b.full.through (Clean A) (Clean B) U := by
  let W := b.full.through (Clean A) (Clean B) U
  refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm ht
  · rintro _ _ ⟨L, R, G, hl, hr, hg, rfl⟩ ⟨N, hn, rfl⟩
    rw [Matrix.mul_assoc, bank_mul]
    exact b.full.factor (Allows.clean fun i => contains_reader (hn i) (hl i rfl)) hr hg
  · simp
  · simp
  · intro a d e _ _ _ ha hd
    rw [Matrix.add_mul]
    exact W.add_mem ha hd
  · intro a d e _ _ _ hd he
    rw [Matrix.mul_add]
    exact W.add_mem hd he
  · intro c M N _ _ h
    rw [Matrix.smul_mul]
    exact W.smul_mem c h
  · intro c M N _ _ h
    rw [Matrix.mul_smul]
    exact W.smul_mem c h

/-- Preparation has an empty input. No operation is inserted to stand
for a missing leading block. -/
theorem from_empty (ha : IsEmpty A) (hg : Eᴴ * E = 1) (hv : b.onCode E U V) :
    V ≤ b.full.through (Clean A) (Clean B) U := by
  have ht : (1 : Act X A A) ∈ onBlocks (Reset b E) A :=
    Submodule.subset_span ⟨fun _ => 1, fun i => (ha.false i).elim, bank_one.symm⟩
  intro M hm
  have h := clean_pass hg hv hm ht
  rwa [Matrix.mul_one] at h

theorem from_clean_prefix {R : Space X A A} (hg : Eᴴ * E = 1)
    (hv : b.onCode E U V) (hr : R ≤ onBlocks (Reset b E) A) :
    serial V R ≤ b.full.through (Clean A) (Clean B) U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, T, ht, rfl⟩
  exact clean_pass hg hv hm (hr ht)

theorem from_clean_body {R : Space X A A} {D : Space X A A} (hg : Eᴴ * E = 1)
    (hv : b.onCode E U V) (hd : D ≤ onBlocks (Reset b E) A)
    (hr : R ≤ onBlocks (ContainsErrors b) A) :
    serial (serial V D) R ≤ b.full.through (Clean A) (Clean B) U := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, T, ht, rfl⟩
  exact noisy_pass (from_clean_prefix hg hv hd hm) (hr ht)

end

end FTQCLean.AharonovBenOr.LevelReduction
