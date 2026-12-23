/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ShiftDamage

/-!
# Changing the encoded symbol without enlarging old damage
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Control

variable {D : Control G} {a o : Q}

theorem preserve_blank {M : Act Q S S} (hm : LimitedSites M n) {T : Act Q S start}
    (ht : T ∈ blanks c a b) (hk : n + b ≤ k) :
    M * T ∈ blanks c a k := by
  let V := blanks c a k
  refine Submodule.span_induction (p := fun (N : Act Q S start) _ => M * N ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    rw [← Matrix.mul_assoc]
    exact Submodule.subset_span ⟨_, hm.act hl hk, rfl⟩
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z X _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

theorem Acts.shift_blank (hd : D.Acts c o) {K : S → Mat Q Q} {s : Finset S}
    (hu : ∀ i ∉ s, ∃ z : ℂ, K i = z • (D.shift a).val)
    {T : Act Q S start} (ht : T ∈ blanks c o b) (hk : s.card + b ≤ k) :
    bank K * T ∈ blanks c a k := by
  let V := blanks c a k
  refine Submodule.span_induction (p := fun N _ => bank K * N ∈ V) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨L, hl, rfl⟩
    refine Submodule.span_induction
      (p := fun N _ => bank K * (N * loadWord (A := one) (fun _ => o)) ∈ V)
      ?_ ?_ ?_ ?_ hl
    · rintro _ ⟨t, ht, d, e, _, rfl⟩
      have hh : LimitedSites ((overwrite t d).op (e, ())) b :=
        ⟨t, Limited.card ht, overwrite_supported t d _⟩
      obtain ⟨R, hr, he⟩ := shift_damage (D.shift a) hu hh
      obtain ⟨z, hz⟩ := hd a
      rw [KrausFamily.single_op, ← overwrite_action, Matrix.mul_assoc,
        ← Matrix.mul_assoc, he, Matrix.mul_assoc, hz, Matrix.mul_smul]
      refine V.smul_mem z ?_
      exact preserve_blank (b := 0) hr (Submodule.subset_span ⟨_, sector_own c 0, rfl⟩) (by omega)
    · simp
    · intro X Y _ _ hx hy
      rw [Matrix.add_mul, Matrix.mul_add]
      exact V.add_mem hx hy
    intro z X _ hx
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact V.smul_mem z hx
  · simp
  · intro X Y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro z X _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem z hx

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
