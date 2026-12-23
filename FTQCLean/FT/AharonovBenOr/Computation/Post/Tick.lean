/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Post.Basis

/-!
# Spanning the path of every one-tick layer

No splitting of the fault law or independence of the struck outputs
is used in this linear-algebra identity.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem post_pair (h : J → Bool) {u : Net G J A B} {v : Net G J C D}
    {M : Act Q B A} {N : Act Q D C}
    (hm : M ∈ postBasis u h) (hn : N ∈ postBasis v h) :
    beside M N ∈ postBasis (u.both v) h := by
  obtain ⟨L, i, hl, rfl⟩ := hm
  obtain ⟨R, j, hr, rfl⟩ := hn
  refine ⟨Sum.elim L R, (i, j), ?_, ?_⟩
  · intro z
    cases z with
    | inl a => exact hl a
    | inr b => exact hr b
  rw [← beside_mul, beside_bank]
  rfl

theorem post_tick (u : Net G J A B) (ht : u.ticks = 1) (h : J → Bool) :
    u.path h ≤ Submodule.span ℂ (postBasis u h) := by
  induction u with
  | gate => exact post_gate _ _ _
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [Net.ticks] at ht
    omega
  | both u v hu hv =>
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    rw [Net.ticks] at ht
    let W := Submodule.span ℂ (postBasis (u.both v) h)
    rw [Net.path]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine Submodule.span_induction₂ (p := fun a b _ _ => beside a b ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hu (by omega) hm) (hv (by omega) hn)
    · exact fun _ _ hx hy => Submodule.subset_span (post_pair h hx hy)
    · intro x _
      simp [beside]
    · intro x _
      simp [beside]
    · intro x y z _ _ _ hx hy
      rw [beside, Matrix.add_kronecker, Matrix.submatrix_add]
      exact W.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [beside, Matrix.kronecker_add, Matrix.submatrix_add]
      exact W.add_mem hy hz
    · intro c x y _ _ hx
      rw [beside, Matrix.smul_kronecker, Matrix.submatrix_smul]
      exact W.smul_mem c hx
    · intro c x y _ _ hx
      rw [beside, Matrix.kronecker_smul, Matrix.submatrix_smul]
      exact W.smul_mem c hx
  | wires u i o hu =>
    let W := Submodule.span ℂ (postBasis (u.wires i o) h)
    rw [Net.path]
    rintro _ ⟨M, hm, rfl⟩
    refine Submodule.span_induction (p := fun m _ => rename o i m ∈ W)
      ?_ ?_ ?_ ?_ (hu ht hm)
    · rintro _ ⟨L, j, hl, rfl⟩
      refine Submodule.subset_span ⟨L ∘ o, j, fun b => hl (o b), ?_⟩
      rw [← rename_mul o o i, rename_bank]
      rfl
    · exact W.zero_mem
    · intro x y _ _ hx hy
      exact W.add_mem hx hy
    · intro c x _ hx
      exact W.smul_mem c hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
