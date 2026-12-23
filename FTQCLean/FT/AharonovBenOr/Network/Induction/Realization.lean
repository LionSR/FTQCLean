/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Install

/-!
# Exactly which operator directions a physical fault can generate

At a marked vertex every matrix unit is a hidden outcome of a
trace-preserving replacement. A tensor or product of histories can
be realized using one replacement table because the occurrences
are disjoint. Linearity then gives equality, including for circuits
with ancilla creation, discarded outputs and internal measurements.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

namespace Net

variable {G : Alphabet Q} {J : Type} {h : J → Bool}

theorem serial_history {u : Net G J A B} {v : Net G J B C}
    (hn : (u.events ++ v.events).Nodup)
    {M : Act Q C B} {N : Act Q B A}
    (hm : M ∈ v.histories h) (hn' : N ∈ u.histories h) :
    M * N ∈ (u.thenDo v).histories h := by
  obtain ⟨e, i, rfl⟩ := hm
  obtain ⟨d, j, rfl⟩ := hn'
  obtain ⟨w, hd, he⟩ := joint_installation h u v hn d e
  refine ⟨w, ?_⟩
  rw [run, hd, he]
  exact ⟨(i, j), rfl⟩

theorem parallel_history {u : Net G J A B} {v : Net G J C D}
    (hn : (u.events ++ v.events).Nodup)
    {M : Act Q B A} {N : Act Q D C}
    (hm : M ∈ u.histories h) (hn' : N ∈ v.histories h) :
    beside M N ∈ (u.both v).histories h := by
  obtain ⟨d, i, rfl⟩ := hm
  obtain ⟨e, j, rfl⟩ := hn'
  obtain ⟨w, hd, he⟩ := joint_installation h u v hn d e
  refine ⟨w, ?_⟩
  rw [run, hd, he]
  exact ⟨(i, j), rfl⟩

theorem path_eq_span_histories (u : Net G J A B) (h : J → Bool) (hd : u.events.Nodup) :
    u.path h = Submodule.span ℂ (u.histories h) := by
  refine le_antisymm ?_ (u.histories_le h)
  induction u with
  | gate j g => exact gate_generated h j g
  | thenDo u v a b =>
    have hs := List.nodup_append.mp hd
    let W := Submodule.span ℂ ((u.thenDo v).histories h)
    rw [path]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine Submodule.span_induction₂ (p := fun m n _ _ => m * n ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (b hs.2.1 hm) (a hs.1 hn)
    · exact fun _ _ hx hy => Submodule.subset_span (serial_history hd hx hy)
    · simp
    · simp
    · intro x y z _ _ _ hx hy
      rw [Matrix.add_mul]
      exact W.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [Matrix.mul_add]
      exact W.add_mem hy hz
    · intro c x y _ _ hx
      rw [Matrix.smul_mul]
      exact W.smul_mem c hx
    · intro c x y _ _ hx
      rw [Matrix.mul_smul]
      exact W.smul_mem c hx
  | both u v a b =>
    have hs := List.nodup_append.mp hd
    let W := Submodule.span ℂ ((u.both v).histories h)
    rw [path]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine Submodule.span_induction₂ (p := fun m n _ _ => beside m n ∈ W)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (a hs.1 hm) (b hs.2.1 hn)
    · exact fun _ _ hx hy => Submodule.subset_span (parallel_history hd hx hy)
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
  | wires u i o a =>
    let W := Submodule.span ℂ ((u.wires i o).histories h)
    rw [path]
    rintro _ ⟨M, hm, rfl⟩
    refine Submodule.span_induction (p := fun m _ => rename o i m ∈ W)
      ?_ ?_ ?_ ?_ (a hd hm)
    · rintro _ ⟨d, j, rfl⟩
      exact Submodule.subset_span ⟨d, j, rfl⟩
    · exact W.zero_mem
    · intro x y _ _ hx hy
      exact W.add_mem hx hy
    · intro c x _ hx
      exact W.smul_mem c hx

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
