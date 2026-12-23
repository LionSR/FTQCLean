/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Recursive

/-!
# Intertwining the physical and classical reports

The support invariant on each selected sector yields an operator
identity before any averaging or trace is taken.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

variable [Finite O] [DecidableEq O]

omit [Finite O] in
theorem test_resolution [Fintype O] (f : Wire B Q → O) (M : Act Q B A) :
    ∑ z, test f z * M = M := by
  ext x y
  simp [Matrix.sum_apply, test, Matrix.diagonal_mul]

namespace Terminal

def directions (v : Terminal G J B) (h : J → Bool) : Space Q B B :=
  match v.body with
  | none => Submodule.span ℂ {(1 : Act Q B B)}
  | some t => t.path h

variable {v : Terminal G J B} {u : Net G J A B} {h : J → Bool}
    {f g : Wire B Q → O} {M : Act Q B A} {T : Act Q B B}

omit [Finite O] [DecidableEq O] in
theorem emerge_mem (ht : T ∈ v.directions h) (hm : M ∈ U) : T * M ∈ v.emerge h U := by
  rcases v with ⟨_ | t, _⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
      (show T ∈ Submodule.span ℂ {(1 : Act Q B B)} from ht)
    rw [Matrix.smul_mul, Matrix.one_mul]
    exact U.smul_mem a hm
  exact serial_mem ht hm

omit [Finite O] in
theorem Records.selected (hv : v.Records u h f g) (hm : M ∈ u.path h)
    (ht : T ∈ v.directions h) (x : Wire B Q) (a : Wire A Q) (z : O)
    (hn : (T * (test f z * M)) x a ≠ 0) : g x = z :=
  hv.report z x ⟨_, emerge_mem ht (selected_mem _ _ hm), a, hn⟩ x (fun _ _ => rfl)

theorem Records.intertwines (hv : v.Records u h f g) (hm : M ∈ u.path h)
    (ht : T ∈ v.directions h) (z : O) :
    test g z * (T * M) = T * (test f z * M) := by
  let : Fintype O := Fintype.ofFinite O
  conv_lhs => rw [← test_resolution f M, Matrix.mul_sum, Matrix.mul_sum]
  rw [Finset.sum_eq_single z]
  · ext x a
    rw [test, Matrix.diagonal_mul]
    by_cases he : (T * (test f z * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_left rfl, one_mul]
  · intro y _ hy
    ext x a
    rw [test, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases he : (T * (test f y * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_right hy, zero_mul]
  simp

end Terminal

end

end FTQCLean.AharonovBenOr.LevelReduction
