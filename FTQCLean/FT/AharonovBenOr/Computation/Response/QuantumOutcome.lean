/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumRecursion

/-!
# Intertwining physical readout without an ideal classical word decoder
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable {P : Book G S m} {c : Code Q S} {v : Script H S S} {R : Reader G S m}
    {u : Net G J A B} {w : Terminal G J B} {D : O → Act Q B B} {g : Wire B Q → O}

variable {h : J → Bool} {M : Act Q B A} {T : Act Q B B}

theorem Observes.selected (hv : Observes w u h D g) (hm : M ∈ u.path h)
    (ht : T ∈ w.directions h) (x : Wire B Q) (a : Wire A Q) (z : O)
    (hn : (T * (D z * M)) x a ≠ 0) : g x = z :=
  hv.report z x ⟨_, Terminal.emerge_mem ht (filtered_mem _ hm), a, hn⟩ x (fun _ _ => rfl)

theorem Observes.intertwines [Finite O] [DecidableEq O]
    (hv : Observes w u h D g) (hm : M ∈ u.path h)
    (ht : T ∈ w.directions h) (z : O) :
    test g z * (T * M) = T * (D z * M) := by
  let : Fintype O := Fintype.ofFinite O
  have he : ∑ i, D i * M = M := by rw [← Matrix.sum_mul, hv.resolves, Matrix.one_mul]
  conv_lhs => rw [← he, Matrix.mul_sum, Matrix.mul_sum]
  rw [Finset.sum_eq_single z]
  · ext x a
    rw [test, Matrix.diagonal_mul]
    by_cases he : (T * (D z * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_left rfl, one_mul]
  · intro y _ hy
    ext x a
    rw [test, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases he : (T * (D y * M)) x a = 0
    · rw [he, mul_zero]
    rw [hv.selected hm ht _ _ _ he, ite_eq_right hy, zero_mul]
  simp

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
