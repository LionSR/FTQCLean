/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Prefix

/-!
# Min-plus update on a spatial boundary and an additive signal

An entry is a cost in 0,...,K or the sentinel K+1. Saturation is
used in the implementation. K equal to the number of detector
columns suffices even in the presence of unused columns. Each
candidate specifies one piece at the current time. Subtracting its
signal and first detector endpoint determines exactly one incoming
table entry. There are no history pointers.
-/

open Finset Matrix Function

namespace SurfaceComputation.Frontier

abbrev Key (Q L : Type) := Word Q × Word L
abbrev Book (Q L : Type) (k : ℕ) := Key Q L → Fin (k + 2)

variable {k : ℕ} {Q L : Type}

def clip (k n : ℕ) : Fin (k + 2) := ⟨min n (k + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩

open scoped Classical in
noncomputable def emptyBook (Q L : Type) (k : ℕ) : Book Q L k :=
  fun s => clip k (if s = 0 then 0 else k + 1)

noncomputable def least {U : Type} [Zero U] (f : U → ℕ) : U :=
  argminOn f Set.univ ⟨0, Set.mem_univ _⟩

theorem least_le {U : Type} [Zero U] (f : U → ℕ) (x : U) : f (least f) ≤ f x :=
  argminOn_le f Set.univ (Set.mem_univ x)

variable {N : ℕ} {O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin N × Q) O V} (B : Port D L) {i : ℕ}

def Port.incoming (d : Word Q) (s : Key Q L) (x : B.Piece i) : Key Q L :=
  (d + row D i (B.wire x), s.2 + B.signal (B.wire x))

open scoped Classical in
noncomputable def Port.bid (a : Book Q L k) (d : Word Q) (s : Key Q L) (x : B.Piece i) : ℕ :=
  if row D (i + 1) (B.wire x) = s.1 then
    (a (B.incoming d s x)).val + hammingNorm (B.wire x)
  else k + 1

noncomputable def Port.update (i : ℕ) (a : Book Q L k) (d : Word Q) : Book Q L k :=
  fun s =>
    let f : B.Piece i → ℕ := B.bid a d s
    clip k (f (least f))

theorem Port.test (a : Book Q L k) (d : Word Q) (s : Key Q L) (x : B.Piece i)
    (h : row D (i + 1) (B.wire x) = s.1) :
    (B.update i a d s).val ≤ (a (B.incoming d s x)).val + hammingNorm (B.wire x) := by
  let f : B.Piece i → ℕ := B.bid a d s
  have u := least_le f x
  have e : f x = (a (B.incoming d s x)).val + hammingNorm (B.wire x) := by
    rw [show f x = B.bid a d s x from rfl, Port.bid, ite_eq_left h]
  exact (min_le_left _ _).trans (u.trans_eq e)

theorem Port.winner (a : Book Q L k) (d : Word Q) (s : Key Q L)
    (h : (B.update i a d s).val ≤ k) :
    ∃ x : B.Piece i, row D (i + 1) (B.wire x) = s.1 ∧
      (B.update i a d s).val = (a (B.incoming d s x)).val + hammingNorm (B.wire x) := by
  let x := least (B.bid a d s : B.Piece i → ℕ)
  have e : (B.update i a d s).val = min (B.bid a d s x) (k + 1) := rfl
  rw [Port.bid] at e
  split at e
  · rename_i he
    exact ⟨x, he, by omega⟩
  omega

end SurfaceComputation.Frontier
