/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Chain

/-!
# Reading the same records before and after peeling a child address
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] [Fintype J] {H : Finset J} {K : Finset (J × Fin m)}
    {z : J → Rule J m w}

theorem leaf_flags (H : Finset J) (F : Finset (J × Address m 0)) :
    bits ((leaf m w H).project F) = marks F := by
  funext j
  change decide (j ∈ pull (fun j => some ((j, ()) : J × Address m 0)) F) =
    decide (((j, ()) : J × Address m 0) ∈ F)
  simp [mem_pull]

theorem regroup_marks (F : Finset (J × Address m (r + 1))) :
    marks (pull (SignedClock.regroup J m r) F) = descendants (marks F) := by
  funext x
  change Address.label (fun a =>
    decide ((x, a) ∈ pull (SignedClock.regroup J m r) F)) =
      Address.label (fun a => decide (((x.1, (x.2, a)) : J × Address m (r + 1)) ∈ F))
  congr 1
  funext a
  simp [mem_pull, SignedClock.regroup]

theorem join_flags (h : Gain z H K) (c : Chain m w r K)
    (F : Finset (J × Address m (r + 1))) :
    bits ((join h c).project F) = flags z (bits (c.project (pull (SignedClock.regroup J m r) F))) :=
  selected _ _

variable [DecidableEq I]

def Chain.coarse (c : Chain m w r H) (wire : J × Address m r → Option I) (F : Finset I) :=
  c.project (pull wire F)

theorem Chain.coarse_empty (c : Chain m w r H) (wire : J × Address m r → Option I) :
    c.coarse wire ∅ = ∅ := by
  have he : pull wire ∅ = ∅ := by ext; simp [mem_pull]
  rw [coarse, he, c.zero]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
