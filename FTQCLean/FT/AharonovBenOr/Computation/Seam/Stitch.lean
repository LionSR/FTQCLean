/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Trace

/-!
# Joining disjoint sets of actual occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

variable [DecidableEq J] {L M : List J} {p q : J → Rule J m w}

def stitch (L : List J) (p q : J → Rule J m w) (j : J) :=
  if j ∈ L then p j else q j

theorem stitch_left {a : Record J m} {z : J → Bool}
    (h : ∀ j ∈ L ++ M, z j = (stitch L p q j).run a) :
    ∀ j ∈ L, z j = (p j).run a := by
  intro j hj
  simpa only [stitch, ite_eq_left hj] using h j (List.mem_append_left _ hj)

theorem stitch_right {a : Record J m} {z : J → Bool} (hd : (L ++ M).Nodup)
    (h : ∀ j ∈ L ++ M, z j = (stitch L p q j).run a) :
    ∀ j ∈ M, z j = (q j).run a := by
  intro j hj
  have hn : j ∉ L := fun e => (List.nodup_append.mp hd).2.2 _ e _ hj rfl
  simpa only [stitch, ite_eq_right hn] using h j (List.mem_append_right _ hj)

theorem apart_list (hd : (L ++ M).Nodup) : Disjoint L.toFinset M.toFinset := by
  refine disjoint_left.mpr fun j hj hj' => ?_
  exact (List.nodup_append.mp hd).2.2 _ (List.mem_toFinset.mp hj) _
    (List.mem_toFinset.mp hj') rfl

theorem paid_stitch (hd : (L ++ M).Nodup) (a : Record J m) :
    paid (flags (stitch L p q) a) (L ++ M).toFinset =
      paid (flags p a) L.toFinset + paid (flags q a) M.toFinset := by
  have hh (j) (_ : j ∈ L ++ M) : flags (stitch L p q) a j = (stitch L p q j).run a := rfl
  rw [paid, List.toFinset_append, sum_union (apart_list hd)]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun _ hj => congrArg Bool.toNat (stitch_left hh _ (List.mem_toFinset.mp hj)))
    (sum_congr rfl fun _ hj => congrArg Bool.toNat (stitch_right hd hh _ (List.mem_toFinset.mp hj)))

theorem strikes_append (hd : (L ++ M).Nodup) (a : Record J m) :
    strikes a (L ++ M).toFinset = strikes a L.toFinset + strikes a M.toFinset := by
  rw [strikes, List.toFinset_append, sum_union (apart_list hd)]
  rfl

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
