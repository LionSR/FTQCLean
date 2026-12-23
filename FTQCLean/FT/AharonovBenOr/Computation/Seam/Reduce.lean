/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Strip
import FTQCLean.FT.AharonovBenOr.Computation.Book.CompareBank

/-!
# Unconditional reduction with charges shared along intermediate wires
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

variable [DecidableEq J] {P : Book G S m} {v : Script H S S} {u : Net G J A B}
    {f : A → Rule J m 1}

theorem Trace.reduce (t : Trace P c ℓ w u f)
    (hc : Corrects c q v) (hl : 1 ≤ ℓ) (hk : ℓ ≤ q)
    (a : Record J m) (z : J → Bool) (hz : ∀ j ∈ u.events, z j = (t.marks j).run a)
    {M : Act Q (grid B S) (grid A S)} (hm : M ∈ (P.grow u).path a)
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M * c.columns A ∈ u.path z := by
  rw [compare_matrix, group_columns]
  exact (t.fits a z hz).val.remove
    (fun j => hc.use_reads ((upper hl _ _ _).trans hk) (i j))
    (fun _ => code_writes _ _) (blocks_mem hm)

theorem Trace.calm (t : Trace P c ℓ w u (fun _ => Rule.zero)) (a : Record J m) :
    2 * paid (flags t.marks a) u.events.toFinset + heat t.out a ≤
      strikes a u.events.toFinset := by
  simpa only [heat_zero, Nat.add_zero] using t.charge a

theorem Trace.single (t : Trace P c ℓ w u (fun _ => Rule.zero)) (a : Record J m)
    (ha : strikes a u.events.toFinset ≤ 1) :
    ∀ j ∈ u.events, (t.marks j).run a = false := by
  intro j hj
  have hn := (t.calm a).trans ha
  have hs : ((t.marks j).run a).toNat ≤ paid (flags t.marks a) u.events.toFinset :=
    single_le_sum (f := fun i => (flags t.marks a i).toNat) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hj)
  cases he : (t.marks j).run a
  · rfl
  rw [he] at hs
  change 1 ≤ _ at hs
  omega

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
