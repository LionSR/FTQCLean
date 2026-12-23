/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Paths
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Recursive

/-!
# Level reduction with an encoded input and a hidden auxiliary circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] {u : Net G J A B} {p : J → Bool}

theorem Watch.gain (t : Watch P c ℓ w u p (fun _ => Rule.zero)) :
    Gain (confine (u.events.filter p).toFinset t.marks) univ univ := by
  refine gain_internal fun a => ?_
  have h := t.charge a
  rw [heat_zero, Nat.add_zero] at h
  exact (Nat.le_add_right _ _).trans h

omit [Fintype J] in
theorem Watch.reduce {f : A → Rule J m 1} (t : Watch P c ℓ w u p f)
    (hc : Corrects c q v) (hl : 1 ≤ ℓ) (hk : ℓ ≤ q)
    (a : Record J m) (z : J → Bool) (hz : ∀ j ∈ u.events.filter p, z j = (t.marks j).run a)
    {M : Act Q (grid B S) (grid A S)} (hm : M ∈ (P.grow u).path (retain (child p) a))
    (i : (compareBlocks c v B).Index) :
    (compareBlocks c v B).op i * M * c.columns A ∈ u.path (retain p z) := by
  rw [compare_matrix, group_columns]
  exact (t.fits a z hz).val.remove
    (fun j => hc.use_reads ((upper hl _ _ _).trans hk) (i j))
    (fun _ => code_writes _ _) (blocks_mem hm)

def Trimmed (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (p : J → Bool) (d : Chain m w r (univ : Finset J)) :=
  ∀ F, ∀ M ∈ (P.compile r u).path (retain (scope m r p) (flatten m r (marks F))),
    ∀ i j, (repeatedRead c v r B).op i * M * (repeatedEncode c r A).op j ∈
      u.path (retain p (bits (d.project F)))

theorem trimmed_recursion (hc : Corrects c q v) (hl : 1 < ℓ) (hk : ℓ ≤ q) (x : Q)
    (hp : Holds P c ℓ) (hs : P.Schedule d b) (hw : Bounded G w)
    (r : ℕ) (u : Net G J A B) (hd : (u.events.filter p).Nodup) :
    ∃ t : Chain m w r univ, Trimmed c v P u p t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F M hm i j
    rw [leaf_flags]
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * (1 : Act Q A A) ∈ _
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hm
  | succ r ih =>
    let t := watch x hl hp hw u p hd (fun _ => Rule.zero)
    obtain ⟨a, ha⟩ := ih (P.grow u) (grow_active hs _ hd)
    refine ⟨join t.gain a, ?_⟩
    intro F M hm i j
    rw [join_flags]
    have hi := ha (pull (SignedClock.regroup J m r) F)
    rw [regroup_marks] at hi
    have hu := t.reduce hc hl.le hk _
      (flags (confine (u.events.filter p).toFinset t.marks) _) (fun j hj => by
        rw [flags, confine_on (List.mem_toFinset.mpr hj)]) (hi M hm i.2 j.1) i.1
    exact nested_cut _ _ _ _ _ hu

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
