/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Internal
import FTQCLean.FT.AharonovBenOr.Computation.Book.LevelReduction

/-!
# Recursively reducing a circuit with charges on the joining wires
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

variable [DecidableEq J] [Fintype J] {P : Book G S m} {c : Code Q S} {v : Script H S S}

def Reduces (c : Code Q S) (v : Script H S S) (P : Book G S m)
    (u : Net G J A B) (d : Chain m w r (univ : Finset J)) :=
  ∀ F, ∀ M ∈ (P.compile r u).path (flatten m r (marks F)), ∀ i j,
    (repeatedRead c v r B).op i * M * (repeatedEncode c r A).op j ∈ u.path (bits (d.project F))

theorem recursion (hc : Corrects c q v) (hl : 1 < ℓ) (hk : ℓ ≤ q) (x : Q)
    (hp : Holds P c ℓ) (hs : P.Schedule d b) (hw : Bounded G w)
    (r : ℕ) (u : Net G J A B) (hd : u.events.Nodup) :
    ∃ t : Chain m w r univ, Reduces c v P u t := by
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
    let t := trace x hl hp hw u hd (fun _ => Rule.zero)
    obtain ⟨a, ha⟩ := ih (P.grow u) (hs.once_grow u hd)
    refine ⟨join t.gain a, ?_⟩
    intro F M hm i j
    rw [join_flags]
    have hi := ha (pull (SignedClock.regroup J m r) F)
    rw [regroup_marks] at hi
    have hu := t.reduce hc hl.le hk _
      (flags (confine u.events.toFinset t.marks) _) (fun j hj => by
        rw [flags, confine_on (List.mem_toFinset.mpr hj)]) (hi M hm i.2 j.1) i.1
    exact nested_cut _ _ _ _ _ hu

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
