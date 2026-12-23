/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Peel
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumRecursion

/-!
# A noisy decoder and its measured symbols share the same contraction at every level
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

variable [DecidableEq J] [Fintype J] [Nonempty Q] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {s : Terminal G J B}

def Observed (c : Code Q S) (v : Script H S S) (P : Book G S m) (R : Reader G S m)
    (u : Net G J A B) (s : Terminal G J B) (t : Chain m w r (gates s.marks)) :=
  ∀ F, ∀ (O : Type) (D : O → Act Q B B) (g : Wire B Q → O),
    Observes s u (bits (t.project F)) D g →
    Observes (s.compile P R r) (P.compile r u) (flatten m r (marks F))
      (fun z => (repeatedRead c v r B).adjoint.map (D z)) (g ∘ R.ballot r B)

theorem read_recursion (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hl : 1 < ℓ) (hk : ℓ + 1 ≤ q) (hp : Holds P c ℓ) (hd : Consistent R c 1)
    (hw : Bounded G w) (h₂ : 2 ≤ w) (hs : P.Schedule d b)
    (r : ℕ) (hu : s.Paid u) :
    ∃ t : Chain m w r (gates s.marks), Observed c v P R u s t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F O D g he
    have hh : (fun z => (repeatedRead c v 0 B).adjoint.map (D z)) = D := by
      funext z
      change (KrausFamily.single (1 : Act Q B B)).adjoint.map (D z) = _
      simp only [KrausFamily.map_apply, KrausFamily.adjoint, KrausFamily.single,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Fintype.sum_unique]
    rw [hh]
    rw [leaf_flags] at he
    exact he
  | succ r ih =>
    obtain ⟨z, hz, he⟩ := peel hc hr hl hk hp hd hw h₂ hu
    obtain ⟨t, ht⟩ := ih (hu.next hs R)
    refine ⟨join hz t, ?_⟩
    intro F O D g hF
    rw [join_flags hz t F] at hF
    have h' := ht (pull (SignedClock.regroup J m r) F) _ _ _ (he _ _ D g hF)
    rw [regroup_marks] at h'
    have hh (i : O) : (repeatedRead c v (r + 1) B).adjoint.map (D i) =
        (repeatedRead c v r (grid B S)).adjoint.map
          ((compareBlocks c v B).adjoint.map (D i)) :=
      pull_comp (repeatedRead c v r (grid B S)) (compareBlocks c v B) _
    rw [funext hh]
    exact h'

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
