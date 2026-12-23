/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Pulse.Fresh

/-!
# Every depth for repeated inputs including faults on the loading controls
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

open Entrance

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty A] {L : Reader G S m}

def Loaded (c : Code Q S) (v : Script H S S) (P : Book G S m) (L : Reader G S m)
    (u : Net G J A B) (e : A ↪ J) (p : J → Bool) (t : Chain m w r (gates e)) :=
  ∀ F, ∀ (x : Wire A Q), ∀ M ∈ (Entrance.compile P L r e u).path
    (retain (scope m r p) (flatten m r (marks F))),
    ∀ i, (repeatedRead c v r B).op i * M * loadWord (repetition S r x) ∈
      serial (u.path (retain p (bits (t.project F))))
        (basis x (retain p (bits (t.project F)) ∘ e))

theorem input_recursion [Nonempty Q] (hc : Corrects c q v)
    (hl : 1 < ℓ) (hk : ℓ ≤ q) (hp : Holds P c ℓ) (hd : Careful L c)
    (hw : Bounded G w) (h₁ : 1 ≤ w) (hs : P.Schedule d b)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) {p : J → Bool} (hu : Present u e p) :
    ∃ t : Chain m w r (gates e), Loaded c v P L u e p t := by
  induction r generalizing J A B with
  | zero =>
    refine ⟨leaf _ _ _, ?_⟩
    intro F x M hm i
    rw [leaf_flags]
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * loadWord x ∈ _
    rw [Matrix.one_mul]
    exact serial_mem hm (own _ _)
  | succ r ih =>
    let t := watch (Classical.arbitrary Q) hl hp hw u p hu.once (fun _ => Rule.zero)
    obtain ⟨s, hh⟩ := ih (step P L e u) (L.below e) (hu.next L hs)
    refine ⟨join (front_gain t L h₁ hu.fresh) s, ?_⟩
    intro F x M hm i
    rw [join_flags, retain_basis hu]
    have hi := hh (pull (SignedClock.regroup J m r) F) (duplicate x)
    rw [regroup_marks, retain_basis (hu.next L hs)] at hi
    have hu := t.loaded hc hl.le hk hd h₁ hu.active hu.fresh _ (x := x)
      (hi M hm i.2) i.1
    exact unwrap_column ((compareBlocks c v B).op i.1) ((repeatedRead c v r (grid B S)).op i.2)
      M (loadWord (repetition S r (duplicate x))) hu

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
