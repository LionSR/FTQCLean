/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Candidate
import FTQCLean.FT.Surface.Factory.Source.Hold

/-!
# Storage through a child's injection slot

The phase circuit processes its list tail first. Each preceding
segment reserves 74 instructions, then 33 are reserved to compute
this child's parity and one for the sweep immediately before the
load. Charge a waiting recovery for each such slot, including
unused slots. The order is fixed independently of the fault draw.

The waiting operations are evaluated before the six-patch candidate
because they act on separate, input-independent preparations. The
model makes no assumption on faults conditioned on their results.
A failed storage check returns an erasure to the candidate selector.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Hold

variable {m : ℕ}

noncomputable def delay (u : QRM15Point) : ℕ :=
  Fintype.card SegmentAddr * (univ : Finset QRM15Point).toList.reverse.idxOf u +
    (Fintype.card MoveAddr + 1)

theorem delay_eq (u : QRM15Point) :
    delay u = 74 * (univ : Finset QRM15Point).toList.reverse.idxOf u + 34 := by
  simp [delay, SegmentAddr, MoveAddr, ToggleAddr]

/-- In a decomposition of the list used by `phases`, the suffix is
exactly the collection already consumed by `accumulate`. -/
theorem delay_at (u : QRM15Point) (l r : List QRM15Point)
    (h : (univ : Finset QRM15Point).toList = l ++ u :: r) :
    delay u = 74 * r.length + 34 := by
  have nd := Finset.nodup_toList (univ : Finset QRM15Point)
  rw [h] at nd
  have hr := (List.nodup_cons.mp (List.nodup_append'.mp nd).2.1).1
  rw [delay_eq, h, List.reverse_append, List.reverse_cons, List.append_assoc]
  simp [List.idxOf_append, hr]

theorem delay_bounds (u : QRM15Point) : 34 ≤ delay u ∧ delay u ≤ 1070 := by
  have hi := List.idxOf_lt_length_of_mem
    (show u ∈ (univ : Finset QRM15Point).toList.reverse by simp)
  rw [List.length_reverse, Finset.length_toList, card_univ, QRM15.card] at hi
  rw [delay_eq]
  omega

def address (u : QRM15Point) (j : Fin (delay u)) : Addr :=
  .inr (u, ⟨j.val, by have := (delay_bounds u).2; omega⟩)

theorem separate {u v : QRM15Point} (ne : u ≠ v) (i : Fin (delay u)) (j : Fin (delay v)) :
    address u i ≠ address v j :=
  fun h => ne (congrArg Prod.fst (Sum.inr.inj h))

theorem unique (u : QRM15Point) : Function.Injective (address u) := by
  intro i j eq
  exact Fin.ext (congrArg (@Fin.val 1146) (congrArg Prod.snd (Sum.inr.inj eq)))

noncomputable def faults (D : Addr → Device m) (u : QRM15Point) (j : Fin (delay u)) :=
  (D (address u j)).memory

noncomputable def prepare (D : Addr → Device m) (C : QRM15Point → Draw (Patch m)) (u : QRM15Point) :
    Draw (Option (Patch m)) :=
  (C u).bind (release (faults D u))

theorem prepare_good {D : Addr → Device m} (ok : ∀ j, ¬ (D j).Bad)
    {C : QRM15Point → Draw (Patch m)} {P : Prop} (u : QRM15Point)
    (good : (C u).Ensures (fun p => P → p.Perfect)) :
    (prepare D C u).Ensures (fun s =>
      s ≠ none ∧ (P → (s.getD (resetZero m)).Perfect)) := by
  refine good.bind ?_
  intro p hp
  have clear : ∀ j, ¬ (faults D u j).Fails :=
    fun j bad => ok (address u j) (Or.inr (Or.inl bad))
  exact (ready p _ clear).mono fun _ e => ⟨e.1, fun h => e.2 (hp h)⟩

open scoped Classical in
/-- Even if a waiting child is erased, run the entire candidate, using
encoded zero in its slot. Apply the storage veto only to the final
acceptance flag, after all private outcomes have been sampled. -/
noncomputable def check (D : Addr → Device m) (s : QRM15Point → Option (Patch m)) :
    Draw (Option (Patch m)) :=
  (candidate D (fun u => (s u).getD (resetZero m))).map fun q =>
    if ∀ u, s u ≠ none then q else none

theorem check_weight (D : Addr → Device m) (s : QRM15Point → Option (Patch m))
    (z : (check D s).Tape) :
    (check D s).weight z = (candidate D (fun u => (s u).getD (resetZero m))).weight z := rfl

theorem check_all (D : Addr → Device m) {s : QRM15Point → Option (Patch m)}
    (good : ∀ u, s u ≠ none) :
    check D s = candidate D (fun u => (s u).getD (resetZero m)) := by
  unfold check
  simp only [ite_eq_left good]
  rfl

theorem check_erase (D : Addr → Device m) {s : QRM15Point → Option (Patch m)}
    {u : QRM15Point} (bad : s u = none) (z : (check D s).Tape) : (check D s).value z = none :=
  ite_eq_right (fun h => h u bad)

end Hold

end LatticeSurgery.Seam.Parallel.Register.Factory
