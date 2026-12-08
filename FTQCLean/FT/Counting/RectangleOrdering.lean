/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.OrderedFaultExpansion

/-!
# Checked reordering of coherent fault locations

A chronological product may be changed to a rectangle-ordered product
only along swaps that commute for every branch being summed. This
certificate does not assert that a given physical schedule admits such
a reordering.
-/

namespace FTQCLean.OrderedFaultExpansion

variable {E T I : Type} [Ring E]

/-- A location with stable address, rectangle tag, and operator split. -/
structure Tagged (T I E : Type) where
  rect : T
  address : I
  factor : Split E

def Split.branch (p : Split E) (bad : Bool) : E :=
  if bad then p.bad else p.good

/-- Certificate of reorderings that preserve the operator term for
every fixed subset of original fault addresses. Same-rectangle order
is not changed by a swap. -/
inductive BranchShuffle : List (Tagged T I E) → List (Tagged T I E) → Prop where
  | refl (ps) : BranchShuffle ps ps
  | cons (p) {ps qs} : BranchShuffle ps qs → BranchShuffle (p :: ps) (p :: qs)
  | swap (p q : Tagged T I E) (ps) (htags : p.rect ≠ q.rect)
      (hcomm : ∀ u v, Commute (p.factor.branch u) (q.factor.branch v)) :
      BranchShuffle (p :: q :: ps) (q :: p :: ps)
  | trans {ps qs rs} : BranchShuffle ps qs → BranchShuffle qs rs → BranchShuffle ps rs

/-- Product of operators for a fixed subset of physical faults, encoded
as a total address-to-flag query. -/
def branchProduct (fault : I → Bool) (ps : List (Tagged T I E)) : E :=
  (ps.map (fun p => p.factor.branch (fault p.address))).prod

theorem BranchShuffle.branchProduct_eq {ps qs : List (Tagged T I E)}
    (h : BranchShuffle ps qs) (fault : I → Bool) :
    branchProduct fault ps = branchProduct fault qs := by
  induction h with
  | refl => rfl
  | cons p _ ih =>
      simpa only [branchProduct, List.map_cons, List.prod_cons] using
        congrArg (p.factor.branch (fault p.address) * ·) ih
  | swap p q ps _ hcomm =>
      simp only [branchProduct, List.map_cons, List.prod_cons, ← mul_assoc]
      rw [(hcomm (fault p.address) (fault q.address)).eq]
  | trans _ _ h₁ h₂ =>
      exact h₁.trans h₂

/-- A concrete obstruction to arbitrary regrouping of chronological
locations. Reset and flip of a shared bit are not interchangeable. -/
theorem interleaving_can_change_result :
    ∃ (a b : Bool → Bool), a (b (a false)) ≠ a (a (b false)) :=
  ⟨Bool.not, fun _ => false, by decide⟩

end FTQCLean.OrderedFaultExpansion
