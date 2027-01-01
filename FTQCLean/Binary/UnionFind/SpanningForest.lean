/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Peeling

/-!
# A greedy spanning relative forest

Step 1 of Algorithms 1 and 2 of Delfosse–Zémor (arXiv:1703.01517v1) computes a spanning forest of
the erasure. Their correctness proofs use only that the forest is maximal: no erased edge can be
added without closing a (relative) cycle. This file builds one greedily: run through the erased
edges in any order and keep an edge when the kept set remains a relative forest
(`greedyForest`). The result is a relative forest inside the erasure and spans it
(`greedyForest_spans`), so the peeling decoder may start from it.

The source grows trees by breadth-first search from seeds (the open vertices first, in
Algorithm 2); any such search adds an edge exactly when it does not close a relative cycle, so it
is an instance of the greedy rule for a particular order. This file does not formalize the search
itself.

Source: N. Delfosse and G. Zémor, arXiv:1703.01517v1, Algorithms 1 and 2, step 1.
-/

open Finset

namespace Peeling

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) [DecidablePred O]

open Classical in
/-- One greedy step: add `e` to `F` if `F ∪ {e}` is still a relative forest. -/
noncomputable def greedyStep (F : Finset E) (e : E) : Finset E :=
  if IsForest ends O (insert e F) then insert e F else F

/-- **The greedy forest** of the edges of a list, processed in order from `F`. -/
noncomputable def greedyForest (l : List E) (F : Finset E) : Finset E :=
  l.foldl (greedyStep ends O) F

variable {ends O}

theorem subset_greedyStep (F : Finset E) (e : E) : F ⊆ greedyStep ends O F e := by
  unfold greedyStep
  split_ifs
  · exact subset_insert e F
  · exact subset_refl F

theorem isForest_greedyStep {F : Finset E} (hF : IsForest ends O F) (e : E) :
    IsForest ends O (greedyStep ends O F e) := by
  unfold greedyStep
  split_ifs with h
  · exact h
  · exact hF

theorem greedyStep_subset {F ε : Finset E} (hF : F ⊆ ε) {e : E} (he : e ∈ ε) :
    greedyStep ends O F e ⊆ ε := by
  unfold greedyStep
  split_ifs
  · exact insert_subset he hF
  · exact hF

theorem subset_greedyForest (l : List E) (F : Finset E) : F ⊆ greedyForest ends O l F := by
  induction l generalizing F with
  | nil => exact subset_refl F
  | cons e l ih => exact (subset_greedyStep F e).trans (ih _)

theorem isForest_greedyForest (l : List E) {F : Finset E} (hF : IsForest ends O F) :
    IsForest ends O (greedyForest ends O l F) := by
  induction l generalizing F with
  | nil => exact hF
  | cons e l ih => exact ih (isForest_greedyStep hF e)

theorem greedyForest_subset {ε : Finset E} (l : List E) (hl : ∀ e ∈ l, e ∈ ε) {F : Finset E}
    (hF : F ⊆ ε) : greedyForest ends O l F ⊆ ε := by
  induction l generalizing F with
  | nil => exact hF
  | cons e l ih =>
    exact ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
      (greedyStep_subset hF (hl e List.mem_cons_self))

/-- An edge of the list left out of the greedy forest closes a relative cycle with it. -/
theorem not_isForest_insert_greedyForest (l : List E) (F : Finset E) {x : E} (hx : x ∈ l)
    (hxF : x ∉ greedyForest ends O l F) :
    ¬ IsForest ends O (insert x (greedyForest ends O l F)) := by
  induction l generalizing F with
  | nil => exact absurd hx List.not_mem_nil
  | cons e l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · intro h
      have hFG : F ⊆ greedyForest ends O (x :: l) F :=
        (subset_greedyStep F x).trans (subset_greedyForest l _)
      have hins : IsForest ends O (insert x F) := h.mono (insert_subset_insert x hFG)
      have hstep : greedyStep ends O F x = insert x F := by
        simp only [greedyStep, hins, ↓reduceIte]
      apply hxF
      change x ∈ greedyForest ends O l (greedyStep ends O F x)
      rw [hstep]
      exact subset_greedyForest l _ (mem_insert_self x F)
    · exact ih _ hx hxF

/-- **The greedy forest spans the erasure** (step 1 of Algorithms 1 and 2 of Delfosse–Zémor):
processing the edges of `ε`, listed in any order, greedily from the empty set gives a relative
forest inside `ε` that spans it. -/
theorem greedyForest_spans {ε : Finset E} (l : List E) (hl : ∀ e, e ∈ l ↔ e ∈ ε) :
    IsForest ends O (greedyForest ends O l ∅) ∧ Spans ends O ε (greedyForest ends O l ∅) := by
  have hF0 : IsForest ends O (∅ : Finset E) := fun z hz _ => by
    rw [supp_empty] at hz; exact (Submodule.mem_bot _).1 hz
  have hF := isForest_greedyForest (ends := ends) (O := O) l hF0
  refine ⟨hF, spans_of_maximal hF
    (greedyForest_subset l (fun e he => (hl e).1 he) (empty_subset ε)) fun x hx hxF => ?_⟩
  exact not_isForest_insert_greedyForest l ∅ ((hl x).2 hx) hxF

/-- The greedy forest of `ε.toList`. -/
theorem greedyForest_toList_spans (ε : Finset E) :
    IsForest ends O (greedyForest ends O ε.toList ∅) ∧
      Spans ends O ε (greedyForest ends O ε.toList ∅) :=
  greedyForest_spans _ fun _ => mem_toList

end Peeling
