/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.BlankAllocation

/-!
# Individual blank allocations with a live input register

A clock separates the initially resident sites from the native
initializer list. At an initializer tick, the physical basis is
indexed by the resident sites and the elapsed initializer prefix.
The allocation maps retain arbitrary amplitudes on resident sites.
-/

open Matrix

namespace FTQCLean.BankAllocationClock

variable {S A X Y : Type} [DecidableEq S]

/-- The live basis after the first `n` initializers have run. -/
def live (resident : Finset S) (order : List S) (n : ℕ) : Finset S :=
  resident ∪ (order.take n).toFinset

/-- A one-wire wait after an actual initializer, disjoint from its port. -/
structure Slot (resident : Finset S) (order : List S) where
  tick : Fin order.length
  site : S
  present : site ∈ live resident order (tick.val + 1)
  disjoint : site ≠ order[tick.val]

/-- At a real initialization tick, a disjoint live site was already
present just before the initializer. -/
theorem idle_iff (resident : Finset S) (order : List S) (j : Fin order.length) (s : S) :
    s ∈ live resident order (j.val + 1) ∧ s ≠ order[j.val] ↔
      s ∈ live resident order j.val ∧ s ≠ order[j.val] := by
  rw [live, live, List.take_succ_eq_append_getElem j.isLt]
  simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_singleton]
  tauto

variable [Zero A]

/-- Restrict a populated input configuration to the sites present at
the cut. Its original embedding supplies zero on all absent sites. -/
def restrictInput (l : Finset S) (F : X ↪ (S → A)) (hF : ∀ x s, s ∉ l → F x s = 0) :
    X ↪ ({s // s ∈ l} → A) where
  toFun x s := F x s.val
  inj' := by
    intro x y h
    apply F.injective
    funext s
    by_cases hs : s ∈ l
    · exact congrFun h ⟨s, hs⟩
    · rw [hF x s hs, hF y s hs]

/-- Finishing all blank allocations restores the supplied embedding
on every input column, including dirty data in the resident region. -/
theorem complete_prefix (l : Finset S) (F : X ↪ (S → A)) (hF : ∀ x s, s ∉ l → F x s = 0) (x : X) :
    BlankAllocation.appendZero (fun s => s ∈ l) (restrictInput l F hF x) = F x := by
  funext s
  change (if hs : s ∈ l then F x s else 0) = F x s
  split_ifs with hs
  · rfl
  · exact (hF x s hs).symm

variable [Fintype S] [Fintype A] [DecidableEq A]

/-- A one-dit matrix acts in the actual partial configuration space.
Then the absent sites are allocated and the supplied suffix runs. -/
noncomputable def columns (l : Finset S) (F : X ↪ (S → A)) (hF : ∀ x s, s ∉ l → F x s = 0)
    (s : {s // s ∈ l}) (K : Matrix A A ℂ) (M : Matrix Y (S → A) ℂ) : Matrix Y X ℂ :=
  let J := BlankAllocation.appendZero (A := A) (fun s => s ∈ l)
  M * Matrix.basisInclusion J * ManyBody.placeAt (X := fun _ : {s // s ∈ l} => A) s K *
    Matrix.basisInclusion (restrictInput l F hF)

/-- Resolve the actual cut to the same coordinate in the completed
allocation, without imposing any condition on the retained digits. -/
theorem columns_apply (l : Finset S) (F : X ↪ (S → A)) (hF : ∀ x s, s ∉ l → F x s = 0)
    (s : {s // s ∈ l}) (K : Matrix A A ℂ) (M : Matrix Y (S → A) ℂ) (y : Y) (x : X) :
    columns l F hF s K M y x = (M * ManyBody.placeAt (X := fun _ : S => A) s.val K) y (F x) := by
  rw [columns, Matrix.mul_basisInclusion_apply, BlankAllocation.appendZero_transport_entry,
    complete_prefix]

end FTQCLean.BankAllocationClock
