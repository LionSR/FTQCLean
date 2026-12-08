/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.BlankAllocation
import FTQCLean.Circuit.HeldRegister

/-!
# Individual blank allocations with a live input register

A clock separates the initially resident sites from the native
initializer list. At an initializer tick, the physical basis is
indexed by the resident sites and the elapsed initializer prefix.
The allocation maps retain arbitrary amplitudes on resident sites.
-/

open Matrix
open scoped Kronecker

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

/-- At one initializer tick a bank coordinate is either the active
initializer, already resident and disjoint, or absent from the physical basis. -/
inductive SiteCase (resident : Finset S) (order : List S) (t : Fin order.length) (s : S)
  | initializer (active : s = order[t.val])
  | waiting (present : s ∈ live resident order (t.val + 1)) (disjoint : s ≠ order[t.val])
  | absent (missing : s ∉ live resident order (t.val + 1))

/-- The finite bank index classifies each coordinate at an actual tick. -/
def classify (resident : Finset S) (order : List S) (t : Fin order.length) (s : S) :
    SiteCase resident order t s :=
  if active : s = order[t.val] then .initializer active
  else if present : s ∈ live resident order (t.val + 1) then .waiting present active
  else .absent present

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

variable {H : Type} [Fintype H] [DecidableEq H]

/-- Insert an operator on a wholly retained factor at the actual partial-allocation cut. -/
noncomputable def untouchedColumns (l : Finset S) (F : X ↪ (S → A))
    (hF : ∀ x s, s ∉ l → F x s = 0) (M : Matrix Y (S → A) ℂ) (E : Matrix H H ℂ) :
    Matrix (Y × H) (X × H) ℂ :=
  let pre := Matrix.basisInclusion (restrictInput l F hF)
  let post := M * Matrix.basisInclusion (BlankAllocation.appendZero (A := A) (· ∈ l))
  let J : Matrix H H ℂ := 1
  (post ⊗ₖ J) * ((1 : Matrix ({s // s ∈ l} → A) ({s // s ∈ l} → A) ℂ) ⊗ₖ E) * (pre ⊗ₖ J)

/-- The held replacement is independent of the partial allocation mask.
All initially populated inputs and the joint amplitudes are preserved. -/
theorem untouchedColumns_split (l : Finset S) (F : X ↪ (S → A))
    (hF : ∀ x s, s ∉ l → F x s = 0) (M : Matrix Y (S → A) ℂ) (E : Matrix H H ℂ) :
    untouchedColumns l F hF M E = (M * Matrix.basisInclusion F) ⊗ₖ E := by
  have h : (restrictInput l F hF).trans (BlankAllocation.appendZero (A := A) (· ∈ l)) = F :=
    Function.Embedding.ext fun x => complete_prefix l F hF x
  rw [untouchedColumns, HeldRegister.idle_at_cut, Matrix.mul_assoc,
    Matrix.basisInclusion_mul_basisInclusion, h]

end FTQCLean.BankAllocationClock
