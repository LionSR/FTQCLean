/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.AlphabetMajority
import FTQCLean.FT.AharonovBenOr.Foundation.BasisPartition

/-!
# Qudit basis partition for a sparse mixed-symbol readout

Only the support mask is Boolean. The basis partition itself is a
bijection between an arbitrary-alphabet block word and its retained
and discarded physical symbol registers.
-/

namespace FTQCLean.AharonovBenOr

namespace Word

variable {α : Type} {m : Nat}

/-- Access one raw coordinate of the physical word. -/
def get : {r : Nat} → Word α m r → Address m r → α
  | 0, x, _ => x
  | _r + 1, x, (i, a) => get (x i) a

/-- Fill the physical word with specified leaf values. -/
def ofLeaves : {r : Nat} → (Address m r → α) → Word α m r
  | 0, f => f ()
  | _r + 1, f => fun i => ofLeaves (fun a => f (i, a))

@[simp] theorem get_ofLeaves {r : Nat} (f : Address m r → α) (a : Address m r) :
    get (ofLeaves f) a = f a := by
  induction r with
  | zero =>
      cases a
      rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (fun b => f (i, b)) a

@[simp] theorem ofLeaves_get {r : Nat} (x : Word α m r) :
    ofLeaves (get x) = x := by
  induction r with
  | zero => rfl
  | succ r ih => exact funext (fun i => ih (x i))

def toLeafBasis (α : Type) (m r : Nat) : Word α m r ≃ (Address m r → α) where
  toFun := get
  invFun := ofLeaves
  left_inv := ofLeaves_get
  right_inv f := funext (get_ofLeaves f)

theorem get_retain {r : Nat} (filler : α) (mask : Labels m r)
    (x : Word α m r) (a : Address m r) :
    get (retain filler mask x) a = if Address.get mask a then filler else get x a := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (mask i) (x i) a

variable {ι : Type} {r : Nat}

/-- Reindex the raw quantum measurement basis by retained and discarded
registers. Matrix partial trace can then use its direct product-basis API. -/
def basisSplit (α : Type) (mask : ι → Labels m r) :
    (ι → Word α m r) ≃ (CleanAddress mask → α) × (DirtyAddress mask → α) :=
  (Equiv.piCongrRight (fun _ => toLeafBasis α m r)).trans
    ((Equiv.curry ι (Address m r) α).symm.trans
      (Equiv.piEquivPiSubtypeProd (fun a : ι × Address m r =>
        Address.get (mask a.1) a.2 = false) (fun _ => α)))

@[simp] theorem basisSplit_clean_apply (mask : ι → Labels m r) (x : ι → Word α m r)
    (a : CleanAddress mask) : (basisSplit α mask x).1 a = get (x a.val.1) a.val.2 := rfl

theorem basisSplit_clean_eq_iff (filler : α) (mask : ι → Labels m r)
    (x y : ι → Word α m r) :
    (basisSplit α mask x).1 = (basisSplit α mask y).1 ↔
      ∀ i, retain filler (mask i) (x i) = retain filler (mask i) (y i) := by
  constructor
  · intro h i
    apply (toLeafBasis α m r).injective
    funext a
    change get (retain filler (mask i) (x i)) a = get (retain filler (mask i) (y i)) a
    rw [get_retain, get_retain]
    cases ha : Address.get (mask i) a
    · exact congrFun h ⟨(i, a), ha⟩
    · rfl
  · intro h
    funext a
    have hc := congrArg (fun z => get z a.val.2) (h a.val.1)
    simpa [get_retain, a.property] using hc

variable [DecidableEq α]

theorem majority_of_basisSplit_clean_eq
    (alphabet : List α) (fallback : α) (mask : ι → Labels m r)
    {k : Nat} (hradius : 2 * k < m) (hm : ∀ i, Labels.Sparse k (mask i))
    {x : ι → Word α m r} {b : ι → α} (hb : ∀ i, b i ∈ alphabet)
    (hview : (basisSplit α mask x).1 = (basisSplit α mask (fun i => repetition (b i) r)).1) :
    (fun i => majority alphabet fallback (x i)) = b :=
  funext (fun i => majority_of_retained_eq alphabet fallback fallback (hb i) hradius (hm i)
    ((basisSplit_clean_eq_iff fallback mask _ _).mp hview i))

end Word
end FTQCLean.AharonovBenOr
