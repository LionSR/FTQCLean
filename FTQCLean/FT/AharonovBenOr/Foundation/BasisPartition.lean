/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Locations
import FTQCLean.FT.AharonovBenOr.Foundation.ReadoutLaw
import Mathlib.Logic.Equiv.Set

/-!
# Basis splitting for clean output marginals

One computational-basis bit per physical leaf. A fixed support splits
the measured wires into the retained and discarded coordinates. The
coordinates may be scattered across all output blocks.
-/

namespace FTQCLean.AharonovBenOr

namespace Address

@[simp] theorem label_get {m r : Nat} (x : Labels m r) :
    label (get x) = x := by
  induction r with
  | zero => rfl
  | succ r ih => exact funext (fun i => ih (x i))

/-- The hierarchy is a reindexing of a flat computational basis. -/
def basisEquiv (m r : Nat) : Labels m r ≃ (Address m r → Bool) where
  toFun := get
  invFun := label
  left_inv := label_get
  right_inv f := funext (get_label f)

theorem get_zip {m r : Nat} (f : Bool → Bool → Bool)
    (x y : Labels m r) (a : Address m r) :
    get (Labels.zip f x y) a = f (get x a) (get y a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (x i) (y i) a

end Address

variable {ι : Type} {m r : Nat}

/-- A physical output address whose mask flag is zero. -/
def CleanAddress (mask : ι → Labels m r) :=
  {a : ι × Address m r // Address.get (mask a.1) a.2 = false}

/-- A physical output address that is discarded. -/
def DirtyAddress (mask : ι → Labels m r) :=
  {a : ι × Address m r // ¬ Address.get (mask a.1) a.2 = false}

instance [Fintype ι] (mask : ι → Labels m r) : Fintype (CleanAddress mask) :=
  inferInstanceAs (Fintype {a : ι × Address m r // Address.get (mask a.1) a.2 = false})

instance [Fintype ι] (mask : ι → Labels m r) : Fintype (DirtyAddress mask) :=
  inferInstanceAs (Fintype {a : ι × Address m r // ¬ Address.get (mask a.1) a.2 = false})

instance {m : Nat} (r : Nat) : DecidableEq (Address m r) := by
  induction r with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ r ih => exact inferInstanceAs (DecidableEq (Fin m × Address m r))

instance [DecidableEq ι] (mask : ι → Labels m r) : DecidableEq (CleanAddress mask) :=
  inferInstanceAs (DecidableEq {a : ι × Address m r // Address.get (mask a.1) a.2 = false})

instance [DecidableEq ι] (mask : ι → Labels m r) : DecidableEq (DirtyAddress mask) :=
  inferInstanceAs (DecidableEq {a : ι × Address m r // ¬ Address.get (mask a.1) a.2 = false})

/-- Collect the clean and dirty coordinates as separate basis factors. -/
def basisPartition (mask : ι → Labels m r) :
    (ι → Labels m r) ≃ (CleanAddress mask → Bool) × (DirtyAddress mask → Bool) :=
  (Equiv.piCongrRight (fun _ => Address.basisEquiv m r)).trans
    ((Equiv.curry ι (Address m r) Bool).symm.trans
      (Equiv.piEquivPiSubtypeProd (fun a : ι × Address m r =>
        Address.get (mask a.1) a.2 = false) (fun _ => Bool)))

@[simp] theorem basisPartition_clean_apply (mask x : ι → Labels m r) (a : CleanAddress mask) :
    (basisPartition mask x).1 a = Address.get (x a.val.1) a.val.2 := rfl

theorem basisPartition_clean_eq_iff (mask x y : ι → Labels m r) :
    (basisPartition mask x).1 = (basisPartition mask y).1 ↔ view mask x = view mask y := by
  constructor
  · intro h
    funext i
    apply (Address.basisEquiv m r).injective
    funext a
    change Address.get (Labels.cleanView (mask i) (x i)) a =
      Address.get (Labels.cleanView (mask i) (y i)) a
    simp only [Labels.cleanView, Address.get_zip]
    cases ha : Address.get (mask i) a
    · exact congrFun h ⟨(i, a), ha⟩
    · rfl
  · intro h
    funext a
    have hc := congrArg (fun z => Address.get (z a.val.1) a.val.2) h
    simpa [view, Labels.cleanView, Address.get_zip, a.property] using hc

end FTQCLean.AharonovBenOr
