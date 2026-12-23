/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Kernels
import FTQCLean.FT.AharonovBenOr.Network.Response.Adversary

/-!
# Transport of a whole joint CPTP fault on a slice

Only the inactive subsystem carries the identity operator. The active
Kraus operators need not factor across gates or wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable {s : A → Bool} {r : B → Bool} {i : A ≃ B}

def activeRoute (h : ∀ j, s j = r (i j)) : active s ≃ active r :=
  Equiv.subtypeEquiv i (fun j => by rw [h])

def inactiveRoute (h : ∀ j, s j = r (i j)) : inactive s ≃ inactive r :=
  Equiv.subtypeEquiv i (fun j => by rw [h])

theorem joint_transfer (h : ∀ j, s j = r (i j)) (d : SliceFault Q r) :
    ∃ u : SliceFault Q s, SameChannel (jointLift s u.val) (jointLift r d.val) i i := by
  let e := move Q (activeRoute h)
  let v := move Q (inactiveRoute h)
  let u : SliceFault Q s := ⟨d.val.reindex e e, d.property.reindex e e⟩
  have he (j : (jointLift s u.val).Index) (x y : Wire A Q) :
      (jointLift s u.val).op j x y = (jointLift r d.val).op j (move Q i x) (move Q i y) := by
    change d.val.op j.1 (e ((parts s Q x).1)) (e ((parts s Q y).1)) *
        (1 : Act Q (inactive s) (inactive s)) (parts s Q x).2 (parts s Q y).2 =
      d.val.op j.1 (e ((parts s Q x).1)) (e ((parts s Q y).1)) *
        (1 : Act Q (inactive r) (inactive r)) (v ((parts s Q x).2)) (v ((parts s Q y).2))
    simp only [Matrix.one_apply, v.injective.eq_iff]
  refine ⟨u, SameChannel.of_components (fun a b x y => ?_)⟩
  rw [component, component, KrausFamily.map_matrixUnit_apply, KrausFamily.map_matrixUnit_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [he, he]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
