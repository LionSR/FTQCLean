/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Triples

/-!
# Installing a three-site presentation letter as a timed script

The equality is on channels at the actual boundary ports. Thus
the physical interpreter may subsequently insert noise at the
internal locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.CSSGates

noncomputable section

open PolynomialDensity
open ClosedSubgroupTangent

local notation "U₁" => Matrix.unitaryGroup Bool ℂ
local notation "U₂" => Matrix.unitaryGroup (Bool × Bool) ℂ
local notation "U₃" => Matrix.unitaryGroup ((Bool × Bool) × Bool) ℂ

open LevelReduction

def unpack : Wiring (Script.bus bit triple.ports) triple where
  ports := Equiv.refl _
  basis := triple.unpack
  law x i := congrFun (triple.unpack.symm_apply_apply x).symm i

theorem realize (u : presentation.letters) :
    alphabet.Realizes (KrausFamily.single u.val.val) 3 9 := by
  obtain ⟨g, ⟨w, hw, rfl⟩⟩ := u
  obtain ⟨P, hp, ht, hs, hn⟩ := assembled w hw
  let Q := P.route unpack unpack
  refine ⟨Q.net, Q.timed, ht, hs, ?_, ?_⟩
  · exact hn.trans (by decide)
  have hv : Q.Exact (relabel triple.unpack w).val := by
    rw [relabel_apply]
    exact hp.route unpack unpack
  let : Nonempty bit.Carrier := ⟨false⟩
  exact hv.line.unitary_channel (u := relabel triple.unpack w)

end

end FTQCLean.AharonovBenOr.CSSGates
