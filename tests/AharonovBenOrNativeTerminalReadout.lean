/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NativeTerminalReadout

/-! An addressed gate touching two distinct report columns defeats a
one-column closure certificate even if its ideal operation is identity. -/

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open FTQCLean.AddressedFaultSupport Finset ManyBody

private noncomputable def shared : Gate (fun _ : Wire (Fin 3) => ZMod 11) where
  ports := {(none, 0), (some (), 1)}
  op := 1
  unitary := one_mem _
  supported := one_mem _

private noncomputable def localPair : Gate (fun _ : Wire (Fin 3) => ZMod 11) where
  ports := {(none, 0), (some (), 0)}
  op := 1
  unitary := one_mem _
  supported := one_mem _

example : (some (), 1) ∈ forward [shared] {(none, 0)} := by
  change (some (), (1 : Fin 3)) ∈ advance {(none, 0)} {(none, 0), (some (), 1)}
  decide

example : (some (), 1) ∉ forward [localPair] {(none, 0)} := by
  change (some (), (1 : Fin 3)) ∉ advance {(none, 0)} {(none, 0), (some (), 0)}
  decide
