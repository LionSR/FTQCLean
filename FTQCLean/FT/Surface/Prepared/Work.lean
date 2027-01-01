/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Data

/-!
# Starting the live invariant before the first instruction

The same prepared work patch is used across all input components.
Its private phase is independent of the logical data, so it factors
out of a superposition without observing or dephasing the input.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Square)
open Bell (Frame EndDraw Live pa_zero)
open Relay (RegisterKet)

namespace Setup

variable {n m : ℕ}

theorem join {z : Square m} {b : Bell.Single m} {c : ℂ}
    (e : z.ket = c • pa b *ᵥ Target.ket m .zero) (x : Logical.Bits n) :
    product (wires m z.ket x) =
      c • ((0 : Frame (n + 1) m).set 0 b).op *ᵥ Logical.basis m (Logical.extend x) := by
  have h : Logical.basis m (Logical.extend x) =
      product (fun i => (surfaceLogicalBlock m).ket (Logical.extend x i)) := rfl
  rw [h, framed]
  funext u
  rw [product, Fin.prod_univ_succ, Pi.smul_apply, product, Fin.prod_univ_succ, smul_eq_mul]
  simp only [wires, Fin.cons_zero, Fin.cons_succ, Frame.set, Function.update_self,
    Function.update_of_ne (Fin.succ_ne_zero _), Pi.zero_apply, pa_zero, Matrix.one_mulVec,
    extend_zero, extend_succ, e, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rfl

theorem carries {z : Square m} {b : Bell.Single m}
    (h : Scanned.Phase z.ket (pa b *ᵥ Target.ket m .zero)) (ψ : Logical.State n) :
    Scanned.Phase (((0 : Frame (n + 1) m).set 0 b).op *ᵥ encode m ψ) (startWith z ψ) := by
  obtain ⟨c, hc, hz⟩ := Initialization.reverse h
  refine ⟨c, hc, ?_⟩
  rw [expansion, encode_sum, Matrix.mulVec_sum, Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [join hz, Matrix.mulVec_smul, smul_comm]

theorem work {R : Type} {D : R → EndDraw m} {z : Square m} (h : Supplied D z .zero)
    (ψ : Logical.State n) :
    ∃ a : Frame (n + 1) m, Live D a ∧ Scanned.Phase (a.op *ᵥ encode m ψ) (startWith z ψ) := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨_, Relay.live_set (Live.zero D) 0 hb, carries e ψ⟩

end Setup

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
