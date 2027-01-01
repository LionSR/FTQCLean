/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Tensor
import FTQCLean.FT.Surface.Prepared.Attempt.Round

/-!
# Starting an attempt with six physically prepared patches

The frame on all six data patches survives into the first sweep.
The anchor only names the reservation and has no chronological role.
A separate startup job is issued for every patch of every attempt.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Bell (Frame Live)
open Initialization (Square)
open Relay (Packet)
variable {m n : ℕ}

open Bell (EndDraw)

namespace Setup

theorem plus (m : ℕ) (x : PatchWord m) :
    Target.ket m .plus x = ∑ b : F2, invRoot * (surfaceLogicalBlock m).ket b x := by
  rw [show ∀ f : F2 → ℂ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
  rw [Target.ket, LogicalBlock.ketPlus_eq, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
  rfl

theorem initial (m : ℕ) :
    product (fun i : Fin 6 => Target.ket m (startup i).target) = encode m prep := by
  funext x
  rw [product, Fin.prod_univ_succ, encode_sum]
  have hs (j : Fin 5) : (startup j.succ).target = Target.plus := by
    simp [startup, Kind.target]
  simp only [hs, plus, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Logical.basis,
    Fin.prod_univ_succ (n := 5)]
  simp only [prep, extend_zero, extend_succ]
  change (surfaceLogicalBlock m).ket 0 _ * _ = _
  ring

def anchor : Addr := .inl (.inr (0, .inr ()), 0)

def blocks (s : Panel m) : Fin 6 → Square m := fun i => (s anchor).extra (.inl i)

noncomputable def start (s : Panel m) := assemble (blocks s)

theorem mass_start (s : Panel m) : mass (start s) = 1 := unit _

variable {R : Type} {D : R → EndDraw m} {s : Panel m} {t : Relay.Panel m}

theorem ready (ok : ∀ j, Valid D (s j) (t j)) :
    ∃ a : Frame 6 m, Live D a ∧ ∃ c : ℂ, start s = c • a.op *ᵥ encode m prep := by
  have h (i : Fin 6) : Supplied D (blocks s i) (startup i).target :=
    (ok anchor).extra (.inl i)
  obtain ⟨a, ha, e⟩ := loaded h
  rw [initial] at e
  obtain ⟨c, _, he⟩ := Initialization.reverse e
  exact ⟨a, ha, c, he⟩

end Setup

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
