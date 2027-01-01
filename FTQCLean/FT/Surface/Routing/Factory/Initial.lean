/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Parcel

/-!
# Physical sources of all register inputs

The work qubit and classical data positions have unique outlets.
The positions are the same jobs whose actual kets form the
initial product register, including on a faulty draw.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

namespace Chip

def tag : BankName K r n k → Option (Fin (8 * k))
  | .inl (.inl _) => none
  | .inl (.inr (j, _)) | .inr (j, _) => some j

def own (K r n k : ℕ) : Region K r n k := {x | tag x = none}

def factory (K r n : ℕ) (j : Fin (8 * k)) : Region K r n k := {x | tag x = some j}

theorem disjoint (K r n k : ℕ) :
    Pairwise fun i j : Fin (8 * k) => Disjoint (factory K r n i) (factory K r n j) := by
  intro i j ne
  exact Set.disjoint_left.mpr fun _ h g => ne (Option.some.inj (Eq.trans (Eq.symm h) g))

theorem private_bank (K r n : ℕ) (j : Fin (8 * k)) :
    Disjoint (factory K r n j) (own K r n k) := by
  apply Set.disjoint_left.mpr
  intro x h g
  exact Option.some_ne_none j ((show tag x = some j from h).symm.trans g)

def initLine (K r n : ℕ) (hk : 0 < k) : Fin (n + 1) → RowIndex K r n k :=
  Fin.cons (Basis.first K r n hk) (Basis.atData K r hk)

def initExtra (i : Fin (n + 1)) : Extra := .inr (.inr (decide (i ≠ 0)))

def initProduct (K r n : ℕ) (hk : 0 < k) : Fin (n + 1) → Product K r n k :=
  fun i => .inr (.inl (.inl (initLine K r n hk i), initExtra i))

theorem injective (K r n : ℕ) (hk : 0 < k) : Function.Injective (initProduct K r n hk) := by
  intro i j e
  have h := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj e))
  have g := Sum.inl.inj h.1
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · simp [initExtra] at h
  · simp [initExtra] at h
  simp only [initLine, Fin.cons_succ, EmbeddingLike.apply_eq_iff_eq] at g
  exact congrArg Fin.succ g

def initial (K r n : ℕ) (hk : 0 < k) : Offer K r n k (n + 1) (start K r) where
  source := ⟨initProduct K r n hk, injective K r n hk⟩
  label _ := Equiv.refl _
  done i := by
    change Epoch.due (Job.extra (.inl (initLine K r n hk i)) (initExtra i)) = _
    cases i using Fin.cases with
    | zero =>
      simp only [initLine, Fin.cons_zero]
      exact Epoch.work K r n hk
    | succ j =>
      simpa [initLine, initExtra, Basis.site] using (Epoch.data (K := K) (r := r) hk j)

theorem blocks (hk : 0 < k) (v : Stock K r n k) (i : Fin (n + 1)) :
    Basis.blocks hk v i = v (Job.extra (.inl (initLine K r n hk i)) (initExtra i)) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have h : initExtra j.succ = .inr (.inr true) := by simp [initExtra]
    rw [h]
    erw [Basis.blocks, Fin.cons_succ, initLine, Fin.cons_succ]
    rfl

end Chip

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
