/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Fits

/-!
# The port of a physical packet

A delivered packet specifies the actual last gate on every output
coordinate. Each packet has one unconsumed source in a region of
the physical occurrence table. A bank of disjoint factories can
therefore deliver every selected packet simultaneously.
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

variable {p w t : ℕ}

abbrev BankName (K r n k : ℕ) := Port K r n k ⊕ Seeds r k

structure Parcel (K r n k t : ℕ) where
  net : Network K r n k
  source : Product K r n k
  label : Equiv.Perm (Q K)
  release : ready source = t
  free : net.free source

namespace Parcel

def retime {t' : ℕ} (F : Parcel K r n k t) (h : t = t') : Parcel K r n k t' :=
  ⟨F.net, F.source, F.label, F.release.trans h, F.free⟩

theorem outside {F : Parcel K r n k t} {Z : Region K r n k}
    (d : Disjoint F.net.region Z) {a : Port K r n k} (h : Sum.inl a ∈ Z) (b : Bool) :
    F.source ≠ .inl (a, b) := by
  intro e
  have g := F.free.1
  rw [e] at g
  exact Set.disjoint_left.mp d g h

end Parcel

variable {I : Type} {Z : I → Region K r n k}

structure Pool (K r n k : ℕ) (I : Type) (atTime : I → ℕ) (Z : I → Region K r n k) where
  make : ∀ i, Parcel K r n k (atTime i)
  inside : ∀ i, (make i).net.region ⊆ Z i
  disjoint : Pairwise fun i j => Disjoint (Z i) (Z j)

namespace Pool

variable {atTime : I → ℕ} (S : Pool K r n k I atTime Z)

theorem apart : Pairwise fun i j => Disjoint (S.make i).net.region (S.make j).net.region :=
  fun {_ _} ne => (S.disjoint ne).mono (S.inside _) (S.inside _)

def all : Network K r n k := Network.gather (fun i => (S.make i).net) S.apart

theorem free (i : I) : S.all.free (S.make i).source :=
  Network.available S.apart (i := i) (S.make i).free

theorem bounded {A : Region K r n k} (h : ∀ i, Z i ⊆ A) : S.all.region ⊆ A :=
  Set.iUnion_subset fun i => (S.inside i).trans (h i)

theorem apart_from {A : Region K r n k} (h : ∀ i, Disjoint (Z i) A) :
    Disjoint S.all.region A := by
  apply Set.disjoint_left.mpr
  intro x hx ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.disjoint_left.mp (h i) (S.inside i hi) ha

end Pool

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
