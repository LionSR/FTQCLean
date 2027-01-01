/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Corner

/-!
# Joint faults on the two merged extraction circuits

Both output wires of a coupling take their Pauli marks from one
physical address. This also holds at the bridge, where an X check
actually crosses the pre-merge boundary. Idle wire locations are
distinct by construction of the scan address embedding.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay.Ledger

namespace Wiring

variable {Ω A B : Type} {K : ℕ}

open Memory.Extraction (atRound xDraw zDraw link xBeat zBeat finalMark)

variable (path : Ω → Finset (Slot K A B)) (L : Ω → Slot K A B → Stamp) (ω : Ω) (a : A)
    (i : Fin (K + 1 + 1))

noncomputable def xLink (b : (Merged.checks (K + 1)).sx.Edge) : Slot K A B :=
  let S := (Merged.checks (K + 1)).sx
  scan a (.inl ⟨(i, xBeat (link (S.color b))), .inl ⟨b, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩)

noncomputable def zLink (b : (Merged.checks (K + 1)).sz.Edge) : Slot K A B :=
  let S := (Merged.checks (K + 1)).sz
  scan a (.inl ⟨(i, zBeat (link (S.color b))), .inl ⟨b, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩)

theorem jointX (b : (Merged.checks (K + 1)).sx.Edge) :
    let S := (Merged.checks (K + 1)).sx
    let t := link (S.color b)
    let g := xDraw (atRound (circuit (padded path) (expand L) ω a) i)
    (S.mark g t (.inl b.val.1), S.mark g t (.inr b.val.2)) =
      if xLink a i b ∈ path ω then L ω (xLink a i b) else 0 := by
  intro S t g
  have h : b ∈ S.gates (S.color b) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [S.paired_mark g h]
  exact scan_at path L ω a (.inl ⟨(i, xBeat t), .inl ⟨b, h⟩⟩)

theorem jointZ (b : (Merged.checks (K + 1)).sz.Edge) :
    let S := (Merged.checks (K + 1)).sz
    let t := link (S.color b)
    let g := zDraw (atRound (circuit (padded path) (expand L) ω a) i)
    (S.mark g t (.inl b.val.1), S.mark g t (.inr b.val.2)) =
      if zLink a i b ∈ path ω then L ω (zLink a i b) else 0 := by
  intro S t g
  have h : b ∈ S.gates (S.color b) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  rw [S.paired_mark g h]
  exact scan_at path L ω a (.inl ⟨(i, zBeat t), .inl ⟨b, h⟩⟩)

def bridgeX (K : ℕ) : (Merged.checks (K + 1)).sx.Edge :=
  ⟨(.inl (0, Fin.last _), .inr 0), by simp [Merged.checks, surfaceMergeHX]⟩

def bridgeZ (K : ℕ) : (Merged.checks (K + 1)).sz.Edge :=
  ⟨(.inr 0, .inr 0), by simp [Merged.checks, surfaceMergeHZ, openRepCheck]⟩

theorem wait_at (q : Data (K + 1)) :
    finalMark (circuit (padded path) (expand L) ω a) q =
      (if scan a (.inr q) ∈ path ω then L ω (scan a (.inr q)) else 0).1 :=
  congrArg Prod.fst (scan_at path L ω a (.inr q))

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
