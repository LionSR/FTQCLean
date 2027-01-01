/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Twin
import FTQCLean.FT.Surface.Trellis.RowContrast.Odds
import FTQCLean.FT.Surface.Register.Merged.Routing

/-!
# The actual seam readout gates and an independent physical draw

Choose a single fixed X mark on the first port of every faulty
occurrence. This includes the waits, gate locations and readouts
of both extraction circuits. The chosen set has size w in the
unconditional ledger, before the first report is known.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

abbrev Support (m T : ℕ) := Finset (Location m T)

noncomputable def ledger (S : Support m T) : Ledger m T :=
  Merged.draw id (fun _ _ => xStamp) S

variable (j₀ : Fin (m + 1))

def port : Vertex (Data m) (Check m) (SurfaceMergeXCheck m) :=
  .inr (.inl (atRow j₀))

def sensor (T : ℕ) (i : Fin (T + 1)) : Location m T :=
  .inl ⟨(i, zBeat last), Sum.inl (atRow j₀)⟩

theorem placed (i : Fin (T + 1)) :
    (table m T).place (sensor j₀ T i) =
      (frameOrder _ _ _ _ (.inl (i, port j₀)), zBeat last) := rfl

theorem measured (S : Support m T) (i : Fin (T + 1)) :
    atRound (ledger S) i (port j₀) (zBeat last) =
      if sensor j₀ T i ∈ S then xStamp else 0 :=
  at_location id (fun _ _ => xStamp) S (sensor j₀ T i)

variable {w : ℕ} (hw : w ≤ T + 1)

def firstSites (hw : w ≤ T + 1) : Fin w ↪ Location m T where
  toFun j := sensor j₀ T (j.castLE hw)
  inj' := by
    intro i j h
    obtain ⟨a, _⟩ := Sigma.mk.inj (Sum.inl.inj h)
    exact Fin.ext (congrArg (fun k : Fin (T + 1) => k.val) (Prod.mk.inj a).1)

def sites (hw : w ≤ T + 1) : Support m T := univ.map (firstSites j₀ hw)

theorem count : (sites j₀ hw).card = w := by simp [sites]

theorem inside (i : Fin (T + 1)) (hi : i.val < w) :
    sensor j₀ T i ∈ sites j₀ hw :=
  mem_map.mpr ⟨⟨i.val, hi⟩, mem_univ _, rfl⟩

theorem only (i : Fin (T + 1)) (v : Vertex (Data m) (Check m) (SurfaceMergeXCheck m))
    (b : Beat) (e : Location m T) (he : e ∈ sites j₀ hw)
    (eq : (table m T).place e = (frameOrder _ _ _ _ (.inl (i, v)), b)) :
    i.val < w ∧ v = port j₀ ∧ b = zBeat last := by
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  change (table m T).place (sensor j₀ T (a.castLE hw)) = _ at eq
  rw [placed] at eq
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj ((frameOrder _ _ _ _).injective e₁))
  exact ⟨a.isLt, rfl, e₂.symm⟩

end LatticeSurgery.Seam.Parallel.Merged.Deadline
