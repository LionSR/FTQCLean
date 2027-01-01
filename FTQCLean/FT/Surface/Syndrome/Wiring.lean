/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Noise
import FTQCLean.FT.Surface.Factory.Source.IdleSource

/-!
# Physical marks and their restriction to fixed subcircuits

The physical seed marks a pair of output Paulis at each address. All marks
are masked by the same path. The already compiled seam instrument keeps its
own list of fault values, clipped to its active single-time addresses by
the existing physical layout. The projection does not inspect any readout.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory

variable {Ω U V W : Type} {m : ℕ}

/-- Pauli labels and the original seam fault values, with no supplied
effective memory or growth histories. -/
structure Labels (Ω V : Type) (m : ℕ) where
  pauli : Ω → V → Beat → Stamp
  merge : Ω → V → Faults m m

/-- The restriction of one draw to the reserved occurrences in a region. -/
structure Seed (V : Type) (m : ℕ) where
  enabled : V → Bool
  stamp : V → Beat → Stamp
  merge : V → Faults m m

def Seed.part (s : Seed V m) (e : U ↪ V) : Seed U m :=
  ⟨s.enabled ∘ e, s.stamp ∘ e, s.merge ∘ e⟩

theorem Seed.part_comp (s : Seed W m) (e : U ↪ V) (g : V ↪ W) :
    (s.part g).part e = s.part (e.trans g) := rfl

namespace Labels

variable [Fintype V] [DecidableEq V]
variable (L : Labels Ω V m) (path : Ω → Finset (V × Beat)) (A : Plan V)

def seed (ω : Ω) : Seed V m where
  enabled v := decide ((v, single) ∈ path ω)
  stamp := Plan.draw path L.pauli ω
  merge := L.merge ω

def projected := A.effective path L.pauli

def values : Raw.Marks Ω V m where
  merge := L.merge
  x ω v := decide ((A.values (L.seed path ω).stamp v).1 ≠ 0)
  z ω v := decide ((A.values (L.seed path ω).stamp v).2 ≠ 0)
  read ω v := decide (((L.seed path ω).stamp v single).1.1 ≠ 0)
  encoder ω v := (L.seed path ω).stamp v single

theorem direct (e : U ↪ V) (h : (Plan.direct U).Part A e) (ω : Ω) (u : U) :
    e u ∈ L.projected path A ω ↔ (L.seed path ω).enabled (e u) = true := by
  simp only [projected, Plan.effective, mem_filter, mem_univ, true_and, seed, decide_eq_true_eq]
  rw [h]
  by_cases k : (e u, single) ∈ path ω
  · simp [k]
  · simp [Plan.direct, Function.comp_apply, Plan.draw, k]

theorem stamp_zero {ω : Ω} {v : V} (h : v ∉ L.projected path A ω) :
    (L.seed path ω).stamp v single = 0 := by
  exact ite_eq_right (fun e => h (mem_filter.mpr ⟨mem_univ _, Or.inl e⟩))

variable [Fintype U]

private theorem selected (ω : Ω) (e : U ↪ V) (p : F2 × F2 → F2) (zero : p 0 = 0) :
    Layout.active (L.projected path A ω) e
      (fun v => decide (p (A.values (L.seed path ω).stamp v) ≠ 0)) =
        F2.support (fun u => p (A.values (L.seed path ω).stamp (e u))) := by
  ext u
  simp only [Layout.active, mem_filter, mem_univ, true_and, decide_eq_true_eq, F2.mem_support]
  refine ⟨And.right, fun k => ⟨?_, k⟩⟩
  exact mem_filter.mpr ⟨mem_univ _, Or.inr (fun h => k ((congrArg p h).trans zero))⟩

theorem selectedX (ω : Ω) (e : U ↪ V) :
    Layout.active (L.projected path A ω) e ((L.values path A).x ω) =
      F2.support (fun u => (A.values (L.seed path ω).stamp (e u)).1) :=
  L.selected path A ω e Prod.fst rfl

theorem selectedZ (ω : Ω) (e : U ↪ V) :
    Layout.active (L.projected path A ω) e ((L.values path A).z ω) =
      F2.support (fun u => (A.values (L.seed path ω).stamp (e u)).2) :=
  L.selected path A ω e Prod.snd rfl

end Labels

end LatticeSurgery.Seam.Parallel.Memory.Extraction
