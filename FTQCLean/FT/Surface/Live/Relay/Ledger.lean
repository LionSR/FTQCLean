/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Seed
import FTQCLean.FT.Surface.Live.Relay.Selection

/-!
# One physical ledger for live data and factories

The first index set addresses all register and factory instructions,
including the waiting ports. The second addresses raw encoders and
their strip growth circuits. Each physical event has one address.
A stage reserves the two halves of one terminal at the final width.
Wires outside its current rectangles are unused.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

open Memory.Extraction (Stamp)

namespace Ledger

abbrev PortEvent (m : ℕ) := (Sweep.Latency.Concurrent.Syndrome.LayoutTable.instruction m).Event
abbrev LeafEvent (K : ℕ) := (Sweep.Latency.Concurrent.Syndrome.LayoutTable.leaf K).Event

abbrev Index (K : ℕ) (A B : Type) := A ⊕ B × Fin K
abbrev Base (K : ℕ) (A B : Type) := (A × PortEvent (K + 1)) ⊕ B × LeafEvent K
abbrev Space (K : ℕ) (A B : Type) :=
  Base K A B ⊕ Endpoint (Index K A B) (K + 1)

structure Labels (Ω : Type) (K : ℕ) (A B : Type) where
  mark : Ω → Space K A B → Stamp
  merge : Ω → A → Faults (K + 1) (K + 1)

abbrev DeviceSpace (m : ℕ) (R : Type) := PortEvent m ⊕ Endpoint R m
abbrev SeedSpace (K : ℕ) := LeafEvent K ⊕ Endpoint (Fin K) (K + 1)

variable {K : ℕ} {Ω A B X Y : Type}

def devicePort (i : A) : DeviceSpace (K + 1) (Index K A B) ↪ Space K A B where
  toFun := Sum.elim (fun e => .inl (.inl (i, e))) Sum.inr
  inj' := by rintro (e|e) (f|f) h <;> simp_all

def seedPort (j : B) : SeedSpace K ↪ Space K A B where
  toFun := Sum.elim (fun e => .inl (.inr (j, e)))
    fun t => .inr ((.inr (j, t.1.1), t.1.2), t.2)
  inj' := by
    rintro (e|⟨⟨e, q⟩, t⟩) (f|⟨⟨f, p⟩, u⟩) h <;> simp_all

theorem seed_apart {i j : B} (ne : i ≠ j) (x y : SeedSpace K) :
    seedPort (A := A) i x ≠ seedPort j y := by
  let addr : Space K A B → Option B
    | .inl (.inr (b, _)) => some b
    | .inr ((.inr (b, _), _), _) => some b
    | _ => none
  have key (b : B) (t : SeedSpace K) : addr (seedPort b t) = some b := by cases t <;> rfl
  intro h
  have h' := congrArg addr h
  rw [key, key] at h'
  exact ne (Option.some.inj h')

/-- Pull back the global fault set along a fixed address embedding.
The random variable and its law are not changed. -/
def restrict [Fintype X] [DecidableEq Y] (e : X ↪ Y) (path : Ω → Finset Y) (ω : Ω) :=
  univ.filter fun x => e x ∈ path ω

@[simp] theorem mem_restrict [Fintype X] [DecidableEq Y] (e : X ↪ Y) (path : Ω → Finset Y)
    (ω : Ω) (x : X) : x ∈ restrict e path ω ↔ e x ∈ path ω := by
  simp [restrict]

/-- Keep the support region when passing from a local alphabet back
to the common physical alphabet. Disjoint child regions will be used
by the retry witness, including under correlated noise. -/
theorem lift [Fintype X] [DecidableEq Y] (e : X ↪ Y) {path : Ω → Finset Y}
    {ρ : Y → ℝ} {E : Ω → Prop} {b : ℝ}
    (h : Witnessed (restrict e path) (ρ ∘ e) univ E b) :
    Witnessed path ρ (univ.map e) E b := by
  obtain ⟨F, _, hit, cost⟩ := h
  let embed : Finset X ↪ Finset Y := ⟨fun u => u.map e, Finset.map_injective _⟩
  refine ⟨F.map embed, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, _, rfl⟩ := mem_map.mp hg
    exact map_subset_map.mpr (subset_univ f)
  · intro ω he
    obtain ⟨f, hf, hs⟩ := hit ω he
    exact ⟨_, mem_map_of_mem embed hf, fits_map fun x hx =>
      (mem_restrict e path ω x).mp (hs hx)⟩
  · unfold BadFamily.enumerator at cost ⊢
    rw [Finset.sum_map]
    simpa only [embed, Function.Embedding.coeFn_mk, Finset.prod_map, Function.comp_apply]
      using cost

end Ledger

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
