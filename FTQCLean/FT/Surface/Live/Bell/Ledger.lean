/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Routes

/-!
# One physical draw and its failure bound

The disjoint union of the existing ledger and terminal locations
supports the actual program and every comparison history. We pay
for all possible frame origins, independent of the branch taken.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live

/-!
## One draw for all register and factory occurrences

The first summand is the original physical extraction ledger,
including factory and waiting locations. The second reserves the
live terminal per register row. A path may be correlated across the
entire sum and the labels are fixed before any tape is sampled.
-/

section Ledger

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

/-- The rows of the schedule: one for every one of its steps. -/
abbrev _root_.LatticeSurgery.Seam.Parallel.Register.Factory.Relay.RowIndex (K r n k : ℕ) :=
  Fin (steps n (Timing.ticks K r) k)

open Register.Factory.Relay (RowIndex)

abbrev Terminal (K r n k : ℕ) := Endpoint (RowIndex K r n k) (K + 1)

abbrev Location (K r n k : ℕ) :=
  Syndrome.Location K r n k ⊕ Terminal K r n k

structure FaultLabels (Ω : Type) (K r n k : ℕ) where
  original : Syndrome.FaultLabels Ω K r n k
  terminal : Ω → Terminal K r n k → Stamp

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def source (ω : Ω) := Syndrome.draw (firstPath path) L.original ω

noncomputable def row (ω : Ω) (i : RowIndex K r n k) : DeviceDraw (K + 1) :=
  Syndrome.row (source path L ω) i

def ends (ω : Ω) (i : RowIndex K r n k) : EndDraw (K + 1) :=
  packets (path ω) (L.terminal ω) i

abbrev Choice (K r n k : ℕ) := RowIndex K r n k ×
  Origin (RowIndex K r n k) × Origin (RowIndex K r n k)

noncomputable instance choices : Fintype (Choice K r n k) := by
  unfold Choice Origin
  infer_instance

noncomputable def adjustedRow (c : Choice K r n k) (ω : Ω) :=
  adjusted (row path L ω c.1) (ends path L ω c.1)
    (residualAt (ends path L ω) c.2.1) (residualAt (ends path L ω) c.2.2)

def Fails (ω : Ω) := ∃ c, (adjustedRow path L c ω).Bad

theorem safe {ω : Ω} (h : ¬ Fails path L ω) (i : RowIndex K r n k) :
    Bell.Safe (ends path L ω) (row path L ω i) (ends path L ω i) :=
  fun x y e => h ⟨(i, x, y), e⟩

end Ledger

/-!
## Influence bounds on the common physical alphabet

At most 357 prior addresses and seven groups of eleven terminal
locations contribute to an effective slot. A physical occurrence
affects at most seventeen slots, even when the origin indices repeat.
-/

section Relation

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

variable [DecidableEq (Locations K r n k)]

noncomputable def relation (c : Choice K r n k) :=
  (base (Syndrome.board K r n k) (Syndrome.table K r n k)).beside
    (connections (dataPort c.1) c.1 c.2.1 c.2.2)

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

def originalPath := (Syndrome.table K r n k).path (firstPath path)

noncomputable def effective := Syndrome.path' (originalPath path) L.original.expand

noncomputable def values := Syndrome.marks (originalPath path) L.original.expand

theorem effective_sub (c : Choice K r n k) (ω : Ω) :
    effective path L ω ⊆ (relation c).reached path ω :=
  base_sub (Syndrome.board K r n k) (Syndrome.table K r n k)
    (connections (dataPort c.1) c.1 c.2.1 c.2.2) path L.original.expand.pauli ω

variable [DecidableEq (Syndrome.Location K r n k)]

theorem adjusted_fits (c : Choice K r n k) (ω : Ω) :
    Fits (dataPort c.1) ((relation c).reached path ω) (adjustedRow path L c ω) := by
  have h : Covers (dataPort c.1) ((relation c).reached path ω)
      (residualAt (ends path L ω) c.2.1) (residualAt (ends path L ω) c.2.2)
      (ends path L ω c.1).arrive := by
    apply covered _ c.1 c.2.1 c.2.2 (path ω) (L.terminal ω)
    intro l hl v hv
    exact Contact.sees (relation c) path hl hv
  refine Fits.adjust ?_ h
  rw [row, source, Syndrome.draw, Syndrome.row_eq]
  exact port_fits (register (effective path L) (values path L) c.1) (dataPort c.1)
    rfl rfl rfl rfl (effective_sub path L c ω)

end Relation

/-!
## The physical local-stochastic charge per choice

There are at most 434 possible physical sources for an effective
location and each source influences at most seventeen locations.
This gives a uniform positive sufficient rate with the same exponent
as the original extraction ledger.
-/

section Bounds

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

noncomputable def q : ℝ := 1 / (10 : ℝ) ^ 16

noncomputable def rate : ℝ := q ^ 17 / 434

theorem rate_pos : 0 < rate := by unfold rate q; positivity

theorem small : q < cutoff 25 := Concurrent.rate_lt_cutoff

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

variable {ρ : Location K r n k → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)

omit [DecidableEq (Syndrome.Location K r n k)] in
include hρ hp in
theorem pull (c : Choice K r n k) {s : Finset (Locations K r n k)} {E : Ω → Prop} {b : ℝ}
    {eff : Ω → Finset (Locations K r n k)}
    (sub : ∀ ω, eff ω ⊆ (relation c).reached path ω)
    (h : Witnessed eff (fun _ => q) s E b) : Witnessed path ρ univ E b := by
  refine (relation c).transfer path hρ (by unfold q; positivity) (by unfold q; norm_num) ?_ sub h
  intro l
  rw [pulse_count]
  exact hp l

include hρ hp in
theorem one_choice (c : Choice K r n k) :
    Witnessed path ρ univ (fun ω => (adjustedRow path L c ω).Bad) (cost q (K + 2)) := by
  let a := fitted (dataPort c.1) ((relation c).reached path) (adjustedRow path L c)
    (adjusted_fits path L c)
  have hq : 0 ≤ q := by unfold q; positivity
  exact pull path hρ hp c (fun _ => subset_rfl)
    (a.witnessed (d := K + 2) (by omega) hq (below (by norm_num) hq small).1)

include hρ hp in
theorem adjusted_bound :
    Witnessed path ρ univ (Fails path L)
      (Fintype.card (Choice K r n k) * cost q (K + 2)) := by
  have h := Witnessed.biUnion hρ univ (fun c _ => one_choice path L hρ hp c)
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  exact h.mono (subset_univ _) (fun _ ⟨c, hc⟩ => ⟨c, mem_univ _, hc⟩) le_rfl

end Bounds

/-!
## Joint bound, including failed factory deliveries

The original factory witness and the union over live register tests
are pulled back separately to one alphabet. The former needs no origin
index and therefore covers the empty program as well.
-/

section Budget

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

def emptyRoutes (K r n k : ℕ) : Contact (Terminal K r n k) (Locations K r n k) 77 7 where
  toRel _ _ := False
  sources _ := ⟨∅, by simp, fun _ h => h.elim⟩
  targets _ := ⟨∅, by simp, fun _ h => h.elim⟩

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

def originalBad := Grid.Bad (grid (effective path L) (values path L))

def Bad (ω : Ω) : Prop := originalBad path L ω ∨ Fails path L ω

noncomputable def checks (K r n k : ℕ) :=
  steps n (Timing.ticks K r) k + Fintype.card (Choice K r n k)

noncomputable def budget (K r n k : ℕ) :=
  checks K r n k * (cost q (K + 2) + supplyCost q K r)

variable {ρ : Location K r n k → ℝ} (hρ : ∀ l, 0 ≤ ρ l) (hp : ∀ l, ρ l ≤ rate)

omit [DecidableEq (Syndrome.Location K r n k)] in
include hρ hp in
theorem original_bound :
    Witnessed path ρ univ (originalBad path L)
      ((steps n (Timing.ticks K r) k : ℝ) * (cost q (K + 2) + supplyCost q K r)) := by
  have hq : 0 ≤ q := by unfold q; positivity
  have w := Concurrent.witnessed (effective path L) (values path L) hq small
  have e := base_sub (Syndrome.board K r n k) (Syndrome.table K r n k)
    (emptyRoutes K r n k) path L.original.expand.pauli
  exact (Contact.transfer _ path hρ hq (by unfold q; norm_num) hp e w).mono
    subset_rfl (fun _ h => h) (budget_le n k K r hq small)

include hρ hp in
theorem witnessed :
    Witnessed path ρ univ (Bad path L) (budget K r n k) := by
  have old := original_bound path L hρ hp
  have fresh := adjusted_bound path L hρ hp
  refine (old.or hρ fresh).mono (subset_univ _) (fun _ h => h) ?_
  rw [budget, checks, Nat.cast_add, add_mul]
  have hq : 0 ≤ q := by unfold q; positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (supplyCost_nonneg K r hq small)) (by positivity))

end Budget

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live
