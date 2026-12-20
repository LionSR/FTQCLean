/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceRegisterController
import FTQCLean.FT.SurfaceParallelThreshold

/-!
# Charging the adaptive register to one physical fault law

Each site reserves supports for a merge, a memory step, a destructive
readout and a quantum factory slot. Unused alternatives are charged too.
Each embedding is fixed before sampling. A single path can couple the
reservations, including the data faults in both memory frames.
-/

open Finset SurfaceComputation SurfaceUniversal SurfaceDelivery LatticeSurgery

namespace LatticeSurgery.Seam.Parallel.Register

variable {Loc Ω : Type} [DecidableEq Loc] {path : Ω → Finset Loc}
  {m d r k s : ℕ} {p N₀ δ : ℝ}

/-- The maps into physical locations cannot depend on the seed. Fault
values for each reserved site are fixed by that seed before the run. -/
structure Port (path : Ω → Finset Loc) (m : ℕ) where
  scan : Operation m m ↪ Loc
  loc : Ω → Finset (Operation m m)
  fits : ∀ ω, (loc ω).map scan ⊆ path ω
  merge : Ω → Faults m m
  onPath : ∀ ω, (merge ω).On (loc ω)
  x : MemSlot m m ↪ Loc
  z : MemZSlot m m ↪ Loc
  mem : Ω → Memory.Fault m m
  fitsX : ∀ ω, (mem ω).x.map x ⊆ path ω
  fitsZ : ∀ ω, (mem ω).z.map z ⊆ path ω
  read : SurfaceQubit m ↪ Loc
  flips : Ω → Finset (SurfaceQubit m)
  fitsRead : ∀ ω, (flips ω).map read ⊆ path ω

namespace Port

variable (a : Port path m)

def Bad (ω : Ω) : Prop :=
  (a.merge ω).Fails ∨ (a.mem ω).Fails ∨ Readout.Fails (F2.indicator (a.flips ω))

noncomputable def region : Finset Loc :=
  univ.map a.scan ∪ ((univ.map a.x ∪ univ.map a.z) ∪ univ.map a.read)

omit [DecidableEq Loc] in
private theorem lower {R : Finset Loc} {E : Ω → Prop} {b q : ℝ} (hp : 0 ≤ p) (le : p ≤ q)
    (h : Witnessed path (fun _ => q) R E b) : Witnessed path (fun _ => p) R E b := by
  obtain ⟨F, reg, hit, cost⟩ := h
  exact ⟨F, reg, hit, (F.enumerator_mono (fun _ => hp) (fun _ => le)).trans cost⟩

variable (c : Port path (d - 1))

private theorem memory_cost (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold) :
    Witnessed path (fun _ => p) (univ.map c.x ∪ univ.map c.z) (fun ω => (c.mem ω).Fails)
      (uniformBound 20 10 (effectiveRate p) d) := by
  apply lower hp (le_effectiveRate hp small)
  exact witnessed_memoryStepXZ_uniform hd _
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving _
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving c.x c.z le_rfl le_rfl
    (Real.sqrt_nonneg _) (by exact_mod_cast rate_lt_one hp small) (fun ω => (c.mem ω).x) c.fitsX
    (fun ω => (c.mem ω).z) c.fitsZ 0 0 0 0

omit [DecidableEq Loc] in
private theorem read_cost (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold) :
    Witnessed path (fun _ => p) (univ.map c.read)
      (fun ω => Readout.Fails (F2.indicator (c.flips ω)))
      (uniformBound 2 10 (effectiveRate p) d) := by
  apply lower hp (le_effectiveRate hp small)
  have hr : 2 * Real.exp 1 * (↑(10 : ℕ) : ℝ) * Real.sqrt (effectiveRate p) < 1 := by
    exact_mod_cast rate_lt_one hp small
  have h := witnessed_readStep (path := path) (readProblem _).minWeightDecoder
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving (Target.ket _ .zero)
    (Target.mem _ .zero) c.read (Real.sqrt_nonneg _)
    (rate_le_of_le (by decide : 6 ≤ 10) hr) c.flips c.fitsRead 0 0
  refine h.mono subset_rfl (fun _ h => h) ?_
  refine clusterBound_mono (by positivity) ?_ (by norm_num) (by omega) hd (by omega) hr
  rw [card_surfaceQubit, Nat.sub_add_cancel hd]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsub : ((d - 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d 1
  have hsub0 : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_le_mul hsub hsub hsub0 (by linarith),
    pow_le_pow_right₀ hd1 (by decide : 2 ≤ 3)]

/-- Common cost of one instruction, in the data register or inside a factory. -/
theorem witnessed (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold) :
    Witnessed path (fun _ => p) c.region c.Bad (uniformBound 58 10 (effectiveRate p) d) := by
  have hρ : ∀ _ : Loc, 0 ≤ p := fun _ => hp
  have hm := witnessed_faults hd c.scan hp small c.loc c.fits c.merge c.onPath
  have hh := Witnessed.or hρ (c.memory_cost hd hp small) (c.read_cost hd hp small)
  refine (Witnessed.or hρ hm hh).mono subset_rfl (fun _ e => e) (le_of_eq ?_)
  rw [uniformBound, uniformBound, uniformBound, uniformBound, clusterBound_add, clusterBound_add]
  congr 1
  ring

end Port

/-- A register instruction with a supplied quantum factory. -/
structure Cell (path : Ω → Finset Loc) (p N₀ δ : ℝ) (m r : ℕ) extends Port path m where
  factory : QFactory Ω Loc path p N₀ δ m r

namespace Cell

variable (a : Cell path p N₀ δ m r)

def site (ω : Ω) : Site m := ⟨a.merge ω, a.mem ω, a.flips ω, a.factory.state ω⟩

def Live (μ : Ω → ℝ) : Prop :=
  ∀ ω, 0 < μ ω → a.factory.label ω = .good → a.factory.state ω ≠ 0

def Bad (ω : Ω) : Prop :=
  a.toPort.Bad ω ∨ a.factory.label ω ≠ .good

theorem good {μ : Ω → ℝ} (live : a.Live μ) {ω : Ω} (pos : 0 < μ ω) (ok : ¬ a.Bad ω) :
    (a.site ω).Good := by
  simp only [Bad, Port.Bad, not_or, not_not] at ok
  exact ⟨ok.1.1, ok.1.2.1, ok.1.2.2,
    Target.supply_good a.factory ok.2 (live ω pos ok.2)⟩

noncomputable def region : Finset Loc :=
  a.toPort.region ∪ a.factory.region

variable (c : Cell path p N₀ δ (d - 1) r)

/-- The merge costs 36, the two memory frames 20 and the readout 2
in units of the common cluster bound. The factory is charged separately. -/
theorem witnessed (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold)
    (growth : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) :
    Witnessed path (fun _ => p) c.region c.Bad
      (uniformBound 58 10 (effectiveRate p) d + factoryBound 15 3 3 (injWeight N₀ p) δ r) := by
  exact Witnessed.or (fun _ => hp) (c.toPort.witnessed hd hp small)
    (c.factory.isQSlot.slotBound hp growth).2

end Cell

abbrev Table (path : Ω → Finset Loc) (p N₀ δ : ℝ) (m r k s : ℕ) :=
  Fin k → Fin s → Cell path p N₀ δ m r

namespace Table

variable (D : Table path p N₀ δ m r k s)

def schedule : Schedule Ω m k s := fun i c => (D i c).site

def Live (μ : Ω → ℝ) : Prop := ∀ i c, (D i c).Live μ

def Bad (ω : Ω) : Prop := ∃ i c, (D i c).Bad ω

theorem good {μ : Ω → ℝ} (live : Live D μ) (ω : Ω) (pos : 0 < μ ω) (ok : ¬ Bad D ω) :
    ∀ i c, (schedule D i c ω).Good :=
  fun i c => (D i c).good (live i c) pos fun bad => ok ⟨i, c, bad⟩

end Table

variable {n : ℕ} {Y : Type} [Fintype Loc] [Fintype Ω] [Fintype Y] [DecidableEq Y]
  {μ : Ω → ℝ}

/-- Actual and ideal output laws for a bounded-depth adaptive controller.
The default outputs of failed or rejected factories remain in the law. -/
theorem output_bound (hd : 1 ≤ d) (hp : 0 ≤ p) (small : p < threshold)
    (growth : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (pathLaw path μ) (fun _ => p))
    (P : Controller n s Y k) (D : Table path p N₀ δ (d - 1) r k s)
    (live : Table.Live D μ) {ψ : SurfReg n (d - 1) → ℂ}
    (enc : ψ ∈ surfRegCode n (d - 1)) (unit : mass ψ = 1) :
    IsProbDist (P.physical (Table.schedule D) μ ψ) ∧ IsProbDist (P.ideal ψ) ∧
      statDist (P.physical (Table.schedule D) μ ψ) (P.ideal ψ) ≤
        (k : ℝ) * s * (uniformBound 58 10 (effectiveRate p) d +
          factoryBound 15 3 3 (injWeight N₀ p) δ r) := by
  classical
  have seed := prob_seed hμ noise
  have each (i : Fin k) (c : Fin s) := (D i c).witnessed hd hp small growth
  have rows (i : Fin k) := Witnessed.composite (fun _ => hp) (each i)
  refine ⟨P.physical_dist _ seed unit, P.ideal_dist unit,
    (P.statDist_le _ seed unit enc (Table.Bad D) (Table.good D live)).trans ?_⟩
  rw [mul_assoc]
  exact Witnessed.prob_le hμ noise (Witnessed.composite (fun _ => hp) rows)

end LatticeSurgery.Seam.Parallel.Register
