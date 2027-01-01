/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Schedule
import FTQCLean.FT.Surface.Live.Bell.LastPulse

/-!
# The corner experiment at the public interface

For any positive physical rate up to one, the public execution
driver admits a draw with that probability of leaving the code.
The measured bit, replacement and arbitrary continuation still agree
with the ideal law.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live

open Register.Factory.Relay (RowIndex)

/-!
## The corner experiment uses the public physical path

All marks from the previous reservation are masked out by the path,
even when the unused fault labels depend on the seed. The only
potential fault is a feedback occurrence in one designated data row.
-/

section CornerPath

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

open Memory.Extraction (Plan Seed Labels Reservation)
open Bell.LastPulse

namespace Corner

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (L : Syndrome.FaultLabels Bool K r n k) (u : RowIndex K r n k)

def q (K : ℕ) : SurfaceQubit (K + 1) := .inl (0, 0)

def trace (u : RowIndex K r n k) : Bool → Finset (Location K r n k) :=
  LastPulse.path (LastPulse.wire u (q K))

def faults : FaultLabels Bool K r n k where
  original := L
  terminal _ := LastPulse.label

omit [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)] in
theorem base_empty (b : Bool) : firstPath (trace u) b = ∅ := by
  cases b <;> ext <;> simp [firstPath, trace, LastPulse.path, LastPulse.wire]

omit [DecidableEq (Syndrome.Location K r n k)] in
theorem clean (b : Bool) (v : RowIndex K r n k) :
    (row (trace u) (faults L) b v).stamp = 0 := by
  funext l t
  simp [row, source, Syndrome.row, Seed.part, Syndrome.draw, Labels.seed, Plan.draw,
    Reservation.path, base_empty]

omit [DecidableEq (Syndrome.Location K r n k)] in
theorem memory_clear (b : Bool) (v : RowIndex K r n k) :
    DeviceDraw.memory (row (trace u) (faults L) b v) = 0 := by
  funext x t
  simp [DeviceDraw.memory, clean]

omit [DecidableEq (Syndrome.Location K r n k)] in
theorem read_clear (b : Bool) (v : RowIndex K r n k) :
    readMask (row (trace u) (faults L) b v) = 0 := by
  funext x
  simp [readMask, DeviceDraw.device, DeviceDraw.flips, clean, F2.indicator]

omit [DecidableEq (Locations K r n k)] in
theorem terminal (b : Bool) :
    ends (trace u) (faults L) b u = trial (Syndrome.Location K r n k) u (q K) b := rfl

end Corner

end CornerPath

/-!
## A live idle followed by a controller-visible replacement

The regression uses the public execution driver at two reserved
indices. Replacement can load a delivered T patch and retain the
reported logical bit for feed-forward.
-/

section CornerDriver

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

open Memory.Extraction (Plan Seed Labels Reservation)
open Bell.LastPulse

namespace Corner

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (L : Syndrome.FaultLabels Bool K r n k) (u : RowIndex K r n k)

theorem cursor (b : Bool) (v : RowIndex K r n k) (p : Patch (K + 1))
    (a : Act (n + 1)) :
    (driver (trace u) (faults L) b).act v.val p a =
      Bell.actual (row (trace u) (faults L) b v) (ends (trace u) (faults L) b v) p a :=
  dite_eq_left v.isLt

variable {i j : Fin (n + 1)}

noncomputable def tick (h : i ≠ j) (b : Bool) :=
  (driver (trace u) (faults L) b).act u.val (resetZero (K + 1)) (.gate .idle i j h)

noncomputable def next (v : RowIndex K r n k) (i : Fin (n + 1))
    (p : Patch (K + 1)) (dst : Target) (b : Bool) :=
  (driver (trace u) (faults L) b).act v.val p (.read i dst)

theorem exits (h : i ≠ j) {ψ : Vector n (K + 1)} (enc : ψ ∈ surfRegCode (n + 1) (K + 1)) :
    let I := tick L u h true
    ∀ t, 0 < mass (I.op t *ᵥ ψ) → I.op t *ᵥ ψ ∉ surfRegCode (n + 1) (K + 1) := by
  rw [tick, cursor L u true u]
  simp only [Bell.actual, memory_clear, terminal, trial, fired]
  exact outside h K (K + 1) enc

theorem continuation (h : i ≠ j) (hk : 0 < K) (v : RowIndex K r n k)
    (dst : Target) {p : Patch (K + 1)} (delivered : Delivered p)
    {V : Follow (n + 1) (K + 1)} (hv : Homogeneous V)
    {ψ : Vector n (K + 1)} (enc : ψ ∈ surfRegCode (n + 1) (K + 1)) (b : Bool) :
    (tick L u h b).eval (fun _ => (next L u v i p dst b).eval V) ψ =
      ((Act.read i dst).ideal (K + 1)).eval V ψ := by
  rw [tick, next, cursor, cursor]
  simp only [Bell.actual, Instrument.eval, memory_clear, read_clear, terminal]
  exact each_read _ h (K + 1) u (q K) (by omega) b dst (Target.supply_mass _ _)
    (delivered dst) hv enc

end Corner

end CornerDriver

/-!
## Corner-fault regression through the public register driver

The physical event has probability p, and every positive-weight
memory branch on that event exits the code. The total visible law
nevertheless agrees with the ideal law for any homogeneous
continuation after the read and replacement.
-/

section Corner

open LatticeSurgery.Seam.Parallel.Bell
open LatticeSurgery.Seam.Parallel.Memory.Extraction (Stamp DeviceDraw)
open LatticeSurgery.Seam.Parallel.Register.Logical
open SurfaceUniversal PatchRegister

variable {K r n k : ℕ} {Ω : Type}

open Memory.Extraction (Plan Seed Labels Reservation)
open Bell.LastPulse

namespace Corner

variable [DecidableEq (Locations K r n k)] [DecidableEq (Syndrome.Location K r n k)]
    (L : Syndrome.FaultLabels Bool K r n k) (u : RowIndex K r n k)

variable {i j : Fin (n + 1)}

theorem experiment (h : i ≠ j) (hk : 0 < K) {p : ℝ} (hp : 0 < p) (high : p ≤ 1)
    (v : RowIndex K r n k) (dst : Target) {s : Patch (K + 1)} (ok : Delivered s)
    {V : Follow (n + 1) (K + 1)} (hv : Homogeneous V)
    {ψ : Vector n (K + 1)} (enc : ψ ∈ surfRegCode (n + 1) (K + 1)) (unit : mass ψ = 1) :
    let I := tick L u h true
    IsLocalStochastic (fiberWeight (trace u) (bernoulliWeight p)) (fun _ => p) ∧
    bernoulliWeight p true * (∑ t, mass (I.op t *ᵥ ψ)) = p ∧
    (∀ t, 0 < mass (I.op t *ᵥ ψ) → I.op t *ᵥ ψ ∉ surfRegCode (n + 1) (K + 1)) ∧
    (∑ b, bernoulliWeight p b * (tick L u h b).eval (fun _ => (next L u v i s dst b).eval V) ψ) =
      ((Act.read i dst).ideal (K + 1)).eval V ψ := by
  intro I
  refine ⟨coin _ hp.le high, ?_, exits L u h enc, ?_⟩
  · rw [mass_tp I.tp, unit, mul_one]
    rfl
  · simp_rw [continuation L u h hk v dst ok hv enc]
    rw [← Finset.sum_mul, Fintype.sum_bool]
    simp [bernoulliWeight]

end Corner

end Corner

end LatticeSurgery.Seam.Parallel.Register.Factory.Sweep.Latency.Concurrent.Live
