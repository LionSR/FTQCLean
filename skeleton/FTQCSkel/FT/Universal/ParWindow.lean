/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.ParSched

/-!
# The schedule of the compiled circuit: one window of 459 steps per time step

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.5 (the
storage gadget: a wait on every qubit of the block), Definition 10.6 (error correction after
every gadget, storage gadgets included), Section 15.5.1.

The compilation `QSpec.compile` replaces a location by its segment, a gadget followed by the
EC gadgets of its blocks, of at most `459` locations. A schedule `τ` of the circuit gives the
schedule `QSpec.ctime` of the compiled circuit: the location `t` of the segment of `j` runs at
the step `459 τ j + t`. The segments of the locations of one step of the circuit run in
parallel; inside a segment the locations run one per step.

The segment of a wait location is seven physical wait locations followed by the EC gadget of
the block: the storage gadget of Definition 10.5 with its error correction.

If the circuit has no idle step, a qubit of the compiled circuit is idle for at most `916`
steps before a location that is not a preparation: a data qubit is used in every segment on
its block, and the other qubits of a block are prepared afresh before their first use in every
segment. So at most `1835` wait locations precede a location of the compiled circuit.

## Main definitions

* `QSpec.ctime`: the schedule of the compiled circuit.

## Main statements

* `QSpec.isSched_compile`: it is a valid schedule.
* `segOp_ws_prep_or_earlier`, `segOp_touch_data`: the use of the qubits of a block in a segment.
* `QSpec.gap_compile_le`, `QSpec.wlen_compile_le`: the bounds `916` and `1836`.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

-- SKEL unit=g10.par_window size=M route=cases on a; vOp_first, ecOp_first, le_of_mem_supp_vOp
omit [Fintype Q] in
/-- **The qubits of a block outside the data are prepared afresh in every segment**: a location
of a segment acting on a qubit of a verification of the EC gadget is the preparation of that
qubit, or is preceded in the segment by a location acting on it. -/
theorem segOp_ws_prep_or_earlier {a : QK Q} {t : ℕ} (ht : t < a.len) {q : Q} {κ : Fin 2}
    {p : Fin 3 × Fin 7} (hx : (q, jV κ p) ∈ (segOp a t).supp) :
    segOp a t = .prep (q, jV κ p) ∨ ∃ s < t, (q, jV κ p) ∈ (segOp a s).supp := by
  sorry

-- SKEL unit=g10.par_window size=S route=cases on a; the column location i, or vOp_first, injOp_val
omit [Fintype Q] in
/-- **Every segment on a block acts on each of its data qubits.** -/
theorem segOp_touch_data {a : QK Q} {q : Q} (hq : q ∈ a.supp) (i : Fin 7) :
    ∃ t < a.len, (q, dq i) ∈ (segOp a t).supp := by
  sorry

namespace QSpec

/-- **The schedule of the compiled circuit**: the location `t` of the segment of `j` runs at
the step `459 τ j + t`. -/
def ctime (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (y : Fin (A.nc + 2)) : ℕ :=
  459 * τ (A.locEq.symm y).1 + (A.locEq.symm y).2.val

theorem ctime_locEq (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) (j : Fin (n + 2))
    (t : Fin (A.kind j).len) : A.ctime τ (A.locEq ⟨j, t⟩) = 459 * τ j + t.val := by
  unfold ctime
  rw [Equiv.symm_apply_apply]

-- SKEL unit=g10.par_window size=M route=τ j₂ ≤ τ j₁; segOp_supp; only segMeas writes data slots
/-- **The compiled circuit of a scheduled circuit is scheduled** by `ctime`: the segments of
two locations that may run in either order act on disjoint blocks, read the memory of other
blocks only through their decoded data slots, and write data slots only when their location
writes the slot of the block. -/
theorem isSched_compile {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (h : A.IsSched τ) :
    A.compile.IsSched (A.ctime τ) := by
  sorry

-- SKEL unit=g10.par_window size=L route=prev in the segment: ≤ 458; else a data qubit and IsFull
/-- **A qubit of the compiled circuit of a full circuit is idle for at most `916` steps**
before a location acting on it. -/
theorem gap_compile_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (y : Fin (A.nc + 2)) {x : Q × MQ} (hx : x ∈ A.compile.blk y) :
    A.compile.gap (A.ctime τ) y x ≤ 916 := by
  sorry

-- SKEL unit=g10.par_window size=S route=wcells: at most two qubits, gap_compile_le
/-- **At most `1835` wait locations precede a location of the compiled circuit of a full
circuit.** -/
theorem wlen_compile_le {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ)
    (hF : A.IsFull τ) (y : Fin (A.nc + 2)) : A.compile.wlen (A.ctime τ) y ≤ 1836 := by
  sorry

end QSpec

end MemTower

end HilbertMB
