/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.Protocol.ExtractionSchedule
import FTQCLean.FT.ConstantOverhead.HGP.MainTheorem

/-!
# Staggered syndrome extraction: one block in `s` at a time

Gottesman's constant-overhead scheme does not extract the syndromes of all blocks at once: it
extracts on a fraction `1 / s` of the blocks at a time, so that the syndrome ancillas exist only
for those blocks (`arXiv:1310.2984v3`, Section 7, eq. (39)). The total overhead is then
`(1 + O(1 / s)) / R`, which is below `η / R` for any `η > 1` once `s` is large, at the price of a
threshold that depends on `η` through `s`.

This file defines that schedule for the block architecture of
`FTQCLean.FT.ConstantOverhead.SingleShot.Blocks`. Every block `i` is given a slot `slot i < s`, and
a per-block schedule `τ₀ : C → Q → Fin S₀` is run, for block `i`, in the time steps
`[slot i · S₀, (slot i + 1) · S₀)` of a round of depth `s · S₀`:

  `stagger slot τ₀ (i, j) (i', q) = slot i · S₀ + τ₀ j q`.

The standard choice is `slot i = i mod s` (`modSlot`); then at most `⌈B / s⌉` blocks share a slot
(`card_filter_modSlot_le`). The ancillas of block `i` are then needed only during slot `slot i` of
each round; `FTQCLean.FT.ConstantOverhead.HGP.Overhead.Space` counts the qubits alive at a time from
this.

No new probabilistic statement is needed: the failure bound `TeleMeasBound` of
`FTQCLean.FT.ConstantOverhead.HGP.Teleportation.Teleport` quantifies over every schedule of every
depth `S`, so it holds for the staggered schedule of depth `s · S₀`, below the threshold
`p_comp(D, 2, 2, s · S₀, s', K')` (`SingleShotCSSFamily.staggered_overhead` in
`FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadStagger`). The threshold decreases with `s`
through `extK (2 D) (s · S₀)`, the number of extraction locations a spacetime bit can be reached
from: a longer round leaves every data qubit idle for more time steps. This is the source's
`p_T(η)`.

**Scope restriction (bare ancillas with hooks):** the extraction circuits are those of the
engine, one bare ancilla per check with hook errors (`FTQCLean.FT.ConstantOverhead.Protocol.CSS`),
not the Shor cat-state ancillas whose count `r' (n - k) / s` enters Gottesman's eq. (37). The two
sectors are separate bit-flip models with their own schedules `τX`, `τZ` of depth `s · S₀`; a joint
interleaving of the `X`- and `Z`-type CNOTs inside one slot is not formalized (as in
`FTQCLean.FT.ConstantOverhead.Protocol.CSS`, Restrictions).

## Main definitions

* `ExtractionSchedule.stagger`: the staggered schedule.
* `ExtractionSchedule.modSlot`: the slot `i mod s` of block `i`.

## Main statements

* `ExtractionSchedule.card_filter_modSlot_le`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 7, eqs. (37)–(39);
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace ExtractionSchedule

variable {β C Q : Type*}

/-- `i S₀ + k < s S₀` for `i < s` and `k < S₀`. -/
theorem slot_mul_add_lt {s S₀ i k : ℕ} (hi : i < s) (hk : k < S₀) : i * S₀ + k < s * S₀ :=
  calc i * S₀ + k < (i + 1) * S₀ := by rw [add_mul, one_mul]; omega
    _ ≤ s * S₀ := Nat.mul_le_mul_right _ hi

/-- **The staggered schedule** (Gottesman, arXiv:1310.2984, Section 7, eq. (39)). Block `i`
runs the per-block schedule `τ₀` in its slot: the CNOT between data qubit `q` and the ancilla of
check `j` of block `i` is at the time step `slot i · S₀ + τ₀ j q` of a round of depth `s · S₀`.
The schedule of a check on a qubit of another block is irrelevant (`bdiag` vanishes there); it is
defined by the same formula. -/
def stagger {s S₀ : ℕ} (slot : β → Fin s) (τ₀ : C → Q → Fin S₀) :
    β × C → β × Q → Fin (s * S₀) :=
  fun a q => ⟨(slot a.1 : ℕ) * S₀ + τ₀ a.2 q.2, slot_mul_add_lt (slot a.1).isLt (τ₀ a.2 q.2).isLt⟩

@[simp] theorem stagger_val {s S₀ : ℕ} (slot : β → Fin s) (τ₀ : C → Q → Fin S₀) (a : β × C)
    (q : β × Q) : (stagger slot τ₀ a q : ℕ) = (slot a.1 : ℕ) * S₀ + τ₀ a.2 q.2 :=
  rfl

/-- The slot `i mod s` of block `i`. -/
def modSlot {s : ℕ} (hs : 0 < s) (B : ℕ) : Fin B → Fin s :=
  fun i => ⟨i.val % s, Nat.mod_lt _ hs⟩

/-- **At most `⌈B / s⌉` blocks share a slot** of `modSlot`. -/
theorem card_filter_modSlot_le {s : ℕ} (hs : 0 < s) (B : ℕ) (σ : Fin s) :
    #(univ.filter fun i : Fin B => modSlot hs B i = σ) ≤ (B + s - 1) / s := by
  have hceil : B ≤ (B + s - 1) / s * s := by
    have h := Nat.lt_div_mul_add (a := B + s - 1) hs
    generalize (B + s - 1) / s * s = x at h ⊢
    omega
  refine (card_le_card_of_injOn (fun i : Fin B => i.val / s) (fun i _ => ?_) ?_).trans
    (card_range _).le
  · rw [coe_range, Set.mem_Iio]
    exact (Nat.div_lt_iff_lt_mul hs).2 (i.isLt.trans_le hceil)
  · intro i hi j hj h
    have hi' : i.val % s = σ := congrArg Fin.val (mem_filter.1 (Finset.mem_coe.1 hi)).2
    have hj' : j.val % s = σ := congrArg Fin.val (mem_filter.1 (Finset.mem_coe.1 hj)).2
    refine Fin.ext ?_
    rw [← Nat.div_add_mod i.val s, ← Nat.div_add_mod j.val s, hi', hj']
    exact congrArg (s * · + (σ : ℕ)) h

end ExtractionSchedule
