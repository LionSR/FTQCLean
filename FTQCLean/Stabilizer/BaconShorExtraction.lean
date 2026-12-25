/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Subsystem
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Fault-tolerant syndrome extraction for the Bacon–Shor code

The Bacon–Shor code (`SubsystemCode.baconShor`) has weight-2 gauge operators: horizontal
`X_{(i, j)} X_{(i, j')}` and vertical `Z_{(i, j)} Z_{(i', j)}`. Its stabilizer generators have
weight `2m` or `2n`, but they need not be measured directly: each is a product of gauge
operators, so its syndrome bit is the sum of the gauge outcomes (Aliferis–Cross; Gottesman,
Section 18.3). Each gauge measurement uses one ancilla and touches only two data qubits, so a
single fault causes at most one effective error per row and per column, which the code corrects.

## The fault model

The statements are in the Pauli-frame model (as in `FTQCLean.FT.FTMeasurement`): a data error
is a pair of bit vectors `(X part, Z part)`. A weight-2 check is measured by one ancilla and two
`CNOT` gates:

* `xCheck q₁ q₂`: ancilla in `|+⟩`, `CNOT` ancilla → `q₁`, `CNOT` ancilla → `q₂`, `X`
  measurement of the ancilla;
* `zCheck q₁ q₂`: ancilla in `|0⟩`, `CNOT` `q₁` → ancilla, `CNOT` `q₂` → ancilla, `Z`
  measurement.

Errors propagate by conjugation through the `CNOT`s. A fault (`CheckFault`) is an arbitrary
Pauli after the preparation (on the ancilla), after each `CNOT` (on the ancilla and its data
qubit), or a flip of the outcome; `CheckFault.count` counts the faulty locations. The reported
bit is the flip relative to the ideal outcome of the same branch. The ideal outcomes of
individual gauge checks are random, but their product over a stabilizer generator is `+1` on the
code; so the stabilizer syndrome is the sum of the reported flips.

## Main results

* `xCheck_eq`, `zCheck_eq`: closed forms of the gadgets; `xCheck_zero`, `zCheck_zero`: a
  fault-free gadget reports the commutation bit and does not disturb the data;
  `xCheck_support`, `zCheck_support`: the data error from faults is supported on the two qubits.
* `xCheck_single_fault`, `zCheck_single_fault`: one fault in an `X`-check gives an `X` error on
  the two qubits of its row and a `Z` error on at most one of them (no hook error), and dually.
* `GaugeCheck.run_single_fault`: hence a row/column-bounded error (`RowColBounded`), and
  `exists_rowSum_single`, `exists_colSum_single`: such an error is, modulo the gauge group, at
  most one `X` and one `Z` error, a weight-1 error per row and per column.
* `runRound_single_fault`, `runRound_single_fault_correctable`: a whole round of gauge
  measurements with at most one fault leaves a row/column-bounded error, which the Bacon–Shor
  code corrects for `m, n ≥ 3` (`baconShor_correctsPaulis_rowColErrors`).
* `GaugeCheck.bit_eq_form`, `form_baconShorStabX`, `form_baconShorStabZ`, `sum_xCheck_outcomes`,
  `sum_zCheck_outcomes`: the products of the gauge outcomes over the rows (columns) give the
  syndrome of the double-column `X` (double-row `Z`) stabilizer generators.

## References

* P. Aliferis, A. W. Cross, *Subsystem fault tolerance with the Bacon–Shor code*, Phys. Rev.
  Lett. 98, 220502 (2007).
* D. Bacon, *Operator quantum error-correcting subsystems for self-correcting quantum memories*,
  Phys. Rev. A 73, 012340 (2006).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 9.3 and
  Chapter 18, Section 18.3 (draft of 2026).
-/

open Finset SubsystemCode

namespace BaconShorExtraction

/-! ### A Pauli frame for a data block and one ancilla -/

section Frame

variable {ι : Type*} [DecidableEq ι]

/-- A Pauli error on the data qubits `ι`, as its `X` part and its `Z` part. -/
abbrev DataErr (ι : Type*) := (ι → F2) × (ι → F2)

/-- The faults of one weight-2 check gadget, located after each of its operations: a Pauli
`(X, Z)` on the ancilla after its preparation; a two-qubit Pauli
`((X, Z) on the ancilla, (X, Z) on the data qubit)` after each of the two `CNOT` gates; a flip
of the measurement outcome. -/
@[ext]
structure CheckFault where
  /-- The Pauli on the ancilla after its preparation. -/
  prep : F2 × F2
  /-- The Pauli on the ancilla and the first data qubit after the first `CNOT`. -/
  gate₁ : (F2 × F2) × (F2 × F2)
  /-- The Pauli on the ancilla and the second data qubit after the second `CNOT`. -/
  gate₂ : (F2 × F2) × (F2 × F2)
  /-- The flip of the measurement outcome. -/
  meas : F2

instance : Zero CheckFault := ⟨⟨0, 0, 0, 0⟩⟩

/-- The number of faulty locations of a check gadget. -/
def CheckFault.count (f : CheckFault) : ℕ :=
  (if f.prep = 0 then 0 else 1) + (if f.gate₁ = 0 then 0 else 1) +
    (if f.gate₂ = 0 then 0 else 1) + (if f.meas = 0 then 0 else 1)

theorem CheckFault.count_eq_zero {f : CheckFault} : f.count = 0 ↔ f = 0 := by
  constructor
  · intro h
    simp only [CheckFault.count, Nat.add_eq_zero_iff, ite_eq_left_iff, one_ne_zero,
      imp_false, not_not] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    exact CheckFault.ext h₁ h₂ h₃ h₄
  · rintro rfl
    rfl

/-- Propagation through `CNOT` with the ancilla as control and the data qubit `q` as target:
`X` on the ancilla spreads to `q`, `Z` on `q` spreads to the ancilla. -/
def cnotAncData (q : ι) (s : DataErr ι × (F2 × F2)) : DataErr ι × (F2 × F2) :=
  ((s.1.1 + Pi.single q s.2.1, s.1.2), (s.2.1, s.2.2 + s.1.2 q))

/-- Propagation through `CNOT` with the data qubit `q` as control and the ancilla as target:
`X` on `q` spreads to the ancilla, `Z` on the ancilla spreads to `q`. -/
def cnotDataAnc (q : ι) (s : DataErr ι × (F2 × F2)) : DataErr ι × (F2 × F2) :=
  ((s.1.1, s.1.2 + Pi.single q s.2.2), (s.2.1 + s.1.1 q, s.2.2))

/-- A fault on the ancilla. -/
def addAnc (a : F2 × F2) (s : DataErr ι × (F2 × F2)) : DataErr ι × (F2 × F2) :=
  (s.1, s.2 + a)

/-- A fault on the data qubit `q`. -/
def addData (q : ι) (d : F2 × F2) (s : DataErr ι × (F2 × F2)) : DataErr ι × (F2 × F2) :=
  ((s.1.1 + Pi.single q d.1, s.1.2 + Pi.single q d.2), s.2)

/-- **Measurement of the weight-2 check `X_{q₁} X_{q₂}`** with one ancilla: prepare the ancilla in
`|+⟩`, apply `CNOT` from the ancilla to `q₁` and to `q₂`, measure the ancilla in the `X` basis.
Given the input data error `e` and the faults `f`, it returns the output data error and the flip
of the measured bit relative to the ideal outcome (a `Z` on the ancilla flips it). -/
def xCheck (q₁ q₂ : ι) (e : DataErr ι) (f : CheckFault) : DataErr ι × F2 :=
  let s₀ := addAnc f.prep (e, (0, 0))
  let s₁ := addData q₁ f.gate₁.2 (addAnc f.gate₁.1 (cnotAncData q₁ s₀))
  let s₂ := addData q₂ f.gate₂.2 (addAnc f.gate₂.1 (cnotAncData q₂ s₁))
  (s₂.1, s₂.2.2 + f.meas)

/-- **Measurement of the weight-2 check `Z_{q₁} Z_{q₂}`** with one ancilla: prepare the ancilla in
`|0⟩`, apply `CNOT` from `q₁` and from `q₂` to the ancilla, measure the ancilla in the `Z` basis
(an `X` on the ancilla flips the outcome). -/
def zCheck (q₁ q₂ : ι) (e : DataErr ι) (f : CheckFault) : DataErr ι × F2 :=
  let s₀ := addAnc f.prep (e, (0, 0))
  let s₁ := addData q₁ f.gate₁.2 (addAnc f.gate₁.1 (cnotDataAnc q₁ s₀))
  let s₂ := addData q₂ f.gate₂.2 (addAnc f.gate₂.1 (cnotDataAnc q₂ s₁))
  (s₂.1, s₂.2.1 + f.meas)

/-- The closed form of the `X`-check. -/
theorem xCheck_eq {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (e : DataErr ι) (f : CheckFault) :
    xCheck q₁ q₂ e f =
      ((e.1 + Pi.single q₁ (f.prep.1 + f.gate₁.2.1) +
          Pi.single q₂ (f.prep.1 + f.gate₁.1.1 + f.gate₂.2.1),
        e.2 + Pi.single q₁ f.gate₁.2.2 + Pi.single q₂ f.gate₂.2.2),
      e.2 q₁ + e.2 q₂ + f.prep.2 + f.gate₁.1.2 + f.gate₂.1.2 + f.meas) := by
  simp only [xCheck, cnotAncData, addAnc, addData, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.single_eq_of_ne' hq, add_zero, zero_add, Pi.single_add]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only
    abel
  · simp only
  · simp only
    abel

/-- The closed form of the `Z`-check. -/
theorem zCheck_eq {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (e : DataErr ι) (f : CheckFault) :
    zCheck q₁ q₂ e f =
      ((e.1 + Pi.single q₁ f.gate₁.2.1 + Pi.single q₂ f.gate₂.2.1,
        e.2 + Pi.single q₁ (f.prep.2 + f.gate₁.2.2) +
          Pi.single q₂ (f.prep.2 + f.gate₁.1.2 + f.gate₂.2.2)),
      e.1 q₁ + e.1 q₂ + f.prep.1 + f.gate₁.1.1 + f.gate₂.1.1 + f.meas) := by
  simp only [zCheck, cnotDataAnc, addAnc, addData, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.single_eq_of_ne' hq, add_zero, zero_add, Pi.single_add]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp only
  · simp only
    abel
  · simp only
    abel

@[simp] theorem CheckFault.zero_prep : (0 : CheckFault).prep = 0 := rfl
@[simp] theorem CheckFault.zero_gate₁ : (0 : CheckFault).gate₁ = 0 := rfl
@[simp] theorem CheckFault.zero_gate₂ : (0 : CheckFault).gate₂ = 0 := rfl
@[simp] theorem CheckFault.zero_meas : (0 : CheckFault).meas = 0 := rfl

/-- At most one faulty location: if the first gate is faulty, the second is not. -/
theorem CheckFault.gate₂_eq_zero_of_count_le_one {f : CheckFault} (hf : f.count ≤ 1)
    (h₁ : f.gate₁ ≠ 0) : f.gate₂ = 0 := by
  by_contra h₂
  simp only [CheckFault.count, h₁, h₂, ↓reduceIte] at hf
  omega

/-- **A fault-free check gadget** leaves the data error unchanged and reports its commutation bit
with the check: for the `X`-check, `e_Z(q₁) + e_Z(q₂)`. -/
theorem xCheck_zero {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (e : DataErr ι) :
    xCheck q₁ q₂ e 0 = (e, e.2 q₁ + e.2 q₂) := by
  rw [xCheck_eq hq]
  simp

theorem zCheck_zero {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (e : DataErr ι) :
    zCheck q₁ q₂ e 0 = (e, e.1 q₁ + e.1 q₂) := by
  rw [zCheck_eq hq]
  simp

/-- **Linearity of the frame**: the output data error is the input error plus the contribution of
the faults alone, and the reported bit is the ideal bit plus the flip caused by the faults. -/
theorem xCheck_eq_add {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (e : DataErr ι) (f : CheckFault) :
    xCheck q₁ q₂ e f = (e + (xCheck q₁ q₂ 0 f).1, e.2 q₁ + e.2 q₂ + (xCheck q₁ q₂ 0 f).2) := by
  rw [xCheck_eq hq, xCheck_eq hq]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero, Pi.zero_apply, zero_add] <;> abel

theorem zCheck_eq_add {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (e : DataErr ι) (f : CheckFault) :
    zCheck q₁ q₂ e f = (e + (zCheck q₁ q₂ 0 f).1, e.1 q₁ + e.1 q₂ + (zCheck q₁ q₂ 0 f).2) := by
  rw [zCheck_eq hq, zCheck_eq hq]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero, Pi.zero_apply, zero_add] <;> abel

/-- **Each check touches only its two data qubits**: whatever the faults, the data error they
cause is supported on `{q₁, q₂}`. -/
theorem xCheck_support {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (f : CheckFault) {p : ι} (h₁ : p ≠ q₁)
    (h₂ : p ≠ q₂) : (xCheck q₁ q₂ 0 f).1.1 p = 0 ∧ (xCheck q₁ q₂ 0 f).1.2 p = 0 := by
  rw [xCheck_eq hq]
  simp [h₁, h₂]

theorem zCheck_support {q₁ q₂ : ι} (hq : q₁ ≠ q₂) (f : CheckFault) {p : ι} (h₁ : p ≠ q₁)
    (h₂ : p ≠ q₂) : (zCheck q₁ q₂ 0 f).1.1 p = 0 ∧ (zCheck q₁ q₂ 0 f).1.2 p = 0 := by
  rw [zCheck_eq hq]
  simp [h₁, h₂]

/-- **A single fault in an `X`-check** causes an `X` error on a subset of `{q₁, q₂}` and a `Z`
error on at most one of the two qubits (the `Z` part does not spread: no hook error). -/
theorem xCheck_single_fault {q₁ q₂ : ι} (hq : q₁ ≠ q₂) {f : CheckFault} (hf : f.count ≤ 1) :
    ∃ a b c : F2, ∃ q, (q = q₁ ∨ q = q₂) ∧
      (xCheck q₁ q₂ 0 f).1 = (Pi.single q₁ a + Pi.single q₂ b, Pi.single q c) := by
  rw [xCheck_eq hq]
  by_cases h₁ : f.gate₁ = 0
  · refine ⟨f.prep.1 + f.gate₁.2.1, f.prep.1 + f.gate₁.1.1 + f.gate₂.2.1, f.gate₂.2.2, q₂,
      Or.inr rfl, ?_⟩
    simp [h₁]
  · have h₂ := CheckFault.gate₂_eq_zero_of_count_le_one hf h₁
    refine ⟨f.prep.1 + f.gate₁.2.1, f.prep.1 + f.gate₁.1.1 + f.gate₂.2.1, f.gate₁.2.2, q₁,
      Or.inl rfl, ?_⟩
    simp [h₂]

/-- **A single fault in a `Z`-check** causes a `Z` error on a subset of `{q₁, q₂}` and an `X`
error on at most one of the two qubits. -/
theorem zCheck_single_fault {q₁ q₂ : ι} (hq : q₁ ≠ q₂) {f : CheckFault} (hf : f.count ≤ 1) :
    ∃ a b c : F2, ∃ q, (q = q₁ ∨ q = q₂) ∧
      (zCheck q₁ q₂ 0 f).1 = (Pi.single q c, Pi.single q₁ a + Pi.single q₂ b) := by
  rw [zCheck_eq hq]
  by_cases h₁ : f.gate₁ = 0
  · refine ⟨f.prep.2 + f.gate₁.2.2, f.prep.2 + f.gate₁.1.2 + f.gate₂.2.2, f.gate₂.2.1, q₂,
      Or.inr rfl, ?_⟩
    simp [h₁]
  · have h₂ := CheckFault.gate₂_eq_zero_of_count_le_one hf h₁
    refine ⟨f.prep.2 + f.gate₁.2.2, f.prep.2 + f.gate₁.1.2 + f.gate₂.2.2, f.gate₁.2.1, q₁,
      Or.inl rfl, ?_⟩
    simp [h₂]

end Frame

/-! ### Row and column parities -/

section Parity

variable {m n : ℕ}

theorem hammingNorm_single_le {κ : Type*} [Fintype κ] [DecidableEq κ] (k : κ) (a : F2) :
    hammingNorm (Pi.single k a : κ → F2) ≤ 1 := by
  refine (hammingNorm_le_card_of_forall_notMem (S := {k}) fun i hi ↦ ?_).trans (by simp)
  simp [Finset.mem_singleton.not.mp hi]

theorem hammingNorm_add_le {κ : Type*} [Fintype κ] (a b : κ → F2) :
    hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := by
  classical
  refine (hammingNorm_le_card_of_forall_notMem
    (S := (univ.filter fun i ↦ a i ≠ 0) ∪ (univ.filter fun i ↦ b i ≠ 0)) fun i hi ↦ ?_).trans
    (card_union_le _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hi
  simp [hi.1, hi.2]

theorem rowSum_single (p : Fin m × Fin n) (a : F2) :
    baconShorRowSum m n (Pi.single p a) = (Pi.single p.1 a : Fin m → F2) := by
  funext i
  simp only [baconShorRowSum, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : i = p.1
  · subst hi
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro j _ hj
      simp [Prod.ext_iff, hj]
    · simp
  · simp [Prod.ext_iff, hi]

theorem colSum_single (p : Fin m × Fin n) (a : F2) :
    baconShorColSum m n (Pi.single p a) = (Pi.single p.2 a : Fin n → F2) := by
  funext j
  simp only [baconShorColSum, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hj : j = p.2
  · subst hj
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro i _ hi
      simp [Prod.ext_iff, hi]
    · simp
  · simp [Prod.ext_iff, hj]

/-- A data error is **row/column bounded** when its `X` part has odd parity in at most one row
and its `Z` part has odd parity in at most one column. Since `X` errors in the same row (and `Z`
errors in the same column) differ by gauge operators, such an error is equivalent, modulo the
gauge group, to at most one `X` error and one `Z` error (`exists_rowSum_single`): it is a
weight-1 error "per row and per column". -/
def RowColBounded (m n : ℕ) (d : DataErr (Fin m × Fin n)) : Prop :=
  hammingNorm (baconShorRowSum m n d.1) ≤ 1 ∧ hammingNorm (baconShorColSum m n d.2) ≤ 1

theorem rowColBounded_zero : RowColBounded m n 0 := by
  simp [RowColBounded]

theorem hammingNorm_le_one_iff_exists_single {κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {v : κ → F2} : hammingNorm v ≤ 1 ↔ ∃ k, v = Pi.single k (v k) := by
  constructor
  · intro h
    by_cases hv : v = 0
    · obtain ⟨k⟩ := ‹Nonempty κ›
      exact ⟨k, by simp [hv]⟩
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
      refine ⟨k, funext fun i ↦ ?_⟩
      by_cases hik : i = k
      · subst hik
        simp
      · rw [Pi.single_eq_of_ne hik]
        by_contra hi
        have := Finset.card_le_one.mp h i (by simpa using hi) k (by simpa using hk)
        exact hik this
  · rintro ⟨k, hk⟩
    rw [hk]
    exact hammingNorm_single_le k _

/-- **At most a weight-1 error per row, modulo the gauge**: an `X` error whose row parities have
weight at most one differs by an element of the `X`-gauge code (horizontal pairs) from an `X`
error on at most one qubit. -/
theorem exists_rowSum_single (hn : 1 ≤ n) [NeZero m] {x : Fin m × Fin n → F2}
    (hx : hammingNorm (baconShorRowSum m n x) ≤ 1) :
    ∃ y : Fin m × Fin n → F2, hammingNorm y ≤ 1 ∧ x - y ∈ baconShorGX m n := by
  obtain ⟨i, hi⟩ := hammingNorm_le_one_iff_exists_single.mp hx
  refine ⟨Pi.single (i, ⟨0, hn⟩) (baconShorRowSum m n x i), hammingNorm_single_le _ _, ?_⟩
  change baconShorRowSum m n (x - _) = 0
  rw [map_sub, rowSum_single, ← hi, sub_self]

/-- **At most a weight-1 error per column, modulo the gauge**. -/
theorem exists_colSum_single (hm : 1 ≤ m) [NeZero n] {z : Fin m × Fin n → F2}
    (hz : hammingNorm (baconShorColSum m n z) ≤ 1) :
    ∃ y : Fin m × Fin n → F2, hammingNorm y ≤ 1 ∧ z - y ∈ baconShorGZ m n := by
  obtain ⟨j, hj⟩ := hammingNorm_le_one_iff_exists_single.mp hz
  refine ⟨Pi.single (⟨0, hm⟩, j) (baconShorColSum m n z j), hammingNorm_single_le _ _, ?_⟩
  change baconShorColSum m n (z - _) = 0
  rw [map_sub, colSum_single, ← hj, sub_self]

end Parity

/-! ### Gauge checks of the Bacon–Shor code -/

section Checks

variable {m n : ℕ}

/-- A weight-2 gauge check of the `m × n` Bacon–Shor code: the horizontal `X`-check
`X_{(i, j)} X_{(i, j')}` (`baconShorGaugeX`) or the vertical `Z`-check `Z_{(i, j)} Z_{(i', j)}`
(`baconShorGaugeZ`). -/
inductive GaugeCheck (m n : ℕ)
  | x (i : Fin m) (j j' : Fin n)
  | z (i i' : Fin m) (j : Fin n)

namespace GaugeCheck

/-- The two qubits of a check are distinct. -/
def Valid : GaugeCheck m n → Prop
  | x _ j j' => j ≠ j'
  | z i i' _ => i ≠ i'

/-- The check as a Pauli operator. -/
def toPauli : GaugeCheck m n → Pauli (Fin m × Fin n)
  | x i j j' => baconShorGaugeX m n i j j'
  | z i i' j => baconShorGaugeZ m n i i' j

/-- The measurement gadget of a check: `xCheck` on `(i, j), (i, j')` or `zCheck` on
`(i, j), (i', j)`. -/
def run : GaugeCheck m n → DataErr (Fin m × Fin n) → CheckFault →
    DataErr (Fin m × Fin n) × F2
  | x i j j', e, f => xCheck (i, j) (i, j') e f
  | z i i' j, e, f => zCheck (i, j) (i', j) e f

/-- The ideal syndrome bit of a check on the data error `e`: its commutation with `e`. -/
def bit : GaugeCheck m n → DataErr (Fin m × Fin n) → F2
  | x i j j', e => e.2 (i, j) + e.2 (i, j')
  | z i i' j, e => e.1 (i, j) + e.1 (i', j)

theorem mem_gauge (hm : 1 ≤ m) (hn : 1 ≤ n) (c : GaugeCheck m n) :
    c.toPauli ∈ (baconShor m n hm hn).gauge := by
  cases c with
  | x i j j' => exact baconShorGaugeX_mem_gauge hm hn i j j'
  | z i i' j => exact baconShorGaugeZ_mem_gauge hm hn i i' j

/-- Every gauge check has weight `2`. -/
theorem weight_toPauli {c : GaugeCheck m n} (hc : c.Valid) : c.toPauli.weight = 2 := by
  cases c with
  | x i j j' => exact weight_baconShorGaugeX i hc
  | z i i' j => exact weight_baconShorGaugeZ hc j

/-- The ideal bit is the symplectic product of the error with the check (Gottesman, Section 3.4):
a measurement of the check reports whether it anticommutes with the error. -/
theorem bit_eq_form (c : GaugeCheck m n) (E : Pauli (Fin m × Fin n)) :
    c.bit (E.x, E.z) = Symp.form E.toSymp c.toPauli.toSymp := by
  cases c with
  | x i j j' =>
    simp only [bit, toPauli, baconShorGaugeX, Symp.form_apply, GenPauli.x_toSymp,
      GenPauli.z_toSymp, GenPauli.mul_x, GenPauli.mul_z, GenPauli.X_x, GenPauli.X_z, add_zero,
      dotProduct_zero, sub_zero, dotProduct_add, dotProduct_single, mul_one]
  | z i i' j =>
    simp only [bit, toPauli, baconShorGaugeZ, Symp.form_apply, GenPauli.x_toSymp,
      GenPauli.z_toSymp, GenPauli.mul_x, GenPauli.mul_z, GenPauli.Z_x, GenPauli.Z_z, add_zero,
      dotProduct_zero, zero_sub, dotProduct_add, dotProduct_single, mul_one]
    rw [ZModModule.neg_eq_self]

theorem run_zero {c : GaugeCheck m n} (hc : c.Valid) (e : DataErr (Fin m × Fin n)) :
    c.run e 0 = (e, c.bit e) := by
  cases c with
  | x i j j' => exact xCheck_zero (by simpa [Valid] using hc) e
  | z i i' j => exact zCheck_zero (by simpa [Valid] using hc) e

theorem run_eq_add {c : GaugeCheck m n} (hc : c.Valid) (e : DataErr (Fin m × Fin n))
    (f : CheckFault) : c.run e f = (e + (c.run 0 f).1, c.bit e + (c.run 0 f).2) := by
  cases c with
  | x i j j' => exact xCheck_eq_add (by simpa [Valid] using hc) e f
  | z i i' j => exact zCheck_eq_add (by simpa [Valid] using hc) e f

/-- **A single fault in the measurement of a gauge check leaves a row/column-bounded error**: for
a horizontal `X`-check the `X` part of the error lies in one row and the `Z` part on one qubit;
for a vertical `Z`-check the `Z` part lies in one column and the `X` part on one qubit. -/
theorem run_single_fault {c : GaugeCheck m n} (hc : c.Valid) {f : CheckFault}
    (hf : f.count ≤ 1) : RowColBounded m n (c.run 0 f).1 := by
  cases c with
  | x i j j' =>
    have hq : (i, j) ≠ (i, j') := by simpa [Valid] using hc
    obtain ⟨a, b, c, q, hq', hd⟩ := xCheck_single_fault hq hf
    change RowColBounded m n (xCheck (i, j) (i, j') 0 f).1
    rw [hd, RowColBounded]
    simp only [map_add, rowSum_single, colSum_single, ← Pi.single_add]
    exact ⟨hammingNorm_single_le _ _, hammingNorm_single_le _ _⟩
  | z i i' j =>
    have hq : (i, j) ≠ (i', j) := by simpa [Valid] using hc
    obtain ⟨a, b, c, q, hq', hd⟩ := zCheck_single_fault hq hf
    change RowColBounded m n (zCheck (i, j) (i', j) 0 f).1
    rw [hd, RowColBounded]
    simp only [map_add, rowSum_single, colSum_single, ← Pi.single_add]
    exact ⟨hammingNorm_single_le _ _, hammingNorm_single_le _ _⟩

end GaugeCheck

end Checks

/-! ### A round of gauge measurements -/

section Round

variable {m n : ℕ}

/-- A round of gauge measurements: the checks are measured one after the other, each with its own
faults. The data error is threaded through the gadgets; the result is the final data error and
the list of reported bits (as flips relative to the ideal record). -/
def runRound : List (GaugeCheck m n × CheckFault) → DataErr (Fin m × Fin n) →
    DataErr (Fin m × Fin n) × List F2
  | [], e => (e, [])
  | (c, f) :: l, e =>
    let r := c.run e f
    let rest := runRound l r.1
    (rest.1, r.2 :: rest.2)

/-- The total number of faulty locations in a round. -/
def faultCount (l : List (GaugeCheck m n × CheckFault)) : ℕ :=
  (l.map fun p ↦ p.2.count).sum

/-- **A fault-free round** does not change the data error and reports the ideal bit of every
check. -/
theorem runRound_of_faultCount_eq_zero {l : List (GaugeCheck m n × CheckFault)}
    (hv : ∀ p ∈ l, p.1.Valid) (h : faultCount l = 0) (e : DataErr (Fin m × Fin n)) :
    runRound l e = (e, l.map fun p ↦ p.1.bit e) := by
  induction l generalizing e with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c, f⟩ := p
    simp only [faultCount, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at h
    have hf : f = 0 := CheckFault.count_eq_zero.mp h.1
    subst hf
    simp only [runRound, GaugeCheck.run_zero (hv _ List.mem_cons_self),
      ih (fun p hp ↦ hv p (List.mem_cons_of_mem _ hp)) h.2, List.map_cons]

/-- **One fault in a whole round of gauge measurements leaves a correctable error** (Aliferis–
Cross; Gottesman, Section 18.3): each gauge measurement touches only two data qubits, so at most
one fault anywhere in the round changes the data error by a row/column-bounded error, at most a
weight-1 error per row and per column modulo the gauge. -/
theorem runRound_single_fault {l : List (GaugeCheck m n × CheckFault)}
    (hv : ∀ p ∈ l, p.1.Valid) (h : faultCount l ≤ 1) (e : DataErr (Fin m × Fin n)) :
    ∃ d, RowColBounded m n d ∧ (runRound l e).1 = e + d := by
  induction l generalizing e with
  | nil => exact ⟨0, rowColBounded_zero, by simp [runRound]⟩
  | cons p l ih =>
    obtain ⟨c, f⟩ := p
    have hv' : ∀ p ∈ l, p.1.Valid := fun p hp ↦ hv p (List.mem_cons_of_mem _ hp)
    have hc : c.Valid := hv _ List.mem_cons_self
    simp only [faultCount, List.map_cons, List.sum_cons] at h
    by_cases hf : f.count = 0
    · rw [CheckFault.count_eq_zero] at hf
      subst hf
      have h0 : (0 : CheckFault).count = 0 := rfl
      obtain ⟨d, hd, hd'⟩ := ih hv' (by simpa [faultCount, h0] using h) e
      refine ⟨d, hd, ?_⟩
      simp only [runRound, GaugeCheck.run_zero hc, hd']
    · have hl : faultCount l = 0 := by unfold faultCount; omega
      refine ⟨(c.run 0 f).1, GaugeCheck.run_single_fault hc (by omega), ?_⟩
      simp only [runRound, runRound_of_faultCount_eq_zero hv' hl, GaugeCheck.run_eq_add hc e f]

end Round

/-! ### Products of gauge outcomes give the stabilizer syndrome -/

section Syndrome

variable {m n : ℕ}

theorem dotProduct_col_indicator (z : Fin m × Fin n → F2) (j : Fin n) :
    z ⬝ᵥ (fun p ↦ if p.2 = j then 1 else 0) = ∑ i, z (i, j) := by
  simp [dotProduct, Fintype.sum_prod_type]

theorem dotProduct_row_indicator (x : Fin m × Fin n → F2) (i : Fin m) :
    x ⬝ᵥ (fun p ↦ if p.1 = i then 1 else 0) = ∑ j, x (i, j) := by
  simp only [dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

/-- **The `X` stabilizer syndrome is the sum of the `X`-gauge bits of its rows**: the double-column
stabilizer `X`-generator is the product over the rows `i` of the gauge checks
`X_{(i, j)} X_{(i, j')}`, so its commutation bit with any error is the sum of theirs. -/
theorem form_baconShorStabX (E : Pauli (Fin m × Fin n)) (j j' : Fin n) :
    Symp.form E.toSymp (baconShorStabX m n j j').toSymp =
      ∑ i, Symp.form E.toSymp (GaugeCheck.x i j j').toPauli.toSymp := by
  rw [Finset.sum_congr rfl fun i _ ↦ (GaugeCheck.bit_eq_form (GaugeCheck.x i j j') E).symm]
  simp only [GaugeCheck.bit, baconShorStabX, baconShorColX, Symp.form_apply, GenPauli.x_toSymp,
    GenPauli.z_toSymp, GenPauli.mul_x, GenPauli.mul_z, GenPauli.ofX_x, GenPauli.ofX_z, add_zero,
    dotProduct_zero, sub_zero, dotProduct_add, dotProduct_col_indicator, Finset.sum_add_distrib]

/-- **The `Z` stabilizer syndrome is the sum of the `Z`-gauge bits of its columns**. -/
theorem form_baconShorStabZ (E : Pauli (Fin m × Fin n)) (i i' : Fin m) :
    Symp.form E.toSymp (baconShorStabZ m n i i').toSymp =
      ∑ j, Symp.form E.toSymp (GaugeCheck.z i i' j).toPauli.toSymp := by
  rw [Finset.sum_congr rfl fun j _ ↦ (GaugeCheck.bit_eq_form (GaugeCheck.z i i' j) E).symm]
  simp only [GaugeCheck.bit, baconShorStabZ, baconShorRowZ, Symp.form_apply, GenPauli.x_toSymp,
    GenPauli.z_toSymp, GenPauli.mul_x, GenPauli.mul_z, GenPauli.ofZ_x, GenPauli.ofZ_z, add_zero,
    dotProduct_zero, zero_sub, dotProduct_add, dotProduct_row_indicator, Finset.sum_add_distrib]
  rw [ZModModule.neg_eq_self]

/-- **Fault-free gauge measurements give the `X` stabilizer syndrome**: the sum (product, in
`±1` notation) of the outcomes of the `X`-gauge checks `X_{(i, j)} X_{(i, j')}` over all rows is
the syndrome bit of the stabilizer generator `baconShorStabX j j'`. -/
theorem sum_xCheck_outcomes (E : Pauli (Fin m × Fin n)) {j j' : Fin n} (hj : j ≠ j') :
    ∑ i, ((GaugeCheck.x i j j').run (E.x, E.z) 0).2 =
      Symp.form E.toSymp (baconShorStabX m n j j').toSymp := by
  rw [form_baconShorStabX]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [GaugeCheck.run_zero (c := GaugeCheck.x i j j') hj, GaugeCheck.bit_eq_form]

/-- **Fault-free gauge measurements give the `Z` stabilizer syndrome**. -/
theorem sum_zCheck_outcomes (E : Pauli (Fin m × Fin n)) {i i' : Fin m} (hi : i ≠ i') :
    ∑ j, ((GaugeCheck.z i i' j).run (E.x, E.z) 0).2 =
      Symp.form E.toSymp (baconShorStabZ m n i i').toSymp := by
  rw [form_baconShorStabZ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [GaugeCheck.run_zero (c := GaugeCheck.z i i' j) hi, GaugeCheck.bit_eq_form]

end Syndrome

/-! ### Correcting row/column-bounded errors -/

section Correction

variable {m n : ℕ}

/-- The Pauli errors whose `X` part has odd parity in at most one row and whose `Z` part has odd
parity in at most one column. -/
def rowColErrors (m n : ℕ) : Set (Pauli (Fin m × Fin n)) :=
  {E | hammingNorm (baconShorRowSum m n E.x) ≤ 1 ∧ hammingNorm (baconShorColSum m n E.z) ≤ 1}

theorem hammingNorm_const {κ : Type*} [Fintype κ] {c : F2} (hc : c ≠ 0) :
    hammingNorm (fun _ : κ ↦ c) = Fintype.card κ := by
  simp [hammingNorm, hc]

/-- **The Bacon–Shor code corrects every row/column-bounded error** (for `m, n ≥ 3`): two such
errors that are not distinguished by the stabilizer differ by a gauge operator. With
`runRound_single_fault`, a round of gauge measurements with one fault, on an error-free block,
leaves a correctable error. -/
theorem baconShor_correctsPaulis_rowColErrors (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (baconShor m n (by omega) (by omega)).CorrectsPaulis (rowColErrors m n) := by
  intro E hE F hF hN
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  replace hN : E⁻¹ * F ∈ (baconShorCSS m n hm1 hn1).toStabCode.normalizer := hN
  rw [CSSCode.mem_normalizer_toStabCode] at hN
  obtain ⟨hx, hz⟩ := hN
  change (E⁻¹ * F).x ∈ (baconShorSZ m n hn1).dual at hx
  change (E⁻¹ * F).z ∈ (baconShorSX m n hm1).dual at hz
  rw [mem_dual_baconShorSZ hm1 hn1] at hx
  rw [mem_dual_baconShorSX hm1 hn1] at hz
  -- the row parities of `(E⁻¹ F).x` are all equal, and of weight at most two
  have hrow : baconShorRowSum m n (E⁻¹ * F).x = 0 := by
    have hconst : baconShorRowSum m n (E⁻¹ * F).x =
        fun _ ↦ ∑ j : Fin n, (E⁻¹ * F).x (⟨0, hm1⟩, j) := funext hx
    have hle : hammingNorm (baconShorRowSum m n (E⁻¹ * F).x) ≤ 2 := by
      rw [GenPauli.mul_x, GenPauli.inv_x, map_add, map_neg]
      refine (hammingNorm_add_le _ _).trans ?_
      rw [hammingNorm_neg]
      exact Nat.add_le_add hE.1 hF.1
    rw [hconst] at hle ⊢
    by_contra hne
    have hc : ∑ j : Fin n, (E⁻¹ * F).x (⟨0, hm1⟩, j) ≠ 0 := fun h0 ↦ hne (funext fun _ ↦ h0)
    rw [hammingNorm_const hc, Fintype.card_fin] at hle
    omega
  have hcol : baconShorColSum m n (E⁻¹ * F).z = 0 := by
    have hconst : baconShorColSum m n (E⁻¹ * F).z =
        fun _ ↦ ∑ i : Fin m, (E⁻¹ * F).z (i, ⟨0, hn1⟩) := funext hz
    have hle : hammingNorm (baconShorColSum m n (E⁻¹ * F).z) ≤ 2 := by
      rw [GenPauli.mul_z, GenPauli.inv_z, map_add, map_neg]
      refine (hammingNorm_add_le _ _).trans ?_
      rw [hammingNorm_neg]
      exact Nat.add_le_add hE.2 hF.2
    rw [hconst] at hle ⊢
    by_contra hne
    have hc : ∑ i : Fin m, (E⁻¹ * F).z (i, ⟨0, hn1⟩) ≠ 0 := fun h0 ↦ hne (funext fun _ ↦ h0)
    rw [hammingNorm_const hc, Fintype.card_fin] at hle
    omega
  exact toSymp_mem_gaugeHat ⟨hrow, hcol⟩

/-- **Fault tolerance of Bacon–Shor gauge-measurement rounds**: if a round of weight-2 gauge
measurements on an error-free block has at most one fault, the final data error lies in the set
`rowColErrors` corrected by the `m × n` Bacon–Shor code (`m, n ≥ 3`). -/
theorem runRound_single_fault_correctable {l : List (GaugeCheck m n × CheckFault)}
    (hv : ∀ p ∈ l, p.1.Valid) (h : faultCount l ≤ 1) :
    ∃ E ∈ rowColErrors m n, (runRound l 0).1 = (E.x, E.z) := by
  obtain ⟨d, hd, hd'⟩ := runRound_single_fault hv h 0
  refine ⟨Pauli.ofSymp (Symp.mk d.1 d.2), hd, ?_⟩
  rw [hd', zero_add]
  rfl

end Correction

end BaconShorExtraction
