/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.TimedParity
import FTQCLean.FT.Noise.Models.TimedDepolarizing

/-!
# Noise with a strength for every operation, and wrong reports

`FT/Noise/Models/TimedDepolarizing.lean` gives all operations of a step the same strength. The error
models of `1009.3686`, p. 2, have separate failure probabilities for gates, idle qubits and
measurements. Here the strength `p n op` depends on the step and on the operation. The faults and
their effects are the same.

A measurement that is not the last operation on its qubit can also fail in a second way: it reports
the wrong eigenstate and leaves the qubit in the right one. These *wrong reports* are additional
faults without a Pauli error. The set `S` contains the measurements that have them, each with
probability `r`. A wrong report and a Pauli error of the same measurement exclude each other. For
`S = ∅` the faults are those of `TimedCircuit.faultModel`.

## Main definitions

* `FaultModel.addReports`: a fault model with additional faults that only change the record.
* `TimedCircuit.reportModel S`: the faults of a timed circuit with wrong reports.
* `TimedCircuit.opRate p r`: their probabilities; `TimedCircuit.opWeight p r`: the distribution of
  the fault path.

## Main statements

* `TimedCircuit.opRate_eq_faultRate`: for a strength that depends only on the step the rates are
  those of depolarizing noise.
* `TimedCircuit.isLocalStochastic_opWeight`: the noise is local stochastic.
* `TimedCircuit.IsStepRegion.stepMask_dotProduct_flipVec`: the effect of a fault on a parity.
* `TimedCircuit.linkRate_wire_op`, `TimedCircuit.linkRate_wire_op_le`,
  `TimedCircuit.le_linkRate_wire_op`, `TimedCircuit.rateAfter_le_linkRate_wire_op`: the rate of a
  wire, and bounds from above and below.
-/

open Matrix Finset FlatCircuit

/-- A fault model with additional faults that only change the record of the outcomes. -/
def FaultModel.addReports {ι : Type} {c : FlatCircuit ι} (Λ : FaultModel c) {M : Type}
    [Fintype M] [DecidableEq M] (f : M → Fin c.numMeas → F2) : FaultModel c where
  Mech := Λ.Mech ⊕ M
  step := Sum.elim Λ.step fun _ => 0
  pauli := Sum.elim Λ.pauli fun _ => 1
  roFlip := Sum.elim Λ.roFlip f

namespace TimedCircuit

variable {ι : Type} [DecidableEq ι] [Fintype ι] (C : TimedCircuit ι)

/-- The measurements of a circuit: the step, the basis and the qubit. -/
abbrev Report : Type := Fin C.N × CheckBasis × ι

/-- The operation of a report. -/
def Report.op {C : TimedCircuit ι} (s : C.Report) : TimedOp ι := .meas s.2.1 s.2.2

variable (S : Finset C.Report)

/-- **The faults of a timed circuit with wrong reports** of the measurements in `S`. -/
noncomputable def reportModel : FaultModel C.flat :=
  C.faultModel.addReports fun s : S =>
    if s.val.op ∈ C.ops s.val.1 then C.reportFlip s.val.1 s.val.2.1 s.val.2.2 else 0

instance : DecidableEq (C.Mech ⊕ S) := @instDecidableEqSum _ _ inferInstance inferInstance

/-- The operation to which a fault belongs. -/
def opSite : C.Mech ⊕ S → Fin C.N × TimedOp ι :=
  Sum.elim (fun μ => (μ.1, μ.2.1)) fun s => (s.val.1, s.val.op)

/-- The probability of a fault: `p n op` for the operation `op` of step `n`, divided between its
Pauli errors as in depolarizing noise, and `r` for a wrong report. -/
noncomputable def opRate (p : ℕ → TimedOp ι → ℝ) (r : ℝ) : C.Mech ⊕ S → ℝ :=
  Sum.elim (fun μ => if μ.2.1 ∈ C.ops μ.1 then p μ.1 μ.2.1 * μ.2.1.errorProb μ.2.2 else 0)
    fun s => if s.val.op ∈ C.ops s.val.1 then r else 0

/-- The distribution of the fault path: independent operations, exclusive errors. -/
noncomputable def opWeight (p : ℕ → TimedOp ι → ℝ) (r : ℝ) : Finset (C.Mech ⊕ S) → ℝ :=
  exclusiveWeight (C.opSite S) (C.opRate S p r)

omit [Fintype ι] in
theorem opRate_eq_faultRate (p : ℕ → ℝ) (r : ℝ) (μ : C.Mech) :
    C.opRate S (fun n _ => p n) r (.inl μ) = C.faultRate p μ := rfl

omit [Fintype ι] in
theorem opRate_nonneg {p : ℕ → TimedOp ι → ℝ} (hp : ∀ n op, 0 ≤ p n op) {r : ℝ} (hr : 0 ≤ r)
    (μ : C.Mech ⊕ S) : 0 ≤ C.opRate S p r μ := by
  rcases μ with μ | s <;> simp only [opRate, Sum.elim_inl, Sum.elim_inr] <;> split_ifs
  · exact mul_nonneg (hp _ _) (TimedOp.errorProb_nonneg _ _)
  · exact le_rfl
  · exact hr
  · exact le_rfl

/-- **The noise is local stochastic** with the rates of the single faults, if every operation fails
with probability at most one. -/
theorem isLocalStochastic_opWeight {p : ℕ → TimedOp ι → ℝ} (hp0 : ∀ n op, 0 ≤ p n op) {r : ℝ}
    (hr : 0 ≤ r) (hp1 : ∀ n op, p n op ≤ 1) (hr1 : ∀ n b q, p n (.meas b q) + r ≤ 1) :
    IsLocalStochastic (C.opWeight S p r) (C.opRate S p r) := by
  refine isLocalStochastic_exclusiveWeight (C.opRate_nonneg S hp0 hr) fun ⟨n, op⟩ => ?_
  rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
  have h1 : ∑ μ : C.Mech with C.opSite S (.inl μ) = (n, op), C.opRate S p r (.inl μ) =
      if op ∈ C.ops n then p n op else 0 := by
    have h : ∑ μ : C.Mech with C.opSite S (.inl μ) = (n, op), C.opRate S p r (.inl μ) =
        ∑ P, C.opRate S p r (.inl (n, op, P)) := by
      refine sum_bij' (fun μ _ => μ.2.2) (fun P _ => (n, op, P)) (by simp) (by simp [opSite])
        ?_ (by simp) ?_ <;>
      · rintro ⟨n', op', P⟩ hμ
        obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa [opSite] using hμ
        rfl
    rw [h]
    by_cases hop : op ∈ C.ops n
    · simp only [opRate, Sum.elim_inl, hop, ite_true, ← mul_sum, TimedOp.sum_errorProb, mul_one]
    · simp [opRate, hop]
  have h2 : ∑ s : S with C.opSite S (.inr s) = (n, op), C.opRate S p r (.inr s) ≤
      if ∃ b q, op = .meas b q ∧ op ∈ C.ops n then r else 0 := by
    by_cases hs : ∃ s : S, C.opSite S (.inr s) = (n, op)
    · obtain ⟨s, hs⟩ := hs
      have h : (univ.filter fun s' : S => C.opSite S (.inr s') = (n, op)) = {s} := by
        ext s'
        simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hs]
        refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
        obtain ⟨h1, h2, h3⟩ : s'.val.1 = s.val.1 ∧ s'.val.2.1 = s.val.2.1 ∧
            s'.val.2.2 = s.val.2.2 := by simpa [opSite, Report.op] using h
        exact Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))
      rw [h, sum_singleton]
      obtain ⟨rfl, rfl⟩ : s.val.1 = n ∧ s.val.op = op := by simpa [opSite] using hs
      simp only [opRate, Sum.elim_inr]
      by_cases hop : s.val.op ∈ C.ops s.val.1
      · rw [ite_eq_left hop, ite_eq_left ⟨_, _, rfl, hop⟩]
      · rw [ite_eq_right hop]
        split_ifs <;> simp [hr]
    · push Not at hs
      rw [filter_false_of_mem fun s _ => hs s, sum_empty]
      split_ifs <;> simp [hr]
  refine (add_le_add h1.le h2).trans ?_
  by_cases hop : op ∈ C.ops n
  · rw [ite_eq_left hop]
    split_ifs with h
    · obtain ⟨b, q, rfl, -⟩ := h
      exact hr1 _ _ _
    · simpa using hp1 _ _
  · rw [ite_eq_right hop, ite_eq_right fun ⟨_, _, _, h⟩ => hop h]
    simp

variable {C}

/-- **The effect of a fault on a parity**: a Pauli error flips the parity iff its region contains
the wire of the error, and a wrong report flips it iff the outcome belongs to the parity. -/
theorem IsStepRegion.stepMask_dotProduct_flipVec {φ : ℕ → ι → CheckBasis} {u R : ℕ → ι → F2}
    (h : C.IsStepRegion φ u R) (μ : C.Mech ⊕ S) :
    C.stepMask u ⬝ᵥ (C.reportModel S).flipVec μ = Sum.elim
      (fun μ => (C.wire φ μ).elim 0 fun w => R w.1 w.2)
      (fun s => if s.val.op ∈ C.ops s.val.1 then u s.val.1 s.val.2.2 else 0) μ := by
  rcases μ with ⟨n, op, e₁, e₂⟩ | s
  swap
  · have h0 : (C.reportModel S).flipVec (.inr s) = if s.val.op ∈ C.ops s.val.1 then
        C.reportFlip s.val.1 s.val.2.1 s.val.2.2 else 0 := by
      refine (congrArg (· + _) (C.flat.pauliFlipVec_one 0)).trans (zero_add _)
    refine (congrArg (C.stepMask u ⬝ᵥ ·) h0).trans ?_
    simp only [Sum.elim_inr]
    split_ifs with hs
    · exact stepMask_dotProduct_reportFlip u s.val.1.isLt hs
    · exact dotProduct_zero _
  have h0 : (C.reportModel S).flipVec (.inl (n, op, e₁, e₂)) =
      C.flat.pauliFlipVec (C.pos (C.faultStep (n, op, e₁, e₂)))
        (if op ∈ C.ops n then op.error (e₁, e₂) else 1) := add_zero _
  refine (congrArg (C.stepMask u ⬝ᵥ ·) h0).trans
    ((h.stepMask_dotProduct_pauliFlipVec (C.faultStep_le _) _).trans ?_)
  simp only [Sum.elim_inl]
  by_cases hop : op ∈ C.ops n
  swap
  · have : ∀ b : CheckBasis, b.flips (0, 0) = 0 := by decide
    simp [wire, hop, this]
  simp only [wire, hop, ite_true]
  have hpull := h.pull n n.isLt op hop
  have hone : ∀ (b : CheckBasis) (x : F2), b.flips (0, 0) * x = 0 := fun b x => by
    cases b <;> exact zero_mul x
  have hsingle : ∀ (ψ : ι → CheckBasis) (r : ι → F2) (q : ι),
      ∑ i, (ψ i).flips ((Pi.single q e₁.1 : ι → F2) i, (Pi.single q e₁.2 : ι → F2) i) * r i =
        (ψ q).flips e₁ * r q := by
    intro ψ r q
    refine (sum_eq_single q (fun i _ hi => ?_) (by simp)).trans ?_
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
      exact hone _ _
    · rw [Pi.single_eq_same, Pi.single_eq_same]
  have hval : ∀ (x y : F2) (w : ℕ × ι), y = R w.1 w.2 →
      x * y = (if x = 1 then some w else none).elim 0 fun w => R w.1 w.2 := by
    intro x y w hy
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [hy]
  cases op with
  | cnot c t =>
    have hct := C.cnot_ne n c t hop
    obtain ⟨-, -, h3, h4, h5⟩ := hpull
    have hE : ∑ i, (φ (n + 1) i).flips ((TimedOp.error (e₁, e₂) (.cnot c t) : Pauli ι).x i,
        (TimedOp.error (e₁, e₂) (.cnot c t) : Pauli ι).z i) * R (n + 1) i =
        (φ (n + 1) c).flips e₁ * R (n + 1) c + (φ (n + 1) c).flips e₂ * R (n + 1) t := by
      rw [← sum_subset (subset_univ {c, t}), sum_pair hct, ← h3]
      · simp [TimedOp.error, hct, hct.symm]
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [TimedOp.error, hi.1, hi.2, hone]
    refine hE.trans ?_
    simp only [TimedOp.wire]
    rcases F2.eq_zero_or_eq_one ((φ (n + 1) c).flips e₁) with a | a <;>
      rcases F2.eq_zero_or_eq_one ((φ (n + 1) c).flips e₂) with b | b <;>
      simp only [a, b, zero_mul, one_mul, zero_add, add_zero, zero_ne_one, ite_true, ite_false,
        Option.elim_none, Option.elim_some]
    split_ifs with hz
    · rw [h4, ite_eq_left hz]
    · rw [h5, ite_eq_right hz, add_comm]
  | meas b q => exact (hsingle _ _ q).trans (hval _ _ (↑n, q) rfl)
  | _ => exact (hsingle _ _ _).trans (hval _ _ (↑n + 1, _) rfl)

omit [Fintype ι] in
theorem _root_.TimedOp.rateAfter_nonneg (ψ : ι → CheckBasis) (q : ι) (op : TimedOp ι) :
    0 ≤ op.rateAfter ψ q := by
  cases op <;> simp only [TimedOp.rateAfter] <;> (try split_ifs) <;> norm_num

omit [Fintype ι] in
theorem _root_.TimedOp.rateBefore_nonneg (ψ ψ' : ι → CheckBasis) (q : ι) (op : TimedOp ι) :
    0 ≤ op.rateBefore ψ ψ' q := by
  cases op <;> simp only [TimedOp.rateBefore] <;> (try split_ifs) <;> norm_num

variable (C) (φ : ℕ → ι → CheckBasis)

/-- **The rate of a wire**, for noise with a strength for every operation, is the sum of the rates
of the seen errors right after the operation before it and right before the operation after it. -/
theorem linkRate_wire_op (p : ℕ → TimedOp ι → ℝ) (r : ℝ) (m : ℕ) (q : ι) :
    linkRate (C.wire φ) (fun μ => C.opRate S p r (.inl μ)) (m, q) =
      ∑ n : Fin C.N, ∑ op ∈ C.ops n,
        ((if m = n + 1 then p n op * op.rateAfter (φ (n + 1)) q else 0) +
          if m = n then p n op * op.rateBefore (φ n) (φ (n + 1)) q else 0) := by
  unfold linkRate
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ (C.ops n))]
  · refine sum_congr rfl fun op hop => ?_
    have h1 := congrArg (p n op * ·)
      (TimedOp.sum_errorProb_wire (φ := φ n) (φ' := φ (n + 1))
        (fun c t h => C.cnot_ne n c t (h ▸ hop)) n m q)
    simp only [mul_add, mul_ite, mul_zero, mul_sum] at h1
    rw [← h1]
    refine sum_congr rfl fun P _ => ?_
    simp only [wire, opRate, Sum.elim_inl, hop, ite_true]
  · intro op _ hop
    simp [wire, hop]

/-- **A bound for the rate of a wire**, for noise with a strength for every operation: `a` bounds
the rate of the seen errors right after the operation of step `m - 1` on `q`, and `b` bounds the
rate of the seen errors right before the operation of step `m` on `q`. -/
theorem linkRate_wire_op_le {p : ℕ → TimedOp ι → ℝ} (r : ℝ) {m : ℕ} {q : ι} {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∀ n, m = n + 1 → ∀ op ∈ C.ops n, q ∈ op.support →
      p n op * op.rateAfter (φ (n + 1)) q ≤ a)
    (hb : ∀ op ∈ C.ops m, q ∈ op.support →
      p m op * op.rateBefore (φ m) (φ (m + 1)) q ≤ b) :
    linkRate (C.wire φ) (fun μ => C.opRate S p r (.inl μ)) (m, q) ≤ a + b := by
  rw [linkRate_wire_op]
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (g := fun n : Fin C.N => if (n : ℕ) = m - 1 then a else 0)
      fun n _ => ?_).trans ?_
    · by_cases hm : m = n + 1
      · subst hm
        simp only [ite_true, Nat.add_sub_cancel]
        exact C.sum_ops_le (fun _ h => by rw [TimedOp.rateAfter_eq_zero h, mul_zero]) ha0
          (ha _ rfl)
      · simp only [hm, ite_false, sum_const_zero]
        split_ifs <;> simp [ha0]
    · by_cases hm : m - 1 < C.N
      · rw [sum_eq_single ⟨m - 1, hm⟩ (fun n _ hn => ite_eq_right fun h => hn (Fin.ext h))
          (by simp)]
        simp
      · rw [sum_eq_zero fun n _ => ite_eq_right (by have := n.isLt; omega)]
        exact ha0
  · refine (sum_le_sum (g := fun n : Fin C.N => if (n : ℕ) = m then b else 0)
      fun n _ => ?_).trans ?_
    · by_cases hm : m = n
      · subst hm
        simp only [ite_true]
        exact C.sum_ops_le (fun _ h => by rw [TimedOp.rateBefore_eq_zero h, mul_zero]) hb0 hb
      · simp [hm, Ne.symm hm]
    · by_cases hm : m < C.N
      · rw [sum_eq_single ⟨m, hm⟩ (fun n _ hn => ite_eq_right fun h => hn (Fin.ext h))
          (by simp)]
        simp
      · rw [sum_eq_zero fun n _ => ite_eq_right (by have := n.isLt; omega)]
        exact hb0

/-- **A lower bound for the rate of a wire**: the rates of the seen errors right after one operation
of step `n` and right before one operation of step `n + 1`. -/
theorem le_linkRate_wire_op {p : ℕ → TimedOp ι → ℝ} (hp : ∀ n op, 0 ≤ p n op) (r : ℝ) {n : ℕ}
    (hn : n + 1 < C.N) (q : ι) {op op' : TimedOp ι} (hop : op ∈ C.ops n)
    (hop' : op' ∈ C.ops (n + 1)) :
    p n op * op.rateAfter (φ (n + 1)) q +
        p (n + 1) op' * op'.rateBefore (φ (n + 1)) (φ (n + 2)) q ≤
      linkRate (C.wire φ) (fun μ => C.opRate S p r (.inl μ)) (n + 1, q) := by
  rw [linkRate_wire_op]
  have h1 : ∀ k op, 0 ≤ p k op * op.rateAfter (φ (k + 1)) q := fun k op =>
    mul_nonneg (hp _ _) (TimedOp.rateAfter_nonneg _ _ _)
  have h2 : ∀ k op, 0 ≤ p k op * op.rateBefore (φ k) (φ (k + 1)) q := fun k op =>
    mul_nonneg (hp _ _) (TimedOp.rateBefore_nonneg _ _ _ _)
  have h3 : ∀ (k : Fin C.N), ∀ op ∈ C.ops k,
      0 ≤ (if n + 1 = (k : ℕ) + 1 then p k op * op.rateAfter (φ (k + 1)) q else 0) +
        if n + 1 = (k : ℕ) then p k op * op.rateBefore (φ k) (φ (k + 1)) q else 0 :=
    fun k op _ => add_nonneg (by split_ifs <;> simp [h1]) (by split_ifs <;> simp [h2])
  have hne : (⟨n, by omega⟩ : Fin C.N) ≠ ⟨n + 1, hn⟩ := by simp
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {⟨n, by omega⟩, ⟨n + 1, hn⟩})
    fun k _ _ => sum_nonneg (h3 k))
  rw [sum_pair hne]
  refine add_le_add ?_ ?_
  · refine le_trans (by simp) (single_le_sum (h3 ⟨n, by omega⟩) hop)
  · refine le_trans (by simp) (single_le_sum (h3 ⟨n + 1, hn⟩) hop')

/-- A lower bound for the rate of a wire: the rate of the seen errors right after one operation. -/
theorem rateAfter_le_linkRate_wire_op {p : ℕ → TimedOp ι → ℝ} (hp : ∀ n op, 0 ≤ p n op) (r : ℝ)
    {n : ℕ} (hn : n < C.N) (q : ι) {op : TimedOp ι} (hop : op ∈ C.ops n) :
    p n op * op.rateAfter (φ (n + 1)) q ≤
      linkRate (C.wire φ) (fun μ => C.opRate S p r (.inl μ)) (n + 1, q) := by
  rw [linkRate_wire_op]
  have h3 : ∀ (k : Fin C.N), ∀ op ∈ C.ops k,
      0 ≤ (if n + 1 = (k : ℕ) + 1 then p k op * op.rateAfter (φ (k + 1)) q else 0) +
        if n + 1 = (k : ℕ) then p k op * op.rateBefore (φ k) (φ (k + 1)) q else 0 := by
    intro k op _
    have h1 := mul_nonneg (hp k op) (TimedOp.rateAfter_nonneg (φ (k + 1)) q op)
    have h2 := mul_nonneg (hp k op) (TimedOp.rateBefore_nonneg (φ k) (φ (k + 1)) q op)
    exact add_nonneg (by split_ifs <;> simp [h1]) (by split_ifs <;> simp [h2])
  refine le_trans ?_ (single_le_sum (fun k _ => sum_nonneg (h3 k)) (mem_univ ⟨n, hn⟩))
  exact le_trans (by simp) (single_le_sum (h3 ⟨n, hn⟩) hop)

end TimedCircuit
