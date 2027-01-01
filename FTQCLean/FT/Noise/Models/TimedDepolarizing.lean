/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Timed
import FTQCLean.FT.Noise.Models.Exclusive
import FTQCLean.FT.Noise.Models.Pushforward

/-!
# Circuit-level depolarizing noise on timed circuits

The standard circuit-level noise model (Fowler–Mariantoni–Martinis–Cleland `1208.0928`, Section VII;
Fowler `1206.0800v2`, p. 1), with strength `p n` in step `n` of a timed circuit:

* a preparation prepares the orthogonal state with probability `p n`;
* a Hadamard gate and a waiting qubit suffer each of `X, Y, Z` with probability `p n / 3`;
* a `CNOT` gate suffers each of the 15 nontrivial two-qubit Pauli errors with probability
  `p n / 15`;
* a measurement reports the wrong outcome with probability `p n`.

Different operations fail independently, and the errors of one operation exclude each other.

For the parities whose regions have given frames (`TimedCircuit.IsRegion`), every one of these
faults acts like a single error on one *wire* `(n, q)`, the qubit `q` at the start of step `n`
(`TimedCircuit.wire`): in the frame `Z`, an error `X ⊗ X` after a `CNOT` gate acts like `X` on the
control before the gate; in the frame `X`, an error `Z ⊗ Z` acts like `Z` on the target. The rate
of a wire is therefore a sum of two terms, one for the operation before it and one for the operation
after it (`TimedCircuit.linkRate_wire`).

## Main definitions

* `TimedCircuit.Mech`: the faults; `TimedCircuit.faultRate p`: their probabilities.
* `TimedCircuit.faultModel`: the faults as a `FaultModel` of the flat circuit.
* `TimedCircuit.depolWeight p`: the distribution of the fault path.
* `TimedCircuit.wire`: the wire on which a fault acts.

## Main statements

* `TimedCircuit.isLocalStochastic_depolWeight`: the noise is local stochastic.
* `TimedCircuit.IsRegion.parityMask_dotProduct_flipVec`: a fault flips a parity iff the region of
  the parity contains its wire.
* `TimedCircuit.linkRate_wire`: the rate of a wire.
-/

open Matrix Finset FlatCircuit

namespace TimedOp

variable {ι : Type*} [DecidableEq ι]

/-- The probability of the Pauli error `P = ((x₁, z₁), (x₂, z₂))` of an operation, in units of the
strength of the noise. Operations on one qubit use only the first pair. The error of a preparation
or of a measurement exchanges the two states of its basis. -/
noncomputable def errorProb : TimedOp ι → (F2 × F2) × (F2 × F2) → ℝ
  | prep b _, P | meas b _, P => if P = (b.flipError, (0, 0)) then 1 else 0
  | idle _, P | had _, P => if P.1 ≠ (0, 0) ∧ P.2 = (0, 0) then 1 / 3 else 0
  | cnot _ _, P => if P ≠ ((0, 0), (0, 0)) then 1 / 15 else 0

omit [DecidableEq ι] in
theorem errorProb_nonneg (op : TimedOp ι) (P : (F2 × F2) × (F2 × F2)) : 0 ≤ op.errorProb P := by
  cases op <;> simp only [errorProb] <;> split_ifs <;> norm_num

omit [DecidableEq ι] in
theorem sum_errorProb (op : TimedOp ι) : ∑ P, op.errorProb P = 1 := by
  cases op with
  | prep b q => simp [errorProb]
  | meas b q => simp [errorProb]
  | idle q | had q =>
    simp only [errorProb]
    rw [← sum_filter, sum_const, show (univ.filter fun P : (F2 × F2) × (F2 × F2) =>
      P.1 ≠ (0, 0) ∧ P.2 = (0, 0)).card = 3 by decide]
    norm_num
  | cnot c t =>
    simp only [errorProb]
    rw [← sum_filter, sum_const, show (univ.filter fun P : (F2 × F2) × (F2 × F2) =>
      P ≠ ((0, 0), (0, 0))).card = 15 by decide]
    norm_num

/-- The Pauli error `P` on the qubits of an operation. -/
def error (P : (F2 × F2) × (F2 × F2)) : TimedOp ι → Pauli ι
  | prep _ q | idle q | had q | meas _ q => ⟨Pi.single q P.1.1, Pi.single q P.1.2, 0⟩
  | cnot c t => ⟨Pi.single c P.1.1 + Pi.single t P.2.1, Pi.single c P.1.2 + Pi.single t P.2.2, 0⟩

/-- The wire on which the error `P` of an operation of step `n` acts, seen by regions with the frame
`φ` before the step and `φ'` after it. An error of a `CNOT` gate that is seen on both qubits acts
like an error before the gate, on the control in the frame `Z` and on the target in the frame
`X`. -/
def wire (φ φ' : ι → CheckBasis) (n : ℕ) (P : (F2 × F2) × (F2 × F2)) : TimedOp ι → Option (ℕ × ι)
  | prep _ q | idle q | had q => if (φ' q).flips P.1 = 1 then some (n + 1, q) else none
  | meas _ q => if (φ q).flips P.1 = 1 then some (n, q) else none
  | cnot c t =>
    if (φ' c).flips P.1 = 1 then
      (if (φ' c).flips P.2 = 1 then some (n, if φ' c = .Z then c else t) else some (n + 1, c))
    else if (φ' c).flips P.2 = 1 then some (n + 1, t) else none

/-- The rate of the errors that are seen on the qubit `q` right after an operation. -/
noncomputable def rateAfter (φ' : ι → CheckBasis) (q : ι) : TimedOp ι → ℝ
  | prep b q' => if q = q' ∧ φ' q = b then 1 else 0
  | idle q' | had q' => if q = q' then 2 / 3 else 0
  | cnot c t => if q = c ∨ q = t then 4 / 15 else 0
  | meas _ _ => 0

/-- The rate of the errors that are seen on the qubit `q` right before an operation. -/
noncomputable def rateBefore (φ φ' : ι → CheckBasis) (q : ι) : TimedOp ι → ℝ
  | meas b q' => if q = q' ∧ φ q = b then 1 else 0
  | cnot c t => if q = if φ' c = .Z then c else t then 4 / 15 else 0
  | _ => 0

variable {φ φ' : ι → CheckBasis}

theorem rateAfter_eq_zero {q : ι} {op : TimedOp ι} (h : q ∉ op.support) :
    op.rateAfter φ' q = 0 := by
  cases op <;> simp_all [rateAfter, support]

theorem rateBefore_eq_zero {q : ι} {op : TimedOp ι} (h : q ∉ op.support) :
    op.rateBefore φ φ' q = 0 := by
  cases op with
  | cnot c t =>
    simp only [support, mem_insert, mem_singleton, not_or] at h
    simp only [rateBefore]
    split_ifs <;> simp_all
  | _ => simp_all [rateBefore, support]

/-- The errors of an operation that act on a given wire. -/
theorem sum_errorProb_wire {op : TimedOp ι} (hne : ∀ c t, op = .cnot c t → c ≠ t) (n m : ℕ)
    (q : ι) : ∑ P, (if op.wire φ φ' n P = some (m, q) then op.errorProb P else 0) =
      (if m = n + 1 then op.rateAfter φ' q else 0) + if m = n then op.rateBefore φ φ' q else 0 := by
  have h01 : (0 : F2) ≠ 1 := by decide
  have hF : ∀ f : F2 → ℝ, ∑ a, f a = f 0 + f 1 := fun f => Fin.sum_univ_two f
  have hn : ¬ n = n + 1 := by omega
  have hcard : #{x : F2 × F2 | x = (0, 0)} = 1 := by decide
  cases op with
  | cnot c t =>
    have hct := hne c t rfl
    cases hb : φ' c <;>
      simp only [Fintype.sum_prod_type, hF, wire, errorProb, rateAfter, rateBefore, hb,
        CheckBasis.flips, reduceCtorEq, ite_false, ite_true]
    all_goals
      by_cases h1 : m = n + 1
      · subst h1
        by_cases hc : q = c
        · subst hc; simp [h01, hct, hct.symm]; norm_num
        · by_cases ht : q = t
          · subst ht; simp [h01, hct, hct.symm]; norm_num
          · simp [h01, hc, ht, Ne.symm hc, Ne.symm ht]
      · by_cases h2 : m = n
        · subst h2
          by_cases hc : q = c
          · subst hc; norm_num [h01, hct, hct.symm]
          · by_cases ht : q = t
            · subst ht; norm_num [h01, hct, hct.symm]
            · simp [h01, hc, ht, Ne.symm hc, Ne.symm ht]
        · simp [h01, h1, h2, Ne.symm h1, Ne.symm h2]
  | prep b q' =>
    by_cases hq : q = q'
    · subst hq
      by_cases h1 : m = n + 1
      · subst h1
        cases b <;> cases hb : φ' q <;> simp [Fintype.sum_prod_type, hF, wire, errorProb, rateAfter,
          hb, CheckBasis.flips, CheckBasis.flipError, h01, hcard]
      · simp [wire, rateBefore, h1, Ne.symm h1]
    · simp [wire, rateAfter, rateBefore, hq, Ne.symm hq]
  | meas b q' =>
    by_cases hq : q = q'
    · subst hq
      by_cases h1 : m = n
      · subst h1
        cases b <;> cases hb : φ q <;> simp [Fintype.sum_prod_type, hF, wire, errorProb,
          rateBefore, hb, CheckBasis.flips, CheckBasis.flipError, h01, hcard]
      · simp [wire, rateAfter, h1, Ne.symm h1]
    · simp [wire, rateAfter, rateBefore, hq, Ne.symm hq]
  | idle q' | had q' =>
    by_cases hq : q = q'
    · subst hq
      by_cases h1 : m = n + 1
      · subst h1
        cases hb : φ' q <;> simp [Fintype.sum_prod_type, hF, wire, errorProb, rateAfter,
          hb, CheckBasis.flips, h01] <;> norm_num
      · simp [wire, rateBefore, h1, Ne.symm h1]
    · simp [wire, rateAfter, rateBefore, hq, Ne.symm hq]

end TimedOp

namespace TimedCircuit

variable {ι : Type} [DecidableEq ι] [Fintype ι] (C : TimedCircuit ι)

/-- The faults of a timed circuit: a step, an operation and a Pauli error of the operation. Triples
whose operation does not occur in the step have probability zero and no effect. -/
abbrev Mech : Type _ := Fin C.N × TimedOp ι × ((F2 × F2) × (F2 × F2))

/-- The probability of a fault, for noise of strength `p n` in step `n`. -/
noncomputable def faultRate (p : ℕ → ℝ) (μ : C.Mech) : ℝ :=
  if μ.2.1 ∈ C.ops μ.1 then p μ.1 * μ.2.1.errorProb μ.2.2 else 0

/-- The step before which a fault acts: errors of a measurement precede it, all others follow their
operation. -/
def faultStep (μ : C.Mech) : ℕ :=
  match μ.2.1 with
  | .meas _ _ => μ.1
  | _ => μ.1 + 1

omit [Fintype ι] in
theorem faultStep_le (μ : C.Mech) : C.faultStep μ ≤ C.N := by
  have := μ.1.isLt
  unfold faultStep
  split <;> omega

/-- The faults as a fault model of the flat circuit. -/
noncomputable def faultModel : FaultModel C.flat where
  Mech := C.Mech
  step μ := C.pos (C.faultStep μ)
  pauli μ := if μ.2.1 ∈ C.ops μ.1 then μ.2.1.error μ.2.2 else 1
  roFlip _ := 0

/-- The distribution of the fault path: independent operations, exclusive errors. -/
noncomputable def depolWeight (p : ℕ → ℝ) : Finset C.Mech → ℝ :=
  exclusiveWeight (fun μ : C.Mech => (μ.1, μ.2.1)) (C.faultRate p)

omit [Fintype ι] in
theorem faultRate_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (μ : C.Mech) : 0 ≤ C.faultRate p μ := by
  unfold faultRate
  split_ifs
  · exact mul_nonneg (hp _) (TimedOp.errorProb_nonneg _ _)
  · exact le_rfl

/-- **Circuit-level depolarizing noise is local stochastic.** -/
theorem isLocalStochastic_depolWeight {p : ℕ → ℝ} (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) :
    IsLocalStochastic (C.depolWeight p) (C.faultRate p) := by
  refine isLocalStochastic_exclusiveWeight (C.faultRate_nonneg hp0) fun ⟨n, op⟩ => ?_
  have h : ∑ μ : C.Mech with (μ.1, μ.2.1) = (n, op), C.faultRate p μ =
      ∑ P, C.faultRate p (n, op, P) := by
    refine sum_bij' (fun μ _ => μ.2.2) (fun P _ => (n, op, P)) ?_ ?_ ?_ ?_ ?_
    · simp
    · simp
    · rintro ⟨n', op', P⟩ hμ
      obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa using hμ
      rfl
    · simp
    · rintro ⟨n', op', P⟩ hμ
      obtain ⟨rfl, rfl⟩ : n' = n ∧ op' = op := by simpa using hμ
      rfl
  rw [h]
  by_cases hop : op ∈ C.ops n
  · simp only [faultRate, hop, ite_true, ← mul_sum, TimedOp.sum_errorProb, mul_one]
    exact hp1 n
  · simp [faultRate, hop]

/-- The wire on which a fault acts, for regions with the frames `φ`. -/
def wire (φ : ℕ → ι → CheckBasis) (μ : C.Mech) : Option (ℕ × ι) :=
  if μ.2.1 ∈ C.ops μ.1 then μ.2.1.wire (φ μ.1) (φ (μ.1 + 1)) μ.1 μ.2.2 else none

variable {C}

/-- **A fault flips a parity iff the region of the parity contains the wire of the fault.** -/
theorem IsRegion.parityMask_dotProduct_flipVec {φ : ℕ → ι → CheckBasis} {u : ι → F2}
    {R : ℕ → ι → F2} (h : C.IsRegion φ u R) (μ : C.Mech) :
    parityMask u C.flat ⬝ᵥ C.faultModel.flipVec μ =
      (C.wire φ μ).elim 0 fun w => R w.1 w.2 := by
  obtain ⟨n, op, e₁, e₂⟩ := μ
  have h0 : C.faultModel.flipVec (n, op, e₁, e₂) =
      C.flat.pauliFlipVec (C.pos (C.faultStep (n, op, e₁, e₂)))
        (if op ∈ C.ops n then op.error (e₁, e₂) else 1) := add_zero _
  rw [h0, h.parityMask_dotProduct_pauliFlipVec (C.faultStep_le _)]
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

variable (C) (φ : ℕ → ι → CheckBasis)

/-- **The rate of a wire** is the sum of the rates of the seen errors right after the operation
    before it and
right before the operation after it. -/
theorem linkRate_wire (p : ℕ → ℝ) (m : ℕ) (q : ι) :
    linkRate (C.wire φ) (C.faultRate p) (m, q) =
      ∑ n : Fin C.N, ∑ op ∈ C.ops n, p n *
        ((if m = n + 1 then op.rateAfter (φ (n + 1)) q else 0) + if m = n then op.rateBefore (φ n)
            (φ (n + 1)) q else 0) := by
  unfold linkRate
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type, ← sum_subset (subset_univ (C.ops n))]
  · refine sum_congr rfl fun op hop => ?_
    rw [← TimedOp.sum_errorProb_wire (fun c t h => C.cnot_ne n c t (h ▸ hop)), mul_sum]
    refine sum_congr rfl fun P _ => ?_
    simp only [wire, faultRate, hop, ite_true]
    split_ifs <;> simp
  · intro op _ hop
    simp [wire, hop]

/-- **A bound for the rate of a wire**: `a` bounds the rate of the seen errors right after the
    operation of
step `m - 1` on `q` and `b` bounds the rate of the seen errors right before the operation of step
    `m` on `q`. -/
theorem linkRate_wire_le {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) {m : ℕ} {q : ι} {a b : ℝ} (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (ha : ∀ n, m = n + 1 → ∀ op ∈ C.ops n,
        q ∈ op.support → op.rateAfter (φ (n + 1)) q ≤ a)
    (hb : ∀ op ∈ C.ops m, q ∈ op.support → op.rateBefore (φ m) (φ (m + 1)) q ≤ b) :
    linkRate (C.wire φ) (C.faultRate p) (m, q) ≤ p (m - 1) * a + p m * b := by
  rw [linkRate_wire]
  simp only [mul_add, sum_add_distrib, ← mul_sum]
  refine add_le_add ?_ ?_
  · have h0 : 0 ≤ p (m - 1) * a := mul_nonneg (hp _) ha0
    refine (sum_le_sum (g := fun n : Fin C.N => if (n : ℕ) = m - 1 then p (m - 1) * a else 0)
      fun n _ => ?_).trans ?_
    · by_cases hm : m = n + 1
      · subst hm
        simp only [ite_true, Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_left
          (C.sum_ops_le (fun _ => TimedOp.rateAfter_eq_zero) ha0 (ha _ rfl)) (hp _)
      · simp only [hm, ite_false, sum_const_zero, mul_zero]
        split_ifs <;> simp [h0]
    · by_cases hm : m - 1 < C.N
      · rw [sum_eq_single ⟨m - 1, hm⟩ (fun n _ hn => ite_eq_right fun h => hn (Fin.ext h))
          (by simp)]
        simp
      · rw [sum_eq_zero fun n _ => ite_eq_right (by have := n.isLt; omega)]
        exact h0
  · have h0 : 0 ≤ p m * b := mul_nonneg (hp _) hb0
    refine (sum_le_sum (g := fun n : Fin C.N => if (n : ℕ) = m then p m * b else 0)
      fun n _ => ?_).trans ?_
    · by_cases hm : m = n
      · subst hm
        simp only [ite_true]
        exact mul_le_mul_of_nonneg_left
          (C.sum_ops_le (fun _ => TimedOp.rateBefore_eq_zero) hb0 hb) (hp _)
      · simp [hm, Ne.symm hm]
    · by_cases hm : m < C.N
      · rw [sum_eq_single ⟨m, hm⟩ (fun n _ hn => ite_eq_right fun h => hn (Fin.ext h))
          (by simp)]
        simp
      · rw [sum_eq_zero fun n _ => ite_eq_right (by have := n.isLt; omega)]
        exact h0

end TimedCircuit
