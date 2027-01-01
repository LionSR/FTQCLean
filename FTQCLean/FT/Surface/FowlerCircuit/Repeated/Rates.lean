/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Graph

/-!
# The noise of the circuit with repeated measurements

The error models of `1009.3686`, p. 2, have separate failure probabilities for gates, idle qubits
and measurements. We use five numbers:

* `gate`: a `CNOT` gate is followed by one of the 15 Pauli errors, each with probability `gate/15`;
* `idle`: a waiting qubit has one of the three Pauli errors, each with probability `idle/3`;
* `project`: a measurement projects on the wrong eigenstate and reports it;
* `misread`: a measurement projects on the right eigenstate and reports the wrong one;
* `prep`: a preparation makes the opposite state.

The reports of the measurements in the set `S` can be wrong. For `S = ∅` the number `misread` has no
effect.

This file bounds the rates of the wires of the circuit, and it reduces a bound for the rate of a
line to a table with one entry for every wire of the line (`repeatedRate_le_of_table`). At most one
wrong report acts on a line.

## Main definitions

* `OpRates`: the five failure probabilities.
* `repeatedNoise e S`: the distribution of the fault path.
* `repeatedRate e S`: the rate of a line.
* `lateRate`, `earlyRate`: bounds for the rates of the errors after and before an operation.
-/

open Finset TimedCircuit

namespace FowlerCircuit

variable {m T n : ℕ} {b : CheckBasis}

/-- **The failure probabilities of the operations**: parameters of the noise. -/
structure OpRates where
  /-- A `CNOT` gate. -/
  gate : ℝ
  /-- A waiting qubit. -/
  idle : ℝ
  /-- A measurement projects on the wrong eigenstate. -/
  project : ℝ
  /-- A measurement reports the wrong eigenstate. -/
  misread : ℝ
  /-- A preparation. -/
  prep : ℝ

/-- The numbers are failure probabilities. -/
structure OpRates.IsValid (e : OpRates) : Prop where
  /-- The gates. -/
  gate_nonneg : 0 ≤ e.gate
  /-- The waiting qubits. -/
  idle_nonneg : 0 ≤ e.idle
  /-- The wrong projections. -/
  project_nonneg : 0 ≤ e.project
  /-- The wrong reports. -/
  misread_nonneg : 0 ≤ e.misread
  /-- The preparations. -/
  prep_nonneg : 0 ≤ e.prep
  /-- The gates. -/
  gate_le : e.gate ≤ 1
  /-- The waiting qubits. -/
  idle_le : e.idle ≤ 1
  /-- The two errors of a measurement exclude each other. -/
  meas_le : e.project + e.misread ≤ 1
  /-- The preparations. -/
  prep_le : e.prep ≤ 1

/-- The strength of the noise on every operation. Hadamard gates do not occur in the circuit. -/
def OpRates.strength (e : OpRates) {ι : Type} : ℕ → TimedOp ι → ℝ
  | _, .prep _ _ => e.prep
  | _, .idle _ => e.idle
  | _, .had _ | _, .cnot _ _ => e.gate
  | _, .meas _ _ => e.project

variable {e : OpRates} {S : Finset (RepeatedReport b m T)}

theorem OpRates.IsValid.strength_nonneg (he : e.IsValid) {ι : Type} (n : ℕ) (op : TimedOp ι) :
    0 ≤ e.strength n op := by
  cases op <;> simp only [OpRates.strength, he.gate_nonneg, he.idle_nonneg, he.project_nonneg,
    he.prep_nonneg]

/-- **The distribution of the fault path.** -/
noncomputable def repeatedNoise (e : OpRates) (S : Finset (RepeatedReport b m T)) :
    Finset ((repeatedCircuit b m T).Mech ⊕ S) → ℝ :=
  (repeatedCircuit b m T).opWeight S e.strength e.misread

theorem isLocalStochastic_repeatedNoise (he : e.IsValid) :
    IsLocalStochastic (repeatedNoise e S)
      ((repeatedCircuit b m T).opRate S e.strength e.misread) := by
  refine (repeatedCircuit b m T).isLocalStochastic_opWeight S he.strength_nonneg he.misread_nonneg
    (fun n op => ?_) fun _ _ _ => he.meas_le
  have := he.misread_nonneg
  have := he.meas_le
  cases op <;> simp only [OpRates.strength, he.gate_le, he.idle_le, he.prep_le]
  linarith

/-- The rate of a line: the sum of the probabilities of the faults that act on it. -/
noncomputable def repeatedRate (e : OpRates) (S : Finset (RepeatedReport b m T))
    (l : Sym2 (ℤ × ℤ × ℤ)) : ℝ :=
  linkRate (repeatedGraph b m T S).lab ((repeatedCircuit b m T).opRate S e.strength e.misread) l

/-- The rate of a line is the sum of the rates of the Pauli errors and of the wrong reports. -/
theorem repeatedRate_eq_add (l : Sym2 (ℤ × ℤ × ℤ)) : repeatedRate e S l =
    linkRate (fun μ => ((repeatedCircuit b m T).wire (fun _ _ => b) μ).bind fun w =>
        wireLink b T w.1 (w.2.role b))
      (fun μ => (repeatedCircuit b m T).opRate S e.strength e.misread (.inl μ)) l +
    ∑ s : S with repeatedLab S (.inr s) = some l,
      (repeatedCircuit b m T).opRate S e.strength e.misread (.inr s) := by
  unfold repeatedRate linkRate
  rw [sum_filter, Fintype.sum_sum_type, ← sum_filter, ← sum_filter]
  rfl

/-- The rate of the Pauli errors on a line is at most the rate of the line. -/
theorem linkRate_wire_le_repeatedRate (he : e.IsValid) (l : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (fun μ => ((repeatedCircuit b m T).wire (fun _ _ => b) μ).bind fun w =>
        wireLink b T w.1 (w.2.role b))
      (fun μ => (repeatedCircuit b m T).opRate S e.strength e.misread (.inl μ)) l ≤
    repeatedRate e S l := by
  rw [repeatedRate_eq_add]
  exact le_add_of_nonneg_right (sum_nonneg fun s _ =>
    opRate_nonneg _ _ he.strength_nonneg he.misread_nonneg _)

/-! ### The rates of the wires -/

/-- A bound, in units of `1/15`, for the rate of the errors right after step `n`, on the qubit with
a given role. -/
noncomputable def lateRate (e : OpRates) (b : CheckBasis) (n : ℕ) : Qubit m 0 → ℝ
  | .h X Y => if n = 0 then 15 * e.prep
      else if n % 8 = 5 - lag b then (if Y.val = m then 10 * e.idle else 4 * e.gate)
      else if n % 8 = lag b then (if X.val = m then 10 * e.idle else 4 * e.gate)
      else if n % 8 = 7 - lag b then (if X.val = 0 then 10 * e.idle else 4 * e.gate)
      else if n % 8 = 2 + lag b then (if Y.val = 0 then 10 * e.idle else 4 * e.gate)
      else if n % 8 = 7 then 10 * e.idle else 0
  | .v _ _ => if n = 0 then 15 * e.prep else if 2 ≤ n % 8 ∧ n % 8 ≤ 5 then 4 * e.gate
      else if n % 8 = 7 then 10 * e.idle else 0
  | .za _ _ Y => if n = 0 then 15 * e.prep
      else if n % 8 = 5 - lag b then (if Y.val = 0 then 10 * e.idle else 4 * e.gate)
      else if n % 8 = 2 + lag b then (if Y.val = m then 10 * e.idle else 4 * e.gate)
      else if n % 8 = lag b ∨ n % 8 = 7 - lag b then 4 * e.gate else 0
  | .xa _ X _ => if n = 0 then 15 * e.prep
      else if n % 8 = lag b then (if X.val = 0 then 10 * e.idle else 4 * e.gate)
      else if n % 8 = 7 - lag b then (if X.val = m then 10 * e.idle else 4 * e.gate)
      else if n % 8 = 5 - lag b ∨ n % 8 = 2 + lag b then 4 * e.gate else 0

/-- A bound, in units of `1/15`, for the rate of the errors right before step `n`, on the qubit with
a given role. -/
noncomputable def earlyRate (e : OpRates) (b : CheckBasis) (T n : ℕ) : Qubit m 0 → ℝ
  | .h _ _ => if n = 8 * T + 7 then 15 * e.project
      else if n % 8 = lag b ∨ n % 8 = 7 - lag b then 4 * e.gate else 0
  | .v _ _ => if n = 8 * T + 7 then 15 * e.project
      else if n % 8 = 5 - lag b ∨ n % 8 = 2 + lag b then 4 * e.gate else 0
  | .za _ _ _ => if n % 8 = 7 then 15 * e.project else 0
  | .xa _ _ _ => if n % 8 = 7 then 15 * e.project
      else if 2 ≤ n % 8 ∧ n % 8 ≤ 5 then 4 * e.gate else 0

theorem lateRate_nonneg (he : e.IsValid) (n : ℕ) (q : Qubit m 0) : 0 ≤ lateRate e b n q := by
  have := he.gate_nonneg
  have := he.idle_nonneg
  have := he.prep_nonneg
  cases q <;> simp only [lateRate] <;> split_ifs <;> positivity

theorem earlyRate_nonneg (he : e.IsValid) (n : ℕ) (q : Qubit m 0) :
    0 ≤ earlyRate e b T n q := by
  have := he.gate_nonneg
  have := he.project_nonneg
  cases q <;> simp only [earlyRate] <;> split_ifs <;> positivity

theorem strength_mul_rateAfter_le (he : e.IsValid) {q : Qubit m 0} {op : TimedOp (Qubit m 0)}
    (hop : RepeatedOp b T n op) (hq : q ∈ op.support) :
    e.strength n op * op.rateAfter (fun _ => b) q ≤ lateRate e b n (q.role b) / 15 := by
  have hX : lag .X = 2 := rfl
  have hZ : lag .Z = 3 := rfl
  have hg := he.gate_nonneg
  have hi := he.idle_nonneg
  have hp := he.prep_nonneg
  have key : ∀ {x y k : ℝ}, 0 ≤ x → y ≤ k / 15 → k * x ≤ lateRate e b n (q.role b) →
      x * y ≤ lateRate e b n (q.role b) / 15 := by
    intro x y k hx hy h
    have := mul_le_mul_of_nonneg_left hy hx
    linarith
  cases op with
  | prep b' q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 15) hp (by simp only [TimedOp.rateAfter]; split_ifs <;> norm_num) (le_of_eq ?_)
    cases b <;> cases q <;> simp only [Qubit.role, Qubit.transpose, lateRate, hop.2,
      ite_true, OpRates.strength]
  | idle q' =>
    obtain rfl := mem_singleton.1 hq
    refine key (k := 10) hi (by simp [TimedOp.rateAfter]; norm_num) (le_of_eq ?_)
    cases b <;> cases q <;> simp only [RepeatedOp, RepeatedWaits] at hop <;>
      simp only [lateRate, Qubit.role, Qubit.transpose] <;> split_ifs <;>
      first | rfl | (exfalso; omega)
  | had q' => exact hop.elim
  | meas b' q' =>
    simp only [TimedOp.rateAfter, mul_zero]
    exact div_nonneg (lateRate_nonneg he _ _) (by norm_num)
  | cnot c t =>
    refine key (k := 4) hg ?_ (le_of_eq ?_)
    · simp only [TimedOp.rateAfter]
      split_ifs <;> norm_num
    · simp only [RepeatedOp] at hop
      rcases (by simpa [TimedOp.support] using hq : q = c ∨ q = t) with rfl | rfl
      · cases b <;> cases q <;> cases t <;> simp only [HasCNOT] at hop <;>
          simp only [lateRate, Qubit.role, Qubit.transpose] <;> split_ifs <;>
          first | rfl | (exfalso; omega)
      · cases b <;> cases q <;> cases c <;> simp only [HasCNOT] at hop <;>
          simp only [lateRate, Qubit.role, Qubit.transpose] <;> split_ifs <;>
          first | rfl | (exfalso; omega)

theorem strength_mul_rateBefore_le (he : e.IsValid) {q : Qubit m 0} {op : TimedOp (Qubit m 0)}
    (hop : RepeatedOp b T n op) (hq : q ∈ op.support) :
    e.strength n op * op.rateBefore (fun _ => b) (fun _ => b) q ≤
      earlyRate e b T n (q.role b) / 15 := by
  have hX : lag .X = 2 := rfl
  have hZ : lag .Z = 3 := rfl
  have h0 := div_nonneg (earlyRate_nonneg (b := b) (T := T) he n (q.role b))
    (by norm_num : (0 : ℝ) ≤ 15)
  cases op with
  | meas b' q' =>
    obtain rfl := mem_singleton.1 hq
    have h1 : earlyRate e b T n (q.role b) = 15 * e.project := by
      have hn := hop.2
      cases b <;> cases q <;> simp only [IsRead] at hn <;>
        simp only [earlyRate, Qubit.role, Qubit.transpose] <;> exact ite_eq_left hn
    rw [h1, mul_div_cancel_left₀ _ (by norm_num)]
    simp only [TimedOp.rateBefore, OpRates.strength]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]; exact he.project_nonneg
  | cnot c t =>
    simp only [TimedOp.rateBefore, OpRates.strength]
    split_ifs with hb hc hc
    · subst hb hc
      have h4 : earlyRate e .Z T n (q.role .Z) = 4 * e.gate := by
        simp only [RepeatedOp] at hop
        cases q <;> cases t <;> simp only [HasCNOT] at hop <;>
          simp only [earlyRate, Qubit.role] <;> split_ifs <;> first | rfl | (exfalso; omega)
      rw [h4]
      linarith
    · rw [mul_zero]; exact h0
    · subst hc
      obtain rfl : b = .X := by cases b <;> simp_all
      have h4 : earlyRate e .X T n (q.role .X) = 4 * e.gate := by
        simp only [RepeatedOp] at hop
        cases c <;> cases q <;> simp only [HasCNOT] at hop <;>
          simp only [earlyRate, Qubit.role, Qubit.transpose] <;> split_ifs <;>
          first | rfl | (exfalso; omega)
      rw [h4]
      linarith
    · rw [mul_zero]; exact h0
  | _ => simpa only [TimedOp.rateBefore, mul_zero] using h0

/-- The rate of a wire at the start of step `n + 1`. -/
theorem repeated_wireRate_succ_le (he : e.IsValid) (n : ℕ) (q : Qubit m 0) :
    linkRate ((repeatedCircuit b m T).wire fun _ _ => b)
      (fun μ => (repeatedCircuit b m T).opRate S e.strength e.misread (.inl μ)) (n + 1, q) ≤
        (lateRate e b n (q.role b) + earlyRate e b T (n + 1) (q.role b)) / 15 := by
  refine (linkRate_wire_op_le _ S _ _ (div_nonneg (lateRate_nonneg he n _) (by norm_num))
    (div_nonneg (earlyRate_nonneg he (n + 1) _) (by norm_num)) (fun k hk op hop hq => ?_)
    fun op hop hq => ?_).trans_eq (add_div _ _ _).symm
  · obtain rfl : n = k := by omega
    exact strength_mul_rateAfter_le he (mem_repeatedCircuit_ops.1 hop) hq
  · exact strength_mul_rateBefore_le he (mem_repeatedCircuit_ops.1 hop) hq

/-- The wires at the start of the circuit have no errors. -/
theorem repeated_wireRate_zero_le (he : e.IsValid) (q : Qubit m 0) :
    linkRate ((repeatedCircuit b m T).wire fun _ _ => b)
      (fun μ => (repeatedCircuit b m T).opRate S e.strength e.misread (.inl μ)) (0, q) ≤ 0 := by
  refine (linkRate_wire_op_le _ S _ _ (a := 0) (b := earlyRate e b T 0 (q.role b) / 15) le_rfl
    (div_nonneg (earlyRate_nonneg he 0 (q.role b)) (by norm_num)) (fun k hk => by omega)
    fun op hop hq => strength_mul_rateBefore_le he (mem_repeatedCircuit_ops.1 hop) hq).trans_eq ?_
  have : earlyRate e b T 0 (q.role b) = 0 := by
    generalize q.role b = q
    cases b <;> cases q <;> simp [earlyRate, lag]
  simp [this]

/-! ### Tables -/

/-- Two measurements with the same line are equal. -/
theorem reportLink_injective {n n' : ℕ} (hn : n < 8 * T + 8) (hn' : n' < 8 * T + 8)
    {q q' : Qubit m 0} (hq : IsRead T n q) (hq' : IsRead T n' q') {l : Sym2 (ℤ × ℤ × ℤ)}
    (h : reportLink b T n q = some l) (h' : reportLink b T n' q' = some l) : n = n' ∧ q = q' := by
  have hl := lag_mem b
  cases q <;> cases q' <;> simp only [IsRead] at hq hq' <;>
    simp only [reportLink, link_h_eq_some, link_v_eq_some, Option.some.injEq,
      reduceCtorEq] at h h' <;>
    (first | subst h | obtain ⟨-, rfl⟩ := h) <;>
    simp only [Sym2.eq_iff, Prod.mk.injEq] at h' <;>
    simp only [Qubit.h.injEq, Qubit.v.injEq, Qubit.za.injEq, reduceCtorEq, and_false,
      Fin.ext_iff] <;> omega

/-- Names for the wires of a line near the time `t`. Steps count from the start of round `t` minus
three for data qubits and from the start of the round for ancillas with the role `za`; the wires of
an ancilla with the role `xa` start at `8`. -/
def repeatedName (t : ℤ) : ℕ × Qubit m 0 → ℕ
  | (n, .h _ _) | (n, .v _ _) => (n + 3 - 8 * t).toNat
  | (n, .za _ _ _) => n % 8
  | (n, .xa _ _ _) => 8 + (n % 8 - 3)

/-- **Rates from a table.** If the wires of a line have different names, then its rate is at most
the sum of the bounds for the named wires and of the probability of a wrong report. -/
theorem repeatedRate_le_of_table (he : e.IsValid) {l : Sym2 (ℤ × ℤ × ℤ)} (t : ℤ) (tab : ℕ → ℝ)
    (K : ℕ) {M : ℝ} (hM : 0 ≤ M) (htab : ∀ k < K, 0 ≤ tab k)
    (hinj : ∀ w w' : ℕ × Qubit m 0, w.1 < 8 * T + 8 → w'.1 < 8 * T + 8 →
      link b w.1 (fresh T w.1 w.2) = some l → link b w'.1 (fresh T w'.1 w'.2) = some l →
      repeatedName t w = repeatedName t w' → w = w')
    (hle : ∀ n (q : Qubit m 0), n + 1 < 8 * T + 8 → link b (n + 1) (fresh T (n + 1) q) = some l →
      repeatedName t (n + 1, q) < K ∧
        lateRate e b n q + earlyRate e b T (n + 1) q ≤ tab (repeatedName t (n + 1, q)))
    (hrep : ∀ n (q : Qubit m 0), n < 8 * T + 8 → IsRead T n q → reportLink b T n q = some l →
      e.misread ≤ M) :
    repeatedRate e S l ≤ (∑ k ∈ range K, tab k) / 15 + M := by
  rw [repeatedRate_eq_add]
  refine add_le_add ?_ ?_
  · rw [sum_div]
    refine linkRate_bind_le (fun μ => (repeatedCircuit b m T).opRate_nonneg S he.strength_nonneg
        he.misread_nonneg _)
      (fun w => repeatedName t (w.1, w.2.role b)) (range K) (fun k => tab k / 15)
      (fun k hk => div_nonneg (htab k (mem_range.1 hk)) (by norm_num)) ?_ ?_
    · rintro ⟨n, q⟩ ⟨n', q'⟩ hw hw' hφ
      obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hw
      obtain ⟨h1', h2'⟩ := Option.ite_none_right_eq_some.1 hw'
      have h3 := hinj (n, q.role b) (n', q'.role b) h1 h1' h2 h2' hφ
      simp only [Prod.mk.injEq] at h3 ⊢
      exact ⟨h3.1, by rw [← Qubit.role_role b q, h3.2, Qubit.role_role]⟩
    · rintro ⟨n, q⟩ hw
      obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hw
      obtain rfl | ⟨k, rfl⟩ : n = 0 ∨ ∃ k, n = k + 1 := by cases n <;> simp
      · exact Or.inl (repeated_wireRate_zero_le he q)
      obtain ⟨h3, h4⟩ := hle k _ h1 h2
      exact Or.inr ⟨mem_range.2 h3, (repeated_wireRate_succ_le he k q).trans
        (div_le_div_of_nonneg_right h4 (by norm_num))⟩
  · have hs : ∀ s : S, repeatedLab S (.inr s) = some l →
        s.val.2.1 = checkBasis b s.val.2.2 ∧ IsRead T s.val.1 (s.val.2.2.role b) ∧
          reportLink b T s.val.1 (s.val.2.2.role b) = some l := by
      intro s hs
      obtain ⟨h1, h2⟩ := Option.ite_none_right_eq_some.1 hs
      obtain ⟨h3, h4⟩ := mem_repeatedCircuit_ops.1 h1
      exact ⟨h3, isRead_role.2 h4, h2⟩
    by_cases hex : ∃ s : S, repeatedLab S (.inr s) = some l
    · obtain ⟨s, hs0⟩ := hex
      have h1 : (univ.filter fun s' : S => repeatedLab S (.inr s') = some l) = {s} := by
        ext s'
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ hs0⟩
        obtain ⟨a1, a2, a3⟩ := hs s hs0
        obtain ⟨b1, b2, b3⟩ := hs s' h
        obtain ⟨c1, c2⟩ := reportLink_injective s'.val.1.isLt s.val.1.isLt b2 a2 b3 a3
        have c3 : s'.val.2.2 = s.val.2.2 := by
          rw [← Qubit.role_role b s'.val.2.2, c2, Qubit.role_role]
        exact Subtype.ext (Prod.ext (Fin.ext c1) (Prod.ext (by rw [b1, a1, c3]) c3))
      rw [h1, sum_singleton]
      obtain ⟨-, a2, a3⟩ := hs s hs0
      have h2 := hrep _ _ s.val.1.isLt a2 a3
      simp only [opRate, Sum.elim_inr]
      split_ifs
      · exact h2
      · exact hM
    · push Not at hex
      rw [filter_false_of_mem fun s _ => hex s, sum_empty]
      exact hM

end FowlerCircuit
