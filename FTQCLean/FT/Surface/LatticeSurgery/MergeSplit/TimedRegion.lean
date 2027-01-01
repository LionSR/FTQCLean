/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Heisenberg

/-!
# Regions of circuits that measure a qubit several times

In `Heisenberg.lean` a parity of the outcomes is a set of measured qubits, so every qubit has one
coefficient for all its measurements. Here the coefficient depends on the time of the measurement.
So a qubit can be measured, used again, and measured again.

* `FlatCircuit.lenMask`: a parity in which the coefficient of a measurement depends on the number of
  instructions after it.
* `TimedCircuit.lenStepMask`: a parity in which it depends on the step of a timed circuit.
* `TimedCircuit.IsRegionV`: the regions, with an operator at the end.
* `TimedCircuit.IsRegionV.toMatrix_mul_noisyKraus`: an operator at the end of a timed circuit with
  faults moves to the start.
-/

open Matrix Finset QuantumCircuit FTQCLean.Semantics

namespace FlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A parity of the outcomes** in which the coefficient of a measurement depends on the number of
instructions after it. -/
def lenMask (u : ℕ → Q → F2) : (c : FlatCircuit Q) → Fin (numMeas c) → F2
  | [] => fun _ => 0
  | .gate _ :: c => lenMask u c
  | .mpp P :: c => fun m => Fin.cases (motive := fun _ : Fin (numMeas c + 1) => F2)
      (u c.length ⬝ᵥ (P.x + P.z)) (lenMask u c) m

/-- A parity `u` of the outcomes with the operator `Λ` at the end **has the region** `r` in the
frame `φ` at the start of `c`. -/
structure HasRegionV (Λ : Pauli Q) (u : ℕ → Q → F2) (c : FlatCircuit Q) (φ : Q → CheckBasis)
    (r : Q → F2) : Prop where
  /-- The operator at the start of the circuit. -/
  backProp : backT Λ c (lenMask u c) = Pauli.framed φ r
  /-- The operator commutes with every measurement. -/
  comm : CommT Λ c (lenMask u c)

variable {Λ : Pauli Q} {u : ℕ → Q → F2} {c : FlatCircuit Q} {φ φ' : Q → CheckBasis} {r r' : Q → F2}

theorem HasRegionV.had (h : HasRegionV Λ u c φ' r) {q : Q} (hq : φ q = φ' q → r q = 0)
    (hφ : ∀ i ≠ q, φ i = φ' i) : HasRegionV Λ u (.gate (.H q) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.hadamard q)⁻¹ P) h.backProp).trans
    (hadamard_inv_framed hq hφ), h.comm⟩

theorem HasRegionV.cnot (h : HasRegionV Λ u c φ r') {a t : Q} (hat : a ≠ t) (hφ : φ a = φ t)
    (ha : r a = r' a + if φ a = .Z then r' t else 0)
    (ht : r t = r' t + if φ a = .Z then 0 else r' a) (hr : ∀ i, i ≠ a → i ≠ t → r i = r' i) :
    HasRegionV Λ u (.gate (.CNOT a t hat) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.cnot a t hat)⁻¹ P) h.backProp).trans
    (cnot_inv_framed hat hφ ha ht hr), h.comm⟩

theorem HasRegionV.mpp (h : HasRegionV Λ u c φ r') {v : Q → F2} (huv : u c.length = v)
    {b : CheckBasis} {q : Q}
    (hq : φ q ≠ b → v q = 0 ∧ r' q = 0) (hrq : r q = r' q + v q) (hr : ∀ i ≠ q, r i = r' i) :
    HasRegionV Λ u (.mpp (b.op q) :: c) φ r := by
  subst huv
  have hu : u c.length ⬝ᵥ ((b.op q).x + (b.op q).z) = u c.length q := by
    cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ]
  refine ⟨?_, ?_, h.comm⟩
  · change (if u c.length ⬝ᵥ ((b.op q).x + (b.op q).z) = 1 then b.op q else 1) *
      backT Λ c (lenMask u c) = _
    rw [h.backProp, hu]
    by_cases hb : φ q = b
    · rcases F2.eq_zero_or_eq_one (u c.length q) with h0 | h0
      · have : r = r' := funext fun i => by
          by_cases hi : i = q
          · rw [hi, hrq, h0, add_zero]
          · exact hr i hi
        simp [h0, this]
      · rw [ite_eq_left h0]
        ext i
        · by_cases hi : i = q
          · subst hi
            cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
              Pauli.framed, hb, hrq, h0, add_comm]
          · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
              Pauli.framed, hi, hr i hi]
        · by_cases hi : i = q
          · subst hi
            cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
              Pauli.framed, hb, hrq, h0, add_comm]
          · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
              Pauli.framed, hi, hr i hi]
        · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
            Pauli.framed, hb]
    · obtain ⟨h0, h1⟩ := hq hb
      have : r = r' := funext fun i => by
        by_cases hi : i = q
        · rw [hi, hrq, h0, add_zero]
        · exact hr i hi
      simp [h0, this]
  · change Symp.form (backT Λ c (lenMask u c)).toSymp (b.op q).toSymp = 0
    rw [h.backProp, Symp.form_apply]
    by_cases hb : φ q = b
    · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, hb, GenPauli.toSymp]
    · have h1 := (hq hb).2
      cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, h1, GenPauli.toSymp]

/-- The sign of the faults is the sum over the times of the faults. -/
theorem signV_eq_sum (Λ : Pauli Q) (u : ℕ → Q → F2) (c : FlatCircuit Q) :
    ∀ F : Fin (c.length + 1) → Pauli Q, signT Λ c F (lenMask u c) =
      ∑ s : Fin (c.length + 1), Symp.form (F s).toSymp
        (backT Λ (c.drop s) (lenMask u (c.drop s))).toSymp := by
  induction c with
  | nil =>
    intro F
    change _ = ∑ s : Fin 1, _
    rw [Fin.sum_univ_one]
    rfl
  | cons instr c ih =>
    intro F
    refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
    cases instr with
    | gate g => exact congrArg _ (ih fun t => F t.succ)
    | mpp P => exact congrArg _ (ih fun t => F t.succ)

/-- The sign of the faults of a fault model is the sum of the signs of the single faults. -/
theorem signV_combinedPauli (Λ : Pauli Q) (u : ℕ → Q → F2) (c : FlatCircuit Q) (M : FaultModel c)
    (E : Finset M.Mech) : signT Λ c (M.combinedPauli E) (lenMask u c) =
      ∑ μ ∈ E, Symp.form (M.pauli μ).toSymp
        (backT Λ (c.drop (M.step μ)) (lenMask u (c.drop (M.step μ)))).toSymp := by
  rw [signV_eq_sum]
  have h2 : ∀ s, Symp.form (M.combinedPauli E s).toSymp
      (backT Λ (c.drop s) (lenMask u (c.drop s))).toSymp =
      ∑ μ ∈ E, if M.step μ = s then Symp.form (M.pauli μ).toSymp
        (backT Λ (c.drop s) (lenMask u (c.drop s))).toSymp else 0 := by
    intro s
    rw [FaultModel.combinedPauli, GenPauli.toSymp_ofSymp, map_sum, LinearMap.sum_apply, sum_filter]
  simp only [h2]
  rw [sum_comm]
  exact sum_congr rfl fun μ _ => by rw [sum_ite_eq, ite_eq_left (mem_univ _)]

end FlatCircuit

section Region

open FlatCircuit

variable {ι : Type} [DecidableEq ι] [Fintype ι] {Λ : Pauli ι}

/-- The pull-back through one operation, with an operator at the end. -/
theorem TimedOp.Pull.hasRegionV {u : ℕ → ι → F2} {v : ι → F2} {φ φ' : ι → CheckBasis}
    {r r' : ι → F2}
    {op : TimedOp ι} (h : op.Pull v φ φ' r r') (hne : ∀ c t, op = .cnot c t → c ≠ t)
    (hout : ∀ q ∉ op.support, φ q = φ' q ∧ r q = r' q) {c : FlatCircuit ι}
    (huv : ∀ l, c.length ≤ l → l < (op.instrs ++ c).length → u l = v)
    (hc : HasRegionV Λ u c φ' r') : HasRegionV Λ u (op.instrs ++ c) φ r := by
  have hsame : ∀ q, (φ q = φ' q ∧ r q = r' q) → (∀ i ≠ q, φ i = φ' i ∧ r i = r' i) →
      φ = φ' ∧ r = r' := fun q hq h => by
    constructor <;> funext i <;> by_cases hi : i = q
    · exact hi ▸ hq.1
    · exact (h i hi).1
    · exact hi ▸ hq.2
    · exact (h i hi).2
  cases op with
  | prep b q | idle q =>
    obtain ⟨rfl, rfl⟩ := hsame q h fun i hi => hout i (by simpa [support] using hi)
    exact hc
  | had q =>
    have hr : r = r' := funext fun i => by
      by_cases hi : i = q
      · exact hi ▸ h.2
      · exact (hout i (by simpa [support] using hi)).2
    subst hr
    exact hc.had h.1 fun i hi => (hout i (by simpa [support] using hi)).1
  | cnot a t =>
    have hat := hne a t rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hφ : φ = φ' := funext fun i => by
      by_cases hi : i = a
      · exact hi ▸ h1
      by_cases hi' : i = t
      · exact hi' ▸ h2
      exact (hout i (by simp [support, hi, hi'])).1
    subst hφ
    simp only [instrs, hat, ne_eq, not_false_eq_true, dite_true]
    exact hc.cnot hat h3 h4 h5 fun i hi hi' => (hout i (by simp [support, hi, hi'])).2
  | meas b q =>
    obtain ⟨h1, h2, h3⟩ := h
    have hφ : φ = φ' := funext fun i => by
      by_cases hi : i = q
      · exact hi ▸ h1
      · exact (hout i (by simpa [support] using hi)).1
    subst hφ
    exact hc.mpp (huv _ le_rfl (by simp [TimedOp.instrs])) h3 h2 fun i hi =>
    (hout i (by simpa [support] using hi)).2

open Classical in
/-- The pull-back through a list of operations on disjoint qubits, with an operator at the end. -/
theorem FlatCircuit.HasRegionV.flatMap_instrs {u : ℕ → ι → F2} {v : ι → F2}
    {φ φ' : ι → CheckBasis} {r r' : ι → F2}
    {l : List (TimedOp ι)} (hl : l.Nodup)
    (hdis : ∀ op ∈ l, ∀ op' ∈ l, op ≠ op' → Disjoint op.support op'.support)
    (hne : ∀ c t, .cnot c t ∈ l → c ≠ t) (h : ∀ op ∈ l, op.Pull v φ φ' r r')
    {c : FlatCircuit ι}
    (huv : ∀ l', c.length ≤ l' → l' < (l.flatMap TimedOp.instrs ++ c).length → u l' = v)
    (hc : HasRegionV Λ u c φ' r') :
    HasRegionV Λ u (l.flatMap TimedOp.instrs ++ c)
      (fun q => if ∃ op ∈ l, q ∈ op.support then φ q else φ' q)
      (fun q => if ∃ op ∈ l, q ∈ op.support then r q else r' q) := by
  induction l with
  | nil => simpa using hc
  | cons op l ih =>
    obtain ⟨hop, hl⟩ := List.nodup_cons.1 hl
    have h1 := ih hl (fun a ha b hb => hdis a (by simp [ha]) b (by simp [hb]))
      (fun c t h => hne c t (by simp [h])) (fun op h' => h op (by simp [h']))
      fun l' h1 h2 => huv l' h1 (by
        simp only [List.flatMap_cons, List.length_append] at h2 ⊢
        omega)
    have hout : ∀ q ∈ op.support, ¬ ∃ op' ∈ l, q ∈ op'.support := by
      rintro q hq ⟨op', hop', hq'⟩
      exact disjoint_left.1 (hdis op (by simp) op' (by simp [hop'])
        fun h => hop (h ▸ hop')) hq hq'
    rw [List.flatMap_cons, List.append_assoc]
    refine TimedOp.Pull.hasRegionV ((h op (by simp)).congr fun q hq => ?_)
      (fun a t h => hne a t (by simp [h])) (fun q hq => ?_)
      (fun l' h2 h3 => huv l' (by simp only [List.length_append] at h2; omega)
        (by simpa only [List.flatMap_cons, List.append_assoc] using h3)) h1
    · have h2 : ∃ op' ∈ op :: l, q ∈ op'.support := ⟨op, by simp, hq⟩
      simp only [ite_eq_left h2, ite_eq_right (hout q hq), and_self]
    · simp only [List.mem_cons, exists_eq_or_imp, hq, false_or, and_self]

namespace TimedCircuit

variable {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis} {u : ℕ → ι → F2} {R : ℕ → ι → F2}

variable (C) in
/-- **A family of regions with an operator at the end**: as `TimedCircuit.IsRegion`, but the region
`R C.N` at the end need not be empty. -/
structure IsRegionV (φ : ℕ → ι → CheckBasis) (u : ℕ → ι → F2) (R : ℕ → ι → F2) : Prop where
  /-- The pull-back through an operation. -/
  pull : ∀ n < C.N, ∀ op ∈ C.ops n, op.Pull (u n) (φ n) (φ (n + 1)) (R n) (R (n + 1))
  /-- Nothing changes on a qubit without operation. -/
  stay : ∀ n < C.N, ∀ q, (∀ op ∈ C.ops n, q ∉ op.support) →
    φ n q = φ (n + 1) q ∧ R n q = R (n + 1) q

omit [Fintype ι] in
variable (C) in
theorem length_tail_anti {n k : ℕ} (h : n ≤ k) : (C.tail k).length ≤ (C.tail n).length := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine le_trans ?_ ih
    by_cases hk : k < C.N
    · rw [C.tail_of_lt hk, List.length_append]
      exact Nat.le_add_left _ _
    · rw [C.tail_of_le (by omega : C.N ≤ k + 1)]
      exact Nat.zero_le _

variable (C) in
/-- The coefficients of the steps, as a function of the number of instructions that follow. -/
noncomputable def lenStep (u : ℕ → ι → F2) (l : ℕ) : ι → F2 :=
  u (sInf {n | (C.tail (n + 1)).length ≤ l})

variable (C) in
/-- **A parity of the outcomes** in which the coefficient of a measurement depends on its step. -/
noncomputable def lenStepMask (u : ℕ → ι → F2) : Fin C.flat.numMeas → F2 :=
  lenMask (C.lenStep u) C.flat

omit [Fintype ι] in
variable (C) in
theorem lenStep_eq (u : ℕ → ι → F2) {n : ℕ} (hn : n < C.N) (l : ℕ)
    (h1 : (C.tail (n + 1)).length ≤ l)
    (h2 : l < ((C.ops n).toList.flatMap TimedOp.instrs ++ C.tail (n + 1)).length) :
    C.lenStep u l = u n := by
  rw [← C.tail_of_lt hn] at h2
  refine congrArg u (le_antisymm (Nat.sInf_le h1) ?_)
  by_contra h3
  have h4 := Nat.sInf_mem (s := {n | (C.tail (n + 1)).length ≤ l}) ⟨n, h1⟩
  have h5 := C.length_tail_anti (Nat.succ_le_of_lt (not_le.1 h3))
  have h6 : (C.tail (sInf {n | (C.tail (n + 1)).length ≤ l} + 1)).length ≤ l := h4
  exact absurd (h5.trans h6) (not_le.2 h2)

/-- **The region at the start of step `n`** is `R n`. -/
theorem IsRegionV.hasRegionV_tail (h : C.IsRegionV φ u R) {n : ℕ} (hn : n ≤ C.N) :
    HasRegionV (Pauli.framed (φ C.N) (R C.N)) (C.lenStep u) (C.tail n) (φ n) (R n) := by
  classical
  induction hn using Nat.decreasingInduction with
  | self => rw [C.tail_of_le le_rfl]; exact ⟨rfl, trivial⟩
  | of_succ n hn ih =>
    have h1 := ih.flatMap_instrs (C.ops n).nodup_toList
      (fun a ha b hb => C.disjoint n a (mem_toList.1 ha) b (mem_toList.1 hb))
      (fun c t h => C.cnot_ne n c t (mem_toList.1 h))
      (fun op hop => h.pull n hn op (mem_toList.1 hop)) (C.lenStep_eq u hn)
    rw [C.tail_of_lt hn]
    convert h1 using 1 <;> funext q <;> split_ifs with hq
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).1
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).2

/-- **An operator at the end of a timed circuit with faults moves to the start**: the sign is the
parity of the outcomes plus the signs of the faults. -/
theorem IsRegionV.toMatrix_mul_noisyKraus (h : C.IsRegionV φ u R) (E : Finset C.Mech)
    (p : C.Branch E) :
    Pauli.toMatrix (Pauli.framed (φ C.N) (R C.N)) * C.noisyKraus E p =
      (-1 : ℂ) ^ (C.lenStepMask u ⬝ᵥ C.outcomes E p + ∑ μ ∈ E, C.faultSign φ R μ).val •
        (C.noisyKraus E p * Pauli.toMatrix (Pauli.framed (φ 0) (R 0))) := by
  have h0 : HasRegionV (Pauli.framed (φ C.N) (R C.N)) (C.lenStep u) C.flat (φ 0) (R 0) :=
    h.hasRegionV_tail (Nat.zero_le _)
  have h1 := toMatrix_mul_faultedKraus (Pauli.framed (φ C.N) (R C.N)) C.flat C.measHermitian_flat
    (C.faultModel.combinedPauli E) h0.comm p
  rw [h0.backProp] at h1
  have hsign : signT (Pauli.framed (φ C.N) (R C.N)) C.flat (C.faultModel.combinedPauli E)
      (C.lenStepMask u) = ∑ μ ∈ E, C.faultSign φ R μ := by
    refine (signV_combinedPauli _ _ C.flat C.faultModel E).trans (sum_congr rfl fun μ _ => ?_)
    have hdrop : ∀ c : FlatCircuit ι, c = C.tail (C.faultStep μ) →
        backT (Pauli.framed (φ C.N) (R C.N)) c (lenMask (C.lenStep u) c) =
          Pauli.framed (φ (C.faultStep μ)) (R (C.faultStep μ)) := by
      rintro c rfl
      exact (h.hasRegionV_tail (C.faultStep_le μ)).backProp
    refine (congrArg (fun P : Pauli ι => Symp.form (C.faultModel.pauli μ).toSymp P.toSymp)
      (hdrop _ (C.drop_pos (C.faultStep_le μ)))).trans ?_
    exact Pauli.form_toSymp_framed _ _ _
  exact h1.trans (congrArg (fun x : F2 => (-1 : ℂ) ^ (_ + x).val • _) hsign)

end TimedCircuit

end Region
