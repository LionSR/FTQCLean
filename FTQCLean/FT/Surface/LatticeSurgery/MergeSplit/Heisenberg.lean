/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.TimedDepolarizing

/-!
# Operators at the end of a circuit with faults

A Pauli operator `Λ` at the end of a circuit, together with a parity of the measured outcomes, is
moved to the start of the circuit. This generalizes the detecting regions of `CheckRegion.lean` and
`Timed.lean`, which are empty at the end.

* `FlatCircuit.backT`, `FlatCircuit.CommT`: the operator at the start, and the condition that it
  commutes with all measurements on the way.
* `FlatCircuit.toMatrix_mul_faultedKraus`: **for every Kraus operator `K` of the circuit with Pauli
  faults, `Λ K = ± K B`**, where `B` is the operator at the start, and the sign is the parity of the
  outcomes times a sign for every fault that anticommutes with the operator at its time.
* `FlatCircuit.HasRegionT`, `TimedCircuit.IsRegionT`: the regions with an operator at the end.
* `TimedCircuit.toMatrix_mul_noisyKraus`: the statement for the fault model of a timed circuit.
-/

open Matrix Finset QuantumCircuit FTQCLean.Semantics

namespace FlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The operator at the start of the circuit for the parity `w` of the outcomes and the operator `Λ`
at the end. -/
def backT (Λ : Pauli Q) : (c : FlatCircuit Q) → (Fin (numMeas c) → F2) → Pauli Q
  | [], _ => Λ
  | .gate g :: c, w => g.toPauliAut⁻¹ (backT Λ c w)
  | .mpp P :: c, w =>
      (if w (0 : Fin (numMeas c + 1)) = 1 then P else 1) *
        backT Λ c (fun m : Fin (numMeas c) => w m.succ)

/-- Every measurement commutes with the operator that follows it. -/
def CommT (Λ : Pauli Q) : (c : FlatCircuit Q) → (Fin (numMeas c) → F2) → Prop
  | [], _ => True
  | .gate _ :: c, w => CommT Λ c w
  | .mpp P :: c, w =>
      Symp.form (backT Λ c (fun m : Fin (numMeas c) => w m.succ)).toSymp P.toSymp = 0 ∧
        CommT Λ c (fun m : Fin (numMeas c) => w m.succ)

/-- The sign, as a bit, of the faults that anticommute with the operator at their time. -/
def signT (Λ : Pauli Q) : (c : FlatCircuit Q) → (Fin (c.length + 1) → Pauli Q) →
    (Fin (numMeas c) → F2) → F2
  | [], F, _ => Symp.form (F 0).toSymp Λ.toSymp
  | .gate g :: c, F, w => Symp.form (F 0).toSymp (backT Λ (.gate g :: c) w).toSymp +
      signT Λ c (fun t => F t.succ) w
  | .mpp P :: c, F, w => Symp.form (F 0).toSymp (backT Λ (.mpp P :: c) w).toSymp +
      signT Λ c (fun t => F t.succ) (fun m : Fin (numMeas c) => w m.succ)

/-- The Kraus operator of the circuit with the Pauli faults `F`. -/
noncomputable def faultedKraus (c : FlatCircuit Q) (F : Fin (c.length + 1) → Pauli Q)
    (p : (toFaultedQICCircuit c F).Index) : Matrix (Q → F2) (Q → F2) ℂ :=
  (toFaultedQICCircuit c F).kraus StabGate.ev p

theorem toMatrix_mul_comm_sign (A F : Pauli Q) : Pauli.toMatrix A * Pauli.toMatrix F =
    (-1 : ℂ) ^ (Symp.form F.toSymp A.toSymp).val • (Pauli.toMatrix F * Pauli.toMatrix A) := by
  rcases F2.eq_zero_or_eq_one (Symp.form F.toSymp A.toSymp) with h | h
  · rw [h, ZMod.val_zero, pow_zero, one_smul]
    exact ((Pauli.commute_iff.2 h).map Pauli.toMatrix).eq.symm
  · rw [h, show (1 : F2).val = 1 from rfl, pow_one, neg_one_smul,
      Pauli.toMatrix_mul_eq_neg_iff.2 h, neg_neg]

theorem faultedKraus_nil (F : Fin 1 → Pauli Q)
    (p : (toFaultedQICCircuit ([] : FlatCircuit Q) F).Index) :
    faultedKraus ([] : FlatCircuit Q) F p = Pauli.toMatrix (F 0) := by
  rcases p with ⟨i, q⟩
  change (1 : Matrix (Q → F2) (Q → F2) ℂ) *
    (StabGate.cliffLayer (.pauli (F 0))).kraus StabGate.ev i = _
  rw [Matrix.one_mul, StabGate.kraus_cliffLayer]
  rfl

theorem faultedKraus_gate (g : CliffordGate Q) (c : FlatCircuit Q)
    (F : Fin ((CircuitInstr.gate g :: c).length + 1) → Pauli Q)
    (p : (toFaultedQICCircuit (CircuitInstr.gate g :: c) F).Index) :
    faultedKraus (CircuitInstr.gate g :: c) F p =
      faultedKraus c (fun t => F t.succ) p.2.2 * g.toMatrix * Pauli.toMatrix (F 0) := by
  rcases p with ⟨i, j, q⟩
  change ((toFaultedQICCircuit c (fun t => F t.succ)).kraus StabGate.ev q *
      (StabGate.cliffLayer g).kraus StabGate.ev j) *
      (StabGate.cliffLayer (.pauli (F 0))).kraus StabGate.ev i = _
  rw [StabGate.kraus_cliffLayer, StabGate.kraus_cliffLayer]
  rfl

theorem faultedKraus_mpp (P : Pauli Q) (c : FlatCircuit Q)
    (F : Fin ((CircuitInstr.mpp P :: c).length + 1) → Pauli Q)
    (p : (toFaultedQICCircuit (CircuitInstr.mpp P :: c) F).Index) :
    faultedKraus (CircuitInstr.mpp P :: c) F p = faultedKraus c (fun t => F t.succ) p.2.2 *
      Pauli.measProj P (StabGate.mppOutcome P p.2.1) * Pauli.toMatrix (F 0) := by
  rcases p with ⟨i, j, q⟩
  change ((toFaultedQICCircuit c (fun t => F t.succ)).kraus StabGate.ev q *
      (StabGate.mppLayer P).kraus StabGate.ev j) *
      (StabGate.cliffLayer (.pauli (F 0))).kraus StabGate.ev i = _
  rw [StabGate.kraus_mppLayer, StabGate.kraus_cliffLayer]
  rfl

omit [DecidableEq Q] in
/-- Moving an operator through three factors. -/
theorem move_three {n : Type*} [Fintype n] {L K G F B B' : Matrix n n ℂ} {a b c : F2}
    (h1 : L * K = (-1 : ℂ) ^ a.val • (K * B')) (h2 : B' * G = (-1 : ℂ) ^ b.val • (G * B))
    (h3 : B * F = (-1 : ℂ) ^ c.val • (F * B)) :
    L * (K * G * F) = (-1 : ℂ) ^ (a + b + c).val • (K * G * F * B) := by
  calc L * (K * G * F) = (L * K) * G * F := by simp only [Matrix.mul_assoc]
    _ = (-1 : ℂ) ^ a.val • (K * (B' * G) * F) := by
        rw [h1]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((-1 : ℂ) ^ a.val * (-1) ^ b.val) • (K * G * (B * F)) := by
        rw [h2]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, smul_smul]
    _ = _ := by
        rw [h3, F2.neg_one_pow_val_add, F2.neg_one_pow_val_add]
        simp only [Matrix.mul_smul, Matrix.mul_assoc, smul_smul]

/-- **An operator at the end of a circuit with faults moves to the start.** -/
theorem toMatrix_mul_faultedKraus (Λ : Pauli Q) (c : FlatCircuit Q) (hc : MeasHermitian c)
    (F : Fin (c.length + 1) → Pauli Q) {w : Fin (numMeas c) → F2} (hw : CommT Λ c w)
    (p : (toFaultedQICCircuit c F).Index) :
    Pauli.toMatrix Λ * faultedKraus c F p =
      (-1 : ℂ) ^ (w ⬝ᵥ rawFaultedReadout c F p + signT Λ c F w).val •
        (faultedKraus c F p * Pauli.toMatrix (backT Λ c w)) := by
  induction c with
  | nil =>
    have hdot : w ⬝ᵥ rawFaultedReadout [] F p = 0 := Fin.sum_univ_zero _
    rw [faultedKraus_nil, hdot, zero_add]
    exact toMatrix_mul_comm_sign Λ (F 0)
  | cons instr c ih =>
    cases instr with
    | gate g =>
      have h2 : Pauli.toMatrix (backT Λ c w) * g.toMatrix = (-1 : ℂ) ^ (0 : F2).val •
          (g.toMatrix * Pauli.toMatrix (backT Λ (.gate g :: c) w)) := by
        rw [ZMod.val_zero, pow_zero, one_smul, backT, g.toMatrix_mul_toMatrix,
          ← CliffordGate.toPauliAut_apply, PauliAut.apply_inv_apply]
      have h := move_three (ih hc (fun t => F t.succ) hw p.2.2) h2
        (toMatrix_mul_comm_sign (backT Λ (.gate g :: c) w) (F 0))
      rw [faultedKraus_gate, h]
      refine congrArg (fun x : F2 => (-1 : ℂ) ^ x.val • _) ?_
      have hadd : ∀ x y z : F2, x + y + 0 + z = x + (z + y) := by decide
      exact hadd _ _ _
    | mpp P =>
      let w' : Fin (numMeas c) → F2 := fun m => w m.succ
      let z : Fin (numMeas c + 1) := 0
      set y := StabGate.mppOutcome P p.2.1 with hy
      have hcomm : Pauli.toMatrix (backT Λ c w') * Pauli.measProj P y =
          Pauli.measProj P y * Pauli.toMatrix (backT Λ c w') := by
        have h := measProj_mul_toMatrix P (backT Λ c w') y
        rw [show Symp.form (backT Λ c w').toSymp P.toSymp = 0 from hw.1, add_zero] at h
        exact h.symm
      have hhead : Pauli.measProj P y * Pauli.toMatrix (if w z = 1 then P else 1) =
          (-1 : ℂ) ^ (w z * y).val • Pauli.measProj P y := by
        rcases F2.eq_zero_or_eq_one (w z) with h0 | h1
        · simp [h0]
        · simp only [h1, ↓reduceIte, one_mul]
          exact Pauli.measProj_mul_toMatrix_self hc.1 y
      have hsq : ∀ x : F2, ((-1 : ℂ) ^ x.val) * (-1 : ℂ) ^ x.val = 1 := fun x => by
        rw [← mul_pow]; simp
      have h2 : Pauli.toMatrix (backT Λ c w') * Pauli.measProj P y =
          (-1 : ℂ) ^ (w z * y).val •
            (Pauli.measProj P y * Pauli.toMatrix (backT Λ (.mpp P :: c) w)) := by
        have h3 : backT Λ (.mpp P :: c) w = (if w z = 1 then P else 1) * backT Λ c w' := rfl
        rw [h3, map_mul, ← Matrix.mul_assoc, hhead, Matrix.smul_mul, smul_smul, hsq, one_smul,
          hcomm]
      have h := move_three (ih hc.2 (fun t => F t.succ) hw.2 p.2.2) h2
        (toMatrix_mul_comm_sign (backT Λ (.mpp P :: c) w) (F 0))
      rw [faultedKraus_mpp, h]
      refine congrArg (fun x : F2 => (-1 : ℂ) ^ x.val • _) ?_
      have hdot : w ⬝ᵥ rawFaultedReadout (.mpp P :: c) F p =
          w z * y + w' ⬝ᵥ rawFaultedReadout c (fun t => F t.succ) p.2.2 := Fin.sum_univ_succ _
      rw [hdot]
      have hadd : ∀ x y u v : F2, x + y + u + v = u + x + (v + y) := by decide
      exact hadd _ _ _ _

/-! ### Regions with an operator at the end -/

section Pull

/-- A parity `u` of the outcomes with the operator `Λ` at the end **has the region** `r` in the
frame `φ` at the start of `c`. For `Λ = 1` this is `FlatCircuit.HasRegion`. -/
structure HasRegionT (Λ : Pauli Q) (u : Q → F2) (c : FlatCircuit Q) (φ : Q → CheckBasis)
    (r : Q → F2) : Prop where
  /-- The operator at the start of the circuit. -/
  backProp : backT Λ c (parityMask u c) = Pauli.framed φ r
  /-- The operator commutes with every measurement. -/
  comm : CommT Λ c (parityMask u c)

variable {Λ : Pauli Q} {u : Q → F2} {c : FlatCircuit Q} {φ φ' : Q → CheckBasis} {r r' : Q → F2}

theorem HasRegionT.had (h : HasRegionT Λ u c φ' r) {q : Q} (hq : φ q = φ' q → r q = 0)
    (hφ : ∀ i ≠ q, φ i = φ' i) : HasRegionT Λ u (.gate (.H q) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.hadamard q)⁻¹ P) h.backProp).trans
    (hadamard_inv_framed hq hφ), h.comm⟩

theorem HasRegionT.cnot (h : HasRegionT Λ u c φ r') {a t : Q} (hat : a ≠ t) (hφ : φ a = φ t)
    (ha : r a = r' a + if φ a = .Z then r' t else 0)
    (ht : r t = r' t + if φ a = .Z then 0 else r' a) (hr : ∀ i, i ≠ a → i ≠ t → r i = r' i) :
    HasRegionT Λ u (.gate (.CNOT a t hat) :: c) φ r :=
  ⟨(congrArg (fun P => (PauliAut.cnot a t hat)⁻¹ P) h.backProp).trans
    (cnot_inv_framed hat hφ ha ht hr), h.comm⟩

theorem HasRegionT.mpp (h : HasRegionT Λ u c φ r') {b : CheckBasis} {q : Q}
    (hq : φ q ≠ b → u q = 0 ∧ r' q = 0) (hrq : r q = r' q + u q) (hr : ∀ i ≠ q, r i = r' i) :
    HasRegionT Λ u (.mpp (b.op q) :: c) φ r := by
  have hu : u ⬝ᵥ ((b.op q).x + (b.op q).z) = u q := by
    cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ]
  refine ⟨?_, ?_, h.comm⟩
  · change (if u ⬝ᵥ ((b.op q).x + (b.op q).z) = 1 then b.op q else 1) *
      backT Λ c (parityMask u c) = _
    rw [h.backProp, hu]
    by_cases hb : φ q = b
    · rcases F2.eq_zero_or_eq_one (u q) with h0 | h0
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
  · change Symp.form (backT Λ c (parityMask u c)).toSymp (b.op q).toSymp = 0
    rw [h.backProp, Symp.form_apply]
    by_cases hb : φ q = b
    · cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, hb, GenPauli.toSymp]
    · have h1 := (hq hb).2
      cases b <;> simp [CheckBasis.op, GenPauli.X, GenPauli.Z, GenPauli.ofX, GenPauli.ofZ,
        Pauli.framed, h1, GenPauli.toSymp]

end Pull

/-- The sign of the faults is the sum over the times of the faults. -/
theorem signT_eq_sum (Λ : Pauli Q) (u : Q → F2) (c : FlatCircuit Q) :
    ∀ F : Fin (c.length + 1) → Pauli Q, signT Λ c F (parityMask u c) =
      ∑ s : Fin (c.length + 1), Symp.form (F s).toSymp
        (backT Λ (c.drop s) (parityMask u (c.drop s))).toSymp := by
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
theorem signT_combinedPauli (Λ : Pauli Q) (u : Q → F2) (c : FlatCircuit Q) (M : FaultModel c)
    (E : Finset M.Mech) : signT Λ c (M.combinedPauli E) (parityMask u c) =
      ∑ μ ∈ E, Symp.form (M.pauli μ).toSymp
        (backT Λ (c.drop (M.step μ)) (parityMask u (c.drop (M.step μ)))).toSymp := by
  rw [signT_eq_sum]
  have h2 : ∀ s, Symp.form (M.combinedPauli E s).toSymp
      (backT Λ (c.drop s) (parityMask u (c.drop s))).toSymp =
      ∑ μ ∈ E, if M.step μ = s then Symp.form (M.pauli μ).toSymp
        (backT Λ (c.drop s) (parityMask u (c.drop s))).toSymp else 0 := by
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
theorem TimedOp.Pull.hasRegionT {u : ι → F2} {φ φ' : ι → CheckBasis} {r r' : ι → F2}
    {op : TimedOp ι} (h : op.Pull u φ φ' r r') (hne : ∀ c t, op = .cnot c t → c ≠ t)
    (hout : ∀ q ∉ op.support, φ q = φ' q ∧ r q = r' q) {c : FlatCircuit ι}
    (hc : HasRegionT Λ u c φ' r') : HasRegionT Λ u (op.instrs ++ c) φ r := by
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
    exact hc.mpp h3 h2 fun i hi => (hout i (by simpa [support] using hi)).2

open Classical in
/-- The pull-back through a list of operations on disjoint qubits, with an operator at the end. -/
theorem FlatCircuit.HasRegionT.flatMap_instrs {u : ι → F2} {φ φ' : ι → CheckBasis} {r r' : ι → F2}
    {l : List (TimedOp ι)} (hl : l.Nodup)
    (hdis : ∀ op ∈ l, ∀ op' ∈ l, op ≠ op' → Disjoint op.support op'.support)
    (hne : ∀ c t, .cnot c t ∈ l → c ≠ t) (h : ∀ op ∈ l, op.Pull u φ φ' r r')
    {c : FlatCircuit ι} (hc : HasRegionT Λ u c φ' r') :
    HasRegionT Λ u (l.flatMap TimedOp.instrs ++ c)
      (fun q => if ∃ op ∈ l, q ∈ op.support then φ q else φ' q)
      (fun q => if ∃ op ∈ l, q ∈ op.support then r q else r' q) := by
  induction l with
  | nil => simpa using hc
  | cons op l ih =>
    obtain ⟨hop, hl⟩ := List.nodup_cons.1 hl
    have h1 := ih hl (fun a ha b hb => hdis a (by simp [ha]) b (by simp [hb]))
      (fun c t h => hne c t (by simp [h])) fun op h' => h op (by simp [h'])
    have hout : ∀ q ∈ op.support, ¬ ∃ op' ∈ l, q ∈ op'.support := by
      rintro q hq ⟨op', hop', hq'⟩
      exact disjoint_left.1 (hdis op (by simp) op' (by simp [hop'])
        fun h => hop (h ▸ hop')) hq hq'
    rw [List.flatMap_cons, List.append_assoc]
    refine TimedOp.Pull.hasRegionT ((h op (by simp)).congr fun q hq => ?_)
      (fun a t h => hne a t (by simp [h])) (fun q hq => ?_) h1
    · have h2 : ∃ op' ∈ op :: l, q ∈ op'.support := ⟨op, by simp, hq⟩
      simp only [ite_eq_left h2, ite_eq_right (hout q hq), and_self]
    · simp only [List.mem_cons, exists_eq_or_imp, hq, false_or, and_self]

namespace TimedCircuit

variable {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis} {u : ι → F2} {R : ℕ → ι → F2}

variable (C) in
/-- **A family of regions with an operator at the end**: as `TimedCircuit.IsRegion`, but the region
`R C.N` at the end need not be empty. -/
structure IsRegionT (φ : ℕ → ι → CheckBasis) (u : ι → F2) (R : ℕ → ι → F2) : Prop where
  /-- The pull-back through an operation. -/
  pull : ∀ n < C.N, ∀ op ∈ C.ops n, op.Pull u (φ n) (φ (n + 1)) (R n) (R (n + 1))
  /-- Nothing changes on a qubit without operation. -/
  stay : ∀ n < C.N, ∀ q, (∀ op ∈ C.ops n, q ∉ op.support) →
    φ n q = φ (n + 1) q ∧ R n q = R (n + 1) q

/-- **The region at the start of step `n`** is `R n`. -/
theorem IsRegionT.hasRegionT_tail (h : C.IsRegionT φ u R) {n : ℕ} (hn : n ≤ C.N) :
    HasRegionT (Pauli.framed (φ C.N) (R C.N)) u (C.tail n) (φ n) (R n) := by
  classical
  induction hn using Nat.decreasingInduction with
  | self => rw [C.tail_of_le le_rfl]; exact ⟨rfl, trivial⟩
  | of_succ n hn ih =>
    have h1 := ih.flatMap_instrs (C.ops n).nodup_toList
      (fun a ha b hb => C.disjoint n a (mem_toList.1 ha) b (mem_toList.1 hb))
      (fun c t h => C.cnot_ne n c t (mem_toList.1 h))
      fun op hop => h.pull n hn op (mem_toList.1 hop)
    rw [C.tail_of_lt hn]
    convert h1 using 1 <;> funext q <;> split_ifs with hq
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).1
    · rfl
    · exact (h.stay n hn q fun op hop hq' => hq ⟨op, mem_toList.2 hop, hq'⟩).2

variable (C) in
/-- The index of a branch of the circuit with the faults `E`. -/
abbrev Branch (E : Finset C.Mech) : Type :=
  (toFaultedQICCircuit C.flat (C.faultModel.combinedPauli E)).Index

variable (C) in
/-- **The Kraus operator** of a branch of the circuit with the faults `E`. -/
noncomputable def noisyKraus (E : Finset C.Mech) (p : C.Branch E) :
    Matrix (ι → F2) (ι → F2) ℂ := faultedKraus C.flat (C.faultModel.combinedPauli E) p

variable (C) in
/-- The outcomes of a branch. -/
noncomputable def outcomes (E : Finset C.Mech) (p : C.Branch E) : Fin C.flat.numMeas → F2 :=
  rawFaultedReadout C.flat (C.faultModel.combinedPauli E) p

variable (C) in
/-- The sign, as a bit, of a fault: whether it anticommutes with the region at its time. -/
noncomputable def faultSign (φ : ℕ → ι → CheckBasis) (R : ℕ → ι → F2) (μ : C.Mech) : F2 :=
  ∑ q, (φ (C.faultStep μ) q).flips ((C.faultModel.pauli μ).x q, (C.faultModel.pauli μ).z q) *
    R (C.faultStep μ) q

/-- **An operator at the end of a timed circuit with faults moves to the start**: the sign is the
parity of the outcomes plus the signs of the faults. -/
theorem IsRegionT.toMatrix_mul_noisyKraus (h : C.IsRegionT φ u R) (E : Finset C.Mech)
    (p : C.Branch E) :
    Pauli.toMatrix (Pauli.framed (φ C.N) (R C.N)) * C.noisyKraus E p =
      (-1 : ℂ) ^ (parityMask u C.flat ⬝ᵥ C.outcomes E p + ∑ μ ∈ E, C.faultSign φ R μ).val •
        (C.noisyKraus E p * Pauli.toMatrix (Pauli.framed (φ 0) (R 0))) := by
  have h0 : HasRegionT (Pauli.framed (φ C.N) (R C.N)) u C.flat (φ 0) (R 0) :=
    h.hasRegionT_tail (Nat.zero_le _)
  have h1 := toMatrix_mul_faultedKraus (Pauli.framed (φ C.N) (R C.N)) C.flat C.measHermitian_flat
    (C.faultModel.combinedPauli E) h0.comm p
  rw [h0.backProp] at h1
  have hsign : signT (Pauli.framed (φ C.N) (R C.N)) C.flat (C.faultModel.combinedPauli E)
      (parityMask u C.flat) = ∑ μ ∈ E, C.faultSign φ R μ := by
    refine (signT_combinedPauli _ u C.flat C.faultModel E).trans (sum_congr rfl fun μ _ => ?_)
    have hdrop : ∀ c : FlatCircuit ι, c = C.tail (C.faultStep μ) →
        backT (Pauli.framed (φ C.N) (R C.N)) c (parityMask u c) =
          Pauli.framed (φ (C.faultStep μ)) (R (C.faultStep μ)) := by
      rintro c rfl
      exact (h.hasRegionT_tail (C.faultStep_le μ)).backProp
    refine (congrArg (fun P : Pauli ι => Symp.form (C.faultModel.pauli μ).toSymp P.toSymp)
      (hdrop _ (C.drop_pos (C.faultStep_le μ)))).trans ?_
    exact Pauli.form_toSymp_framed _ _ _
  rw [hsign] at h1
  exact h1

end TimedCircuit

end Region
