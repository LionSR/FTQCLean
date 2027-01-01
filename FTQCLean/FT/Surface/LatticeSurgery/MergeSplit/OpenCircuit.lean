/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Heisenberg
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Joint

/-!
# The rounds of the printed circuit without preparation and measurement of the data qubits

`openCircuit m T` consists of the `T + 1` rounds of the printed circuit of Fowler
(`1206.0800v2`). The data qubits are neither prepared nor measured, so the circuit maps states of
the data qubits to states of the data qubits. It is a part of the memory experiments of both
bases.

* `isRegionT_open`: the regions of both bases, with an operator of the data qubits at the end.
* `faultSign_open`: every fault has the same effect as in the memory experiment.
* `open_heisenberg`: how an operator at the end moves to the start of the noisy circuit.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {a b : CheckBasis}

/-- A data qubit. -/
def IsData : Qubit m T → Prop
  | .h _ _ | .v _ _ => True
  | _ => False

/-- A preparation or a measurement of a data qubit. -/
def IsDataSpam : TimedOp (Qubit m T) → Prop
  | .prep _ q | .meas _ q => IsData q
  | _ => False

theorem rebase_eq (a : CheckBasis) {op : TimedOp (Qubit m T)} (h : ¬ IsDataSpam op) :
    rebase a op = op := by
  cases op with
  | prep b' q => cases q <;> first | rfl | exact (h trivial).elim
  | meas b' q => cases q <;> first | rfl | exact (h trivial).elim
  | _ => rfl

open Classical in
/-- **The rounds of the printed circuit** without the preparation and the measurement of the data
qubits. -/
noncomputable def openCircuit (m T : ℕ) : TimedCircuit (Qubit m T) where
  N := 8 * T + 8
  ops n := ((circuit .Z m T).ops n).filter fun op => ¬ IsDataSpam op
  disjoint n op h op' h' :=
    (circuit .Z m T).disjoint n op (mem_filter.1 h).1 op' (mem_filter.1 h').1
  cnot_ne n c t h := (circuit .Z m T).cnot_ne n c t (mem_filter.1 h).1

/-- The circuit is a part of the memory experiment of each basis. -/
theorem mem_open_iff (a : CheckBasis) {n : ℕ} {op : TimedOp (Qubit m T)} :
    op ∈ (openCircuit m T).ops n ↔ HasOp a n op ∧ ¬ IsDataSpam op := by
  classical
  refine mem_filter.trans (and_congr_left fun h => ?_)
  rw [mem_ops]
  exact ⟨fun h1 => rebase_eq a h ▸ h1.rebase a, fun h1 => rebase_eq .Z h ▸ h1.rebase .Z⟩

open Classical in
/-- The region of a function on the vertices in the open circuit: on the data qubits it stays
after the last round. -/
noncomputable def openRegion (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) (n : ℕ) (q : Qubit m T) : F2 :=
  if IsData q then potential a f (min n (8 * T + 7)) (q.role a) else potential a f n (q.role a)

open Classical in
/-- The ancilla outcomes in the parity of a function on the vertices. -/
noncomputable def openParity (a : CheckBasis) (f : ℤ × ℤ × ℤ → F2) (q : Qubit m T) : F2 :=
  if IsData q then 0 else potential a f (measStep q) (q.role a)

theorem openRegion_eq (f : ℤ × ℤ × ℤ → F2) {n : ℕ} {q : Qubit m T}
    (h : IsData q → n ≤ 8 * T + 7) : openRegion a f n q = potential a f n (q.role a) := by
  unfold openRegion
  split_ifs with hq
  · rw [min_eq_left (h hq)]
  · rfl

/-- The operations on data qubits are over before the last step. -/
theorem HasOp.lt_of_data {n : ℕ} {op : TimedOp (Qubit m T)} (h : HasOp a n op)
    (hs : ¬ IsDataSpam op) {q : Qubit m T} (hq : q ∈ op.support) (hd : IsData q) :
    n + 1 ≤ 8 * T + 7 := by
  cases op with
  | prep b' q' =>
    obtain rfl := mem_singleton.1 hq
    exact (hs hd).elim
  | meas b' q' =>
    obtain rfl := mem_singleton.1 hq
    exact (hs hd).elim
  | idle q' =>
    obtain rfl := mem_singleton.1 hq
    cases q with
    | h X Y => exact h.2.1
    | v i Y => exact h.2.1
    | _ => exact hd.elim
  | had q' =>
    obtain rfl := mem_singleton.1 hq
    cases q with
    | h X Y => exact h.elim
    | v i Y => exact h.elim
    | _ => exact hd.elim
  | cnot c t =>
    simp only [HasOp] at h
    cases c <;> cases t <;> simp only [HasCNOT] at h <;> omega

/-- **The regions of the open circuit**, for both bases `a`, with an operator at the end. -/
theorem isRegionT_open {f : ℤ × ℤ × ℤ → F2} {c c' : F2} (ha : ∀ t Y, f (t, 0, Y) = c)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c') :
    (openCircuit m T).IsRegionT (frame a) (openParity a f) (openRegion a f) := by
  have h := isRegion_potential (b := a) (T := T) ha hb
  refine ⟨fun n hn op hop => ?_, fun n hn q hq => ?_⟩
  · obtain ⟨hop1, hs⟩ := (mem_open_iff a).1 hop
    have h1 := h.pull n hn op (mem_ops.2 hop1)
    have h2 : op.Pull (fun q => potential a f (measStep q) (q.role a)) (frame a n)
        (frame a (n + 1)) (openRegion a f n) (openRegion a f (n + 1)) := by
      refine h1.congr fun q hq => ⟨rfl, rfl, ?_, ?_⟩
      · exact (openRegion_eq f fun hd => by have := hop1.lt_of_data hs hq hd; omega).symm
      · exact (openRegion_eq f fun hd => hop1.lt_of_data hs hq hd).symm
    cases op with
    | meas b' q =>
      have hu : openParity a f q = potential a f (measStep q) (q.role a) := ite_eq_right hs
      simpa only [TimedOp.Pull, hu] using h2
    | _ => exact h2
  · by_cases hd : IsData q
    · have hf : ∀ k, frame a k q = a := fun k => frame_data (by
        cases q with
        | h X Y => exact Or.inl ⟨X, Y, rfl⟩
        | v i Y => exact Or.inr ⟨i, Y, rfl⟩
        | _ => exact hd.elim)
      refine ⟨by rw [hf, hf], ?_⟩
      have hn : n < 8 * T + 8 := hn
      by_cases hlast : n = 8 * T + 7
      · subst hlast
        unfold openRegion
        rw [ite_eq_left hd, ite_eq_left hd, min_eq_left le_rfl, min_eq_right (by omega)]
      · rw [openRegion_eq f fun _ => by omega, openRegion_eq f fun _ => by omega]
        by_cases hop : ∃ op ∈ (circuit a m T).ops n, q ∈ op.support
        · obtain ⟨op, hop, hqop⟩ := hop
          have hop1 := mem_ops.1 hop
          have hs : IsDataSpam op := by
            by_contra hs
            exact hq op ((mem_open_iff a).2 ⟨hop1, hs⟩) hqop
          have h1 := h.pull n hn op hop
          cases op with
          | prep b' q' =>
            obtain rfl := mem_singleton.1 hqop
            exact h1.2
          | meas b' q' =>
            obtain rfl := mem_singleton.1 hqop
            have h2 := hop1.meas_eq.2
            cases q with
            | h X Y => exact absurd h2 hlast
            | v i Y => exact absurd h2 hlast
            | _ => exact hd.elim
          | _ => exact hs.elim
        · push Not at hop
          exact (h.stay n hn q hop).2
    · have h1 := h.stay n hn q fun op hop hqop => by
        have hop1 := mem_ops.1 hop
        refine hq op ((mem_open_iff a).2 ⟨hop1, fun hs => hd ?_⟩) hqop
        cases op with
        | prep b' q' => obtain rfl := mem_singleton.1 hqop; exact hs
        | meas b' q' => obtain rfl := mem_singleton.1 hqop; exact hs
        | _ => exact hs.elim
      rw [openRegion_eq f fun h' => (hd h').elim, openRegion_eq f fun h' => (hd h').elim]
      exact h1

/-- **A fault of the open circuit has the sign that it has in the memory experiment** of the
basis `a`. -/
theorem faultSign_open {f : ℤ × ℤ × ℤ → F2} {c c' : F2} (ha : ∀ t Y, f (t, 0, Y) = c)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c') {μ : (circuit a m T).Mech}
    (hμ : μ.2.1 ∈ (openCircuit m T).ops μ.1) :
    (openCircuit m T).faultSign (frame a) (openRegion a f) μ =
      regionMask a m T f ⬝ᵥ (circuit a m T).faultModel.flipVec μ := by
  obtain ⟨n, op, P⟩ := μ
  obtain ⟨hop1, hs⟩ := (mem_open_iff a).1 hμ
  have h := isRegion_potential (b := a) (T := T) ha hb
  have h0 : (circuit a m T).faultModel.flipVec (n, op, P) =
      (circuit a m T).flat.pauliFlipVec ((circuit a m T).pos ((circuit a m T).faultStep (n, op, P)))
        ((circuit a m T).faultModel.pauli (n, op, P)) := add_zero _
  rw [h0]
  refine Eq.trans ?_ (h.parityMask_dotProduct_pauliFlipVec
    ((circuit a m T).faultStep_le (n, op, P)) _).symm
  have hpauli : (openCircuit m T).faultModel.pauli (n, op, P) =
      (circuit a m T).faultModel.pauli (n, op, P) := by
    change (if op ∈ (openCircuit m T).ops n then _ else _) =
      if op ∈ (circuit a m T).ops n then _ else _
    rw [ite_eq_left hμ, ite_eq_left (mem_ops.2 hop1)]
  have hstep : (circuit a m T).faultStep (n, op, P) ≤ 8 * T + 7 := by
    have hn : n.val < 8 * T + 8 := n.isLt
    unfold TimedCircuit.faultStep
    cases op with
    | meas b' q => simp only; omega
    | prep b' q => cases q <;> simp only [HasOp] at hop1 <;> simp only <;> omega
    | had q =>
      cases q <;> simp only [HasOp] at hop1
      simp only
      omega
    | idle q => cases q <;> simp only [HasOp, Waits] at hop1 <;> simp only <;> omega
    | cnot c t =>
      simp only [HasOp] at hop1
      cases c <;> cases t <;> simp only [HasCNOT] at hop1 <;> simp only <;> omega
  exact sum_congr rfl fun q _ => congrArg₂ (· * ·)
    (congrArg (fun E : Pauli (Qubit m T) =>
      (frame a ((circuit a m T).faultStep (n, op, P)) q).flips (E.x q, E.z q)) hpauli)
    (openRegion_eq f fun _ => hstep)

/-- The operator of a function on the vertices after the last round. -/
noncomputable def endOp (a : CheckBasis) (m T : ℕ) (f : ℤ × ℤ × ℤ → F2) : Pauli (Qubit m T) :=
  Pauli.framed (frame a (8 * T + 8)) (openRegion a f (8 * T + 8))

/-- The parity of the outcomes of a function on the vertices. -/
noncomputable def endParity (a : CheckBasis) (m T : ℕ) (f : ℤ × ℤ × ℤ → F2) :
    Fin (openCircuit m T).flat.numMeas → F2 :=
  FlatCircuit.parityMask (openParity a f) (openCircuit m T).flat

/-- **An operator after the last round moves to the start of the noisy circuit.** The sign is the
parity of the outcomes plus the effect of the faults in the memory experiment of the basis `a`. -/
theorem open_heisenberg {f : ℤ × ℤ × ℤ → F2} {c c' : F2} (ha : ∀ t Y, f (t, 0, Y) = c)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = c') {E : Finset (openCircuit m T).Mech}
    (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1) (p : (openCircuit m T).Branch E) :
    Pauli.toMatrix (endOp a m T f) * (openCircuit m T).noisyKraus E p =
      (-1 : ℂ) ^ (endParity a m T f ⬝ᵥ (openCircuit m T).outcomes E p +
        ∑ μ ∈ E, regionMask a m T f ⬝ᵥ (circuit a m T).faultModel.flipVec μ).val •
        ((openCircuit m T).noisyKraus E p *
          Pauli.toMatrix (startOp a fun q => potential a f 0 q)) := by
  have h := (isRegionT_open (a := a) (T := T) ha hb).toMatrix_mul_noisyKraus E p
  have hs : ∑ μ ∈ E, (openCircuit m T).faultSign (frame a) (openRegion a f) μ =
      ∑ μ ∈ E, regionMask a m T f ⬝ᵥ (circuit a m T).faultModel.flipVec μ :=
    sum_congr rfl fun μ hμ => faultSign_open ha hb (hE μ hμ)
  have h0 : Pauli.framed (frame a 0) (openRegion a f 0) =
      (startOp a fun q => potential a f 0 q : Pauli (Qubit m T)) :=
    congrArg (Pauli.framed (frame a 0)) (funext fun q => openRegion_eq f fun _ => by omega)
  rw [hs, h0] at h
  exact h

end FowlerCircuit
