/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClassRouted
import FTQCLean.FT.Generic.Kit.CSSLoc
import FTQCLean.FT.Threshold.CSSCircuit.SelectFixedEnds
import FTQCLean.FT.Tower.Scheduling.KrausLayers

/-!
# A circuit with selected attempts as a circuit with classical control

A circuit with selected attempts `D` (`CSSTower.SelectCircuit`) prepares several attempts at a
block and, after their verification, moves the chosen one into its slot. In the quantum circuit
the attempts are prepared on their own qubits, and the slot receives the chosen block at its
switch: the next location acting on a qubit `s` of the slot after the choice, a wait of `D`
(`CSSTower.SelectCircuit.IsSwitched`). There the circuit exchanges `s` with the qubit `a` at the
position of `s` in the chosen attempt, and then rests. The choice is read from the records, so
this is a circuit with classical control (Gottesman, Definition 10.1): the switch applies
`SWAP(s, a)` with `a` a function of the classical memory.

This file builds that circuit, `CSSTower.SelectCircuit.routedCM`, on the qubits of `D` with the
records of `D` as its classical memory, one location for every location of `D`, and its Pauli
faults (`CSSTower.SelectCircuit.pauliRouted`): a fault of `D` at a location acts after it on the
qubits of the location, so at a switch on `s`. The location acts on the qubits of the location of
`D` and, at a switch, on the qubit `a` of the chosen attempt (`CSSTower.SelectCircuit.routedBlk`):
the blocks of a location depend on the memory. Noise of Definition 14.1 on this circuit is
`CMCircuit.noisySharedM` with these blocks.

A fault at a switch acts on `s` and `a` and on the environment. Before the switch `s` holds the
fresh `|0⟩` of a qubit not yet used, which the fault may act on as on a part of its environment.
The blocks at a switch are those of the chosen attempt only, not the union over the attempts that
the memory might choose: with the union a fault at the switch could act on every attempt, which
the adversary of the book cannot do, since a fault acts on the qubits of its location
(Definition 14.1) and the location at a switch acts on the chosen attempt only.

## Main definitions

* `CSSTower.SelectCircuit.movesInto`: the moves into a switch, at fixed choices.
* `CSSTower.SelectCircuit.switchOp`, `CSSTower.SelectCircuit.switchBlk`: the exchange of a switch
  and its qubits.
* `CSSTower.SelectCircuit.routedCM`: **the circuit with classical control of `D`**.
* `CSSTower.SelectCircuit.routedBlk`: the qubits of its locations, a function of the memory.
* `CSSTower.SelectCircuit.pauliRouted`: a pattern of Pauli faults as a realization.

## Main statements

* `CSSTower.SelectCircuit.gateLocalM_routedCM`: the locations act on their qubits.
* `CSSTower.SelectCircuit.meets_pauliRouted`: **a pattern of Pauli faults is a realization of the
  noise of Definition 14.1 on the circuit**, ideal off the faulty locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace CSSTower

open BitTower HilbertStrip HilbertMB HilbertMB.Kit MInj

/-! ### Kraus families -/

/-- **A projective instrument followed by a unitary is projective.** -/
theorem KFam.isProj_mul_unitary {X : Type} [Fintype X] [DecidableEq X] {G : KFam X}
    (hG : G.IsProj) {U : Matrix X X ℂ} (hU : Uᴴ * U = 1) :
    (KFam.mk G.idx fun o => G.op o * U).IsProj := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have h1 : ∀ o, (G.op o * U)ᴴ * (G.op o * U) = Uᴴ * ((G.op o)ᴴ * G.op o) * U := fun o => by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, fun o ho => hG.ne o ?_, fun a b hab => ?_⟩
  · change ∑ o, (G.op o * U)ᴴ * (G.op o * U) = 1
    simp only [h1]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [show ∑ o, (G.op o)ᴴ * G.op o = 1 from hG.tp, Matrix.mul_one, hU]
  · change G.op o * U = 0 at ho
    rw [← Matrix.mul_one (G.op o), ← hU', ← Matrix.mul_assoc, ho, Matrix.zero_mul]
  · change (G.op a * U)ᴴ * (G.op a * U) * ((G.op b * U)ᴴ * (G.op b * U)) = 0
    rw [h1, h1]
    calc Uᴴ * ((G.op a)ᴴ * G.op a) * U * (Uᴴ * ((G.op b)ᴴ * G.op b) * U)
        = Uᴴ * ((G.op a)ᴴ * G.op a * (U * Uᴴ) * ((G.op b)ᴴ * G.op b)) * U := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hU', Matrix.mul_one, hG.orth a b hab, Matrix.mul_zero, Matrix.zero_mul]

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The Pauli operator of no fault is the identity. -/
theorem pmat_fault_zero (op : Op Q) : pmat (toF (faultX op 0)) (toF (faultZ op 0)) = 1 := by
  have h1 : toF (faultX op 0) = 0 ∧ toF (faultZ op 0) = 0 := by
    constructor <;> funext i <;>
      cases op <;> simp [faultX, faultZ, toF, F2.ofBool, Pi.single_apply, Bool.zero_eq_false]
  rw [h1.1, h1.2]
  ext t s
  simp [pmat_apply, Matrix.one_apply]

/-- The Kraus operator of a location without fault is its ideal Kraus operator. -/
theorem kraus_zero_fault (β : Bool) (op : Op Q) (m : Bool) : kraus β op 0 m = baseKraus β op m := by
  rw [kraus, pmat_fault_zero, Matrix.one_mul]

/-- **The ideal Kraus operators of a location act on its qubits.** -/
theorem isSupportedOn_baseKraus (β : Bool) (op : Op Q) (m : Bool) :
    Matrix.IsSupportedOn (baseKraus β op m) op.supp.toFinset := by
  rw [← kraus_zero_fault]
  exact isSupportedOn_kraus β op 0 m

/-- **The ideal Kraus operators of a location form a projective instrument**, with the outcomes of
its shape. -/
theorem isProj_baseKraus (β : Bool) (op : Op Q) :
    (KFam.mk (shOf β false op).O fun o => baseKraus β op ((shOf β false op).bit o)).IsProj := by
  have hlift : ∀ {n : ℕ} (ι : Fin n ↪ Q) (op' : Op (Fin n)) (o : Bool),
      lift ι (baseKraus β op' o) = baseKraus β (op'.map ι ι.injective) o := fun ι op' o => by
    rw [lift_eq_liftM, HilbertMB.Kit.liftM_baseKraus ι.injective]
  cases op with
  | prep q =>
    have h := isProj_lift (X := F2) (oneSys q) (isProj_baseKraus_prep β)
    simp only [hlift] at h
    exact h
  | meas q =>
    have h := isProj_lift (X := F2) (oneSys q) (isProj_baseKraus_meas β)
    simp only [hlift] at h
    exact h
  | cnot a c hac =>
    refine KFam.isProj_unitFam (U := baseKraus β (.cnot a c hac) false) ?_
    cases β
    · have h := Clifford.cnot_mem_unitaryGroup hac
      rwa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at h
    · have h := Clifford.cnot_mem_unitaryGroup (Ne.symm hac)
      rwa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at h
  | wait q =>
    refine KFam.isProj_unitFam (U := baseKraus β (.wait q) false) ?_
    simp [baseKraus]

/-- The exchange of a qubit with itself is the identity. -/
theorem swap_self (a : Q) : Clifford.swap a a = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
  ext s' s
  simp [Clifford.swap, Matrix.one_apply]

/-- **The exchange of two qubits is unitary.** -/
theorem swap_conjTranspose_mul (a b : Q) : (Clifford.swap a b)ᴴ * Clifford.swap a b = 1 := by
  by_cases h : a = b
  · subst h
    rw [CSSTower.swap_self, conjTranspose_one, Matrix.one_mul]
  · have hU := CRec.swap_mem_unitaryGroup (ι := Q) h
    rwa [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose] at hU

/-- **The exchange of two qubits acts on them only.** -/
theorem isSupportedOn_swap (a b : Q) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (Clifford.swap a b) {a, b} := by
  by_cases h : a = b
  · subst h
    rw [CSSTower.swap_self]
    exact Matrix.isSupportedOn_one _
  · have h1 := isSupportedOn_lift (X := F2) (pairEmb h) (Clifford.swap (0 : Fin 2) 1)
    rw [lift_swap] at h1
    have h2 : univ.map (pairEmb h) = {a, b} := by
      ext x
      rw [mem_pairEmb h, Finset.mem_insert, Finset.mem_singleton]
    rw [h2] at h1
    exact h1

end Kraus

namespace SelectCircuit

variable {Out : Type} (D : SelectCircuit Out)

/-! ### The switches -/

/-- **The moves into the location `j`** at the fixed choices `c`: the pairs `(s, a)` of a qubit `s`
of the slot of a choice whose next use after the choice is `j`, and the qubit `a` at the position
of `s` in the chosen attempt. -/
def movesInto (c : Choice D.Q D.L) (j : D.L) : List (D.Q × D.Q) :=
  D.prog.flatMap fun x =>
    (D.movesAt c x).filter fun p => nextUse (skel D.prog) x.1 p.1 = some j

/-- **The exchange of a switch** at the fixed choices `c`: at a location into which a move is made,
the exchange `SWAP(s, a)` of the qubit `s` of the slot and the qubit `a` of the chosen attempt at
its position; the identity at every other location. -/
noncomputable def switchOp (c : Choice D.Q D.L) (j : D.L) : Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  match (D.movesInto c j).head? with
  | some p => Clifford.swap p.1 p.2
  | none => 1

/-- **The qubits of the exchange of a switch**: `s` and `a`, at a location into which a move is
made. -/
def switchBlk (c : Choice D.Q D.L) (j : D.L) : Finset D.Q :=
  match (D.movesInto c j).head? with
  | some p => {p.1, p.2}
  | none => ∅

/-- The exchange of a switch is unitary. -/
theorem switchOp_conjTranspose_mul (c : Choice D.Q D.L) (j : D.L) :
    (D.switchOp c j)ᴴ * D.switchOp c j = 1 := by
  unfold switchOp
  split
  · exact swap_conjTranspose_mul _ _
  · rw [conjTranspose_one, Matrix.one_mul]

/-- The exchange of a switch acts on its qubits. -/
theorem isSupportedOn_switchOp (c : Choice D.Q D.L) (j : D.L) :
    Matrix.IsSupportedOn (X := fun _ : D.Q => F2) (D.switchOp c j) (D.switchBlk c j) := by
  unfold switchOp switchBlk
  split
  · exact isSupportedOn_swap _ _
  · exact Matrix.isSupportedOn_one _

/-! ### The circuit with classical control -/

variable {D} in
theorem lt_length_of_two (h2 : 2 ≤ D.prog.length) (j : Fin (D.prog.length - 2 + 2)) :
    j.val < D.prog.length := by
  have := j.isLt
  omega

/-- The location number `j` of `D`. -/
def locAt (h2 : 2 ≤ D.prog.length) (j : Fin (D.prog.length - 2 + 2)) : D.L × Op D.Q :=
  D.prog[j.val]'(lt_length_of_two h2 j)

/-- **The circuit with selected attempts as a circuit with classical control** (Gottesman,
Definition 10.1): the locations of `D` in their order on the qubits of `D`, all in `|0⟩` at the
start, with the records of `D` as the classical memory. The location of `D` with the basis `β`
applies its ideal Kraus operators, after the exchange of the switch (`switchOp`) chosen by the
memory: at a switch of a qubit `s` of a slot, `SWAP(s, a)` with `a` the qubit at the position of
`s` in the attempt chosen on the records so far, then the rest of `s`. The readout is that of
`D` on the final records. -/
noncomputable def routedCM (h2 : 2 ≤ D.prog.length) :
    CMCircuit (D.prog.length - 2) (D.Q → F2) (D.L → Bool) Out where
  O j := (shOf (D.basis (D.locAt h2 j).1) false (D.locAt h2 j).2).O
  gate j m o := baseKraus (D.basis (D.locAt h2 j).1) (D.locAt h2 j).2
      ((shOf (D.basis (D.locAt h2 j).1) false (D.locAt h2 j).2).bit o) *
    D.switchOp (D.choicesOn m) (D.locAt h2 j).1
  gate_proj j m := KFam.isProj_mul_unitary (isProj_baseKraus _ _)
    (D.switchOp_conjTranspose_mul _ _)
  upd j m o := updOf (D.basis (D.locAt h2 j).1) (D.locAt h2 j).1 false (D.locAt h2 j).2
    ((shOf (D.basis (D.locAt h2 j).1) false (D.locAt h2 j).2).vis o) m
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  m0 := 0
  read m _ := D.readout m

/-- **The qubits of a location of the circuit with classical control**, given the memory: those of
the location of `D`, and at a switch the qubit of the chosen attempt. -/
def routedBlk (h2 : 2 ≤ D.prog.length) (j : Fin (D.prog.length - 2 + 2)) (m : D.L → Bool) :
    Finset D.Q :=
  (D.locAt h2 j).2.supp.toFinset ∪ D.switchBlk (D.choicesOn m) (D.locAt h2 j).1

/-- **The locations act on their qubits**, given the memory. -/
theorem gateLocalM_routedCM (h2 : 2 ≤ D.prog.length) :
    (D.routedCM h2).GateLocalM (D.routedBlk h2) := by
  intro j m o
  exact ((isSupportedOn_baseKraus _ _ _).mono subset_union_left).mul
    ((D.isSupportedOn_switchOp _ _).mono subset_union_right)

/-! ### Pauli faults -/

/-- The Pauli operator of the fault `f` at a location acting as `op`. -/
noncomputable def faultPmat (op : Op D.Q) (f : Fault) : Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  pmat (toF (faultX op f)) (toF (faultZ op f))

theorem faultPmat_zero (op : Op D.Q) : D.faultPmat op 0 = 1 :=
  pmat_fault_zero op

/-- The Pauli operator of the fault, then the ideal Kraus operator, is the Kraus operator with the
fault. -/
theorem faultPmat_mul_baseKraus (β : Bool) (op : Op D.Q) (f : Fault) (b : Bool) :
    D.faultPmat op f * baseKraus β op b = kraus β op f b :=
  rfl

/-- **A pattern of Pauli faults as a realization of the circuit with classical control**: after
every location the Pauli operator of its fault acts on the qubits of the location of `D` (at a
switch on the qubit of the slot), and a measured bit may be flipped; there is no environment. -/
noncomputable def pauliRouted (h2 : 2 ≤ D.prog.length) (F : D.L → Fault) :
    (D.routedCM h2).ViewRealization Unit univ where
  env := 1
  env_psd := PosSemidef.one
  env_trace := by simp
  I := (D.routedCM h2).O
  op j G k := (D.faultPmat (D.locAt h2 j).2 (F (D.locAt h2 j).1) * G k) ⊗ₖ (1 : Matrix Unit Unit ℂ)
  outc j _ k := flipO (D.basis (D.locAt h2 j).1)
    (flipOf (D.basis (D.locAt h2 j).1) (F (D.locAt h2 j).1)) false (D.locAt h2 j).2 k
  tp j m := (KFam.idealOn_extOne
      ⟨_, fun k => D.faultPmat (D.locAt h2 j).2 (F (D.locAt h2 j).1) *
        (D.routedCM h2).gate j m k⟩).isTP (by
    have h := ((D.routedCM h2).gate_proj j m).tp
    change ∑ k, _ = 1 at h
    change ∑ k, (D.faultPmat _ _ * (D.routedCM h2).gate j m k)ᴴ *
      (D.faultPmat _ _ * (D.routedCM h2).gate j m k) = 1
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D.faultPmat _ _)ᴴ, faultPmat,
      pmat_conjTranspose_mul_self, Matrix.one_mul])
  ideal j hj := absurd (mem_univ j) hj

/-- **A pattern of Pauli faults is a realization of the noise of Definition 14.1 on the circuit
with classical control**: the locations without fault are ideal, and every location acts on its
qubits, given the memory, and on no environment. -/
theorem meets_pauliRouted (h2 : 2 ≤ D.prog.length) (F : D.L → Fault)
    {Φ : Finset (Fin (D.prog.length - 2 + 2))} (hF : ∀ j ∉ Φ, F (D.locAt h2 j).1 = 0) :
    (D.pauliRouted h2 F).Meets Φ ((D.routedCM h2).idealCond Unit)
      ((D.routedCM h2).regCondM (D.routedBlk h2) Unit) := by
  refine ⟨fun j hj m => ?_, fun j m k u u' => ?_⟩
  · have h0 := hF j hj
    refine ⟨fun _ => 1, fun k => ?_, fun a => ?_⟩
    · change (D.faultPmat (D.locAt h2 j).2 (F (D.locAt h2 j).1) *
          (D.routedCM h2).gate j m k) ⊗ₖ (1 : Matrix Unit Unit ℂ) =
        (D.routedCM h2).gate j m (flipO (D.basis (D.locAt h2 j).1)
          (flipOf (D.basis (D.locAt h2 j).1) (F (D.locAt h2 j).1)) false (D.locAt h2 j).2 k) ⊗ₖ
            (1 : Matrix Unit Unit ℂ)
      rw [h0, faultPmat_zero, flipOf_zero, flipO_false, Matrix.one_mul]
      rfl
    · classical
      change ∑ k ∈ univ.filter (fun k => flipO (D.basis (D.locAt h2 j).1)
        (flipOf (D.basis (D.locAt h2 j).1) (F (D.locAt h2 j).1)) false (D.locAt h2 j).2 k = a),
        (1 : Matrix Unit Unit ℂ)ᴴ * 1 = 1
      have key : ∀ {T : Type} [Fintype T] [DecidableEq T] (p : T → Prop) [DecidablePred p]
          (a : T), (∀ k, p k ↔ k = a) → ∑ k ∈ univ.filter p, (1 : Matrix Unit Unit ℂ)ᴴ * 1 = 1 := by
        intro T _ _ p _ a hp
        rw [Finset.filter_congr fun k _ => hp k, Finset.filter_eq']
        simp
      exact key _ a fun k => by rw [h0, flipOf_zero, flipO_false]; rfl
  · change Matrix.IsSupportedOn (X := fun _ : D.Q => F2) (fun σ τ =>
      ((D.faultPmat (D.locAt h2 j).2 (F (D.locAt h2 j).1) * (D.routedCM h2).gate j m k) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) (σ, u) (τ, u')) (D.routedBlk h2 j m)
    have e : (fun σ τ => ((D.faultPmat (D.locAt h2 j).2 (F (D.locAt h2 j).1) *
        (D.routedCM h2).gate j m k) ⊗ₖ (1 : Matrix Unit Unit ℂ)) (σ, u) (τ, u')) =
        kraus (D.basis (D.locAt h2 j).1) (D.locAt h2 j).2 (F (D.locAt h2 j).1)
          ((shOf (D.basis (D.locAt h2 j).1) false (D.locAt h2 j).2).bit k) *
        D.switchOp (D.choicesOn m) (D.locAt h2 j).1 := by
      funext σ τ
      rw [kronecker_apply, Subsingleton.elim u u', Matrix.one_apply_eq, mul_one]
      change (D.faultPmat _ _ * (baseKraus _ _ _ * D.switchOp _ _) :
        Matrix (D.Q → F2) (D.Q → F2) ℂ) σ τ = _
      rw [← Matrix.mul_assoc, faultPmat_mul_baseKraus]
    rw [e]
    exact ((isSupportedOn_kraus _ _ _ _).mono subset_union_left).mul
      ((D.isSupportedOn_switchOp _ _).mono subset_union_right)

end SelectCircuit

end CSSTower
