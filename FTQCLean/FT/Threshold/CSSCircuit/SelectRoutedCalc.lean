/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedFrame
import FTQCLean.FT.ExRec.Hilbert.Memory.Trunc

/-!
# Explicit Pauli frames of the circuits with classical control

The locations of the circuit with classical control of a circuit with selected attempts
(`CSSTower.SelectCircuit.routedCM`) are preparations, controlled-NOTs, measurements and waits,
each after the exchange of its switch, if any (Gottesman, Definition 10.1, Section 14.3.3). This
file makes the Pauli covariance of `FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedFrame` explicit,
in both directions, so that the Pauli frames of the branches of a gadget can be computed
classically.

* **Forward** (Gottesman, Section 6.4): a Pauli operator `X^x Z^z` before a location is, up to a
  scalar, a Pauli operator after it, computed by the classical rules of the Pauli-frame model
  (`CSSTower.RLoc.push`): a preparation clears its qubit, a `CNOT` copies the `X` part from the
  control to the target and the `Z` part from the target to the control, an exchange exchanges;
  the outcome of a preparation or measurement is flipped by the `X` part (the `Z` part in the `X`
  basis) at its qubit (`CSSTower.RLoc.flip`).
* **Backward** (the stabilizer formalism, Gottesman, Sections 3.2 and 6.4): a Pauli operator after
  a location is exactly, with a sign, a Pauli operator before it, when it commutes with the
  prepared or measured observable (`CSSTower.RLoc.back`): a preparation absorbs the stabilizer of
  the prepared state, a measurement of `Z` lets a `Z` on its qubit be multiplied in with the sign
  of the outcome.

For a list of locations with outcome bits these give `CSSTower.pathK_mul_spMat` and
`CSSTower.spMat_mul_pathK`. A circuit with classical control whose gates are such locations
(`HilbertStrip.CMCircuit.RView`, for instance `CSSTower.SelectCircuit.rview`) has every branch with
at most one Pauli fault equal, up to a scalar, to a Pauli operator computed classically times the
ideal operator with outcome bits computed classically
(`HilbertStrip.CMCircuit.RView.branch_eq_of_le_one`).

## Main definitions

* `CSSTower.RLoc`: a location as the circuit applies it: basis bit, shape, exchange.
* `CSSTower.RLoc.push`, `CSSTower.RLoc.flip`, `CSSTower.RLoc.back`: the classical rules.
* `CSSTower.pathK`, `CSSTower.pathPush`, `CSSTower.flipPath`, `CSSTower.pathBack`,
  `CSSTower.pathSgn`: the same for lists of locations with outcome bits.
* `HilbertStrip.CMCircuit.RView`: a circuit with classical control whose gates are locations;
  `HilbertStrip.CMCircuit.RView.trunc`: the same for its first locations.

## Main statements

* `CSSTower.pathK_mul_spMat`: **a Pauli operator moves forward through a list of locations.**
* `CSSTower.spMat_mul_pathK`: **a Pauli operator moves backward through a list of locations.**
* `HilbertStrip.CMCircuit.RView.branch_eq_of_le_one`: **a branch with at most one Pauli fault is
  a Pauli frame times the ideal operator with flipped outcome bits.**
* `CSSTower.SelectCircuit.rview`: the circuit with classical control of a circuit with selected
  attempts is such a circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.2, 6.4 and 14.3.3, Definitions 10.1, 14.1; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset Matrix

namespace CSSTower

open HilbertStrip HilbertStrip.CMCircuit HilbertMB.Kit

/-! ### Pauli operators without phase -/

/-- The Pauli operators without phase `X^x Z^z` of the qubits `Q`, as the pairs `(x, z)`. -/
abbrev SP (Q : Type) : Type := (Q → F2) × (Q → F2)

section PauliOps

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The matrix `X^x Z^z` of a pair `(x, z)`. -/
noncomputable abbrev spMat (v : SP Q) : Matrix (Q → F2) (Q → F2) ℂ := pmat v.1 v.2

/-- The product of two Pauli operators without phase (Gottesman, Section 3.1). -/
theorem spMat_mul_spMat (v w : SP Q) :
    spMat v * spMat w = F2.sign ℂ (v.2 ⬝ᵥ w.1) • spMat (v + w) :=
  pmat_mul_pmat _ _ _ _

/-- A Pauli operator is its phase times its Pauli operator without phase. -/
theorem toMatrix_eq_smul_spMat (P : Pauli Q) :
    Pauli.toMatrix P = Pauli.phaseChar P.phase • spMat (P.x, P.z) := by
  conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P]
  rw [map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
  rfl

/-- **A Pauli operator without phase vanishing on `S` commutes with the operators acting on
`S`.** -/
theorem spMat_commute {S : Finset Q} {A : Matrix (Q → F2) (Q → F2) ℂ}
    (hA : Matrix.IsSupportedOn (X := fun _ : Q => F2) A S) {v : SP Q}
    (hv : ∀ q ∈ S, v.1 q = 0 ∧ v.2 q = 0) : spMat v * A = A * spMat v := by
  refine (Pauli.isSupportedOn_toMatrix (⟨v.1, v.2, 0⟩ : Pauli Q)).commute_of_disjoint hA ?_
  rw [Finset.disjoint_left]
  intro q hq hqS
  rw [GenPauli.mem_support] at hq
  obtain ⟨h1, h2⟩ := hv q hqS
  exact hq.elim (fun h => h h1) fun h => h h2

/-- The pair with the qubit `q` cleared. -/
def clr (q : Q) (v : SP Q) : SP Q :=
  (Function.update v.1 q 0, Function.update v.2 q 0)

/-- **A Pauli operator without phase is its part off `q` times its part on `q`.** -/
theorem spMat_eq_clr_mul (q : Q) (v : SP Q) :
    spMat v = spMat (clr q v) * pmat (Pi.single q (v.1 q)) (Pi.single q (v.2 q)) := by
  rw [spMat, pmat_mul_pmat, dotProduct_single]
  simp only [clr, Function.update_self, zero_mul, F2.sign_zero, one_smul]
  congr 1 <;> funext p <;> by_cases hp : p = q
  · subst hp; simp
  · simp [hp]
  · subst hp; simp
  · simp [hp]

omit [Fintype Q] in
/-- The pair with the qubit `q` cleared vanishes at `q`. -/
theorem clr_self (q : Q) (v : SP Q) : (clr q v).1 q = 0 ∧ (clr q v).2 q = 0 :=
  ⟨Function.update_self .., Function.update_self ..⟩

/-! ### One qubit -/

/-- Moving `X^a Z^c` to the left of the projection of a measurement of `Z` on `q` shifts its
outcome by the bit `a q`. -/
theorem measProjZ_mul_pmat_shift (q : Q) (b : F2) (a c : Q → F2) :
    Pauli.measProj (Pauli.Z q) b * pmat a c = pmat a c * Pauli.measProj (Pauli.Z q) (b + a q) := by
  rw [pmat, FTQCLean.Semantics.measProj_mul_toMatrix]
  congr 2
  simp [GenPauli.toSymp, Pauli.Z, GenPauli.ofZ, Symp.form_mk, dotProduct_single]

/-- Moving `X^a Z^c` to the left of the projection of a measurement of `X` on `q` shifts its
outcome by the bit `c q`. -/
theorem measProjX_mul_pmat_shift (q : Q) (b : F2) (a c : Q → F2) :
    Pauli.measProj (Pauli.X q) b * pmat a c = pmat a c * Pauli.measProj (Pauli.X q) (b + c q) := by
  rw [pmat, FTQCLean.Semantics.measProj_mul_toMatrix]
  congr 2
  simp [GenPauli.toSymp, Pauli.X, GenPauli.ofX, Symp.form_mk, dotProduct_single]

/-- A `Z` on `q` before the projection of a measurement of `Z` on `q` is its sign. -/
theorem pmatZ_mul_measProjZ (q : Q) (t b : F2) :
    pmat 0 (Pi.single q t) * Pauli.measProj (Pauli.Z q) b =
      F2.sign ℂ (t * b) • Pauli.measProj (Pauli.Z q) b := by
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · rw [Pi.single_zero, pmat_zero_zero, Matrix.one_mul, zero_mul, F2.sign_zero, one_smul]
  · rw [measProj_Z, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      pmat_mul_pmat, dotProduct_zero, F2.sign_zero, one_smul, add_zero, F2.vec_add_self,
      pmat_zero_zero, one_mul]
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp <;> module

/-- An `X` on `q` before the projection of a measurement of `X` on `q` is its sign. -/
theorem pmatX_mul_measProjX (q : Q) (t b : F2) :
    pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.X q) b =
      F2.sign ℂ (t * b) • Pauli.measProj (Pauli.X q) b := by
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · rw [Pi.single_zero, pmat_zero_zero, Matrix.one_mul, zero_mul, F2.sign_zero, one_smul]
  · rw [measProj_X, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      pmat_mul_pmat, zero_dotProduct, F2.sign_zero, one_smul, add_zero, F2.vec_add_self,
      pmat_zero_zero, one_mul]
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp <;> module

/-- The exchange of two qubits moves a Pauli operator without phase to the exchanged one. -/
theorem swap_mul_pmat (a b : Q) (x z : Q → F2) :
    Clifford.swap a b * pmat x z =
      pmat (x ∘ Equiv.swap a b) (z ∘ Equiv.swap a b) * Clifford.swap a b := by
  have hf : Function.Involutive fun s : Q → F2 => s ∘ Equiv.swap a b := fun s => by
    funext i
    simp
  exact Clifford.permMat_mul_toMatrix hf (PauliAut.swap a b) (fun P => by
      funext i
      simp [PauliAut.swap, PauliAut.perm, GenPauli.reindex]) (fun _ => rfl) ⟨x, z, 0⟩

end PauliOps

/-! ### Locations and their classical rules -/

/-- **A location of a circuit with classical control, as the circuit applies it** (Gottesman,
Definition 10.1, Section 14.3.3): its basis bit, its shape, and the exchange of two qubits made
before it, at a switch. -/
structure RLoc (Q : Type) where
  /-- The basis bit: `|+⟩`, the measurement of `X`, the `CNOT` from the second qubit. -/
  β : Bool
  /-- The shape. -/
  op : Op Q
  /-- The exchange of two qubits made before the location, if any. -/
  sw : Option (Q × Q)

section Rules

variable {Q : Type} [DecidableEq Q]

/-- The exchange of the two qubits of `sw`, if any, on a bit vector. -/
def swVec : Option (Q × Q) → (Q → F2) → Q → F2
  | some p, v => v ∘ Equiv.swap p.1 p.2
  | none, v => v

/-- The exchange of the two qubits of `sw`, if any, on a pair. -/
def swSP (sw : Option (Q × Q)) (v : SP Q) : SP Q :=
  (swVec sw v.1, swVec sw v.2)

/-- An exchange done twice does nothing. -/
theorem swSP_swSP (sw : Option (Q × Q)) (v : SP Q) : swSP sw (swSP sw v) = v := by
  cases sw with
  | none => rfl
  | some p =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp [swSP, swVec]

/-- The `X` part of a Pauli operator after a shape with the basis `β` (as in the X
picture `CSSTower.step` with zero random bits): a preparation clears its qubit, a `CNOT` adds the
control to the target. -/
def opX : Bool → Op Q → (Q → F2) → Q → F2
  | _, .prep q, v => Function.update v q 0
  | false, .cnot a c _, v => Function.update v c (v c + v a)
  | true, .cnot a c _, v => Function.update v a (v a + v c)
  | _, .meas _, v => v
  | _, .wait _, v => v

/-- **The Pauli operator after a shape with the basis `β`** of a Pauli operator before it: its
`X` part in the basis `β`, its `Z` part in the other basis (the X and Z pictures of
`CSSTower.step`). -/
def opPush (β : Bool) (op : Op Q) (v : SP Q) : SP Q :=
  (opX β op v.1, opX (!β) op v.2)

/-- The bit at `q` of the part of a Pauli operator that a preparation or measurement with the
basis `β` on `q` sees: the `X` part for `|0⟩` and `Z`, the `Z` part for `|+⟩` and `X`. -/
def obsBit (β : Bool) (q : Q) (v : SP Q) : F2 :=
  if β then v.2 q else v.1 q

/-- **The flip of the outcome bit of a shape with the basis `β`** by a Pauli operator before it. -/
def opFlip (β : Bool) : Op Q → SP Q → Bool
  | .prep q, v => decide (obsBit β q v = 1)
  | .meas q, v => decide (obsBit β q v = 1)
  | .cnot .., _ => false
  | .wait _, _ => false

/-- A measurement. -/
def opIsMeas : Op Q → Bool
  | .meas _ => true
  | _ => false

/-- **The Pauli operator before a shape with the basis `β`** of a Pauli operator after it, exactly
with a sign: a preparation absorbs the stabilizer of its state, a measurement commutes with the
Pauli operators commuting with its observable and lets the observable be multiplied in (if `s`),
with the sign of the outcome; `none` if the Pauli operator does not commute with the prepared or
measured observable. -/
def opBack (β s : Bool) : Op Q → SP Q → Option (SP Q)
  | .prep q, v => if obsBit β q v = 0 then some (clr q v) else none
  | .cnot a c h, v => some (opPush β (.cnot a c h) v)
  | .meas q, v =>
    if obsBit β q v = 0 then
      some (if s then (if β then (v.1 + Pi.single q 1, v.2) else (v.1, v.2 + Pi.single q 1))
        else v)
    else none
  | .wait _, v => some v

/-- The qubits of the exchange `sw`, if any. -/
def swBlk : Option (Q × Q) → Finset Q
  | some p => {p.1, p.2}
  | none => ∅

namespace RLoc

/-- The qubits of a location: those of its shape and of its exchange. -/
def qubits (i : RLoc Q) : Finset Q :=
  i.op.supp.toFinset ∪ swBlk i.sw

/-- The Pauli operator after a location of a Pauli operator before it. -/
def push (i : RLoc Q) (v : SP Q) : SP Q :=
  opPush i.β i.op (swSP i.sw v)

/-- The flip of the outcome bit of a location by a Pauli operator before it. -/
def flip (i : RLoc Q) (v : SP Q) : Bool :=
  opFlip i.β i.op (swSP i.sw v)

/-- The Pauli operator before a location of a Pauli operator after it, the observable of a
measurement multiplied in if `s`. -/
def back (i : RLoc Q) (s : Bool) (v : SP Q) : Option (SP Q) :=
  (opBack i.β s i.op v).map (swSP i.sw)

/-- A measurement. -/
def isMeas (i : RLoc Q) : Bool :=
  opIsMeas i.op

end RLoc

end Rules

/-! ### The Kraus operators of the locations -/

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The exchange of the two qubits of `sw`, if any. -/
noncomputable def swMat : Option (Q × Q) → Matrix (Q → F2) (Q → F2) ℂ
  | some p => Clifford.swap p.1 p.2
  | none => 1

/-- **The ideal Kraus operator of a location** with the outcome bit `b`: the exchange, then the
Kraus operator of the shape. -/
noncomputable def RLoc.kraus (i : RLoc Q) (b : Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  baseKraus i.β i.op b * swMat i.sw

/-- An exchange moves a Pauli operator to the exchanged one. -/
theorem swMat_mul_spMat (sw : Option (Q × Q)) (v : SP Q) :
    swMat sw * spMat v = spMat (swSP sw v) * swMat sw := by
  cases sw with
  | none => rw [swMat, Matrix.one_mul, Matrix.mul_one]; rfl
  | some p => exact swap_mul_pmat p.1 p.2 v.1 v.2

/-- The Kraus operators of a preparation of `|0⟩`. -/
theorem baseKraus_prep_false' (q : Q) (b : Bool) :
    baseKraus false (.prep q) b =
      pmat (Pi.single q (F2.ofBool b)) 0 * Pauli.measProj (Pauli.Z q) (F2.ofBool b) := by
  simp [baseKraus, toF_single]

/-- The Kraus operators of a preparation of `|+⟩`. -/
theorem baseKraus_prep_true' (q : Q) (b : Bool) :
    baseKraus true (.prep q) b =
      pmat 0 (Pi.single q (F2.ofBool b)) * Pauli.measProj (Pauli.X q) (F2.ofBool b) := by
  simp [baseKraus, toF_single]

/-- `X^s Z^u` on one qubit is `X^s` times `Z^u`. -/
theorem pmat_single_eq_X_mul_Z (q : Q) (s u : F2) :
    pmat (Pi.single q s) (Pi.single q u) = pmat (Pi.single q s) 0 * pmat 0 (Pi.single q u) := by
  rw [pmat_mul_pmat, zero_dotProduct, F2.sign_zero, one_smul, add_zero, zero_add]

/-- `X^s Z^u` on one qubit is, with a sign, `Z^u` times `X^s`. -/
theorem pmat_single_eq_Z_mul_X (q : Q) (s u : F2) :
    pmat (Pi.single q s) (Pi.single q u) =
      F2.sign ℂ (u * s) • (pmat 0 (Pi.single q u) * pmat (Pi.single q s) 0) := by
  rw [pmat_mul_pmat, single_dotProduct, Pi.single_eq_same, smul_smul, F2.sign_mul_self,
    one_smul, add_zero, zero_add]

/-- **A preparation moves a Pauli operator on its qubit forward**, flipping its outcome. -/
theorem prep_mul_pmat_single (β : Bool) (q : Q) (b : Bool) (t u : F2) :
    ∃ c : ℂ, baseKraus β (.prep q) b * pmat (Pi.single q t) (Pi.single q u) =
      c • baseKraus β (.prep q) (xor b (decide ((if β then u else t) = 1))) := by
  cases β
  · simp only [Bool.false_eq_true, ite_false, baseKraus_prep_false', F2.ofBool_xor,
      F2.ofBool_decide]
    refine ⟨F2.sign ℂ (u * (F2.ofBool b + t)), ?_⟩
    rw [Matrix.mul_assoc, measProjZ_mul_pmat_shift, Pi.single_eq_same, ← Matrix.mul_assoc,
      pmat_mul_pmat, zero_dotProduct, F2.sign_zero, one_smul, ← Pi.single_add, zero_add,
      pmat_single_eq_X_mul_Z, Matrix.mul_assoc, pmatZ_mul_measProjZ, Matrix.mul_smul]
  · simp only [ite_true, baseKraus_prep_true', F2.ofBool_xor, F2.ofBool_decide]
    refine ⟨F2.sign ℂ (F2.ofBool b * t) * F2.sign ℂ ((F2.ofBool b + u) * t) *
      F2.sign ℂ (t * (F2.ofBool b + u)), ?_⟩
    rw [Matrix.mul_assoc, measProjX_mul_pmat_shift, Pi.single_eq_same, ← Matrix.mul_assoc,
      pmat_mul_pmat, single_dotProduct, Pi.single_eq_same, zero_add, ← Pi.single_add,
      pmat_single_eq_Z_mul_X, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      pmatX_mul_measProjX, Matrix.mul_smul, smul_smul, smul_smul]

/-- **A preparation absorbs a Pauli operator on its qubit commuting with the prepared state.** -/
theorem pmat_single_mul_prep (β : Bool) (q : Q) (b : Bool) {t u : F2}
    (h : (if β then u else t) = 0) :
    pmat (Pi.single q t) (Pi.single q u) * baseKraus β (.prep q) b = baseKraus β (.prep q) b := by
  cases β
  · simp only [Bool.false_eq_true, ite_false] at h
    subst h
    rw [baseKraus_prep_false', Pi.single_zero, ← Matrix.mul_assoc, pmat_mul_pmat,
      single_dotProduct, Pi.single_eq_same, zero_add, add_zero, pmat_single_eq_X_mul_Z,
      Matrix.smul_mul, Matrix.mul_assoc, pmatZ_mul_measProjZ, Matrix.mul_smul, smul_smul,
      mul_comm u, F2.sign_mul_self, one_smul]
  · simp only [ite_true] at h
    subst h
    rw [baseKraus_prep_true', Pi.single_zero, ← Matrix.mul_assoc, pmat_mul_pmat,
      zero_dotProduct, F2.sign_zero, one_smul, add_zero, zero_add, pmat_single_eq_Z_mul_X,
      Matrix.smul_mul, Matrix.mul_assoc, pmatX_mul_measProjX, Matrix.mul_smul, smul_smul,
      mul_comm t, F2.sign_mul_self, one_smul]

/-- **A `CNOT` moves a Pauli operator forward**: the `X` part from the control to the target, the
`Z` part from the target to the control. -/
theorem cnot_mul_spMat (β : Bool) {a c : Q} (h : a ≠ c) (b : Bool) (v : SP Q) :
    baseKraus β (.cnot a c h) b * spMat v =
      spMat (opPush β (.cnot a c h) v) * baseKraus β (.cnot a c h) b := by
  cases b
  · cases β
    · exact Clifford.cnot_mul_toMatrix a c h ⟨v.1, v.2, 0⟩
    · exact Clifford.cnot_mul_toMatrix c a (Ne.symm h) ⟨v.1, v.2, 0⟩
  · simp [baseKraus]

omit [Fintype Q] in
/-- The push through a `CNOT` is an involution. -/
theorem opPush_cnot_opPush (β : Bool) {a c : Q} (h : a ≠ c) (v : SP Q) :
    opPush β (.cnot a c h) (opPush β (.cnot a c h) v) = v := by
  have h2 : ∀ x y : F2, x + y + y = x := fun x y => by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  cases β <;>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    by_cases hia : i = a <;> by_cases hic : i = c <;>
    simp_all [opPush, opX, Ne.symm h]

/-- **The Kraus operators of a shape move a Pauli operator forward**, up to a scalar, flipping
the outcome bit (Gottesman, Section 6.4). -/
theorem baseKraus_mul_spMat (β : Bool) (op : Op Q) (b : Bool) (v : SP Q) :
    ∃ c : ℂ, baseKraus β op b * spMat v =
      c • (spMat (opPush β op v) * baseKraus β op (xor b (opFlip β op v))) := by
  cases op with
  | prep q =>
    obtain ⟨c, hc⟩ := prep_mul_pmat_single β q b (v.1 q) (v.2 q)
    refine ⟨c, ?_⟩
    have hcomm := spMat_commute (isSupportedOn_baseKraus β (.prep q) b)
      (v := clr q v) (fun p hp => by
        simp only [Op.supp, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_singleton] at hp
        subst hp
        exact clr_self p v)
    have hpush : opPush β (.prep q) v = clr q v := by cases β <;> rfl
    rw [spMat_eq_clr_mul q v, ← Matrix.mul_assoc, ← hcomm, Matrix.mul_assoc, hc, hpush,
      Matrix.mul_smul]
    cases β <;> rfl
  | cnot a c h =>
    refine ⟨1, ?_⟩
    rw [one_smul, cnot_mul_spMat, show opFlip β (.cnot a c h) v = false from rfl,
      Bool.xor_false]
  | meas q =>
    refine ⟨1, ?_⟩
    rw [one_smul]
    cases β
    · change Pauli.measProj (Pauli.Z q) (F2.ofBool b) * pmat v.1 v.2 =
        pmat v.1 v.2 * Pauli.measProj (Pauli.Z q) (F2.ofBool (xor b (decide (v.1 q = 1))))
      rw [measProjZ_mul_pmat_shift, F2.ofBool_xor, F2.ofBool_decide]
    · change Pauli.measProj (Pauli.X q) (F2.ofBool b) * pmat v.1 v.2 =
        pmat v.1 v.2 * Pauli.measProj (Pauli.X q) (F2.ofBool (xor b (decide (v.2 q = 1))))
      rw [measProjX_mul_pmat_shift, F2.ofBool_xor, F2.ofBool_decide]
  | wait q =>
    refine ⟨1, ?_⟩
    cases b <;> simp [baseKraus, opPush, opX, opFlip]

/-- The Kraus operators of a measurement of `Z`. -/
theorem baseKraus_meas_false (q : Q) (b : Bool) :
    baseKraus false (.meas q) b = Pauli.measProj (Pauli.Z q) (F2.ofBool b) := by
  simp [baseKraus]

/-- The Kraus operators of a measurement of `X`. -/
theorem baseKraus_meas_true (q : Q) (b : Bool) :
    baseKraus true (.meas q) b = Pauli.measProj (Pauli.X q) (F2.ofBool b) := by
  simp [baseKraus]

/-- A Pauli operator without `X` at `q` commutes with a measurement of `Z` on `q`. -/
theorem measZ_pass (q : Q) (b : F2) {v : SP Q} (hq : v.1 q = 0) :
    spMat v * Pauli.measProj (Pauli.Z q) b = Pauli.measProj (Pauli.Z q) b * spMat v := by
  rw [measProjZ_mul_pmat_shift, hq, add_zero]

/-- A Pauli operator without `X` at `q` before a measurement of `Z` on `q` takes a `Z` on `q`,
with the sign of the outcome. -/
theorem measZ_strip (q : Q) (b : F2) {x z : Q → F2} (hq : x q = 0) :
    pmat x z * Pauli.measProj (Pauli.Z q) b =
      F2.sign ℂ b • (Pauli.measProj (Pauli.Z q) b * pmat x (z + Pi.single q 1)) := by
  have hZ : pmat x (z + Pi.single q 1) = pmat x z * pmat 0 (Pi.single q 1) := by
    rw [pmat_mul_pmat, dotProduct_zero, F2.sign_zero, one_smul, add_zero]
  rw [measProjZ_mul_pmat_shift, hq, add_zero, hZ, Matrix.mul_assoc, pmatZ_mul_measProjZ,
    one_mul, Matrix.mul_smul, smul_smul, F2.sign_mul_self, one_smul]

/-- A Pauli operator without `Z` at `q` commutes with a measurement of `X` on `q`. -/
theorem measX_pass (q : Q) (b : F2) {v : SP Q} (hq : v.2 q = 0) :
    spMat v * Pauli.measProj (Pauli.X q) b = Pauli.measProj (Pauli.X q) b * spMat v := by
  rw [measProjX_mul_pmat_shift, hq, add_zero]

/-- A Pauli operator without `Z` at `q` before a measurement of `X` on `q` takes an `X` on `q`,
with the sign of the outcome. -/
theorem measX_strip (q : Q) (b : F2) {x z : Q → F2} (hq : z q = 0) :
    pmat x z * Pauli.measProj (Pauli.X q) b =
      F2.sign ℂ b • (Pauli.measProj (Pauli.X q) b * pmat (x + Pi.single q 1) z) := by
  have hX : pmat (x + Pi.single q 1) z = pmat x z * pmat (Pi.single q 1) 0 := by
    rw [pmat_mul_pmat, dotProduct_single, hq, zero_mul, F2.sign_zero, one_smul, add_zero]
  rw [measProjX_mul_pmat_shift, hq, add_zero, hX, Matrix.mul_assoc, pmatX_mul_measProjX,
    one_mul, Matrix.mul_smul, smul_smul, F2.sign_mul_self, one_smul]

/-- **A measurement moves a Pauli operator backward**, exactly with a sign. -/
theorem spMat_mul_baseKraus_meas (β s : Bool) (q : Q) (b : Bool) {v w : SP Q}
    (h : opBack β s (.meas q) v = some w) :
    spMat v * baseKraus β (.meas q) b =
      F2.sign ℂ (F2.ofBool (s && b)) • (baseKraus β (.meas q) b * spMat w) := by
  obtain ⟨x, z⟩ := v
  cases β <;> cases s
  · have h0 : x q = 0 := by by_contra h0; simp [opBack, obsBit, h0] at h
    have hw : w = (x, z) := by simpa [opBack, obsBit, h0] using h.symm
    subst hw
    rw [baseKraus_meas_false, Bool.false_and, F2.ofBool_false, F2.sign_zero, one_smul]
    exact measZ_pass q _ h0
  · have h0 : x q = 0 := by by_contra h0; simp [opBack, obsBit, h0] at h
    have hw : w = (x, z + Pi.single q 1) := by simpa [opBack, obsBit, h0] using h.symm
    subst hw
    rw [baseKraus_meas_false, Bool.true_and]
    exact measZ_strip q _ h0
  · have h0 : z q = 0 := by by_contra h0; simp [opBack, obsBit, h0] at h
    have hw : w = (x, z) := by simpa [opBack, obsBit, h0] using h.symm
    subst hw
    rw [baseKraus_meas_true, Bool.false_and, F2.ofBool_false, F2.sign_zero, one_smul]
    exact measX_pass q _ h0
  · have h0 : z q = 0 := by by_contra h0; simp [opBack, obsBit, h0] at h
    have hw : w = (x + Pi.single q 1, z) := by simpa [opBack, obsBit, h0] using h.symm
    subst hw
    rw [baseKraus_meas_true, Bool.true_and]
    exact measX_strip q _ h0

/-- **The Kraus operators of a shape move a Pauli operator backward**, exactly with a sign, when
it commutes with the prepared or measured observable (Gottesman, Sections 3.2 and 6.4). -/
theorem spMat_mul_baseKraus (β s : Bool) (op : Op Q) (b : Bool) {v w : SP Q}
    (h : opBack β s op v = some w) :
    spMat v * baseKraus β op b =
      F2.sign ℂ (F2.ofBool (s && opIsMeas op && b)) • (baseKraus β op b * spMat w) := by
  cases op with
  | prep q =>
    simp only [opBack] at h
    split_ifs at h with h0
    cases h
    have hcomm := spMat_commute (isSupportedOn_baseKraus β (.prep q) b)
      (v := clr q v) (fun p hp => by
        simp only [Op.supp, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_singleton] at hp
        subst hp
        exact clr_self p v)
    rw [spMat_eq_clr_mul q v, Matrix.mul_assoc, pmat_single_mul_prep β q b h0, hcomm,
      show opIsMeas (.prep q) = false from rfl, Bool.and_false, Bool.false_and,
      F2.ofBool_false, F2.sign_zero, one_smul]
  | cnot a c hac =>
    cases h
    conv_lhs => rw [← opPush_cnot_opPush β hac v]
    rw [← cnot_mul_spMat, show opIsMeas (.cnot a c hac) = false from rfl, Bool.and_false,
      Bool.false_and, F2.ofBool_false, F2.sign_zero, one_smul]
  | meas q =>
    rw [show opIsMeas (.meas q) = true from rfl, Bool.and_true]
    exact spMat_mul_baseKraus_meas β s q b h
  | wait q =>
    cases h
    cases b <;> simp [baseKraus, opIsMeas]

/-- **A location moves a Pauli operator forward**, up to a scalar, flipping its outcome bit. -/
theorem RLoc.kraus_mul_spMat (i : RLoc Q) (b : Bool) (v : SP Q) :
    ∃ c : ℂ, i.kraus b * spMat v = c • (spMat (i.push v) * i.kraus (xor b (i.flip v))) := by
  obtain ⟨c, hc⟩ := baseKraus_mul_spMat i.β i.op b (swSP i.sw v)
  refine ⟨c, ?_⟩
  rw [RLoc.kraus, Matrix.mul_assoc, swMat_mul_spMat, ← Matrix.mul_assoc, hc, Matrix.smul_mul,
    Matrix.mul_assoc]
  rfl

/-- **A location moves a Pauli operator backward**, exactly with a sign. -/
theorem RLoc.spMat_mul_kraus (i : RLoc Q) (s b : Bool) {v w : SP Q} (h : i.back s v = some w) :
    spMat v * i.kraus b = F2.sign ℂ (F2.ofBool (s && i.isMeas && b)) • (i.kraus b * spMat w) := by
  obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 h
  have hsw : swMat i.sw * spMat (swSP i.sw w') = spMat w' * swMat i.sw := by
    rw [swMat_mul_spMat, swSP_swSP]
  rw [RLoc.kraus, ← Matrix.mul_assoc, spMat_mul_baseKraus i.β s i.op b hw', Matrix.smul_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, hsw]
  rfl

end Kraus

/-! ### Lists of locations -/

section PathRules

variable {Q : Type} [DecidableEq Q]

/-- **The Pauli operator after a list of locations** of a Pauli operator before it. -/
def pathPush : List (RLoc Q) → SP Q → SP Q
  | [], v => v
  | i :: L, v => pathPush L (i.push v)

/-- **The flips of the outcome bits of a list of locations** by a Pauli operator before it: the
outcome bits with the flips added. -/
def flipPath : List (RLoc Q × Bool) → SP Q → List (RLoc Q × Bool)
  | [], _ => []
  | i :: L, v => (i.1, xor i.2 (i.1.flip v)) :: flipPath L (i.1.push v)

/-- **The Pauli operator before a list of locations** of a Pauli operator after it, the observable
of the measurement at position `k` multiplied in if `ss` has `true` at `k`. -/
def pathBack : List (RLoc Q) → List Bool → SP Q → Option (SP Q)
  | [], _, v => some v
  | i :: L, ss, v => (pathBack L ss.tail v).bind (i.back (ss.headD false))

/-- The sign bit of `pathBack`: the sum of the outcome bits of the measurements whose observable
is multiplied in. -/
def pathSgn : List (RLoc Q × Bool) → List Bool → Bool
  | [], _ => false
  | i :: L, ss => xor (ss.headD false && i.1.isMeas && i.2) (pathSgn L ss.tail)

omit [DecidableEq Q] in
/-- The flips do not change the locations. -/
theorem map_fst_flipPath [DecidableEq Q] :
    ∀ (L : List (RLoc Q × Bool)) (v : SP Q), (flipPath L v).map Prod.fst = L.map Prod.fst
  | [], _ => rfl
  | i :: L, v => by rw [flipPath, List.map_cons, map_fst_flipPath L, List.map_cons]

end PathRules

section Path

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The ideal operator of a list of locations with outcome bits**, in time order: the first
location acts first. -/
noncomputable def pathK : List (RLoc Q × Bool) → Matrix (Q → F2) (Q → F2) ℂ
  | [] => 1
  | i :: L => pathK L * i.1.kraus i.2

theorem pathK_nil : pathK ([] : List (RLoc Q × Bool)) = 1 :=
  rfl

theorem pathK_cons (i : RLoc Q × Bool) (L : List (RLoc Q × Bool)) :
    pathK (i :: L) = pathK L * i.1.kraus i.2 :=
  rfl

/-- The ideal operator of a concatenation: the later locations act after the earlier ones. -/
theorem pathK_append (L₁ L₂ : List (RLoc Q × Bool)) : pathK (L₁ ++ L₂) = pathK L₂ * pathK L₁ := by
  induction L₁ with
  | nil => rw [List.nil_append, pathK_nil, Matrix.mul_one]
  | cons i L₁ ih => rw [List.cons_append, pathK_cons, ih, pathK_cons, Matrix.mul_assoc]

/-- **A Pauli operator moves forward through a list of locations**, up to a scalar, the outcome
bits being flipped (Gottesman, Section 6.4). -/
theorem pathK_mul_spMat : ∀ (L : List (RLoc Q × Bool)) (v : SP Q), ∃ c : ℂ,
    pathK L * spMat v = c • (spMat (pathPush (L.map Prod.fst) v) * pathK (flipPath L v))
  | [], v => ⟨1, by rw [pathK_nil, Matrix.one_mul, one_smul, List.map_nil, pathPush, flipPath,
      pathK_nil, Matrix.mul_one]⟩
  | i :: L, v => by
    obtain ⟨c₁, h₁⟩ := i.1.kraus_mul_spMat i.2 v
    obtain ⟨c₂, h₂⟩ := pathK_mul_spMat L (i.1.push v)
    refine ⟨c₁ * c₂, ?_⟩
    rw [pathK_cons, Matrix.mul_assoc, h₁, Matrix.mul_smul, ← Matrix.mul_assoc, h₂,
      Matrix.smul_mul, smul_smul, Matrix.mul_assoc, List.map_cons, pathPush, flipPath,
      pathK_cons]

/-- **A Pauli operator moves backward through a list of locations**, exactly with a sign, when the
classical pull-back succeeds (Gottesman, Sections 3.2 and 6.4). -/
theorem spMat_mul_pathK : ∀ (L : List (RLoc Q × Bool)) (ss : List Bool) {v w : SP Q},
    pathBack (L.map Prod.fst) ss v = some w →
    spMat v * pathK L = F2.sign ℂ (F2.ofBool (pathSgn L ss)) • (pathK L * spMat w)
  | [], _, v, w, h => by
    cases h
    rw [pathK_nil, Matrix.one_mul, Matrix.mul_one, pathSgn, F2.ofBool_false, F2.sign_zero,
      one_smul]
  | i :: L, ss, v, w, h => by
    rw [List.map_cons, pathBack, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hw⟩ := h
    rw [pathK_cons, ← Matrix.mul_assoc, spMat_mul_pathK L ss.tail hu, Matrix.smul_mul,
      Matrix.mul_assoc, i.1.spMat_mul_kraus _ _ hw, Matrix.mul_smul, smul_smul,
      ← F2.sign_add, ← F2.ofBool_xor, ← Matrix.mul_assoc, pathSgn, Bool.xor_comm]

end Path

end CSSTower

namespace HilbertStrip.CMCircuit

open CSSTower

variable {n : ℕ} {M Out Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A circuit with classical control whose gates are routed CSS locations** (Gottesman,
Definition 10.1): the gate of `j` from the memory `m` with the outcome `o` is the Kraus operator of
a location, read off `j` and `m`, with an outcome bit read off `o`. -/
structure RView (C : CMCircuit n (Q → F2) M Out) where
  /-- The location applied at `j` from the memory `m`. -/
  loc : Fin (n + 2) → M → RLoc Q
  /-- The outcome bit of an outcome of `j`. -/
  bit : ∀ j, C.O j → Bool
  /-- The gates are the Kraus operators of the locations. -/
  gate_eq : ∀ j m o, C.gate j m o = (loc j m).kraus (bit j o)

namespace RView

variable {C : CMCircuit n (Q → F2) M Out} (V : C.RView)

/-- **The locations of a list with outcome bits**: from the memory `m`, the memory being updated by
the reported outcomes `o`, the outcome bits read off `q`. -/
def path : ∀ l : List (Fin (n + 2)), M → C.OPath l → C.OPath l → List (RLoc Q × Bool)
  | [], _, _, _ => []
  | x :: l, m, o, q => (V.loc x m, V.bit x q.1) :: path l (C.upd x m o.1) o.2 q.2

/-- **The ideal operator of a list of locations is that of its locations with outcome bits.** -/
theorem gatePath_eq : ∀ (l : List (Fin (n + 2))) (m : M) (o q : C.OPath l),
    C.gatePath l m o q = pathK (V.path l m o q)
  | [], _, _, _ => rfl
  | x :: l, m, o, q => by
    change C.gatePath l (C.upd x m o.1) o.2 q.2 * C.gate x m q.1 =
      pathK (V.path l (C.upd x m o.1) o.2 q.2) * (V.loc x m).kraus (V.bit x q.1)
    rw [gatePath_eq l, V.gate_eq]

/-- **A branch without faults is the ideal operator with the reported outcome bits.** -/
theorem branch_eq_of_forall_notMem (F : Finset (Fin (n + 2)))
    (Ts : Fin (n + 2) → M → Set (Matrix (Q → F2) (Q → F2) ℂ)) :
    ∀ (l : List (Fin (n + 2))) (m : M) (o : C.OPath l), (∀ x ∈ l, x ∉ F) →
      ∀ T ∈ C.branchSet F Ts l m o, T = pathK (V.path l m o o)
  | [], _, _, _, T, hT => hT
  | x :: l, m, o, hF, T, hT => by
    obtain ⟨t, ht, hx⟩ := hT
    rcases hx with ⟨hxF, _⟩ | ⟨_, rfl⟩
    · exact absurd hxF (hF x List.mem_cons_self)
    · rw [branch_eq_of_forall_notMem F Ts l _ o.2 (fun y hy => hF y (List.mem_cons_of_mem x hy))
        t ht, V.gate_eq]
      rfl

/-- **A branch with at most one Pauli fault is a Pauli frame times the ideal operator with
flipped outcome bits** (Gottesman, Sections 6.4 and 14.3.3): either no location of `l` is faulty,
or the faulty location is a location `x ∈ F` applied from the memory `m'`, at the position
`L₁ ++ (V.loc x m', b₀) :: L₂`; its Pauli operator `v` acts on `blk x m'` and its instrument gives
the outcome bit `b`; then `v` moves forward through `L₂`, flipping its outcome bits. -/
theorem branch_eq_of_le_one (blk : Fin (n + 2) → M → Finset Q) (F : Finset (Fin (n + 2))) :
    ∀ (l : List (Fin (n + 2))) (m : M) (o : C.OPath l), (l.filter (· ∈ F)).length ≤ 1 →
      ∀ T ∈ C.branchSet F (fun x m => PauliLift.pauliMats (blk x m)) l m o,
        T = pathK (V.path l m o o) ∨
        ∃ (L₁ : List (RLoc Q × Bool)) (x : Fin (n + 2)) (m' : M) (b₀ : Bool)
          (L₂ : List (RLoc Q × Bool)), x ∈ F ∧ V.path l m o o = L₁ ++ (V.loc x m', b₀) :: L₂ ∧
          ∃ (v : SP Q) (b : Bool) (c : ℂ), (∀ q ∉ blk x m', v.1 q = 0 ∧ v.2 q = 0) ∧
            T = c • (spMat (pathPush (L₂.map Prod.fst) v) *
              pathK (L₁ ++ (V.loc x m', b) :: flipPath L₂ v))
  | [], _, _, _, T, hT => Or.inl hT
  | x :: l, m, o, hF, T, hT => by
    obtain ⟨t, ht, hx⟩ := hT
    rcases hx with ⟨hxF, Y, hY, qx, rfl⟩ | ⟨hxF, rfl⟩
    · rw [List.filter_cons_of_pos (by simpa using hxF), List.length_cons] at hF
      have hnil : l.filter (· ∈ F) = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hl : ∀ y ∈ l, y ∉ F := fun y hy hyF => by
        have : y ∈ l.filter (· ∈ F) := List.mem_filter.2 ⟨hy, decide_eq_true hyF⟩
        rw [hnil] at this
        exact List.not_mem_nil this
      have ht' := V.branch_eq_of_forall_notMem F _ l _ o.2 hl t ht
      obtain ⟨P, hP, rfl⟩ := hY
      obtain ⟨c, hc⟩ := pathK_mul_spMat (V.path l (C.upd x m o.1) o.2 o.2) (P.x, P.z)
      refine Or.inr ⟨[], x, m, V.bit x o.1, V.path l (C.upd x m o.1) o.2 o.2, hxF, rfl,
        (P.x, P.z), V.bit x qx, Pauli.phaseChar P.phase * c, fun q hq => ?_, ?_⟩
      · have hq' : q ∉ P.support := fun h => hq (hP h)
        rw [GenPauli.mem_support, not_or, not_not, not_not] at hq'
        exact hq'
      · rw [ht', toMatrix_eq_smul_spMat, V.gate_eq, Matrix.smul_mul, Matrix.mul_smul,
          ← Matrix.mul_assoc, hc, Matrix.smul_mul, smul_smul, List.nil_append, pathK_cons,
          Matrix.mul_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hxF)] at hF
      rcases branch_eq_of_le_one blk F l _ o.2 hF t ht with ht' | ⟨L₁, y, m', b₀, L₂, hyF, hL,
        v, b, c, hv, ht'⟩
      · left
        rw [ht', V.gate_eq]
        rfl
      · right
        refine ⟨(V.loc x m, V.bit x o.1) :: L₁, y, m', b₀, L₂, hyF, ?_, v, b, c, hv, ?_⟩
        · change (V.loc x m, V.bit x o.1) :: V.path l (C.upd x m o.1) o.2 o.2 = _
          rw [hL]
          rfl
        · rw [ht', V.gate_eq, Matrix.smul_mul, Matrix.mul_assoc, List.cons_append, pathK_cons]

/-- **The view of the first `n' + 2` locations.** -/
def trunc {n' : ℕ} (h : n' ≤ n) : (C.trunc n' h).RView where
  loc j := V.loc (truncEmb h j)
  bit j := V.bit (truncEmb h j)
  gate_eq j := V.gate_eq (truncEmb h j)

end RView

end HilbertStrip.CMCircuit

namespace CSSTower.SelectCircuit

open HilbertStrip HilbertStrip.CMCircuit HilbertMB.Kit

variable {Out : Type} (D : SelectCircuit Out)

/-- **The location of the circuit with classical control at `j` from the memory `m`**: the
location of `D` with its basis, after the exchange of its switch at the choices read off `m`. -/
def rloc (h2 : 2 ≤ D.prog.length) (j : Fin (D.prog.length - 2 + 2)) (m : D.L → Bool) :
    RLoc D.Q :=
  ⟨D.basis (D.locAt h2 j).1, (D.locAt h2 j).2,
    (D.movesInto (D.choicesOn m) (D.locAt h2 j).1).head?⟩

/-- The exchange of a switch is that of its first move. -/
theorem swMat_head_movesInto (c : Choice D.Q D.L) (j : D.L) :
    swMat (D.movesInto c j).head? = D.switchOp c j := by
  unfold switchOp
  rcases (D.movesInto c j).head? with _ | p <;> rfl

/-- The qubits of the exchange of a switch are those of its first move. -/
theorem swBlk_head_movesInto (c : Choice D.Q D.L) (j : D.L) :
    swBlk (D.movesInto c j).head? = D.switchBlk c j := by
  unfold switchBlk
  rcases (D.movesInto c j).head? with _ | p <;> rfl

/-- **The circuit with classical control of a circuit with selected attempts applies routed CSS
locations** (Gottesman, Definition 10.1, Section 14.3.3). -/
noncomputable def rview (h2 : 2 ≤ D.prog.length) : (D.routedCM h2).RView where
  loc := D.rloc h2
  bit j o := (shOf (D.basis (D.locAt h2 j).1) false (D.locAt h2 j).2).bit o
  gate_eq j m o := by
    change baseKraus _ _ _ * D.switchOp _ _ = baseKraus _ _ _ * swMat _
    rw [rloc, swMat_head_movesInto]

/-- The qubits of a location of the circuit with classical control are those of its routed
location. -/
theorem routedBlk_eq_qubits (h2 : 2 ≤ D.prog.length) (j : Fin (D.prog.length - 2 + 2))
    (m : D.L → Bool) : D.routedBlk h2 j m = (D.rloc h2 j m).qubits := by
  rw [routedBlk, RLoc.qubits, rloc, swBlk_head_movesInto]

end CSSTower.SelectCircuit
