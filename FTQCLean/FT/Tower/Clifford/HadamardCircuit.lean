/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.QuantumTower

/-!
# Circuits with Hadamard gates: the Born rule in the Heisenberg picture

The CSS circuits of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` (preparations, `CNOT`, waits, `Z`
and `X` measurements) are given a two-bit sampling semantics, which is the Born rule
(`FTQCLean.FT.Tower.CSS.Circuits.BornBridge`) but which does not extend to the Hadamard gate
(`FTQCLean.FT.Tower.CSS.Circuits.HadamardNoGo`). This file sets up circuits with Hadamard gates and
the signed Heisenberg-picture calculus that replaces the sampling model. The Born rule itself is
stated and used for all Clifford circuits, in `FTQCLean.FT.Tower.Clifford.PhaseCircuit`; circuits
with Hadamard gates are those without phase gates.

## The circuit class

A circuit (`HTower.Circuit`) is a CSS circuit of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` in
which some wait locations are flagged (`Circuit.had`) as Hadamard gates. The quantum circuit has the
Kraus operators of `FTQCLean.FT.Tower.CSS.Circuits.BornBridge` (`CSSTower.kraus`) at the unflagged
locations, and `P_f H_q` (outcome `0`) and `0` (outcome `1`) at a flagged wait on `q`
(`HTower.hkraus`), where `P_f` is the Pauli fault. The record of a branch is that of `CSSTower.qrec`
(`HTower.Circuit.qrecord`).

## The Heisenberg calculus

A signed Pauli operator `(-1)^s X^u Z^v` is a triple `(s, u, v)` (`HTower.HV`); the zero operator is
`none`. Every location, summed over its outcome with the weight `(-1)^(c · record)` of a character
`c` of its record, acts on these operators in the Heisenberg picture as a partial function
(`HTower.hstep`): a gate conjugates (`H` exchanges `u_q`, `v_q` with the sign `u_q v_q`), a
measurement of `Z_q` kills an operator with `u_q = 1` and multiplies by `Z_q^c`, a preparation of
`|0⟩` kills `u_q = 1` and removes `v_q`, and a Pauli fault changes the sign by the symplectic
product. The program acts by `HTower.hback` (from the last location to the first).

## Main statements

* `HTower.eq_of_fhat_eq` (Fourier inversion): a function of the records is determined by its
  Fourier transform.
* `HTower.frame_local`: at one location, the forward propagation of the Pauli frame
  (`HTower.frun`, the two pictures of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` with the tape
  `0`, a Hadamard gate exchanging them) and the backward evolution are adjoint.
* `HTower.hstep_gauge`: faults that act trivially (`X` after a `|+⟩` preparation or an `X`
  measurement, `Z` after a `|0⟩` preparation or a `Z` measurement) change no backward evolution.

## Restrictions

* Preparations of `|0⟩`/`|+⟩`, `CNOT`, waits, Hadamard gates, `Z`/`X` measurements; no `S` gate.
* Pauli faults fixed in advance (not depending on outcomes); all qubits start in `|0⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule), 3.1 (Pauli operators), 6.1 (Clifford gates and
their action by conjugation), 6.2 (eq. (6.61), the measurement projections), 10.1 (the model of
locations).
-/

open Matrix Finset

namespace HTower

open CSSTower

/-! ### Signed Pauli operators -/

section Signed

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A signed Pauli operator `(-1)^s X^u Z^v`. -/
abbrev HV (Q : Type) : Type := Bool × (Q → Bool) × (Q → Bool)

/-- A signed Pauli operator or the zero operator (`none`). -/
abbrev HW (Q : Type) : Type := Option (HV Q)

/-- The matrix of a signed Pauli operator. -/
noncomputable def hmat (w : HV Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  F2.sign ℂ (F2.ofBool w.1) • pmat (toF w.2.1) (toF w.2.2)

/-- The matrix of a signed Pauli operator or of zero. -/
noncomputable def hmatO : HW Q → Matrix (Q → F2) (Q → F2) ℂ
  | none => 0
  | some w => hmat w

theorem sg_mul_sg (a b : F2) : F2.sign ℂ a * F2.sign ℂ b = F2.sign ℂ (a + b) :=
  (F2.sign_add (R := ℂ) a b).symm

/-- **Pauli conjugation**: `(X^a Z^b)† X^x Z^z X^a Z^b` is `X^x Z^z` up to the sign of the
symplectic product. -/
theorem pmat_conj (a b x z : Q → F2) (c : F2) :
    (pmat a b)ᴴ * (F2.sign ℂ c • pmat x z) * pmat a b = F2.sign ℂ (c + b ⬝ᵥ x + z ⬝ᵥ a) • pmat x z
      := by
  have hL : (pmat a b)ᴴ * (F2.sign ℂ c • pmat x z) * pmat a b =
      (F2.sign ℂ (a ⬝ᵥ b) * F2.sign ℂ c) • (pmat a b * pmat x z * pmat a b) := by
    rw [pmat_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul]
  rw [hL]
  ext t s
  rw [Matrix.smul_apply, Matrix.smul_apply, mul_pmat_apply, pmat_mul_apply, pmat_apply,
    pmat_apply, smul_eq_mul, smul_eq_mul]
  by_cases h : t = s + x
  · have h' : t + a = s + a + x := by rw [h]; abel
    rw [ite_eq_left h', ite_eq_left h]
    simp only [sg_mul_sg]
    congr 1
    rw [h]
    simp only [dotProduct_add, dotProduct_comm a b]
    have h2 : ∀ y : F2, y + y = 0 := F2.add_self
    linear_combination (h2 (b ⬝ᵥ a)) + h2 (b ⬝ᵥ s)
  · have h' : ¬ t + a = s + a + x := fun he => h (by
      have := congrArg (· + a) he
      rwa [add_assoc, F2.vec_add_self, add_zero, add_right_comm, add_assoc s a a,
        F2.vec_add_self, add_zero] at this)
    rw [ite_eq_right h', ite_eq_right h]
    simp

/-- The library Pauli operator of a signed Pauli operator. -/
def toP (w : HV Q) : Pauli Q :=
  ⟨toF w.2.1, toF w.2.2, F2.toPhase (F2.ofBool w.1)⟩

theorem toMatrix_toP (w : HV Q) : Pauli.toMatrix (toP w) = hmat w := by
  have h : toP w =
      GenPauli.scalar (F2.toPhase (F2.ofBool w.1)) * (⟨toF w.2.1, toF w.2.2, 0⟩ : Pauli Q) := by
    ext1
    · simp [toP]
    · simp [toP]
    · simp [toP]
  rw [h, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, hmat, pmat]
  congr 1
  rcases w with ⟨_ | _, u, v⟩
  · simp [F2.sign]
  · simp [F2.sign, show (2 : ZMod 4).val = 2 from rfl, show (1 : ZMod 2).val = 1 from rfl]

/-- The bit `F2.ofBool` as an additive map. -/
def bfHom : Bool →+ F2 where
  toFun := F2.ofBool
  map_zero' := rfl
  map_add' := bf_add

omit [DecidableEq Q] in
theorem bf_dot (x y : Q → Bool) : F2.ofBool (x ⬝ᵥ y) = toF x ⬝ᵥ toF y := by
  change bfHom (∑ i, x i * y i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => F2.ofBool_and _ _

/-- **The `CNOT` in the Heisenberg picture** (control `c`, target `t`). -/
theorem cnot_heis {c t : Q} (h : c ≠ t) (w : HV Q) :
    (Clifford.cnot c t)ᴴ * hmat w * Clifford.cnot c t =
      hmat (w.1, Function.update w.2.1 t (w.2.1 t + w.2.1 c),
        Function.update w.2.2 c (w.2.2 c + w.2.2 t)) := by
  have hu := Clifford.cnot_mem_unitaryGroup h
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have key := Clifford.cnot_mul_toMatrix c t h (Pauli.cnotFun c t (toP w))
  rw [PauliAut.cnot_apply, Pauli.cnotFun_cnotFun h] at key
  rw [← toMatrix_toP, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    ← toMatrix_toP]
  congr 1
  simp only [Pauli.cnotFun, toP, toF_update, bf_add]
  rfl

/-- **The Hadamard gate in the Heisenberg picture**: it exchanges `u_q` and `v_q`, with the sign
`u_q v_q` (`H Y H = -Y`). -/
theorem hadamard_heis (q : Q) (w : HV Q) :
    (Clifford.hadamard q)ᴴ * hmat w * Clifford.hadamard q =
      hmat (w.1 + (w.2.1 q && w.2.2 q), Function.update w.2.1 q (w.2.2 q),
        Function.update w.2.2 q (w.2.1 q)) := by
  have hu := Clifford.hadamard_mem_unitaryGroup q
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have key := Clifford.hadamard_mul_toMatrix q (Pauli.hadamardFun q (toP w))
  rw [PauliAut.hadamard_apply, Pauli.hadamardFun_hadamardFun] at key
  rw [← toMatrix_toP, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    ← toMatrix_toP]
  congr 1
  simp only [Pauli.hadamardFun, toP, toF_update, bf_add, F2.ofBool_and, map_add, toF_apply]

/-- **A Pauli fault in the Heisenberg picture** only changes the sign. -/
theorem pmat_heis (a b : Q → Bool) (w : HV Q) :
    (pmat (toF a) (toF b))ᴴ * hmat w * pmat (toF a) (toF b) =
      hmat (w.1 + (b ⬝ᵥ w.2.1 + w.2.2 ⬝ᵥ a), w.2.1, w.2.2) := by
  rw [hmat, hmat, pmat_conj, bf_add, bf_add]
  rw [bf_dot, bf_dot, add_assoc]

theorem hmat_sign (s c : Bool) (u v : Q → Bool) :
    hmat (s + c, u, v) = F2.sign ℂ (F2.ofBool c) • hmat (s, u, v) := by
  rw [hmat, hmat, bf_add, F2.sign_add, smul_smul, mul_comm]

/-- Multiplying a signed Pauli operator by `X^a Z^b` on the right. -/
theorem hmat_mul_pmat (w : HV Q) (a b : Q → Bool) :
    hmat w * pmat (toF a) (toF b) = hmat (w.1 + w.2.2 ⬝ᵥ a, w.2.1 + a, w.2.2 + b) := by
  rw [← toMatrix_toP, ← toMatrix_toP, pmat, ← map_mul]
  congr 1
  ext1
  · simp [toP, toF_add]
  · simp [toP, toF_add]
  · simp only [toP, GenPauli.mul_phase, add_zero, bf_add, map_add, bf_dot]

/-- **The sum over the two outcomes of a measurement of `Z` in the Heisenberg picture**: if `Z`
squares to one and `Z M Z = ε M` with `ε = ±1`, then `∑_b (-1)^(c b) Π_b M Π_b` is `M Z^c` when
`ε = 1` and `0` when `ε = -1`. -/
theorem proj_heis {n : Type} [Fintype n] [DecidableEq n] (Z M : Matrix n n ℂ) (hZZ : Z * Z = 1)
    (e : Bool) (hε : Z * M * Z = F2.sign ℂ (F2.ofBool e) • M) (c : Bool) :
    ∑ b : Bool, (if c && b then -1 else 1 : ℂ) •
        (((1 / 2 : ℂ) • (1 + F2.sign ℂ (F2.ofBool b) • Z)) * M * ((1 / 2 : ℂ) • (1 + F2.sign ℂ
          (F2.ofBool b) • Z))) =
      if e then 0 else if c then M * Z else M := by
  have hZM : Z * M = F2.sign ℂ (F2.ofBool e) • (M * Z) := by
    calc Z * M = Z * M * (Z * Z) := by rw [hZZ, Matrix.mul_one]
      _ = (Z * M * Z) * Z := by simp only [Matrix.mul_assoc]
      _ = F2.sign ℂ (F2.ofBool e) • (M * Z) := by rw [hε, Matrix.smul_mul]
  have hexp : ∀ σ : ℂ, σ * σ = 1 → (1 + σ • Z) * M * (1 + σ • Z) =
      (1 + F2.sign ℂ (F2.ofBool e)) • M + (σ * (1 + F2.sign ℂ (F2.ofBool e))) • (M * Z) := by
    intro σ hσ
    have e1 : (1 + σ • Z) * M * (1 + σ • Z) = M + σ • (Z * M) + σ • (M * Z) +
        (σ * σ) • (Z * M * Z) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_add, smul_smul]
      abel
    rw [e1, hσ, one_smul, hε, hZM, smul_smul]
    module
  rw [Fintype.sum_bool]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hexp _ (by simp [F2.ofBool_true, F2.sign_one]), hexp _ (by simp [F2.ofBool_false,
      F2.sign_zero])]
  cases e <;> cases c <;> simp only [F2.ofBool_true, F2.ofBool_false, F2.sign_zero,
      F2.sign_one] <;> simp <;>
    module

theorem sg_bf (b : Bool) : F2.sign ℂ (F2.ofBool b) = if b then -1 else 1 := by
  cases b <;> simp

omit [Fintype Q] in
theorem update_eq_add_single (x : Q → Bool) (q : Q) (c : Bool) :
    Function.update x q c = x + Pi.single q (x q + c) := bvec_upd x q c

@[simp] theorem bool_true_mul (b : Bool) : true * b = b := by cases b <;> rfl

@[simp] theorem bool_mul_true (b : Bool) : b * true = b := by cases b <;> rfl

@[simp] theorem bool_false_mul (b : Bool) : false * b = false := rfl

@[simp] theorem bool_mul_false (b : Bool) : b * false = false := by cases b <;> rfl



theorem bool_false_eq_zero : false = (0 : Bool) := rfl

theorem bool_and_eq_mul (a b : Bool) : (a && b) = a * b := rfl

theorem heis_mul (P A M : Matrix (Q → F2) (Q → F2) ℂ) :
    (P * A)ᴴ * M * (P * A) = Aᴴ * (Pᴴ * M * P) * A := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype Q] in
theorem toF_single_true (q : Q) : toF (Pi.single q true) = Pi.single q 1 := by
  rw [toF_single, F2.ofBool_true]

/-- `Z_q M Z_q` for a signed Pauli operator `M`. -/
theorem Z_conj (q : Q) (w : HV Q) :
    pmat 0 (Pi.single q 1) * hmat w * pmat 0 (Pi.single q 1) =
      F2.sign ℂ (F2.ofBool (w.2.1 q)) • hmat w := by
  have h := pmat_heis 0 (Pi.single q true) w
  rw [toF_zero, toF_single_true, pmat_single_conjTranspose'] at h
  rw [h, single_dotProduct, dotProduct_zero, add_zero, bool_true_mul]
  exact hmat_sign _ _ _ _

/-- `X_q M X_q` for a signed Pauli operator `M`. -/
theorem X_conj (q : Q) (w : HV Q) :
    pmat (Pi.single q 1) 0 * hmat w * pmat (Pi.single q 1) 0 =
      F2.sign ℂ (F2.ofBool (w.2.2 q)) • hmat w := by
  have h := pmat_heis (Pi.single q true) 0 w
  rw [toF_zero, toF_single_true, pmat_single_conjTranspose] at h
  rw [h, zero_dotProduct, dotProduct_single, bool_mul_true, zero_add]
  exact hmat_sign _ _ _ _

theorem hmat_mulZ (q : Q) (w : HV Q) :
    hmat w * pmat 0 (Pi.single q 1) = hmat (w.1, w.2.1, Function.update w.2.2 q (!w.2.2 q)) := by
  have h := hmat_mul_pmat w 0 (Pi.single q true)
  rw [toF_zero, toF_single_true, dotProduct_zero, add_zero, add_zero] at h
  rw [h, update_eq_add_single]
  congr 3
  cases w.2.2 q <;> rfl

theorem hmat_mulX (q : Q) (w : HV Q) :
    hmat w * pmat (Pi.single q 1) 0 =
      hmat (w.1 + w.2.2 q, Function.update w.2.1 q (!w.2.1 q), w.2.2) := by
  have h := hmat_mul_pmat w (Pi.single q true) 0
  rw [toF_zero, toF_single_true, dotProduct_single, bool_mul_true, add_zero] at h
  rw [h, update_eq_add_single]
  congr 3
  cases w.2.1 q <;> rfl

end Signed

/-! ### Circuits with Hadamard gates -/

/-- **A circuit with Hadamard gates**: a CSS circuit of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` whose wait locations flagged by `had` are Hadamard
gates. -/
structure Circuit (Out : Type) extends CSSTower.Circuit Out where
  /-- The waits that are Hadamard gates (the flag is ignored at the other locations). -/
  had : L → Bool

/-! ### The Kraus operators -/

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The ideal Kraus operator of a location with the basis `β` and the Hadamard flag `h`: a
flagged wait on `q` is the Hadamard gate `H_q` (outcome `0`) and `0` (outcome `1`); the other
locations are those of `CSSTower.baseKraus`. -/
noncomputable def baseH (β h : Bool) : Op Q → Bool → Matrix (Q → F2) (Q → F2) ℂ
  | .wait q, m => if h then (if m then 0 else Clifford.hadamard q) else baseKraus β (.wait q) m
  | op, m => baseKraus β op m

/-- **The Kraus operator of a location** with the Pauli fault `f`: the ideal operator followed by
the Pauli operator of the fault. -/
noncomputable def hkraus (β h : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (toF (faultX op f)) (toF (faultZ op f)) * baseH β h op m

/-- The flip of the record of a location: that of a measurement, nothing otherwise. -/
def measFlip (β : Bool) : Op Q → Fault → Bool
  | .meas _, f => flipOf β f
  | _, _ => false

/-- Whether a location is a measurement. -/
def isMeas : Op Q → Bool
  | .meas _ => true
  | _ => false

omit [Fintype Q] [DecidableEq Q] in
/-- Moving a location along an injective map of qubits keeps whether it is a measurement. -/
theorem isMeas_map {Q' : Type} (g : Q → Q') (hg : Function.Injective g) (op : Op Q) :
    isMeas (op.map g hg) = isMeas op := by
  cases op <;> rfl

/-- **A location in the Heisenberg picture**, without its fault, with the character `c` of its
record (see the module docstring). -/
def hbase (β h c : Bool) : Op Q → HV Q → HW Q
  | .prep q, w =>
    if β then (if w.2.2 q then none else some (w.1, Function.update w.2.1 q false, w.2.2))
    else (if w.2.1 q then none else some (w.1, w.2.1, Function.update w.2.2 q false))
  | .cnot a t _, w =>
    if β then some (w.1, Function.update w.2.1 a (w.2.1 a + w.2.1 t),
      Function.update w.2.2 t (w.2.2 t + w.2.2 a))
    else some (w.1, Function.update w.2.1 t (w.2.1 t + w.2.1 a),
      Function.update w.2.2 a (w.2.2 a + w.2.2 t))
  | .meas q, w =>
    if β then (if w.2.2 q then none else some (w.1, Function.update w.2.1 q (w.2.1 q + c), w.2.2))
    else (if w.2.1 q then none else some (w.1, w.2.1, Function.update w.2.2 q (w.2.2 q + c)))
  | .wait q, w =>
    if h then some (w.1 + (w.2.1 q && w.2.2 q), Function.update w.2.1 q (w.2.2 q),
      Function.update w.2.2 q (w.2.1 q))
    else some w

/-- The sign of a Pauli fault and of a record flip in the Heisenberg picture. -/
def fsgn (β c : Bool) (op : Op Q) (f : Fault) (w : HV Q) : Bool :=
  faultZ op f ⬝ᵥ w.2.1 + w.2.2 ⬝ᵥ faultX op f + (c && measFlip β op f)

/-- **A location with its fault in the Heisenberg picture.** -/
def hstep (β h c : Bool) (op : Op Q) (f : Fault) (w : HV Q) : HW Q :=
  hbase β h c op (w.1 + fsgn β c op f w, w.2.1, w.2.2)

theorem baseH_heis (β h c : Bool) (op : Op Q) (w : HV Q) :
    ∑ m : Bool, (if c && isMeas op && m then -1 else 1 : ℂ) •
      ((baseH β h op m)ᴴ * hmat w * baseH β h op m) = hmatO (hbase β h c op w) := by
  obtain ⟨s, u, v⟩ := w
  cases op with
  | prep q =>
    simp only [isMeas, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]
    cases β
    · have hK : ∀ m : Bool, (baseH false h (.prep q) m)ᴴ * hmat (s, u, v) * baseH false h
          (.prep q) m = (if v q && m then -1 else 1 : ℂ) •
            (((1 / 2 : ℂ) • (1 + F2.sign ℂ (F2.ofBool m) • pmat 0 (Pi.single q 1))) * hmat (s, u,
              v) *
              ((1 / 2 : ℂ) • (1 + F2.sign ℂ (F2.ofBool m) • pmat 0 (Pi.single q 1)))) := by
        intro m
        have hp := pmat_heis (Pi.single q m) 0 (s, u, v)
        rw [toF_zero] at hp
        simp only [baseH, baseKraus, Bool.false_eq_true, ↓reduceIte]
        rw [heis_mul, hp, measProj_Z_conjTranspose]
        simp only [dotProduct_single, zero_dotProduct, zero_add]
        rw [hmat_sign, Matrix.mul_smul, Matrix.smul_mul, measProj_Z, sg_bf]
        cases m <;> cases v q <;> rfl
      simp only [hK]
      rw [proj_heis _ _ (pmatZ_mul_self q) (u q) (Z_conj q (s, u, v)) (v q)]
      simp only [hbase, Bool.false_eq_true, ↓reduceIte]
      cases hu : u q
      · cases hv : v q
        · simp only [Bool.false_eq_true, ↓reduceIte, hmatO]
          rw [Function.update_eq_self_iff.mpr hv.symm]
        · simp [hmatO, hmat_mulZ, hv]
      · simp [hmatO]
    · have hK : ∀ m : Bool, (baseH true h (.prep q) m)ᴴ * hmat (s, u, v) * baseH true h
          (.prep q) m = (if u q && m then -1 else 1 : ℂ) •
            (((1 / 2 : ℂ) • (1 + F2.sign ℂ (F2.ofBool m) • pmat (Pi.single q 1) 0)) * hmat (s, u,
              v) *
              ((1 / 2 : ℂ) • (1 + F2.sign ℂ (F2.ofBool m) • pmat (Pi.single q 1) 0))) := by
        intro m
        have hp := pmat_heis 0 (Pi.single q m) (s, u, v)
        rw [toF_zero] at hp
        simp only [baseH, baseKraus, ↓reduceIte]
        rw [heis_mul, hp, measProj_X_conjTranspose]
        simp only [single_dotProduct, dotProduct_zero, add_zero]
        rw [hmat_sign, Matrix.mul_smul, Matrix.smul_mul, measProj_X, sg_bf]
        cases m <;> cases u q <;> rfl
      simp only [hK]
      rw [proj_heis _ _ (pmatX_mul_self q) (v q) (X_conj q (s, u, v)) (u q)]
      simp only [hbase, ↓reduceIte]
      cases hv : v q
      · cases hu : u q
        · simp only [Bool.false_eq_true, ↓reduceIte, hmatO]
          rw [Function.update_eq_self_iff.mpr hu.symm]
        · simp [hmatO, hmat_mulX, hu, hv]
      · simp [hmatO]
  | cnot a t hat =>
    rw [Fintype.sum_bool]
    cases β
    · simp only [baseH, baseKraus, isMeas, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_smul, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        hbase, hmatO]
      exact cnot_heis hat _
    · simp only [baseH, baseKraus, isMeas, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_smul, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        hbase, hmatO]
      exact cnot_heis (Ne.symm hat) _
  | meas q =>
    simp only [isMeas, Bool.and_true]
    cases β
    · simp only [baseH, baseKraus, Bool.false_eq_true, ↓reduceIte]
      simp only [measProj_Z_conjTranspose]
      simp only [measProj_Z]
      rw [proj_heis _ _ (pmatZ_mul_self q) (u q) (Z_conj q (s, u, v)) c]
      simp only [hbase, Bool.false_eq_true, ↓reduceIte]
      cases hu : u q
      · cases c
        · simp [hmatO]
        · simp only [↓reduceIte, Bool.false_eq_true, hmatO, hmat_mulZ]
          congr 3
      · simp [hmatO]
    · simp only [baseH, baseKraus, ↓reduceIte]
      simp only [measProj_X_conjTranspose]
      simp only [measProj_X]
      rw [proj_heis _ _ (pmatX_mul_self q) (v q) (X_conj q (s, u, v)) c]
      simp only [hbase, ↓reduceIte]
      cases hv : v q
      · cases c
        · simp [hmatO]
        · simp only [↓reduceIte, Bool.false_eq_true, hmatO, hmat_mulX, hv, Bool.add_false]
          congr 3
      · simp [hmatO]
  | wait q =>
    rw [Fintype.sum_bool]
    cases h
    · simp [baseH, baseKraus, isMeas, hbase, hmatO]
    · simp only [baseH, isMeas, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, one_smul, conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
        hbase, hmatO]
      exact hadamard_heis q _

/-- **A location with its fault, summed over its outcome with the weight of the character `c`
of its record, acts in the Heisenberg picture as `hstep`.** -/
theorem hkraus_heis (β h c : Bool) (op : Op Q) (f : Fault) (w : HV Q) :
    ∑ m : Bool, (if c && isMeas op && (m + measFlip β op f) then -1 else 1 : ℂ) •
      ((hkraus β h op f m)ᴴ * hmat w * hkraus β h op f m) = hmatO (hstep β h c op f w) := by
  obtain ⟨s, u, v⟩ := w
  have hsplit : ∀ m : Bool, (if c && isMeas op && (m + measFlip β op f) then -1 else 1 : ℂ) =
      F2.sign ℂ (F2.ofBool (c && measFlip β op f)) * (if c && isMeas op && m then -1 else 1) := by
    intro m
    cases op <;> cases c <;> cases m <;> cases hf : flipOf β f <;>
      simp [isMeas, measFlip, hf, show (0 : Bool) = false from rfl]
  have hK : ∀ m : Bool, (hkraus β h op f m)ᴴ * hmat (s, u, v) * hkraus β h op f m =
      (baseH β h op m)ᴴ * hmat (s + (faultZ op f ⬝ᵥ u + v ⬝ᵥ faultX op f), u, v) *
        baseH β h op m := by
    intro m
    rw [hkraus, heis_mul, pmat_heis]
  calc _ = ∑ m : Bool, (if c && isMeas op && m then -1 else 1 : ℂ) •
        ((baseH β h op m)ᴴ * hmat (s + (faultZ op f ⬝ᵥ u + v ⬝ᵥ faultX op f) +
          (c && measFlip β op f), u, v) * baseH β h op m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hsplit, hK, mul_smul, hmat_sign (s + _) (c && measFlip β op f), Matrix.mul_smul,
          Matrix.smul_mul, smul_comm]
    _ = _ := baseH_heis β h c op _
    _ = hmatO (hstep β h c op f (s, u, v)) := by simp only [hstep, fsgn, add_assoc]

end Kraus

/-! ### The Born rule in the Heisenberg picture -/

section Global

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- **The Heisenberg evolution of a program**: the operator `W` after the program, pulled back
through all its locations (the last one first), with the faults `F` and the character `a` of the
records. -/
def hback (β had a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (W : HW Q) : HW Q :=
  P.foldr (fun x W => W.bind (hstep (β x.1) (had x.1) (a x.1) x.2 (F x.1))) W

theorem hback_nil (β had a : L → Bool) (F : L → Fault) (W : HW Q) :
    hback β had a F ([] : List (L × Op Q)) W = W := rfl

theorem hback_cons (β had a : L → Bool) (F : L → Fault) (x : L × Op Q) (P : List (L × Op Q))
    (W : HW Q) : hback β had a F (x :: P) W =
      (hback β had a F P W).bind (hstep (β x.1) (had x.1) (a x.1) x.2 (F x.1)) := rfl

theorem hback_append (β had a : L → Bool) (F : L → Fault) (P P' : List (L × Op Q)) (W : HW Q) :
    hback β had a F (P ++ P') W = hback β had a F P (hback β had a F P' W) := by
  simp [hback, List.foldr_append]

theorem hback_none (β had a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) :
    hback β had a F P none = none := by
  induction P with
  | nil => rfl
  | cons x P ih => rw [hback_cons, ih]; rfl

variable [DecidableEq L]

omit [Fintype Q] [DecidableEq Q] in
theorem qrec_notMem (β : L → Bool) (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (m : L → Bool) : qrec β F P m l = false := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    have hl' : l ∉ P.map Prod.fst := fun h => hl (by
      rw [List.map_append]; exact List.mem_append_left _ h)
    have hx : x.1 ≠ l := fun h => hl (by simp [h])
    rw [qrec_snoc]
    obtain ⟨l', op⟩ := x
    cases op with
    | meas q => simp only [qupd]; rw [Function.update_of_ne (Ne.symm hx)]; exact ih hl'
    | _ => exact ih hl'

variable [Fintype L]

/-- **The character** `(-1)^(a · r)` of the records. -/
def chiR (a r : L → Bool) : ℝ :=
  ∏ l, if a l && r l then -1 else 1

omit [DecidableEq L] in
theorem chiR_zero (a : L → Bool) : chiR a 0 = 1 := by
  simp [chiR]

theorem chiR_update {a R : L → Bool} {l : L} (hR : R l = false) (c : Bool) :
    chiR a (Function.update R l c) = (if a l && c then -1 else 1) * chiR a R := by
  unfold chiR
  rw [← Finset.mul_prod_erase univ _ (mem_univ l), ← Finset.mul_prod_erase univ _ (mem_univ l),
    Function.update_self, hR, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun l' hl' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]

omit [Fintype Q] [DecidableEq Q] in
theorem chiR_qupd (β : L → Bool) (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (op : Op Q) (a m : L → Bool) (c : Bool) :
    chiR a (qupd l op c (qrec β F P m)) =
      (if a l && isMeas op && c then -1 else 1) * chiR a (qrec β F P m) := by
  cases op with
  | meas q => simp only [qupd, isMeas, Bool.and_true]; exact chiR_update (qrec_notMem β F hl m) c
  | _ => simp [qupd, isMeas]

end Global

/-! ### Fourier analysis on records -/

section Fourier

variable {L : Type} [Fintype L] [DecidableEq L]

/-- The Fourier transform of a function of the records, at the character `a`. -/
def fhat (μ : (L → Bool) → ℝ) (a : L → Bool) : ℝ :=
  ∑ r, μ r * chiR a r

omit [DecidableEq L] in
theorem chiR_add (a r r' : L → Bool) : chiR a (r + r') = chiR a r * chiR a r' := by
  have key : ∀ x y z : Bool, (if (x && (y + z)) = true then (-1 : ℝ) else 1) =
      (if (x && y) = true then -1 else 1) * (if (x && z) = true then -1 else 1) := by
    intro x y z
    cases x <;> cases y <;> cases z <;> norm_num
  unfold chiR
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => key _ _ _

omit [DecidableEq L] in
theorem chiR_comm (a r : L → Bool) : chiR a r = chiR r a := by
  unfold chiR
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Bool.and_comm]

omit [Fintype L] [DecidableEq L] in
theorem bvec_add_self (r : L → Bool) : r + r = 0 := by
  funext l
  simp only [Pi.add_apply, Pi.zero_apply]
  cases r l <;> rfl

omit [Fintype L] [DecidableEq L] in
theorem bvec_eq_of_add_eq_zero {r r' : L → Bool} (h : r + r' = 0) : r = r' := by
  funext l
  have := congrFun h l
  simp only [Pi.add_apply, Pi.zero_apply] at this
  revert this
  cases r l <;> cases r' l <;> decide

/-- The character sum: `∑_a (-1)^(a · r)` is `2^n` at `r = 0` and `0` elsewhere. -/
theorem sum_chiR (r : L → Bool) :
    ∑ a, chiR a r = if r = 0 then (2 : ℝ) ^ Fintype.card L else 0 := by
  have h : ∏ l, ∑ b : Bool, (if (b && r l) = true then (-1 : ℝ) else 1) = ∑ a, chiR a r := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [← h]
  split_ifs with hr
  · subst hr
    simp [show (0 : Bool) = false from rfl, Finset.prod_const]
  · obtain ⟨l, hl⟩ : ∃ l, r l = true := by
      by_contra h'
      simp only [not_exists, Bool.not_eq_true] at h'
      exact hr (funext h')
    refine Finset.prod_eq_zero (mem_univ l) ?_
    simp [hl]

/-- **Fourier inversion** for functions of the records. -/
theorem sum_chiR_mul_fhat (μ : (L → Bool) → ℝ) (r : L → Bool) :
    ∑ a, chiR a r * fhat μ a = (2 : ℝ) ^ Fintype.card L * μ r := by
  simp only [fhat, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ r', ∑ a, chiR a r * (μ r' * chiR a r') = μ r' * ∑ a, chiR a (r + r') := by
    intro r'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [chiR_add]
    ring
  simp only [e, sum_chiR]
  rw [Finset.sum_eq_single r]
  · simp only [bvec_add_self, ↓reduceIte]
    ring
  · intro r' _ hr'
    have : ¬ r + r' = 0 := fun he => hr' (bvec_eq_of_add_eq_zero he).symm
    simp [this]
  · simp

/-- **Fourier inversion**: a function of the records is determined by its Fourier transform. -/
theorem eq_of_fhat_eq {μ ν : (L → Bool) → ℝ} (h : ∀ a, fhat μ a = fhat ν a) : μ = ν := by
  funext r
  have h1 := sum_chiR_mul_fhat μ r
  have h2 := sum_chiR_mul_fhat ν r
  simp only [h] at h1
  have hpos : (2 : ℝ) ^ Fintype.card L ≠ 0 := pow_ne_zero _ two_ne_zero
  exact mul_left_cancel₀ hpos (h1.symm.trans h2)

omit [DecidableEq L] in
theorem chiR_mul_self (a d : L → Bool) : chiR a d * chiR a d = 1 := by
  rw [← chiR_add, bvec_add_self, chiR_zero]

/-- The translate of a function of the records. -/
theorem fhat_shift (μ : (L → Bool) → ℝ) (d a : L → Bool) :
    fhat (fun r => μ (r + d)) a = chiR a d * fhat μ a := by
  unfold fhat
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun r => ?_
  simp only [Equiv.coe_addRight, chiR_add]
  linear_combination (-(μ (r + d) * chiR a r)) * chiR_mul_self a d

end Fourier

/-! ### The record of a branch -/

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- The record of the branch `m`: the outcomes of the measurements plus their record flips. -/
def qrecord (F : C.L → Fault) (m : C.L → Bool) : C.L → Bool :=
  qrec C.basis F C.prog m

theorem pmat_zero : pmat (0 : C.Q → F2) 0 = 1 := by
  rw [pmat]
  exact map_one _

end Circuit

/-! ### The Pauli frame and the frame lemma -/

section Frame

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The change of sign of a signed Pauli operator (or of zero). -/
def hshift (c : Bool) : HW Q → HW Q :=
  Option.map fun w => (w.1 + c, w.2.1, w.2.2)

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem hshift_none (c : Bool) : hshift c (none : HW Q) = none := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem hshift_zero (W : HW Q) : hshift false W = W := by
  rcases W with _ | ⟨s, u, v⟩ <;> simp [hshift]

omit [Fintype Q] in
theorem hbase_shift (β h c : Bool) (op : Op Q) (w : HV Q) (t : Bool) :
    hbase β h c op (w.1 + t, w.2.1, w.2.2) = hshift t (hbase β h c op w) := by
  obtain ⟨s, u, v⟩ := w
  cases op <;> cases β <;> cases h <;> simp only [hbase, hshift] <;> split_ifs <;>
    simp [add_right_comm]

theorem hback_shift (β had a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (W : HW Q)
    (t : Bool) : hback β had a F P (hshift t W) = hshift t (hback β had a F P W) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [hback_cons, hback_cons, ih]
    rcases hback β had a F P W with _ | ⟨s, u, v⟩
    · rfl
    · simp only [hshift, Option.map_some, Option.bind_some, hstep, fsgn]
      rw [add_right_comm s t]
      exact hbase_shift _ _ _ _ (s + _, u, v) t

theorem hstep_zero (β h c : Bool) (op : Op Q) (w : HV Q) :
    hstep β h c op 0 w = hbase β h c op w := by
  obtain ⟨s, u, v⟩ := w
  have h1 : faultX op (0 : Fault) = 0 := by cases op <;> simp [faultX]
  have h2 : faultZ op (0 : Fault) = 0 := by cases op <;> simp [faultZ]
  have h3 : measFlip β op (0 : Fault) = false := by cases op <;> cases β <;> rfl
  simp [hstep, fsgn, h1, h2, h3]

theorem bool_dot_update (x y : Q → Bool) (q : Q) (c : Bool) :
    x ⬝ᵥ Function.update y q c = x ⬝ᵥ y + x q * (y q + c) := by
  rw [bvec_upd, dotProduct_add, dotProduct_single]

theorem bool_update_dot (x y : Q → Bool) (q : Q) (c : Bool) :
    Function.update x q c ⬝ᵥ y = x ⬝ᵥ y + (x q + c) * y q := by
  rw [bvec_upd, add_dotProduct, single_dotProduct]

variable [DecidableEq L]

/-- The symplectic pairing of a frame with a signed Pauli operator. -/
def hpair (s : PSt Q L × PSt Q L) (w : HV Q) : Bool :=
  s.1.v ⬝ᵥ w.2.2 + s.2.v ⬝ᵥ w.2.1

/-- **One location acting on the Pauli frame** (the two pictures of
`FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` with the fresh bit `0`): a flagged wait (a Hadamard
gate) exchanges the bits of its qubit between the pictures; the other locations act as in `pstep`.
-/
def fstep (β h : Bool) (l : L) : Op Q → Fault → PSt Q L × PSt Q L → PSt Q L × PSt Q L
  | .wait q, f, s =>
    if h then (⟨Function.update s.1.v q (s.2.v q + f.1.1.1), s.1.r⟩,
      ⟨Function.update s.2.v q (s.1.v q + f.2.1.1), s.2.r⟩)
    else pstep β l (.wait q) f false s
  | op, f, s => pstep β l op f false s

/-- **The Pauli frame of the faults `F`** along a program, from the state `s`. -/
def frun (β had : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (s : PSt Q L × PSt Q L) :
    PSt Q L × PSt Q L :=
  P.foldl (fun s x => fstep (β x.1) (had x.1) x.1 x.2 (F x.1) s) s

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
/-- The record of a frame: the `Z` measurements from the X picture, the `X` measurements from the
Z picture. -/
def crec (β : L → Bool) (s : PSt Q L × PSt Q L) : L → Bool :=
  fun l => if β l then s.2.r l else s.1.r l

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem crec_mk (β : L → Bool) (x y : Q → Bool) (r₁ r₂ : L → Bool) :
    crec β (⟨x, r₁⟩, ⟨y, r₂⟩) = fun l => if β l then r₂ l else r₁ l := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem crec_upd1 {β : L → Bool} {l : L} (hb : β l = false) (v₁ v₂ : Q → Bool)
    (r₁ r₂ : L → Bool) (c : Bool) :
    crec β (⟨v₁, Function.update r₁ l c⟩, ⟨v₂, r₂⟩) =
      Function.update (crec β (⟨v₁, r₁⟩, ⟨v₂, r₂⟩)) l c := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [crec, hb]
  · simp [crec, Function.update_of_ne h]

omit [Fintype Q] [DecidableEq Q] in
theorem crec_upd2 {β : L → Bool} {l : L} (hb : β l = true) (v₁ v₂ : Q → Bool)
    (r₁ r₂ : L → Bool) (c : Bool) :
    crec β (⟨v₁, r₁⟩, ⟨v₂, Function.update r₂ l c⟩) =
      Function.update (crec β (⟨v₁, r₁⟩, ⟨v₂, r₂⟩)) l c := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [crec, hb]
  · simp [crec, Function.update_of_ne h]

variable [Fintype L]

/-- **Adjointness of the forward frame and the backward Heisenberg evolution at one location**:
the pairing of the frame after the location with an operator equals the pairing of the frame
before with the pulled-back operator, corrected by the record the location writes and by its
fault. -/
theorem frame_local (β : L → Bool) (h : Bool) (a : L → Bool) (l : L) (op : Op Q) (f : Fault)
    (Φ : PSt Q L × PSt Q L) (w w' : HV Q) (hw : hbase (β l) h (a l) op w = some w')
    (hr1 : Φ.1.r l = false) (hr2 : Φ.2.r l = false) :
    a ⬝ᵥ crec β Φ + hpair Φ w' + fsgn (β l) (a l) op f w =
      a ⬝ᵥ crec β (fstep (β l) h l op f Φ) + hpair (fstep (β l) h l op f Φ) w := by
  obtain ⟨s, u, v⟩ := w
  obtain ⟨⟨v₁, r₁⟩, ⟨v₂, r₂⟩⟩ := Φ
  simp only at hr1 hr2
  cases op with
  | prep q =>
    cases hb : β l <;> simp only [hbase, hb, Bool.false_eq_true, ↓reduceIte] at hw <;>
      split_ifs at hw with hu <;> cases hw <;>
      simp only [hpair, fsgn, fstep, pstep, step, faultX, faultZ, measFlip, crec_mk,
        bool_dot_update, bool_update_dot, single_dotProduct, dotProduct_single, Bool.not_false,
        Bool.not_true, ↓reduceIte, Bool.false_eq_true, hu, Bool.and_false] <;>
      simp only [bool_false_eq_zero] at * <;> grind
  | cnot x y hxy =>
    cases hb : β l <;> simp only [hbase, hb, Bool.false_eq_true, ↓reduceIte] at hw <;>
      cases hw <;>
      simp only [hpair, fsgn, fstep, pstep, step, faultX, faultZ, measFlip, crec_mk,
        bool_dot_update, bool_update_dot, single_dotProduct, dotProduct_single, Bool.not_false,
        Bool.not_true, ↓reduceIte, Bool.false_eq_true, Bool.and_false, add_dotProduct,
        dotProduct_add, Function.update_apply, Ne.symm hxy] <;>
      simp only [bool_false_eq_zero] at * <;> grind
  | meas q =>
    cases hb : β l <;> simp only [hbase, hb, Bool.false_eq_true, ↓reduceIte] at hw <;>
      split_ifs at hw with hu <;> cases hw
    · simp only [fstep, pstep, step, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rw [crec_upd1 hb]
      simp only [hpair, fsgn, faultX, faultZ, measFlip, flipOf, crec_mk, hb, hr1,
        bool_dot_update, bool_update_dot, single_dotProduct, dotProduct_single,
        Bool.false_eq_true, ↓reduceIte, hu]
      simp only [bool_false_eq_zero, bool_and_eq_mul] at *
      grind
    · simp only [fstep, pstep, step, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [crec_upd2 hb]
      simp only [hpair, fsgn, faultX, faultZ, measFlip, flipOf, crec_mk, hb, hr2,
        bool_dot_update, bool_update_dot, single_dotProduct, dotProduct_single,
        ↓reduceIte, hu]
      simp only [bool_false_eq_zero, bool_and_eq_mul] at *
      grind
  | wait q =>
    cases h <;> cases hb : β l <;> simp only [hbase, Bool.false_eq_true, ↓reduceIte] at hw <;>
      cases hw <;>
      simp only [hpair, fsgn, fstep, pstep, step, faultX, faultZ, measFlip, crec_mk,
        bool_dot_update, bool_update_dot, single_dotProduct, dotProduct_single,
        ↓reduceIte, Bool.false_eq_true, Bool.and_false] <;>
      simp only [bool_false_eq_zero] at * <;> grind

omit [Fintype Q] [Fintype L] in
theorem fstep_r_of_ne (b h : Bool) {l l' : L} (hl : l' ≠ l) (op : Op Q) (f : Fault)
    (s : PSt Q L × PSt Q L) : (fstep b h l op f s).1.r l' = s.1.r l' ∧
      (fstep b h l op f s).2.r l' = s.2.r l' := by
  cases op <;> cases h <;> simp [fstep, pstep, step_r_of_ne hl]

omit [Fintype Q] [Fintype L] in
theorem frun_r_notMem (β had : L → Bool) (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (s : PSt Q L × PSt Q L) :
    (frun β had F P s).1.r l = s.1.r l ∧ (frun β had F P s).2.r l = s.2.r l := by
  induction P generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    obtain ⟨h1, h2⟩ := ih hl.2 (fstep (β x.1) (had x.1) x.1 x.2 (F x.1) s)
    obtain ⟨h3, h4⟩ := fstep_r_of_ne (β x.1) (had x.1) hl.1 x.2 (F x.1) s
    exact ⟨h1.trans h3, h2.trans h4⟩

end Frame

/-! ### Faults that do nothing, and the identity -/

section Gauge

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- Whether a location is a preparation or a measurement. -/
def isPM : Op Q → Bool
  | .prep _ => true
  | .meas _ => true
  | _ => false

/-- **A fault that acts trivially** at a preparation or a measurement with the basis `β`: `X^x`
after a `|+⟩` preparation or an `X` measurement, `Z^x` after a `|0⟩` preparation or a `Z`
measurement (the state is an eigenstate of it). -/
def gaugeF (β : Bool) (op : Op Q) (x : Bool) : Fault :=
  if isPM op then (if β then (((x, false), false), 0) else (0, ((x, false), false))) else 0

omit [Fintype Q] in
theorem faultX_add (op : Op Q) (f g : Fault) : faultX op (f + g) = faultX op f + faultX op g := by
  cases op with
  | cnot a b h => simp only [faultX, Prod.fst_add, Prod.snd_add, Pi.single_add]; abel
  | _ => simp [faultX, Pi.single_add]

omit [Fintype Q] in
theorem faultZ_add (op : Op Q) (f g : Fault) : faultZ op (f + g) = faultZ op f + faultZ op g := by
  cases op with
  | cnot a b h => simp only [faultZ, Prod.snd_add, Prod.fst_add, Pi.single_add]; abel
  | _ => simp [faultZ, Pi.single_add]

omit [Fintype Q] [DecidableEq Q] in
theorem measFlip_add (β : Bool) (op : Op Q) (f g : Fault) :
    measFlip β op (f + g) = measFlip β op f + measFlip β op g := by
  cases op <;> cases β <;> rfl

theorem fsgn_add (β c : Bool) (op : Op Q) (f g : Fault) (w : HV Q) :
    fsgn β c op (f + g) w = fsgn β c op f w + fsgn β c op g w := by
  simp only [fsgn, faultX_add, faultZ_add, measFlip_add, add_dotProduct, dotProduct_add]
  cases c
  · simp only [Bool.false_and, Bool.add_false]
    grind
  · simp only [Bool.true_and]
    grind

theorem fsgn_gauge (β c : Bool) (op : Op Q) (x : Bool) (w : HV Q) :
    fsgn β c op (gaugeF β op x) w = match op with
      | .prep q => if β then w.2.2 q && x else x && w.2.1 q
      | .meas q => if β then w.2.2 q && x else x && w.2.1 q
      | _ => false := by
  obtain ⟨s, u, v⟩ := w
  cases op <;> cases β <;> simp [fsgn, gaugeF, isPM, faultX, faultZ, measFlip, flipOf] <;>
    cases c <;> cases x <;> simp

theorem hstep_gauge (β h c : Bool) (op : Op Q) (f : Fault) (x : Bool) (w : HV Q) :
    hstep β h c op (f + gaugeF β op x) w = hstep β h c op f w := by
  obtain ⟨s, u, v⟩ := w
  have e : hstep β h c op (f + gaugeF β op x) (s, u, v) =
      hshift (fsgn β c op (gaugeF β op x) (s, u, v)) (hstep β h c op f (s, u, v)) := by
    simp only [hstep]
    rw [fsgn_add, ← add_assoc]
    exact hbase_shift _ _ _ _ (s + fsgn β c op f (s, u, v), u, v) _
  rw [e, fsgn_gauge]
  cases op with
  | prep q =>
    cases β <;> cases x <;> simp only [Bool.and_false, Bool.false_and, Bool.and_true,
      Bool.true_and, hshift_zero, ↓reduceIte, Bool.false_eq_true]
    · cases hu : u q
      · exact hshift_zero _
      · simp [hstep, hbase, hu]
    · cases hv : v q
      · exact hshift_zero _
      · simp [hstep, hbase, hv]
  | meas q =>
    cases β <;> cases x <;> simp only [Bool.and_false, Bool.false_and, Bool.and_true,
      Bool.true_and, hshift_zero, ↓reduceIte, Bool.false_eq_true]
    · cases hu : u q
      · exact hshift_zero _
      · simp [hstep, hbase, hu]
    · cases hv : v q
      · exact hshift_zero _
      · simp [hstep, hbase, hv]
  | _ => exact hshift_zero _

theorem hstep_zero_one (β h : Bool) (op : Op Q) :
    hstep β h false op 0 ((false, 0, 0) : HV Q) = some (false, 0, 0) := by
  rw [hstep_zero]
  cases op <;> cases β <;> cases h <;> simp [hbase] <;> rfl

end Gauge

/-! ### The characters of the records as signs -/

section CircLemmas

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
theorem chiR_eq_sg [Fintype L] (a d : L → Bool) : (chiR a d : ℂ) = F2.sign ℂ (F2.ofBool (a ⬝ᵥ d)) :=
  by
  classical
  unfold chiR dotProduct
  induction (univ : Finset L) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.ofReal_mul, ih, bf_add, F2.sign_add,
      sg_bf]
    congr 1
    cases a i <;> cases d i <;> simp

end CircLemmas

/-! ### Waits on unprepared qubits -/

section Fix

variable {Q L : Type}

/-- **Every `CNOT`, measurement and Hadamard gate acts on prepared qubits** (`PrepFirst` with the
Hadamard gates, which are flagged waits, treated like the `CNOT`s). -/
def PrepFirstH (had : L → Bool) (S : Set Q) : List (L × Op Q) → Prop
  | [] => True
  | x :: P =>
    match x.2 with
    | .prep q => PrepFirstH had (insert q S) P
    | .cnot a b _ => a ∈ S ∧ b ∈ S ∧ PrepFirstH had S P
    | .meas q => q ∈ S ∧ PrepFirstH had S P
    | .wait q => (had x.1 = true → q ∈ S) ∧ PrepFirstH had S P

theorem PrepFirstH.prepFirst {had : L → Bool} {S : Set Q} {P : List (L × Op Q)}
    (h : PrepFirstH had S P) : PrepFirst S P := by
  induction P generalizing S with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih h
    | cnot a b _ => exact ⟨h.1, h.2.1, ih h.2.2⟩
    | meas q => exact ⟨h.1, ih h.2⟩
    | wait q => exact ih h.2

theorem prepFirstH_univ (had : L → Bool) :
    ∀ P : List (L × Op Q), PrepFirstH had Set.univ P
  | [] => trivial
  | (l, op) :: P => by
    cases op with
    | prep q =>
      change PrepFirstH had (insert q Set.univ) P
      rw [Set.insert_eq_of_mem (Set.mem_univ q)]
      exact prepFirstH_univ had P
    | cnot a b h => exact ⟨Set.mem_univ _, Set.mem_univ _, prepFirstH_univ had P⟩
    | meas q => exact ⟨Set.mem_univ _, prepFirstH_univ had P⟩
    | wait q => exact ⟨fun _ => Set.mem_univ _, prepFirstH_univ had P⟩

variable [Fintype Q] [DecidableEq Q]

theorem hstep_local {β h c : Bool} {op : Op Q} {f : Fault} {w w' : HV Q}
    (hw : hstep β h c op f w = some w') {q : Q} (hq : q ∉ op.supp) :
    w'.2.1 q = w.2.1 q ∧ w'.2.2 q = w.2.2 q := by
  obtain ⟨s, u, v⟩ := w
  cases op with
  | cnot a b hab =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    cases β <;>
      simp only [hstep, hbase, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw <;>
      subst hw <;> simp [Function.update_of_ne hq.1, Function.update_of_ne hq.2]
  | _ =>
    simp only [Op.supp, List.mem_singleton] at hq
    cases β <;> cases h <;>
      simp only [hstep, hbase, Bool.false_eq_true, ↓reduceIte] at hw <;> (try split_ifs at hw) <;>
      simp only [Option.some.injEq] at hw <;> subst hw <;> simp [Function.update_of_ne hq]

theorem hstep_prep_clear {β h c : Bool} {q : Q} {f : Fault} {w w' : HV Q}
    (hw : hstep β h c (.prep q) f w = some w') : w'.2.1 q = false ∧ w'.2.2 q = false := by
  obtain ⟨s, u, v⟩ := w
  cases β <;> simp only [hstep, hbase, Bool.false_eq_true, ↓reduceIte] at hw <;>
    split_ifs at hw with hc <;> simp only [Option.some.injEq] at hw <;> subst hw <;>
    simp_all

theorem hstep_wait_plain {β c : Bool} {q : Q} {f : Fault} {w w' : HV Q}
    (hw : hstep β false c (.wait q) f w = some w') : w'.2 = w.2 := by
  simp only [hstep, hbase, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hw
  rw [← hw]

theorem hstep_wait_eq_prep {β c : Bool} {q : Q} {f : Fault} {w : HV Q} (hu : w.2.1 q = false)
    (hv : w.2.2 q = false) :
    hstep β false c (.wait q) f w = hstep β false c (.prep q) f w := by
  obtain ⟨s, u, v⟩ := w
  simp only at hu hv
  cases β <;> simp [hstep, hbase, fsgn, faultX, faultZ, measFlip, hu, hv]

variable [DecidableEq L]

end Fix

end HTower
