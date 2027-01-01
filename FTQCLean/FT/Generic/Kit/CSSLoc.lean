/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.CSS

/-!
# A location of a CSS circuit on the places of its qubits, with its Pauli fault

The qubits `Q` of a CSS circuit have places `κ : Q → B` in a register `B`. A wait location may move
its qubit: it is then an exchange of the place of the qubit with an empty one, and the qubits have
other places `κ'` after it (`Kit.NextSeat`). This file gives the location of the alphabet
`Kit.cssAlphabet` (`Kit.shOf`, `Kit.sysOf`) for every location of the circuit, its Kraus operators
followed by the Pauli operator of a fault on the new places (`Kit.faultPm`, `Kit.faultOp`), and
proves that they act on the register as the Kraus operators `CSSTower.kraus` of the circuit on its
qubits (`Kit.faultOp_mul_isoM`), that they act on the systems of the location only
(`Kit.isSupportedOn_faultOp`), and that the recorded bits agree (`Kit.updOf_flipO`).

## Main definitions

* `Kit.shOf`, `Kit.sysOf`, `Kit.updOf`: the shape, the systems and the record of a location.
* `Kit.faultOp`, `Kit.flipO`: its Kraus operators with a Pauli fault and its outcome with a flip.

## Main statements

* `Kit.faultOp_mul_isoM`: **the location on the places is the location of the circuit.**
* `Kit.sum_outcomes`: the sum over the outcomes as a sum over a bit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, Sections 12.3 and 15.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip CSSTower MInj

namespace Kit

/-! ### The shape and the systems of a location -/

section Loc

variable {Q B L : Type}

/-- **The shape of a location** with the basis bit `β`; `mv` says whether a wait location moves its
qubit. -/
def shOf (β : Bool) : Bool → Op Q → CSSSh
  | _, .prep _ => .prep β
  | _, .cnot _ _ _ => .cx
  | _, .meas _ => .meas β
  | false, .wait _ => .wait
  | true, .wait _ => .swap

/-- The update of the record by a location: a measurement writes its cell. -/
def updOf [DecidableEq L] (β : Bool) (l : L) :
    ∀ (mv : Bool) (op : Op Q), (shOf β mv op).Ov → (L → Bool) → L → Bool
  | _, .prep _, _, r => r
  | _, .cnot _ _ _, _, r => r
  | _, .meas _, c, r => Function.update r l c
  | false, .wait _, _, r => r
  | true, .wait _, _, r => r

/-- **The outcome recorded at a location with a fault**: a measured bit is flipped if `c` holds. -/
def flipO (β c : Bool) :
    ∀ (mv : Bool) (op : Op Q), (shOf β mv op).O → (shOf β mv op).O
  | _, .prep _, m => m
  | _, .cnot _ _ _, m => m
  | _, .meas _, m => (show Bool from m) + c
  | false, .wait _, m => m
  | true, .wait _, m => m

theorem flipO_false (β mv : Bool) (op : Op Q) : flipO β false mv op = id := by
  funext m
  cases op with
  | meas q => cases β <;> cases m <;> rfl
  | wait q => cases mv <;> rfl
  | _ => rfl

/-- **The record of a location with a fault.** -/
theorem updOf_flipO [DecidableEq L] (β : Bool) (l : L) (c mv : Bool) (op : Op Q)
    (k : (shOf β mv op).O) (r : L → Bool) :
    updOf β l mv op ((shOf β mv op).vis (flipO β c mv op k)) r =
      qupd l op ((shOf β mv op).bit k + c) r := by
  cases op with
  | wait q => cases mv <;> rfl
  | _ => rfl

theorem updOf_comm [DecidableEq L] {β β' : Bool} {l l' : L} (h : l ≠ l') {mv mv' : Bool}
    {op op' : Op Q} (c : (shOf β mv op).Ov) (c' : (shOf β' mv' op').Ov) (r : L → Bool) :
    updOf β' l' mv' op' c' (updOf β l mv op c r) =
      updOf β l mv op c (updOf β' l' mv' op' c' r) := by
  cases op with
  | meas q =>
    cases op' with
    | meas q' => exact Function.update_comm h (show Bool from c) (show Bool from c') r
    | wait q' => cases mv' <;> rfl
    | _ => rfl
  | wait q => cases mv <;> cases op' <;> cases mv' <;> rfl
  | _ => cases op' <;> cases mv' <;> rfl

variable [DecidableEq B]

/-- **The places of the qubits after a location**: a moving wait exchanges the place of its qubit
with a different one; the other locations move nothing. -/
def NextSeat (κ κ' : Q → B) : Bool → Op Q → Prop
  | _, .prep _ => κ' = κ
  | _, .cnot _ _ _ => κ' = κ
  | _, .meas _ => κ' = κ
  | false, .wait _ => κ' = κ
  | true, .wait q => κ q ≠ κ' q ∧ κ' = Equiv.swap (κ q) (κ' q) ∘ κ

theorem NextSeat.eq_swap {κ κ' : Q → B} {mv : Bool} {op : Op Q} (h : NextSeat κ κ' mv op) :
    ∃ e : Equiv.Perm B, κ' = e ∘ κ := by
  cases op with
  | wait q =>
    cases mv
    · exact ⟨1, h⟩
    · exact ⟨_, h.2⟩
  | _ => exact ⟨1, h⟩

theorem NextSeat.injective {κ κ' : Q → B} {mv : Bool} {op : Op Q} (h : NextSeat κ κ' mv op)
    (hκ : Function.Injective κ) : Function.Injective κ' := by
  obtain ⟨e, rfl⟩ := h.eq_swap
  exact e.injective.comp hκ

/-- Two different systems. -/
def pairEmb {a b : B} (h : a ≠ b) : Fin 2 ↪ B where
  toFun := ![a, b]
  inj' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- One system. -/
def oneSys (a : B) : Fin 1 ↪ B := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩

/-- **The systems of a location**: the places of its qubits; for a move the old place and the new
one. -/
def sysOf {κ κ' : Q → B} (hκ : Function.Injective κ) (β : Bool) :
    ∀ (mv : Bool) (op : Op Q), NextSeat κ κ' mv op → Fin (shOf β mv op).ar ↪ B
  | _, .prep q, _ => oneSys (κ q)
  | _, .cnot _ _ hac, _ => pairEmb (hκ.ne hac)
  | _, .meas q, _ => oneSys (κ q)
  | false, .wait q, _ => oneSys (κ q)
  | true, .wait _, h => pairEmb h.1

omit [DecidableEq B] in
theorem mem_oneSys {a x : B} : x ∈ univ.map (oneSys a) ↔ x = a := by
  simp only [mem_map, mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

omit [DecidableEq B] in
theorem mem_pairEmb {a b x : B} (h : a ≠ b) : x ∈ univ.map (pairEmb h) ↔ x = a ∨ x = b := by
  simp only [mem_map, mem_univ, true_and, Fin.exists_fin_two]
  exact or_congr eq_comm eq_comm

/-- **The systems of a location are the places of its qubits, before and after it.** -/
theorem mem_sysOf {κ κ' : Q → B} (hκ : Function.Injective κ) (β mv : Bool) (op : Op Q)
    (h : NextSeat κ κ' mv op) (x : B) :
    x ∈ univ.map (sysOf hκ β mv op h) ↔ ∃ q ∈ op.supp, x = κ q ∨ x = κ' q := by
  cases op with
  | prep q =>
    have h' : κ' = κ := h
    subst h'
    exact mem_oneSys.trans (by simp [Op.supp])
  | meas q =>
    have h' : κ' = κ := h
    subst h'
    exact mem_oneSys.trans (by simp [Op.supp])
  | cnot a c hac =>
    have h' : κ' = κ := h
    subst h'
    exact (mem_pairEmb (hκ.ne hac)).trans (by simp [Op.supp])
  | wait q =>
    cases mv
    · have h' : κ' = κ := h
      subst h'
      exact mem_oneSys.trans (by simp [Op.supp])
    · exact (mem_pairEmb h.1).trans (by simp [Op.supp])

end Loc

/-! ### The Kraus operators -/

section Op

variable {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] {κ κ' : Q → B}

/-- **A location without fault on the places of the qubits.** -/
theorem lift_gate_mul_isoM (hκ : Function.Injective κ) {β mv : Bool} {op : Op Q}
    (hβ : ∀ a c h, op = .cnot a c h → β = false) (h : NextSeat κ κ' mv op)
    (k : (shOf β mv op).O) :
    lift (sysOf hκ β mv op h) ((shOf β mv op).gate k) * isoM κ =
      isoM κ' * baseKraus β op ((shOf β mv op).bit k) := by
  cases op with
  | prep q =>
    have h' : κ' = κ := h
    subst h'
    exact lift_baseKraus_mul_isoM hκ (oneSys (κ' q)) β (op := .prep q) (op' := .prep 0) rfl k
  | meas q =>
    have h' : κ' = κ := h
    subst h'
    exact lift_baseKraus_mul_isoM hκ (oneSys (κ' q)) β (op := .meas q) (op' := .meas 0) rfl k
  | cnot a c hac =>
    have h' : κ' = κ := h
    subst h'
    obtain rfl := hβ a c hac rfl
    exact lift_baseKraus_mul_isoM hκ (pairEmb (hκ.ne hac)) false (op := .cnot a c hac)
      (op' := .cnot 0 1 (by decide)) rfl false
  | wait q =>
    cases mv
    · have h' : κ' = κ := h
      subst h'
      exact lift_baseKraus_mul_isoM hκ (oneSys (κ' q)) β (op := .wait q) (op' := .wait 0) rfl false
    · refine (lift_swap_mul_isoM hκ (pairEmb h.1)).trans ?_
      change isoM (Equiv.swap (κ q) (κ' q) ∘ κ) = isoM κ' * 1
      rw [Matrix.mul_one, ← h.2]

/-- **The Pauli operator of the fault `f`** of a location, on the places `κ` of its qubits. -/
noncomputable def faultPm (κ : Q → B) (op : Op Q) (f : Fault) : Matrix (B → F2) (B → F2) ℂ :=
  pmat (ext κ (toF (faultX op f))) (ext κ (toF (faultZ op f)))

theorem faultPm_mul_isoM (hκ : Function.Injective κ) (op : Op Q) (f : Fault) :
    faultPm κ op f * isoM κ = isoM κ * pmat (toF (faultX op f)) (toF (faultZ op f)) :=
  QHam.pmat_ext_mul_isoM hκ _ _

omit [Fintype Q] in
theorem faultPm_zero (hκ : Function.Injective κ) (op : Op Q) : faultPm κ op 0 = 1 := by
  have h1 : toF (faultX op 0) = 0 ∧ toF (faultZ op 0) = 0 := by
    constructor <;> funext i <;>
      cases op <;> simp [faultX, faultZ, toF, F2.ofBool, Pi.single_apply, Bool.zero_eq_false]
  have h2 : ext κ (0 : Q → F2) = 0 := by
    funext z
    by_cases hz : z ∈ Set.range κ
    · obtain ⟨q, rfl⟩ := hz
      exact congrFun (ext_comp hκ 0) q
    · exact ext_off _ hz
  ext t s
  rw [faultPm, h1.1, h1.2, h2]
  simp [pmat_apply, Matrix.one_apply]

omit [Fintype Q] in
/-- A fault is a unitary operator. -/
theorem conjTranspose_faultPm_mul_self (κ : Q → B) (op : Op Q) (f : Fault) :
    (faultPm κ op f)ᴴ * faultPm κ op f = 1 :=
  pmat_conjTranspose_mul_self _ _

omit [Fintype Q] [Fintype B] [DecidableEq B] in
/-- The flips of a fault are flips of the qubits of its location. -/
theorem fault_off {op : Op Q} {q : Q} (hq : q ∉ op.supp) (f : Fault) :
    faultX op f q = false ∧ faultZ op f q = false := by
  cases op <;> simp_all [faultX, faultZ, Op.supp, Bool.zero_eq_false]

omit [Fintype Q] in
/-- **The fault of a location acts on the systems of the location.** -/
theorem isSupportedOn_faultPm (hκ : Function.Injective κ) (β mv : Bool) (op : Op Q)
    (h : NextSeat κ κ' mv op) (f : Fault) :
    Matrix.IsSupportedOn (X := fun _ : B => F2) (faultPm κ' op f)
      (univ.map (sysOf hκ β mv op h)) := by
  refine Matrix.IsSupportedOn.mono
    (Pauli.isSupportedOn_toMatrix (⟨_, _, 0⟩ : Pauli B)) fun x hx => ?_
  by_contra hn
  have h1 : ∀ v : Q → Bool, (∀ q ∉ op.supp, v q = false) → ext κ' (toF v) x = 0 := by
    intro v hv
    by_cases hz : x ∈ Set.range κ'
    · obtain ⟨q, rfl⟩ := hz
      refine (congrFun (ext_comp (h.injective hκ) (toF v)) q).trans ?_
      rw [toF_apply, hv q fun hq => hn ((mem_sysOf hκ β mv op h _).mpr ⟨q, hq, .inr rfl⟩),
        F2.ofBool_false]
    · exact ext_off _ hz
  exact (GenPauli.mem_support.mp hx).elim (fun h2 => h2 (h1 _ fun q hq => (fault_off hq f).1))
    fun h2 => h2 (h1 _ fun q hq => (fault_off hq f).2)

/-- **The Kraus operators of a location with the Pauli fault `f`**: the location, then the Pauli
operator of the fault on the new places of its qubits. -/
noncomputable def faultOp (hκ : Function.Injective κ) (β mv : Bool) (op : Op Q)
    (h : NextSeat κ κ' mv op) (f : Fault) (k : (shOf β mv op).O) :
    Matrix (B → F2) (B → F2) ℂ :=
  faultPm κ' op f * lift (sysOf hκ β mv op h) ((shOf β mv op).gate k)

/-- **The location on the places of the qubits is the location of the circuit.** -/
theorem faultOp_mul_isoM (hκ : Function.Injective κ) {β mv : Bool} {op : Op Q}
    (hβ : ∀ a c h, op = .cnot a c h → β = false) (h : NextSeat κ κ' mv op) (f : Fault)
    (k : (shOf β mv op).O) :
    faultOp hκ β mv op h f k * isoM κ = isoM κ' * kraus β op f ((shOf β mv op).bit k) := by
  rw [faultOp, Matrix.mul_assoc, lift_gate_mul_isoM hκ hβ h, ← Matrix.mul_assoc,
    faultPm_mul_isoM (h.injective hκ), Matrix.mul_assoc]
  rfl

omit [Fintype Q] in
theorem faultOp_zero (hκ : Function.Injective κ) (β mv : Bool) (op : Op Q)
    (h : NextSeat κ κ' mv op) (k : (shOf β mv op).O) :
    faultOp hκ β mv op h 0 k = lift (sysOf hκ β mv op h) ((shOf β mv op).gate k) := by
  rw [faultOp, faultPm_zero (h.injective hκ), Matrix.one_mul]

omit [Fintype Q] in
/-- **The Kraus operators of a location with a fault form an instrument.** -/
theorem sum_faultOp [Nonempty (B → F2)] (hκ : Function.Injective κ) (β mv : Bool) (op : Op Q)
    (h : NextSeat κ κ' mv op) (f : Fault) :
    ∑ k, (faultOp hκ β mv op h f k)ᴴ * faultOp hκ β mv op h f k = 1 := by
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    (isProj_lift (sysOf hκ β mv op h) (shOf β mv op).gate_proj).tp
  rw [faultOp, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (faultPm _ _ _)ᴴ,
    conjTranspose_faultPm_mul_self, Matrix.one_mul]

omit [Fintype Q] in
/-- **A location with a fault acts on its systems only.** -/
theorem isSupportedOn_faultOp (hκ : Function.Injective κ) (β mv : Bool) (op : Op Q)
    (h : NextSeat κ κ' mv op) (f : Fault) (k : (shOf β mv op).O) :
    Matrix.IsSupportedOn (X := fun _ : B => F2) (faultOp hκ β mv op h f k)
      (univ.map (sysOf hκ β mv op h)) :=
  (isSupportedOn_faultPm hκ β mv op h f).mul (isSupportedOn_lift _ _)

omit [Fintype Q] [DecidableEq Q] in
/-- **The sum over the outcomes of a location as a sum over a bit**; the locations without an
outcome have the bit `false`. -/
theorem sum_outcomes {M : Type} [AddCommMonoid M] (β mv : Bool) (op : Op Q) (G : Bool → M)
    (hG : (∀ q, op ≠ .prep q ∧ op ≠ .meas q) → G true = 0) :
    ∑ k, G ((shOf β mv op).bit k) = ∑ b, G b := by
  cases op with
  | prep q => rfl
  | meas q => rfl
  | cnot a c h =>
    rw [Fintype.sum_bool, hG (by simp), zero_add]
    exact Fintype.sum_unique (ι := Unit) _
  | wait q =>
    rw [Fintype.sum_bool, hG (by simp), zero_add]
    cases mv <;> exact Fintype.sum_unique (ι := Unit) _

/-- A location without an outcome has no branch `true`. -/
theorem baseKraus_true {op : Op Q} (h : ∀ q, op ≠ .prep q ∧ op ≠ .meas q) (β : Bool) :
    baseKraus β op true = 0 := by
  cases op with
  | prep q => exact absurd rfl (h q).1
  | meas q => exact absurd rfl (h q).2
  | _ => rfl

omit [Fintype Q] [DecidableEq Q] in
/-- **The flip of a location that is not a measurement changes nothing.** -/
theorem flipO_of_not_meas {op : Op Q} (h : ∀ q, op ≠ .meas q) (β c mv : Bool) :
    flipO β c mv op = id := by
  funext m
  cases op with
  | meas q => exact absurd rfl (h q)
  | wait q => cases mv <;> rfl
  | _ => rfl

omit [Fintype Q] [DecidableEq Q] in
/-- The record of a location changes its cell only. -/
theorem updOf_of_ne {L : Type} [DecidableEq L] {l l' : L} (h : l' ≠ l) (β mv : Bool) (op : Op Q)
    (c : (shOf β mv op).Ov) (r : L → Bool) : updOf β l mv op c r l' = r l' := by
  cases op with
  | meas q => exact Function.update_of_ne h _ _
  | wait q => cases mv <;> rfl
  | _ => rfl

end Op

end Kit

end HilbertMB
