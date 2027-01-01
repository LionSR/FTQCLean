/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.CSSLoc
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Compile

/-!
# The CSS gate alphabet with magic states and chosen measurement bases

Universal circuits on a CSS code consume the magic states `|Y⟩ = (|0⟩ + i |1⟩) / √2` and
`|A⟩ = (|0⟩ + e^{iπ/4} |1⟩) / √2` and choose the bases of their measurements on earlier outcomes.
The alphabet `Kit.magicAlphabet` has the shapes of `Kit.cssAlphabet` (preparation of `|0⟩` and of
`|+⟩`, `CNOT`, measurement of `Z` and of `X`, wait, exchange); a preparation may prepare `|Y⟩` or
`|A⟩` instead, and the classical controller may change the basis of a measurement.

As for `Kit.cssAlphabet`, a location on the places of the qubits of a CSS circuit acts as the
location on the qubits (`Kit.lift_gateM_mul_isoM`).

## Main definitions

* `Kit.prepM`: the preparation of a qubit in a given state.
* `Kit.magicAlphabet`: **the gate alphabet with magic states and chosen measurement bases.**
* `Kit.locM`: the Kraus operators of a location of a CSS circuit whose preparations may prepare
  magic states.

## Main statements

* `Kit.lift_gateM_mul_isoM`: the locations on the places of the qubits.
* `Kit.isSupportedOn_locM`: a location acts on its qubits only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 12.3, 13.2, 13.4 and 15.2.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip CSSTower MInj

namespace Kit

/-! ### The preparation of a state -/

section Prep

variable {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]

/-- **The preparation of the qubit `q` in the state `ν`**, found in the basis state `m`: the
operator `|ν⟩⟨m|` on `q`. -/
def prepM (ν : F2 → ℂ) (q : Q) (m : Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun x y => if y q = F2.ofBool m ∧ ∀ i, i ≠ q → x i = y i then ν (x q) else 0

/-- A preparation acts on its qubit only. -/
theorem isSupportedOn_prepM (ν : F2 → ℂ) (q : Q) (m : Bool) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (prepM ν q m) {q} := by
  refine ⟨fun x y ⟨v, hv, h⟩ => ite_eq_right fun h1 => h (h1.2 v (by simpa using hv)),
    fun x y x' y' h1 h2 h3 h4 => ?_⟩
  simp only [mem_singleton, forall_eq] at h1 h2 h3 h4
  simp only [prepM, Matrix.of_apply, h1, h2]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  exact iff_of_true (fun i hi => h3 i hi) fun i hi => h4 i hi

/-- A preparation on the places of the qubits. -/
theorem liftM_prepM {κ : Q → B} (hκ : Function.Injective κ) (ν : F2 → ℂ) (q : Q) (m : Bool) :
    DistillTower.liftM κ (prepM ν q m) = prepM ν (κ q) m := by
  ext x y
  simp only [DistillTower.liftM, prepM, Matrix.of_apply, Function.comp_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, fun i hi => ?_⟩, fun ⟨h1, h2⟩ =>
    ⟨fun i hi => h2 i fun h => hi q h.symm, h1, fun i hi => h2 _ (hκ.ne hi)⟩⟩ rfl rfl
  by_cases h : ∃ p, κ p = i
  · obtain ⟨p, rfl⟩ := h
    exact h3 p fun h => hi (congrArg κ h)
  · exact h1 i fun p hp => h ⟨p, hp⟩

end Prep

/-! ### The alphabet -/

/-- **The state of a label**: `|0⟩`, or a magic state, `|Y⟩` for `false` and `|A⟩` for `true`. -/
noncomputable def magV : Option Bool → F2 → ℂ
  | none => Pi.single 0 1
  | some k => if k then MagicRealize.magA else BS5Compile.magY

theorem sum_norm_magV : ∀ k : Option Bool, ∑ a, ‖magV k a‖ ^ 2 = 1
  | none => by simp [magV, Pi.single_apply, apply_ite]
  | some true => MagicRealize.sum_norm_magA_sq
  | some false => BS5Compile.sum_norm_magY_sq

/-- **The preparation of a state is a projective instrument.** -/
theorem isProj_prepM {ν : F2 → ℂ} (hν : ∑ a, ‖ν a‖ ^ 2 = 1) :
    (KFam.mk Bool (prepM ν (0 : Fin 1))).IsProj := by
  refine isProj_of_measProj (Pauli.isHermitian_Z 0) measProj_Z_ne_zero fun m => ?_
  have h3 : ∀ x y : Fin 1 → F2, (∀ i, i ≠ 0 → x i = y i) ↔ True := fun x y =>
    iff_true_intro fun i h => absurd (Subsingleton.elim i 0) h
  ext x y
  have h2 : ∀ a : Fin 1 → F2, ((prepM ν (0 : Fin 1) m)ᴴ x a * prepM ν (0 : Fin 1) m a y) =
      if x 0 = F2.ofBool m ∧ y 0 = F2.ofBool m then ((‖ν (a 0)‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro a
    simp only [conjTranspose_apply, prepM, Matrix.of_apply, h3, and_true]
    split_ifs <;> simp_all [Complex.conj_mul']
  have h4 : ∑ a : Fin 1 → F2, ‖ν (a 0)‖ ^ 2 = 1 :=
    ((Equiv.funUnique (Fin 1) F2).sum_comp fun a => ‖ν a‖ ^ 2).trans hν
  have h5 : ((prepM ν (0 : Fin 1) m)ᴴ * prepM ν (0 : Fin 1) m) x y =
      if x 0 = F2.ofBool m ∧ y 0 = F2.ofBool m then 1 else 0 := by
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun a _ => h2 a]
    split_ifs
    · rw [← Complex.ofReal_sum, h4, Complex.ofReal_one]
    · simp
  rw [h5]
  obtain ⟨a, rfl⟩ := (Equiv.funUnique (Fin 1) F2).symm.surjective x
  obtain ⟨b, rfl⟩ := (Equiv.funUnique (Fin 1) F2).symm.surjective y
  rw [measProj_Z]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    cases m <;>
    norm_num [pmat_apply, funext_iff, Matrix.one_apply, F2.sign_one, F2.sign_zero, F2.ofBool]

namespace CSSSh

/-- The label of a shape: what a preparation prepares, a magic state or (`none`) its state `|0⟩` or
`|+⟩`. -/
def Lab : CSSSh → Type
  | prep _ => Option Bool
  | cx | meas _ | wait | swap => Unit

/-- The parameter that the classical controller chooses: whether the basis of a measurement is
changed. -/
def Ctl : CSSSh → Type
  | meas _ => Bool
  | prep _ | cx | wait | swap => Unit

/-- **The Kraus operators of a location with its label and its parameter.** -/
noncomputable def gateM : ∀ σ : CSSSh, σ.Lab → σ.Ctl → σ.O →
    Matrix (Fin σ.ar → F2) (Fin σ.ar → F2) ℂ
  | prep β, none, _, m => gate (prep β) m
  | prep _, some k, _, m => prepM (magV (some k)) (0 : Fin 1) m
  | meas β, _, p, m => gate (meas (xor p β)) m
  | cx, _, _, m => gate cx m
  | wait, _, _, m => gate wait m
  | swap, _, _, m => gate swap m

theorem gateM_proj : ∀ (σ : CSSSh) (a : σ.Lab) (p : σ.Ctl), (KFam.mk σ.O (σ.gateM a p)).IsProj
  | prep β, none, _ => gate_proj (prep β)
  | prep _, some k, _ => isProj_prepM (sum_norm_magV (some k))
  | meas β, _, p => gate_proj (meas (xor p β))
  | cx, _, _ => gate_proj cx
  | wait, _, _ => gate_proj wait
  | swap, _, _ => gate_proj swap

theorem measProj_Z_ne_X : Pauli.measProj (Pauli.Z (0 : Fin 1)) 0 ≠
    Pauli.measProj (Pauli.X (0 : Fin 1)) 0 := by
  intro h
  have h1 := congrFun (congrFun h fun _ => 0) fun _ => 1
  rw [measProj_Z, measProj_X] at h1
  norm_num [pmat_apply, funext_iff, Matrix.one_apply] at h1
  exact h1 rfl

theorem gateM_inj : ∀ (σ : CSSSh) (a : σ.Lab), Function.Injective (σ.gateM a)
  | prep _, _ => fun _ _ _ => rfl
  | cx, _ => fun _ _ _ => rfl
  | wait, _ => fun _ _ _ => rfl
  | swap, _ => fun _ _ _ => rfl
  | meas β, _ => fun (p p' : Bool) h => by
    have h1 : ∀ b b' : Bool, gate (meas b) = gate (meas b') → b = b' := by
      have h2 : gate (meas false) ≠ gate (meas true) := fun h => by
        have h3 := congrFun h false
        exact measProj_Z_ne_X h3
      intro b b' h
      cases b <;> cases b'
      · rfl
      · exact absurd h h2
      · exact absurd h.symm h2
      · rfl
    exact (by decide : ∀ a b c : Bool, xor a c = xor b c → a = b) p p' β (h1 _ _ h)

end CSSSh

/-- **The CSS gate alphabet with magic states and chosen measurement bases** (Gottesman,
Definition 10.1, Sections 13.2 and 13.4): the shapes of `Kit.cssAlphabet`, where a preparation may
prepare the magic state `|Y⟩` or `|A⟩`, and the classical controller may change the basis of a
measurement. -/
noncomputable def magicAlphabet : Alphabet F2 where
  Sh := Σ σ : CSSSh, σ.Lab
  ar σ := σ.1.ar
  O σ := σ.1.O
  P σ := σ.1.Ctl
  gate σ p := σ.1.gateM σ.2 p
  gate_proj σ p := σ.1.gateM_proj σ.2 p
  gate_inj σ := σ.1.gateM_inj σ.2
  Ov σ := σ.1.Ov
  vis σ := σ.1.vis
  rep σ := σ.1.rep
  vis_rep σ v := cssAlphabet.vis_rep σ.1 v
  Rd := Unit
  rdL _ := ()

/-! ### The locations of a CSS circuit -/

section Loc

variable {Q B : Type}

/-- The label of a location: a preparation of the qubit `q` prepares the state `μ q`. -/
def labOf (μ : Q → Option Bool) (β : Bool) : ∀ (mv : Bool) (op : Op Q), (shOf β mv op).Lab
  | _, .prep q => μ q
  | _, .cnot _ _ _ => ()
  | _, .meas _ => ()
  | false, .wait _ => ()
  | true, .wait _ => ()

/-- The parameter of a location: the basis of a measurement is changed if `p` holds. -/
def ctlOf (p β : Bool) : ∀ (mv : Bool) (op : Op Q), (shOf β mv op).Ctl
  | _, .prep _ => ()
  | _, .cnot _ _ _ => ()
  | _, .meas _ => p
  | false, .wait _ => ()
  | true, .wait _ => ()

variable [Fintype Q] [DecidableEq Q]

/-- **The Kraus operators of a location whose preparations may prepare magic states**: a preparation
of `q` prepares `|Y⟩` or `|A⟩` if `μ q` says so; the other locations are those of the CSS circuits
in the basis `b`. -/
noncomputable def locM (μ : Q → Option Bool) (b : Bool) :
    Op Q → Bool → Matrix (Q → F2) (Q → F2) ℂ
  | .prep q, m => match μ q with
    | none => baseKraus b (.prep q) m
    | some k => prepM (magV (some k)) q m
  | op, m => baseKraus b op m

variable {μ : Q → Option Bool}

theorem locM_prep_none {q : Q} (h : μ q = none) (b m : Bool) :
    locM μ b (.prep q) m = baseKraus b (.prep q) m := by
  simp only [locM, h]

theorem locM_prep_some {q : Q} {k : Bool} (h : μ q = some k) (b m : Bool) :
    locM μ b (.prep q) m = prepM (magV (some k)) q m := by
  simp only [locM, h]

/-- A location without an outcome has no branch `true`. -/
theorem locM_true {op : Op Q} (h : ∀ q, op ≠ .prep q ∧ op ≠ .meas q) (b : Bool) :
    locM μ b op true = 0 := by
  cases op with
  | prep q => exact absurd rfl (h q).1
  | _ => exact baseKraus_true h b

omit [Fintype Q] [DecidableEq Q] in
/-- The parameter of a measurement tells whether its basis is changed. -/
theorem ctlOf_inj {p p' β mv : Bool} {op : Op Q} (hop : ∃ q, op = .meas q)
    (h : ctlOf p β mv op = ctlOf p' β mv op) : p = p' := by
  obtain ⟨q, rfl⟩ := hop
  exact h

variable [Fintype B] [DecidableEq B] {κ κ' : Q → B}

/-- **A location on the places of the qubits is the location on the qubits**, in the basis `b`
chosen by the controller; only measurements, and the preparations of magic states, whose basis has
no meaning, have other bases than the basis `β` of the circuit. -/
theorem lift_gateM_mul_isoM (hκ : Function.Injective κ) {β b mv : Bool} {op : Op Q}
    (hβ : ∀ a c h, op = .cnot a c h → β = false)
    (hb : (∀ q, op ≠ .meas q) → (∀ q, op = .prep q → μ q = none) → b = β)
    (h : NextSeat κ κ' mv op) (k : (shOf β mv op).O) :
    lift (sysOf hκ β mv op h)
        ((shOf β mv op).gateM (labOf μ β mv op) (ctlOf (xor b β) β mv op) k) * isoM κ =
      isoM κ' * locM μ b op ((shOf β mv op).bit k) := by
  cases op with
  | prep q =>
    cases hq : μ q with
    | none =>
      obtain rfl := hb (by simp) fun q' h' => by
        obtain rfl := Op.prep.inj h'
        exact hq
      rw [locM_prep_none hq, labOf, hq]
      exact lift_gate_mul_isoM hκ hβ h k
    | some c =>
      have h' : κ' = κ := h
      subst h'
      rw [locM_prep_some hq, labOf, hq, ← liftM_mul_isoM hκ, liftM_prepM hκ]
      refine congrArg (· * isoM κ') ?_
      exact (lift_eq_liftM _ _).trans (liftM_prepM (oneSys (κ' q)).injective _ _ _)
  | meas q =>
    have h1 : (shOf β mv (.meas q)).gateM (labOf μ β mv (.meas q))
        (ctlOf (xor b β) β mv (.meas q)) k = (CSSSh.meas b).gate k := by
      change (CSSSh.meas (xor (xor b β) β)).gate k = _
      rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [h1]
    exact lift_gate_mul_isoM (β := b) (mv := mv) (op := .meas q) hκ (by simp) h k
  | cnot a c hac =>
    obtain rfl := hb (by simp) (by simp)
    exact lift_gate_mul_isoM hκ hβ h k
  | wait q =>
    obtain rfl := hb (by simp) (by simp)
    cases mv <;> exact lift_gate_mul_isoM hκ hβ h k

omit [Fintype B] in
/-- A location of the circuit acts on its qubits only. -/
theorem isSupportedOn_baseKraus (β : Bool) (op : Op Q) (m : Bool) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (baseKraus β op m) op.supp.toFinset := by
  have h1 : ∀ {n : ℕ} (ι : Fin n ↪ Q) (op' : Op (Fin n)), op'.map ι ι.injective = op →
      (∀ i, ι i ∈ op.supp) →
      Matrix.IsSupportedOn (X := fun _ : Q => F2) (baseKraus β op m) op.supp.toFinset := by
    intro n ι op' h h2
    have h3 := isSupportedOn_lift ι (baseKraus β op' m)
    rw [lift_eq_liftM, liftM_baseKraus ι.injective, h] at h3
    exact h3.mono fun x hx => by
      obtain ⟨i, -, rfl⟩ := mem_map.mp hx
      exact List.mem_toFinset.mpr (h2 i)
  cases op with
  | prep q => exact h1 (oneSys q) (.prep 0) rfl fun _ => List.mem_singleton.mpr rfl
  | meas q => exact h1 (oneSys q) (.meas 0) rfl fun _ => List.mem_singleton.mpr rfl
  | wait q => exact h1 (oneSys q) (.wait 0) rfl fun _ => List.mem_singleton.mpr rfl
  | cnot a c h =>
    refine h1 (pairEmb h) (.cnot 0 1 (by decide)) rfl fun i => ?_
    fin_cases i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)

omit [Fintype B] in
/-- **A location whose preparations may prepare magic states acts on its qubits only.** -/
theorem isSupportedOn_locM (b : Bool) (op : Op Q) (m : Bool) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (locM μ b op m) op.supp.toFinset := by
  cases op with
  | prep q =>
    cases hq : μ q with
    | none =>
      rw [locM_prep_none hq]
      exact isSupportedOn_baseKraus _ _ _
    | some c =>
      rw [locM_prep_some hq]
      exact (isSupportedOn_prepM _ q m).mono (by simp [Op.supp])
  | _ => exact isSupportedOn_baseKraus b _ m

end Loc

end Kit

end HilbertMB
