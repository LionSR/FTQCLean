/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.IdleRegister
import FTQCLean.FT.Generic.Steane.Code
import FTQCLean.FT.Generic.Kit.UnivDistill
import FTQCLean.FT.Generic.CoherentNoise.Terminal
import FTQCLean.FT.Generic.Scheduling.RegisterAlphabet

/-!
# Circuits on systems as circuits on registers (Sections 3.4, 13.5)

A circuit over an alphabet `A` becomes a circuit over the alphabet of registers `A.reg lam` when
each of its systems is placed at the place `j₀` of its own register. The other places of the
registers hold a fixed basis state and are never used (`Kit.KSpec.toReg`). A fault of a location
acts on whole registers. The unused places of a register belong to one system of the given circuit
only, so they can be counted to the environment of this system: block-local noise on the circuit on
registers is block-local noise on the given circuit, with the same fault paths, the same rates and
the same outcome distribution (`Kit.KSpec.exists_advNoise_of_toReg`).

So a circuit that tolerates fragile faults, for example a distillation program, still does when it
is written on registers. Distillation programs over the qubit alphabet give distillation programs
over the alphabet of registers (`Kit.Distills.toReg`).

## Main definitions

* `Kit.KSpec.toReg`: the circuit on registers.
* `Kit.Distills.toReg`: the distillation programs on registers.

## Main statements

* `Kit.KSpec.toReg_realizedIn`, `Kit.KSpec.toReg_realizedIn_shared`: the realizations of the
  circuit on registers, with an environment per system or one environment shared by all locations,
  as realizations of the given circuit.
* `Kit.KSpec.exists_advNoise_of_toReg`: noise on the circuit on registers.
* `Kit.KSpec.ideal_toReg`: its ideal outcome distribution.
* `Kit.KSpec.FragTol.toReg`, `Kit.KSpec.SharedTol.toReg`: its tolerance of fragile faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4, 13.5, Definitions 10.1, 10.2, 10.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip CMCircuit

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {lam : Type} [Fintype lam] [DecidableEq lam]
  {B : Type}

/-! ### The unused places -/

/-- The basis states of the unused places of a register. -/
abbrev Unused (Lb : Type) (j₀ : lam) : Type := {j : lam // j ≠ j₀} → Lb

/-- **A basis state of a register as basis states of the place `j₀` and of the unused places.** -/
def splitReg (Lb : Type) (j₀ : lam) : (lam → Lb) ≃ Lb × Unused Lb j₀ where
  toFun x := (x j₀, fun j => x j)
  invFun y j := if h : j = j₀ then y.1 else y.2 ⟨j, h⟩
  left_inv x := by
    funext j
    by_cases h : j = j₀
    · subst h
      simp
    · simp [h]
  right_inv y := by
    refine Prod.ext (by simp) (funext fun j => ?_)
    simp [j.property]

/-- The registers of all systems. -/
def splitRegs (B Lb : Type) (j₀ : lam) : (B → lam → Lb) ≃ (B → Lb) × (B → Unused Lb j₀) :=
  (Equiv.piCongrRight fun _ => splitReg Lb j₀).trans (Equiv.arrowProdEquivProdArrow B _ _)

variable [Fintype B] [DecidableEq B]

/-- An operator on the places `j₀` of the registers. -/
def onPlace (j₀ : lam) (N : Matrix (B → Lb) (B → Lb) ℂ) :
    Matrix (B → lam → Lb) (B → lam → Lb) ℂ :=
  CMCircuit.idleOp (splitRegs B Lb j₀) N

/-! ### The circuit on registers -/

variable [Inhabited Lb] {A : Alphabet Lb} {Out : Type}

/-- **A location on systems as a location on registers**, every system at the place `j₀` of its own
register. -/
def Alphabet.toReg (A : Alphabet Lb) (j₀ : lam) (σ : A.Sh) : (A.reg lam).Sh :=
  ⟨σ, A.ar σ, ⟨⟨fun i => (i, j₀), fun _ _ h => congrArg Prod.fst h⟩, fun b => ⟨b, rfl⟩⟩⟩

/-- **The program on registers.** -/
def Prog.toReg {V Mm : Type} {n : ℕ} (P : Prog A V Mm n) (j₀ : lam) : Prog (A.reg lam) V Mm n where
  sh i := A.toReg j₀ (P.sh i)
  pos := P.pos
  sel := P.sel
  upd := P.upd

omit [Fintype Lb] [Inhabited Lb] in
/-- An operator placed on some systems, for an equivalent condition on the other systems. -/
theorem lift_of_iff {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ↪ β)
    (N : Matrix (α → Lb) (α → Lb) ℂ) (x y : β → Lb) {p : Prop} [Decidable p]
    (h : p ↔ ∀ b, (∀ a, e a ≠ b) → x b = y b) :
    lift e N x y = if p then N (x ∘ e) (y ∘ e) else 0 := by
  rw [lift_apply]
  exact if_congr h.symm rfl rfl

/-- The gate of a location on registers. -/
theorem lift_toReg {V Mm : Type} [Fintype V] [DecidableEq V] {n : ℕ} (P : Prog A V Mm n) (j₀ : lam)
    (i : Fin (n + 2)) (m : Mm) (o : A.O (P.sh i)) :
    lift (P.pos i) ((A.reg lam).gate (A.toReg j₀ (P.sh i)) (P.sel i m) o) =
      onPlace j₀ (lift (P.pos i) (A.gate (P.sh i) (P.sel i m) o)) := by
  ext x y
  have key : ((∀ v, (∀ a, P.pos i a ≠ v) → x v = y v) ∧ ∀ q : Fin (A.ar (P.sh i)) × lam,
      (∀ a, (a, j₀) ≠ q) → x (P.pos i q.1) q.2 = y (P.pos i q.1) q.2) ↔
      (∀ v, (∀ a, P.pos i a ≠ v) → x v j₀ = y v j₀) ∧
        (splitRegs V Lb j₀ x).2 = (splitRegs V Lb j₀ y).2 := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun v hv => congrFun (h1 v hv) j₀, funext fun v => funext fun j => ?_⟩
      by_cases hv : ∃ a, P.pos i a = v
      · obtain ⟨a, rfl⟩ := hv
        exact h2 (a, j) fun _ h => j.property (congrArg Prod.snd h).symm
      · exact congrFun (h1 v fun a h => hv ⟨a, h⟩) j
    · rintro ⟨h1, h2⟩
      have h3 : ∀ v j, j ≠ j₀ → x v j = y v j := fun v j hj =>
        congrFun (congrFun h2 v) ⟨j, hj⟩
      refine ⟨fun v hv => funext fun j => ?_, fun q hq => h3 _ _ fun h => hq q.1 (by rw [← h])⟩
      by_cases hj : j = j₀
      · rw [hj]
        exact h1 v hv
      · exact h3 v j hj
  classical
  have e0 := lift_of_iff (P.pos i) ((A.reg lam).gate (A.toReg j₀ (P.sh i)) (P.sel i m) o) x y
    Iff.rfl
  have e1 : (A.reg lam).gate (A.toReg j₀ (P.sh i)) (P.sel i m) o (x ∘ P.pos i) (y ∘ P.pos i) = _ :=
    lift_of_iff (A.toReg j₀ (P.sh i)).2.2.val (A.gate (P.sh i) (P.sel i m) o)
      (fun q => x (P.pos i q.1) q.2) (fun q => y (P.pos i q.1) q.2) Iff.rfl
  have e2 : onPlace j₀ (lift (P.pos i) (A.gate (P.sh i) (P.sel i m) o)) x y = _ :=
    congrArg (· * (1 : Matrix (V → Unused Lb j₀) (V → Unused Lb j₀) ℂ) (splitRegs V Lb j₀ x).2
      (splitRegs V Lb j₀ y).2) (lift_of_iff (P.pos i) (A.gate (P.sh i) (P.sel i m) o)
        (fun v => x v j₀) (fun v => y v j₀) Iff.rfl)
  refine e0.trans (Eq.trans ?_ e2.symm)
  refine (ite_congr rfl (fun _ => e1) fun _ => rfl).trans ?_
  beta_reduce
  rw [Matrix.one_apply, mul_ite, mul_one, mul_zero, ← ite_and, ← ite_and]
  exact if_congr (key.trans and_comm) rfl rfl

/-- The input state on registers: the unused places hold the default basis state. -/
def regInput (j₀ : lam) (ψ : (B → Lb) → ℂ) (x : B → lam → Lb) : ℂ :=
  ψ (splitRegs B Lb j₀ x).1 * if (splitRegs B Lb j₀ x).2 = fun _ _ => default then 1 else 0

theorem regInput_norm (j₀ : lam) {ψ : (B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    star (regInput j₀ ψ) ⬝ᵥ regInput j₀ ψ = 1 := by
  rw [← hψ, dotProduct, dotProduct, ← (splitRegs B Lb j₀).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single (fun _ _ => default)]
  · simp [regInput]
  · intro z hz
    simp [regInput, hz]

/-- **The circuit on registers.** -/
noncomputable def ACircuit.toReg {n : ℕ} {M : Type} (C : ACircuit A n B M Out) (j₀ : lam) :
    ACircuit (A.reg lam) n B M Out where
  prog := C.prog.toReg j₀
  input := regInput j₀ C.input
  input_norm := regInput_norm j₀ C.input_norm
  m0 := C.m0
  read m x := C.read m fun b => x b j₀

/-- **A circuit over the alphabet `A` as a circuit on registers** (Gottesman, Definition 10.1):
every system is the place `j₀` of its own register, and the other places are not used. -/
noncomputable def KSpec.toReg (s : KSpec A Out) (j₀ : lam) : KSpec (A.reg lam) Out where
  n := s.n
  B := s.B
  M := s.M
  circ := s.circ.toReg j₀

/-! ### Realizations -/

section Real

variable {n : ℕ} {M : Type} (C : ACircuit A n B M Out) (j₀ : lam)

/-- The state of the unused places. -/
theorem unusedKet_norm (j₀ : lam) : star (fun u : B → Unused Lb j₀ =>
    if u = fun _ _ => default then (1 : ℂ) else 0) ⬝ᵥ
      (fun u => if u = fun _ _ => default then (1 : ℂ) else 0) = 1 := by
  simp [dotProduct]

/-- **The circuit on registers is the given circuit next to an idle register**, the unused places
of all registers. -/
theorem cm_toReg : (C.toReg j₀).cm = C.cm.addIdle (splitRegs B Lb j₀) (unusedKet_norm j₀) :=
  C.cm.mk_eq_addIdle (splitRegs B Lb j₀) (unusedKet_norm j₀) (gate := (C.toReg j₀).cm.gate)
    (lift_toReg C.prog j₀) (C.toReg j₀).cm.gate_proj (input := (C.toReg j₀).cm.input)
    (fun _ => rfl) (C.toReg j₀).cm.input_norm (read := (C.toReg j₀).cm.read) fun _ _ => rfl

variable {C j₀}

omit [Fintype Lb] [DecidableEq Lb] [Fintype B] [DecidableEq B] [Inhabited Lb] [Fintype lam] in
/-- An operator on the registers of the systems of `S`, between two basis states of the unused
places, acts on the systems of `S`. -/
theorem isSupportedOn_splitRegs {N : Matrix (B → lam → Lb) (B → lam → Lb) ℂ} {S : Finset B}
    (h : Matrix.IsSupportedOn (X := fun _ : B => lam → Lb) N S) (u u' : B → Unused Lb j₀) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ =>
      N ((splitRegs B Lb j₀).symm (σ, u)) ((splitRegs B Lb j₀).symm (τ, u'))) S :=
  IsBlockLocal.isSupportedOn_slice (N := N.submatrix (splitRegs B Lb j₀).symm
    (splitRegs B Lb j₀).symm) (BlockCode.isSupportedOn_submatrix_blkRel h (splitReg Lb j₀)) u u'

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]
  (C₀ : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B) (j₀)

/-- **A realization of a circuit next to the unused places** as a realization of the circuit: the
unused places of a register belong to the environment of its system. -/
theorem noisyViewAny_addIdle_realizedIn :
    ((C₀.addIdle (splitRegs B Lb j₀) (unusedKet_norm j₀)).noisyViewAny blk).RealizedIn
      (C₀.noisyViewAny blk) := fun F (r : AnyViewRealization _ blk F) =>
  ⟨(⟨Unused Lb j₀ × r.Eb, { r.real.toViewRealization.absorbIdle
      (Equiv.arrowProdEquivProdArrow B (fun _ => Unused Lb j₀) fun _ => r.Eb) with
    loc_local := fun i m k => BlockCode.isSupportedOn_submatrix_blkRel (r.real.loc_local i m k)
      (((splitReg Lb j₀).prodCongr (Equiv.refl r.Eb)).trans (Equiv.prodAssoc _ _ _)) }⟩ :
    C₀.AnyViewRealization blk F), ViewRealization.out_absorbIdle _ _⟩

/-- **A realization of a circuit next to the unused places, with an environment shared by all
locations**, as a realization of the circuit with such an environment. -/
theorem noisySharedAny_addIdle_realizedIn :
    ((C₀.addIdle (splitRegs B Lb j₀) (unusedKet_norm j₀)).noisySharedAny blk).RealizedIn
      (C₀.noisySharedAny blk) := by
  rintro F ⟨E, r, hr⟩
  let r' := (r.ofMeets hr).absorbIdle (Equiv.refl ((B → Unused Lb j₀) × E.1))
  exact ⟨⟨⟨(B → Unused Lb j₀) × E.1, inferInstance, inferInstance⟩, r'.toUniv,
    fun j hj m => r'.ideal j hj m, fun j m k u u' =>
      isSupportedOn_splitRegs (hr.2 j m k u.2 u'.2) u.1 u'.1⟩,
    ViewRealization.out_absorbIdle _ _⟩

end Real

/-! ### Noise -/

section Noise

variable [Fintype Out] [DecidableEq Out] (s : KSpec A Out) (j₀ : lam)

/-- **A realization of the circuit on registers as a realization of the given circuit** (Gottesman,
Definitions 10.2 and 10.3): the unused places of a register belong to the environment of its
system. -/
theorem KSpec.toReg_realizedIn : (s.toReg j₀).noisy.RealizedIn s.noisy :=
  (congrArg (fun C' : CMCircuit s.n (s.B → lam → Lb) s.M Out =>
    (C'.noisyViewAny s.circ.layout.blk).RealizedIn s.noisy) (cm_toReg s.circ j₀)).mpr
      (noisyViewAny_addIdle_realizedIn j₀ s.circ.cm s.circ.layout.blk)

/-- **A realization of the circuit on registers with an environment shared by all locations**
(Gottesman, Definition 14.1) as a realization of the given circuit with such an environment, to
which the unused places belong. -/
theorem KSpec.toReg_realizedIn_shared : (s.toReg j₀).noisyShared.RealizedIn s.noisyShared :=
  (congrArg (fun C' : CMCircuit s.n (s.B → lam → Lb) s.M Out =>
    (C'.noisySharedAny s.circ.layout.blk).RealizedIn s.noisyShared) (cm_toReg s.circ j₀)).mpr
      (noisySharedAny_addIdle_realizedIn j₀ s.circ.cm s.circ.layout.blk)

/-- **Block-local noise on the circuit on registers is block-local noise on the given circuit**
(Gottesman, Definitions 10.2, 10.3 and 14.1), with the same rates and the same outcome
distribution. -/
theorem KSpec.exists_advNoise_of_toReg {I : Type} [Fintype I] (ν : AdvNoise (s.toReg j₀).noisy I) :
    ∃ ν' : AdvNoise s.noisy I, ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  (s.toReg_realizedIn j₀).exists_advNoise ν

/-- **The ideal outcome distribution of the circuit on registers** is that of the given circuit. -/
theorem KSpec.ideal_toReg : (s.toReg j₀).noisy.ideal = s.noisy.ideal := by
  let r : (s.toReg j₀).noisy.Real ∅ :=
    ⟨Unit, CMCircuit.trivialViewLocalRealization (gateLocal (s.toReg j₀).circ) Unit fun _ => ()⟩
  obtain ⟨r', hr'⟩ := s.toReg_realizedIn j₀ r
  exact ((s.toReg j₀).noisy.out_empty r).symm.trans (hr'.symm.trans (s.noisy.out_empty r'))

variable {s} {fr : A.Sh → Bool} {τ : Out → ℝ}

omit [Fintype Out] [DecidableEq Out] in
/-- A circuit of unitary gates with a terminal measurement is one on registers. -/
theorem isTerminal_toReg (h : s.circ.IsTerminal) (j₀ : lam) : (s.toReg j₀).circ.IsTerminal :=
  h

/-- **The circuit on registers tolerates the fragile faults that the given circuit tolerates**
(Gottesman, Section 13.5). -/
theorem KSpec.FragTol.toReg {x η : ℝ} (h : s.FragTol fr x η τ) (j₀ : lam) :
    (s.toReg j₀).FragTol (fun σ => fr σ.1) x η τ :=
  h.of_realizedIn (s.toReg_realizedIn j₀)

/-- **The circuit on registers tolerates the fragile faults that the given circuit tolerates**, for
one environment shared by all locations (Gottesman, Definition 14.1 with Section 13.5). -/
theorem KSpec.SharedTol.toReg {x η : ℝ} (h : s.SharedTol fr x η τ) (j₀ : lam) :
    (s.toReg j₀).SharedTol (fun σ => fr σ.1) x η τ :=
  h.of_realizedIn (s.toReg_realizedIn_shared j₀)

/-- **Distillation programs on registers** (Gottesman, Section 13.5) from distillation programs over
the given alphabet: every system is placed in its own register. -/
noncomputable def Distills.toReg {x : ℝ} (D : Distills A fr τ x) (j₀ : lam) :
    Distills (A.reg lam) (fun σ => fr σ.1) τ x :=
  ⟨fun r => (D.spec r).toReg j₀, D.err, fun r => (D.tol r).toReg j₀, D.err_lim⟩

end Noise

end Kit

end HilbertMB
