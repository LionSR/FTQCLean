/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitSteaneCode
import FTQCLean.FT.Generic.KitUnivDistill
import FTQCLean.FT.Generic.Lemma157Terminal
import FTQCLean.FT.Generic.RegisterAlphabet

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

* `Kit.KSpec.toReg`: the circuit on registers; `Kit.ofRegReal`: its realizations as
  realizations of the given circuit.
* `Kit.Distills.toReg`: the distillation programs on registers.

## Main statements

* `Kit.KSpec.exists_advNoise_of_toReg`: noise on the circuit on registers.
* `Kit.KSpec.ideal_toReg`: its ideal outcome distribution.
* `Kit.KSpec.FragTol.toReg`: its tolerance of fragile faults.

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

/-- The unused places counted to the environments of the systems. -/
def splitEnv (B Lb Eb : Type) (j₀ : lam) :
    (B → Lb) × (B → Unused Lb j₀ × Eb) ≃ (B → lam → Lb) × (B → Eb) where
  toFun x := ((splitRegs B Lb j₀).symm (x.1, fun b => (x.2 b).1), fun b => (x.2 b).2)
  invFun x := (((splitRegs B Lb j₀) x.1).1, fun b => (((splitRegs B Lb j₀) x.1).2 b, x.2 b))
  left_inv x := by
    simp
  right_inv x := by
    simp

variable [Fintype B] [DecidableEq B]

/-- An operator on the places `j₀` of the registers. -/
def onPlace (j₀ : lam) (N : Matrix (B → Lb) (B → Lb) ℂ) :
    Matrix (B → lam → Lb) (B → lam → Lb) ℂ :=
  (N ⊗ₖ (1 : Matrix (B → Unused Lb j₀) (B → Unused Lb j₀) ℂ)).submatrix (splitRegs B Lb j₀)
    (splitRegs B Lb j₀)

omit [Fintype Lb] [DecidableEq B] in
/-- An operator on the places `j₀` and an operator on the environment. -/
theorem onPlace_kronecker (j₀ : lam) {Eb : Type} (N : Matrix (B → Lb) (B → Lb) ℂ)
    (X : Matrix (B → Eb) (B → Eb) ℂ) :
    (onPlace j₀ N ⊗ₖ X).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) =
      N ⊗ₖ ((1 : Matrix (B → Unused Lb j₀) (B → Unused Lb j₀) ℂ) ⊗ₖ X).submatrix
        (Equiv.arrowProdEquivProdArrow B _ _) (Equiv.arrowProdEquivProdArrow B _ _) := by
  ext x y
  simp only [onPlace, splitEnv, submatrix_apply, kroneckerMap_apply, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, mul_assoc]
  rfl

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

variable {n : ℕ} {M : Type} (C : ACircuit A n B M Out) (j₀ : lam) {Eb : Type} [Fintype Eb]
  [DecidableEq Eb] {F : Finset (Fin (n + 2))}

/-- The gates of the circuit on registers. -/
theorem gate_toReg (i : Fin (n + 2)) (m : M) :
    (C.toReg j₀).cm.gate i m = fun o => onPlace j₀ (C.cm.gate i m o) :=
  funext fun o => lift_toReg C.prog j₀ i m o

/-- The initial state of the environments of the systems: the default basis state of the unused
places. -/
noncomputable def unusedEnv (j₀ : lam) (E : Matrix (B → Eb) (B → Eb) ℂ) :
    Matrix (B → Unused Lb j₀ × Eb) (B → Unused Lb j₀ × Eb) ℂ :=
  (vecMulVec (Pi.single (fun _ _ => default) 1) (star (Pi.single (fun _ _ => default) 1)) ⊗ₖ
    E).submatrix (Equiv.arrowProdEquivProdArrow B _ _) (Equiv.arrowProdEquivProdArrow B _ _)

variable {C j₀}

/-- **A realization of the circuit on registers as a realization of the given circuit** (Gottesman,
Definitions 10.2 and 10.3): the unused places of a register belong to the environment of its
system. -/
noncomputable def ofRegReal (r : (C.toReg j₀).cm.ViewLocalRealization C.blk Eb F) :
    C.cm.ViewLocalRealization C.blk (Unused Lb j₀ × Eb) F where
  env := unusedEnv j₀ r.env
  env_psd := ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd).submatrix _
  env_trace := by
    rw [unusedEnv, trace_submatrix_equiv, trace_kronecker, r.env_trace, mul_one]
    simp [trace, vecMulVec_apply, Pi.single_apply]
  I := r.I
  op i g k := (r.op i (fun o => onPlace j₀ (g o)) k).submatrix (splitEnv B Lb Eb j₀)
    (splitEnv B Lb Eb j₀)
  outc i g k := r.outc i (fun o => onPlace j₀ (g o)) k
  tp i m := by
    have h := (congrArg (fun g => ∑ k, (r.op i g k)ᴴ * r.op i g k) (gate_toReg C j₀ i m)).symm.trans
      (r.tp i m)
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    refine Eq.trans ?_ ((congrArg (fun N => N.submatrix (splitEnv B Lb Eb j₀)
      (splitEnv B Lb Eb j₀)) h).trans (submatrix_one_equiv _))
    ext x y
    simp only [Matrix.sum_apply, submatrix_apply]
    rfl
  ideal i hi m := by
    obtain ⟨X, hX, hs⟩ := (congrArg (fun g => IdealCM ((C.toReg j₀).cm.gateK i m)
      ⟨r.I i, r.op i g⟩ (r.outc i g)) (gate_toReg C j₀ i m)).mp (r.ideal i hi m)
    refine ⟨fun k => ((1 : Matrix (B → Unused Lb j₀) (B → Unused Lb j₀) ℂ) ⊗ₖ X k).submatrix
      (Equiv.arrowProdEquivProdArrow B _ _) (Equiv.arrowProdEquivProdArrow B _ _), fun k => ?_,
      fun o => ?_⟩
    · refine (congrArg (fun N => N.submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀))
        ((hX k).trans (congrArg (fun g => g (r.outc i (fun o => onPlace j₀ (C.cm.gate i m o)) k) ⊗ₖ
          X k) (gate_toReg C j₀ i m)))).trans ?_
      exact onPlace_kronecker j₀ _ _
    · refine Eq.trans ?_ ((congrArg (fun N => ((1 : Matrix (B → Unused Lb j₀) (B → Unused Lb j₀) ℂ)
        ⊗ₖ N).submatrix (Equiv.arrowProdEquivProdArrow B _ _)
          (Equiv.arrowProdEquivProdArrow B _ _)) (hs o)).trans ?_)
      · ext x y
        simp only [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
          conjTranspose_one, ← mul_kronecker_mul, one_mul, Matrix.sum_apply, submatrix_apply,
          kroneckerMap_apply, mul_sum]
        rfl
      · rw [one_kronecker_one, submatrix_one_equiv]
  loc_local i m k := by
    have h := (congrArg (fun g => ∀ k, IsBlockLocal (r.op i g k) (C.blk i))
      (gate_toReg C j₀ i m)).mp (r.loc_local i m) k
    exact BlockCode.isSupportedOn_submatrix_blkRel h
      (((splitReg Lb j₀).prodCongr (Equiv.refl Eb)).trans (Equiv.prodAssoc _ _ _))

variable [Fintype M] [DecidableEq M] (r : (C.toReg j₀).cm.ViewLocalRealization C.blk Eb F)

/-- One location of the realization of the given circuit. -/
theorem step_ofRegReal (i : Fin (n + 2)) (ρ : M → Matrix ((B → lam → Lb) × (B → Eb))
    ((B → lam → Lb) × (B → Eb)) ℂ) (m' : M) :
    ((ofRegReal r).loc i).step (fun m => (ρ m).submatrix (splitEnv B Lb Eb j₀)
      (splitEnv B Lb Eb j₀)) m' =
        ((r.loc i).step ρ m').submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) := by
  have h : ∀ m, ∑ k : r.I i, (if C.cm.upd i m (r.outc i ((C.toReg j₀).cm.gate i m) k) = m' then
      (r.op i ((C.toReg j₀).cm.gate i m) k).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) *
        (ρ m).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) *
          ((r.op i ((C.toReg j₀).cm.gate i m) k).submatrix (splitEnv B Lb Eb j₀)
            (splitEnv B Lb Eb j₀))ᴴ else 0) =
      (∑ k : r.I i, if C.cm.upd i m (r.outc i ((C.toReg j₀).cm.gate i m) k) = m' then
        r.op i ((C.toReg j₀).cm.gate i m) k * ρ m * (r.op i ((C.toReg j₀).cm.gate i m) k)ᴴ
          else 0).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) := fun m => by
    ext x y
    rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_apply]
    · rfl
  have h2 : ((r.loc i).step ρ m').submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) =
      ∑ m, (∑ k : r.I i, if C.cm.upd i m (r.outc i ((C.toReg j₀).cm.gate i m) k) = m' then
        r.op i ((C.toReg j₀).cm.gate i m) k * ρ m * (r.op i ((C.toReg j₀).cm.gate i m) k)ᴴ
          else 0).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) := by
    ext x y
    rw [Matrix.sum_apply]
    exact Matrix.sum_apply _ _ _ _
  rw [h2]
  refine sum_congr rfl fun m _ => ?_
  rw [← h m, gate_toReg]
  rfl

/-- The states of the realization of the given circuit. -/
theorem state_ofRegReal : ∀ (k : ℕ) (m : M),
    (ofRegReal r).toRealization.state k m =
      (r.toRealization.state k m).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀)
  | 0, m => by
    change (CKFam.one : CKFam _ M).step (Pi.single C.m0 (ofRegReal r).toRealization.initState) m =
      ((CKFam.one : CKFam _ M).step (Pi.single C.m0 r.toRealization.initState) m).submatrix _ _
    rw [CKFam.step_one, CKFam.step_one]
    by_cases h : m = C.m0
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      ext x y
      change C.input x.1 * star (C.input y.1) * (_ * _) =
        regInput j₀ C.input _ * star (regInput j₀ C.input _) * r.env _ _
      simp only [regInput, splitEnv, Equiv.coe_fn_mk, Equiv.apply_symm_apply, vecMulVec_apply,
        Pi.star_apply, Pi.single_apply, star_mul']
      ring_nf
      rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      rfl
  | k + 1, m => by
    rw [CMCircuit.Realization.state_succ, CMCircuit.Realization.state_succ]
    have ih : (ofRegReal r).toRealization.state k = fun m =>
        (r.toRealization.state k m).submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀) :=
      funext (state_ofRegReal k)
    rw [ih]
    by_cases hk : k < n + 2
    · have h1 : (ofRegReal r).toRealization.locN k = (ofRegReal r).loc ⟨k, hk⟩ := dite_eq_left hk
      have h2 : r.toRealization.locN k = r.loc ⟨k, hk⟩ := dite_eq_left hk
      rw [h1, h2]
      exact step_ofRegReal r ⟨k, hk⟩ _ m
    · have h1 : (ofRegReal r).toRealization.locN k = CKFam.one := dite_eq_right hk
      have h2 : r.toRealization.locN k = CKFam.one := dite_eq_right hk
      rw [h1, h2]
      exact (congrFun (CKFam.step_one (M := M) _) m).trans
        (congrArg (fun N => N.submatrix (splitEnv B Lb Eb j₀) (splitEnv B Lb Eb j₀))
          (congrFun (CKFam.step_one (M := M) _) m).symm)

/-- **The outcome distribution is unchanged.** -/
theorem out_ofRegReal [DecidableEq Out] : (ofRegReal r).out = r.out := by
  funext o
  have key : ∀ {X R : Type} [Fintype X] [Fintype R] (p : X → Prop) [DecidablePred p]
      (f : X × R → ℝ), ∑ x with p x, ∑ e, f (x, e) = ∑ z, if p z.1 then f z else 0 := by
    intro X R _ _ p _ f
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rfl
    · simp
  refine sum_congr rfl fun m _ => ?_
  refine (key _ fun z => ((ofRegReal r).toRealization.state (n + 2) m z z).re).trans
    (Eq.trans ?_ (key _ fun z => (r.toRealization.state (n + 2) m z z).re).symm)
  rw [← (splitEnv B Lb Eb j₀).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  refine if_congr (Eq.congr (congrArg (C.cm.read m) (Prod.ext_iff.1
    ((splitRegs B Lb j₀).apply_symm_apply (z.1, fun b => (z.2 b).1))).1.symm) rfl) ?_ rfl
  exact congrArg (fun N : Matrix _ _ ℂ => (N z z).re) (state_ofRegReal r (n + 2) m)

/-- A realization with any environment. -/
noncomputable def ofRegAny (r : (C.toReg j₀).cm.AnyViewRealization C.blk F) :
    C.cm.AnyViewRealization C.blk F :=
  ⟨Unused Lb j₀ × r.Eb, ofRegReal r.real⟩

end Real

/-! ### Noise -/

section Noise

variable [Fintype Out] [DecidableEq Out] (s : KSpec A Out) (j₀ : lam)

/-- The outcome distribution of a realization with any environment. -/
theorem out_ofReg {F : Finset (Fin (s.n + 2))} (r : (s.toReg j₀).noisy.Real F) :
    s.noisy.out (Φ := F) (ofRegAny r) = (s.toReg j₀).noisy.out r :=
  letI := AnyViewRealization.instFintype r
  letI := AnyViewRealization.instDecEq r
  out_ofRegReal (AnyViewRealization.real r)

/-- **Block-local noise on the circuit on registers is block-local noise on the given circuit**
(Gottesman, Definitions 10.2, 10.3 and 14.1), with the same rates and the same outcome
distribution. -/
theorem KSpec.exists_advNoise_of_toReg {I : Type} [Fintype I] (ν : AdvNoise (s.toReg j₀).noisy I) :
    ∃ ν' : AdvNoise s.noisy I, ν'.out = ν.out ∧ ν'.rate = ν.rate :=
  ⟨{  w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ofRegAny (ν.real i)
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le },
    funext fun o => sum_congr rfl fun i _ =>
      congrArg (ν.w i * ·) (congrFun (out_ofReg s j₀ (ν.real i)) o), rfl⟩

/-- **The ideal outcome distribution of the circuit on registers** is that of the given circuit. -/
theorem KSpec.ideal_toReg : (s.toReg j₀).noisy.ideal = s.noisy.ideal := by
  let r : (s.toReg j₀).noisy.Real ∅ :=
    ⟨Unit, CMCircuit.trivialViewLocalRealization (gateLocal (s.toReg j₀).circ) Unit fun _ => ()⟩
  have h1 : (s.toReg j₀).noisy.out r = (s.toReg j₀).noisy.ideal := (s.toReg j₀).noisy.out_empty r
  have h2 : s.noisy.out (Φ := ∅) (ofRegAny r) = s.noisy.ideal := s.noisy.out_empty _
  rw [← h1, ← h2]
  exact (out_ofReg s j₀ r).symm

variable {s} {fr : A.Sh → Bool} {τ : Out → ℝ}

omit [Fintype Out] [DecidableEq Out] in
/-- A circuit of unitary gates with a terminal measurement is one on registers. -/
theorem isTerminal_toReg (h : s.circ.IsTerminal) (j₀ : lam) : (s.toReg j₀).circ.IsTerminal :=
  h

/-- **The circuit on registers tolerates the fragile faults that the given circuit tolerates**
(Gottesman, Section 13.5). -/
theorem KSpec.FragTol.toReg {x η : ℝ} (h : s.FragTol fr x η τ) (j₀ : lam) :
    (s.toReg j₀).FragTol (fun σ => fr σ.1) x η τ := by
  intro I _ q hq ν hν
  obtain ⟨ν', ho, hr⟩ := s.exists_advNoise_of_toReg j₀ ν
  rw [← ho]
  exact h I q hq ν' fun L => (congrFun hr L).trans_le (hν L)

/-- **Distillation programs on registers** (Gottesman, Section 13.5) from distillation programs over
the given alphabet: every system is placed in its own register. -/
noncomputable def Distills.toReg {x : ℝ} (D : Distills A fr τ x) (j₀ : lam) :
    Distills (A.reg lam) (fun σ => fr σ.1) τ x :=
  ⟨fun r => (D.spec r).toReg j₀, D.err, fun r => (D.tol r).toReg j₀, D.err_lim⟩

end Noise

end Kit

end HilbertMB
