/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass

/-!
# An idle part of the register belongs to the environment

A circuit runs on the register `L`. Next to it stands a register `U` in a pure state, which no
ideal location touches and the readout does not use (`CMCircuit.addIdle`). A faulty location may
act on `U` as well. Counted to the environment, `U` disappears: every realization of the larger
circuit is a realization of the given circuit, with the same fault path and the same outcome
distribution, in which the initial state of the environment contains the state of `U`
(`ViewRealization.absorbIdle`, `ViewRealization.out_absorbIdle`).

Two cases are used: the unused places of the registers of `FT/Generic/Scheduling/RegisterPlacement`,
and the environment blocks of `FT/ExRec/SharedEnvironment/Ext`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3 and 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

/-! ### Operators next to an idle register -/

section IdleOp

variable {L L' U : Type} [DecidableEq U]

/-- An operator on the register `L` next to the identity on `U`, on the register `L' ≃ L × U`. -/
def idleOp (e : L' ≃ L × U) (N : Matrix L L ℂ) : Matrix L' L' ℂ :=
  (N ⊗ₖ (1 : Matrix U U ℂ)).submatrix e e

theorem idleOp_conjTranspose (e : L' ≃ L × U) (N : Matrix L L ℂ) :
    (idleOp e N)ᴴ = idleOp e Nᴴ := by
  rw [idleOp, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one, idleOp]

theorem idleOp_mul [Fintype L] [Fintype L'] [Finite U] (e : L' ≃ L × U)
    (N N' : Matrix L L ℂ) :
    idleOp e N * idleOp e N' = idleOp e (N * N') := by
  have := Fintype.ofFinite U
  rw [idleOp, idleOp, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, idleOp]

/-- **The instrument next to an idle register is a projective instrument.** -/
theorem isProj_idleOp [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] [Finite U]
    [Nonempty U] (e : L' ≃ L × U) {I : Type} [Fintype I]
    {G : I → Matrix L L ℂ} (hG : (KFam.mk I G).IsProj) :
    (KFam.mk I fun o => idleOp e (G o)).IsProj := by
  refine ⟨?_, fun o h0 => hG.ne o ?_, fun o o' h => ?_⟩
  · change ∑ o, (idleOp e (G o))ᴴ * idleOp e (G o) = 1
    simp only [idleOp_conjTranspose, idleOp_mul]
    have h : ∑ o, idleOp e ((G o)ᴴ * G o) = idleOp e (∑ o, (G o)ᴴ * G o) := by
      ext x y
      simp only [idleOp, Matrix.sum_apply, submatrix_apply, kroneckerMap_apply, sum_mul]
    rw [h, show ∑ o, (G o)ᴴ * G o = 1 from hG.tp, idleOp, one_kronecker_one, submatrix_one_equiv]
  · ext x y
    have u : U := Classical.arbitrary U
    have h1 := congrFun (congrFun h0 (e.symm (x, u))) (e.symm (y, u))
    simpa [idleOp] using h1
  · change (idleOp e (G o))ᴴ * idleOp e (G o) * ((idleOp e (G o'))ᴴ * idleOp e (G o')) = 0
    rw [idleOp_conjTranspose, idleOp_conjTranspose, idleOp_mul, idleOp_mul, idleOp_mul,
      show (G o)ᴴ * G o * ((G o')ᴴ * G o') = 0 from hG.orth o o' h, idleOp, zero_kronecker]
    rfl

end IdleOp

/-! ### The circuit with an idle register -/

variable {n : ℕ} {L L' U M Out : Type} [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L']
  [Fintype U] [DecidableEq U] (C : CMCircuit n L M Out) (e : L' ≃ L × U) {φ : U → ℂ}
  (hφ : star φ ⬝ᵥ φ = 1)

/-- **The circuit next to an idle register** `U` in the pure state `φ`: the instruments of `C`,
the readout of `C`. -/
noncomputable def addIdle : CMCircuit n L' M Out where
  O := C.O
  gate j m o := idleOp e (C.gate j m o)
  gate_proj j m :=
    have : Nonempty U := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp [dotProduct] at hφ
    isProj_idleOp e (C.gate_proj j m)
  upd := C.upd
  input x := C.input (e x).1 * φ (e x).2
  input_norm := by
    have h1 := C.input_norm
    rw [dotProduct] at h1 hφ
    rw [dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
    calc ∑ x, ∑ u, star (fun x => C.input (e x).1 * φ (e x).2) (e.symm (x, u)) *
          (C.input (e (e.symm (x, u))).1 * φ (e (e.symm (x, u))).2)
        = ∑ x, ∑ u, star C.input x * C.input x * (star φ u * φ u) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
          simp only [Pi.star_apply, Equiv.apply_symm_apply, star_mul']
          ring
      _ = 1 := by simp only [← mul_sum, hφ, mul_one, h1]
  m0 := C.m0
  read m x := C.read m (e x).1

/-- **A circuit whose instruments are those of `C` next to an idle register** is the circuit
`C.addIdle`. -/
theorem mk_eq_addIdle {gate : ∀ j, M → C.O j → Matrix L' L' ℂ}
    (hg : ∀ j m o, gate j m o = idleOp e (C.gate j m o))
    (hp : ∀ j m, (KFam.mk (C.O j) (gate j m)).IsProj) {input : L' → ℂ}
    (hi : ∀ x, input x = C.input (e x).1 * φ (e x).2) (hn : star input ⬝ᵥ input = 1)
    {read : M → L' → Out} (hr : ∀ m x, read m x = C.read m (e x).1) :
    CMCircuit.mk C.O gate hp C.upd input hn C.m0 read = C.addIdle e hφ := by
  obtain rfl : gate = fun j m o => idleOp e (C.gate j m o) :=
    funext fun j => funext fun m => funext (hg j m)
  obtain rfl : input = fun x => C.input (e x).1 * φ (e x).2 := funext hi
  obtain rfl : read = fun m x => C.read m (e x).1 := funext fun m => funext (hr m)
  rfl

/-! ### Its realizations -/

variable {R R' : Type} [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']
  (eR : R' ≃ U × R) {F : Finset (Fin (n + 2))}

/-- The idle register counted to the environment. -/
def absorbEquiv : L × R' ≃ L' × R where
  toFun x := (e.symm (x.1, (eR x.2).1), (eR x.2).2)
  invFun y := ((e y.1).1, eR.symm ((e y.1).2, y.2))
  left_inv x := by simp
  right_inv y := by simp

omit [Fintype L] [DecidableEq L] [Fintype L'] [DecidableEq L'] [Fintype U] [Fintype R]
  [DecidableEq R] [Fintype R'] [DecidableEq R'] in
/-- An operator on `L` and an operator on the environment. -/
theorem idleOp_kronecker_submatrix (N : Matrix L L ℂ) (X : Matrix R R ℂ) :
    (idleOp e N ⊗ₖ X).submatrix (absorbEquiv e eR) (absorbEquiv e eR) =
      N ⊗ₖ ((1 : Matrix U U ℂ) ⊗ₖ X).submatrix eR eR := by
  ext x y
  simp only [idleOp, absorbEquiv, submatrix_apply, kroneckerMap_apply, Equiv.coe_fn_mk,
    Equiv.apply_symm_apply, mul_assoc]

namespace ViewRealization

variable {C e hφ}

/-- **A realization of the circuit next to an idle register as a realization of the circuit**
(Gottesman, Definitions 10.2 and 10.3): the idle register belongs to the environment, whose
initial state is that of `r` next to `|φ⟩⟨φ|`. -/
noncomputable def absorbIdle (r : (C.addIdle e hφ).ViewRealization R F) :
    C.ViewRealization R' F where
  env := (vecMulVec φ (star φ) ⊗ₖ r.env).submatrix eR eR
  env_psd := ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd).submatrix _
  env_trace := by
    rw [trace_submatrix_equiv, trace_kronecker, r.env_trace, mul_one, trace_vecMulVec,
      dotProduct_comm]
    exact hφ
  I := r.I
  op j g k := (r.op j (fun o => idleOp e (g o)) k).submatrix (absorbEquiv e eR) (absorbEquiv e eR)
  outc j g k := r.outc j (fun o => idleOp e (g o)) k
  tp j m := by
    have h : ∑ k, (r.op j (fun o => idleOp e (C.gate j m o)) k)ᴴ *
        r.op j (fun o => idleOp e (C.gate j m o)) k = 1 := r.tp j m
    simp only [conjTranspose_submatrix, submatrix_mul_equiv]
    refine Eq.trans ?_ ((congrArg (fun N => N.submatrix (absorbEquiv e eR) (absorbEquiv e eR))
      h).trans (submatrix_one_equiv _))
    ext x y
    simp only [Matrix.sum_apply, submatrix_apply]
  ideal j hj m := by
    obtain ⟨X, hX, hs⟩ := r.ideal j hj m
    refine ⟨fun k => ((1 : Matrix U U ℂ) ⊗ₖ X k).submatrix eR eR, fun k => ?_, fun o => ?_⟩
    · exact (congrArg (fun N => N.submatrix (absorbEquiv e eR) (absorbEquiv e eR)) (hX k)).trans
        (idleOp_kronecker_submatrix e eR _ _)
    · refine Eq.trans ?_ ((congrArg (fun N => ((1 : Matrix U U ℂ) ⊗ₖ N).submatrix eR eR)
        (hs o)).trans ?_)
      · ext x y
        simp only [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
          conjTranspose_one, ← mul_kronecker_mul, one_mul, Matrix.sum_apply, submatrix_apply,
          kroneckerMap_apply, mul_sum]
        rfl
      · rw [one_kronecker_one, submatrix_one_equiv]

variable [Fintype M] [DecidableEq M] (r : (C.addIdle e hφ).ViewRealization R F)

/-- One location of the realization of the circuit. -/
theorem step_absorbIdle (j : Fin (n + 2)) (ρ : M → Matrix (L' × R) (L' × R) ℂ) (m' : M) :
    ((r.absorbIdle eR).loc j).step (fun m => (ρ m).submatrix (absorbEquiv e eR)
      (absorbEquiv e eR)) m' =
        ((r.loc j).step ρ m').submatrix (absorbEquiv e eR) (absorbEquiv e eR) := by
  change ∑ m, ∑ k : r.I j, (if C.upd j m (r.outc j ((C.addIdle e hφ).gate j m) k) = m' then
      (r.op j ((C.addIdle e hφ).gate j m) k).submatrix (absorbEquiv e eR) (absorbEquiv e eR) *
        (ρ m).submatrix (absorbEquiv e eR) (absorbEquiv e eR) *
          ((r.op j ((C.addIdle e hφ).gate j m) k).submatrix (absorbEquiv e eR)
            (absorbEquiv e eR))ᴴ else 0) =
    (∑ m, ∑ k : r.I j, if C.upd j m (r.outc j ((C.addIdle e hφ).gate j m) k) = m' then
      r.op j ((C.addIdle e hφ).gate j m) k * ρ m * (r.op j ((C.addIdle e hφ).gate j m) k)ᴴ
        else 0).submatrix (absorbEquiv e eR) (absorbEquiv e eR)
  ext x y
  rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun m _ => ?_
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_apply]
  · rfl

/-- The states of the realization of the circuit. -/
theorem state_absorbIdle : ∀ (k : ℕ) (m : M),
    (r.absorbIdle eR).toRealization.state k m =
      (r.toRealization.state k m).submatrix (absorbEquiv e eR) (absorbEquiv e eR)
  | 0, m => by
    change (CKFam.one : CKFam _ M).step (Pi.single C.m0 (r.absorbIdle eR).toRealization.initState)
      m = ((CKFam.one : CKFam _ M).step (Pi.single C.m0 r.toRealization.initState) m).submatrix _ _
    rw [CKFam.step_one, CKFam.step_one]
    by_cases h : m = C.m0
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
      ext x y
      change C.input x.1 * star (C.input y.1) * (φ _ * star (φ _) * r.env _ _) =
        C.input (e (e.symm _)).1 * φ (e (e.symm _)).2 *
          star (C.input (e (e.symm _)).1 * φ (e (e.symm _)).2) * r.env _ _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, star_mul']
      ring_nf
      rfl
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
      rfl
  | k + 1, m => by
    rw [CMCircuit.Realization.state_succ, CMCircuit.Realization.state_succ]
    have ih : (r.absorbIdle eR).toRealization.state k = fun m =>
        (r.toRealization.state k m).submatrix (absorbEquiv e eR) (absorbEquiv e eR) :=
      funext (state_absorbIdle k)
    rw [ih]
    by_cases hk : k < n + 2
    · have h1 : (r.absorbIdle eR).toRealization.locN k = (r.absorbIdle eR).loc ⟨k, hk⟩ :=
        dite_eq_left hk
      have h2 : r.toRealization.locN k = r.loc ⟨k, hk⟩ := dite_eq_left hk
      rw [h1, h2]
      exact r.step_absorbIdle eR ⟨k, hk⟩ _ m
    · have h1 : (r.absorbIdle eR).toRealization.locN k = CKFam.one := dite_eq_right hk
      have h2 : r.toRealization.locN k = CKFam.one := dite_eq_right hk
      rw [h1, h2]
      exact (congrFun (CKFam.step_one (M := M) _) m).trans
        (congrArg (fun N => N.submatrix (absorbEquiv e eR) (absorbEquiv e eR))
          (congrFun (CKFam.step_one (M := M) _) m).symm)

/-- **The outcome distribution is unchanged.** -/
theorem out_absorbIdle [DecidableEq Out] : (r.absorbIdle eR).out = r.out := by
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
  refine (key _ fun z => ((r.absorbIdle eR).toRealization.state (n + 2) m z z).re).trans
    (Eq.trans ?_ (key _ fun z => (r.toRealization.state (n + 2) m z z).re).symm)
  rw [← (absorbEquiv e eR).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  refine if_congr (Eq.congr (congrArg (C.read m) ?_) rfl) ?_ rfl
  · exact (congrArg Prod.fst (e.apply_symm_apply (z.1, (eR z.2).1))).symm
  · exact congrArg (fun N : Matrix _ _ ℂ => (N z z).re) (r.state_absorbIdle eR (n + 2) m)

end ViewRealization

end CMCircuit

end HilbertStrip
