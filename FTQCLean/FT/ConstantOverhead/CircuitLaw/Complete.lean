/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.BornStep

/-!
# The events of the circuit are complete measurements

## Main statements

* `ConstantOverheadProtocol.sum_roundO`: an extraction round on the blocks that exist, with any
  Pauli faults, is a complete measurement.
* `ConstantOverheadProtocol.sum_teleO`: so is a teleportation.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source describes the protocol in words. The operators and the
order of the events are the formulation of this library.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh

namespace ConstantOverheadProtocol

section Complete

/-- Operators whose squared norms add up to that of the vector are complete. -/
theorem sum_conjTranspose_mul_eq_one {M m n : Type*} [Fintype M] [Fintype m] [Fintype n]
    [DecidableEq n] {K : M → Matrix m n ℂ}
    (h : ∀ ψ, ∑ r, vecNormSq (K r *ᵥ ψ) = vecNormSq ψ) :
    ∑ r, (K r)ᴴ * K r = 1 := by
  refine ext_of_star_dotProduct_mulVec fun ψ φ => ?_
  have h2 := star_dotProduct_mulVec_eq_of_diag (Q := ⊤) (A := ∑ r, (K r)ᴴ * K r) (c := 1)
    (fun ψ _ => ?_) ψ trivial φ trivial
  · rw [h2, one_mul, one_mulVec]
  · rw [one_mul, ← vecNormSq_eq_dotProduct, ← h ψ, Complex.ofReal_sum,
      Matrix.sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [vecNormSq_eq_dotProduct, ← mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← star_mulVec]

/-- Operators on a part of a register are complete if they are complete on that part. -/
theorem sum_liftM_conj {A B M : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype M] {g : A → B} (hg : Function.Injective g) {K : M → Matrix (A → F2) (A → F2) ℂ}
    (h : ∑ r, (K r)ᴴ * K r = 1) :
    ∑ r, (DistillTower.liftM g (K r))ᴴ * DistillTower.liftM g (K r) = 1 := by
  have h2 : ∀ s : Finset M, ∑ r ∈ s, DistillTower.liftM g ((K r)ᴴ * K r) =
      DistillTower.liftM g (∑ r ∈ s, (K r)ᴴ * K r) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [liftM_zero]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, liftM_add]
  simp only [conjTranspose_liftM, ← liftM_mul hg]
  rw [h2, h, liftM_one hg]

/-- The outcomes of the transversal measurement of two blocks are complete. -/
theorem sum_vecNormSq_contract {ι Q : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (Ψ : (Q → F2) → ℂ) :
    ∑ mZ, ∑ mX, vecNormSq (contract σ mX mZ *ᵥ Ψ) = vecNormSq Ψ := by
  have h : vecNormSq Ψ = ∑ d : ι → F2, ∑ a : ι → F2, ∑ b : ι → F2, ‖Ψ (glue σ d a b)‖ ^ 2 := by
    rw [vecNormSq_eq_sum_norm_sq, ← Equiv.sum_comp (σ.arrowCongr (Equiv.refl F2)),
      ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
    rfl
  rw [h]
  simp only [vecNormSq_eq_sum_norm_sq, contract_mulVec]
  calc _ = ∑ mZ, ∑ d, ∑ a, ‖Ψ (glue σ d a mZ)‖ ^ 2 := sum_congr rfl fun mZ _ => by
        rw [sum_comm]
        exact sum_congr rfl fun d _ => sum_vecNormSq_hadRow fun a => Ψ (glue σ d a mZ)
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun d _ => sum_comm

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]

theorem vecNormSq_pmat {A : Type} [Fintype A] [DecidableEq A] (x z : A → F2) (ψ : (A → F2) → ℂ) :
    vecNormSq (pmat x z *ᵥ ψ) = vecNormSq ψ := Pauli.vecNormSq_toMatrix_mulVec _ _

theorem vecNormSq_cnotMat {A : Type} [Fintype A] [DecidableEq A] (ψ : (Fin 3 × A → F2) → ℂ) :
    vecNormSq (cnotMat (0 : Fin 3) 1 *ᵥ ψ) = vecNormSq ψ := by
  have h : Function.Involutive (cnotMap (ι := A) (0 : Fin 3) 1) := fun v => by
    funext ⟨i, q⟩
    simp only [cnotMap]
    fin_cases i
    · simp
    · simp [add_assoc, CharTwo.add_self_eq_zero]
    · simp
  rw [cnotMat_mulVec]
  exact vecNormSq_comp h.toPerm ψ

/-- A sum over the records of all blocks that are zero on the blocks without `p`. -/
theorem sum_onBlk {A B M : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [AddCommMonoid M] (p : β → Prop) [DecidablePred p]
    (f : ({b // p b} × A → F2) → ({b // p b} × B → F2) → M)
    (P : (β × A → F2) × (β × B → F2) → Prop) [DecidablePred P]
    (hP : ∀ r, P r ↔ ∀ b, ¬ p b → (∀ i, r.1 (b, i) = 0) ∧ ∀ j, r.2 (b, j) = 0) :
    (∑ r, if P r then f (onBlk Subtype.val r.1) (onBlk Subtype.val r.2) else 0) =
      ∑ r : ({b // p b} × A → F2) × ({b // p b} × B → F2), f r.1 r.2 := by
  rw [← sum_filter]
  have h : ∀ {C : Type} (x : {b // p b} × C → F2),
      onBlk Subtype.val (fun c : β × C => if h : p c.1 then x (⟨c.1, h⟩, c.2) else 0) = x := by
    intro C x
    funext c
    exact dite_eq_left c.1.property
  have h' : ∀ {C : Type} (x : β × C → F2), (∀ b, ¬ p b → ∀ i, x (b, i) = 0) →
      (fun c : β × C => if _ : p c.1 then x (c.1, c.2) else 0) = x := by
    intro C x hx
    funext c
    split_ifs with hc
    · rfl
    · exact (hx _ hc _).symm
  refine sum_nbij' (fun r => (onBlk Subtype.val r.1, onBlk Subtype.val r.2))
    (fun r => (fun c => if h : p c.1 then r.1 (⟨c.1, h⟩, c.2) else 0,
      fun c => if h : p c.1 then r.2 (⟨c.1, h⟩, c.2) else 0)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    fun _ _ => rfl
  · intro r _
    refine mem_filter.2 ⟨mem_univ _, (hP _).2 fun b hb => ⟨fun i => ?_, fun i => ?_⟩⟩
    · exact dite_eq_right hb
    · exact dite_eq_right hb
  · intro r hr
    have h2 := (hP r).1 (mem_filter.1 hr).2
    exact Prod.ext (h' r.1 fun b hb => (h2 b hb).1) (h' r.2 fun b hb => (h2 b hb).2)
  · intro r _
    exact Prod.ext (h r.1) (h r.2)

/-- An extraction round after a Pauli operator is a complete measurement. -/
theorem extraction_complete {Q Cp Cb : Type} [Fintype Q] [DecidableEq Q] [Fintype Cp]
    [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] {HX : Matrix Cp Q F2} {HZ : Matrix Cb Q F2}
    {τX : Cp → Q → Fin S} {τZ : Cb → Q → Fin S} (h : IsProperCSS HX HZ τX τZ)
    (F G : ℕ → Pauli (Wire Q Cp Cb)) (x z : Q → F2) :
    ∑ r : (Cp → F2) × (Cb → F2), (matOf (extractionRound HX τX HZ τZ F G r.1 r.2) * pmat x z)ᴴ *
      (matOf (extractionRound HX τX HZ τZ F G r.1 r.2) * pmat x z) = 1 := by
  refine sum_conjTranspose_mul_eq_one fun ψ => ?_
  rw [← vecNormSq_pmat x z ψ, ← sum_vecNormSq_extractionRound h F G (pmat x z *ᵥ ψ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun mX _ => sum_congr rfl fun mZ _ => ?_
  rw [← mulVec_mulVec, matOf_mulVec (fun χ ψ => extractionRound_add _ _ _ _ F G mX mZ χ ψ)
    fun c χ => extractionRound_smul _ _ _ _ F G mX mZ c χ]

/-- **An extraction round of the circuit is a complete measurement.** -/
theorem sum_roundO {Pp : DistProblem Cp Op Q} {τp : Cp → Q → Fin S} {Pb : DistProblem Cb Ob Q}
    {τb : Cb → Q → Fin S} (hτ : IsMeasuringCSS Pp.H Pb.H τp τb) (pt : β → Fin D)
    (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (t : Fin D)
    (y : (β × Cp → F2) × (β × Cb → F2) → Record β Q Cp Cb act D) (hy : ∀ r, (y r t).1 = r) :
    ∑ r, (roundO Pp τp Pb τb pt ctrl e co (y r) t)ᴴ *
      roundO Pp τp Pb τb pt ctrl e co (y r) t = 1 := by
  classical
  have hg : Function.Injective fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
      homeO (D := D) act ctrl t (x.1.val, x.2) := fun x x' h => by
    have h2 := homeO_injective ctrl t h
    simp only [Prod.mk.injEq] at h2
    exact Prod.ext (Subtype.ext h2.1) h2.2
  let K : (Born (fun b => (pt b).val) (t + 1) × Cp → F2) →
      (Born (fun b => (pt b).val) (t + 1) × Cb → F2) → _ := fun mX mZ =>
    matOf (extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H)
          (blockSched _ τb)
          (fun n => blkPauli Subtype.val 0 ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.1 t n))
          (fun n => blkPauli Subtype.val 0 ((noisyFaults Pp τp Pb τb (roundOnly e t)).val.2 t n))
          mX mZ) * newPauli (fun b => (pt b).val) t fun b q => co (.inr b) q
  have h1 : ∑ r : _ × _, (K r.1 r.2)ᴴ * K r.1 r.2 = 1 :=
    extraction_complete (isMeasuringCSS_block hτ).proper _ _ _ _
  refine Eq.trans ?_ (sum_liftM_conj hg h1)
  refine Eq.trans ?_ (sum_onBlk (fun b => (pt b).val < t + 1)
    (fun mX mZ => (DistillTower.liftM (fun x : Born (fun b => (pt b).val) (t + 1) × Q =>
      homeO act ctrl t (x.1.val, x.2)) (K mX mZ))ᴴ * DistillTower.liftM (fun x :
        Born (fun b => (pt b).val) (t + 1) × Q => homeO act ctrl t (x.1.val, x.2)) (K mX mZ))
    (fun r => ∀ b, t < pt b → (∀ i, r.1 (b, i) = 0) ∧ ∀ j, r.2 (b, j) = 0) fun r => ?_)
  · refine sum_congr rfl fun r _ => ?_
    unfold roundO
    rw [hy]
    split_ifs
    · rfl
    · simp
  · refine forall_congr' fun b => imp_congr ?_ Iff.rfl
    rw [Fin.lt_def]
    omega

/-- The squared norm does not change if the measured qubits are left in basis states. -/
theorem vecNormSq_reset {A : Type} [Fintype A] [DecidableEq A] (mX mZ : A → F2)
    (φ : (A → F2) → ℂ) : vecNormSq (fun u : Fin 3 × A → F2 =>
      if (fun q => u (0, q)) = mZ ∧ (fun q => u (1, q)) = mX then φ fun q => u (2, q) else 0) =
      vecNormSq φ := by
  let σ := knillEquiv A
  rw [vecNormSq_eq_sum_norm_sq, ← Equiv.sum_comp (σ.arrowCongr (Equiv.refl F2)),
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type,
    vecNormSq_eq_sum_norm_sq φ]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type,
    sum_eq_single mZ, sum_eq_single mX]
  · exact congrArg (‖·‖ ^ 2) (ite_eq_left ⟨rfl, rfl⟩)
  · intro b _ hb
    refine (congrArg (‖·‖ ^ 2) (ite_eq_right fun h => hb h.2)).trans (by simp)
  · simp
  · intro b _ hb
    refine sum_eq_zero fun c _ => ?_
    refine (congrArg (‖·‖ ^ 2) (ite_eq_right fun h => hb h.1)).trans (by simp)
  · simp

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
/-- **A teleportation of the circuit is a complete measurement.** -/
theorem sum_teleO (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (co : ∀ x, FacReg act Q D a x → F2 × F2) (t : Fin D)
    (y : (ActReg act Q t → F2) × (ActReg act Q t → F2) → Record β Q Cp Cb act D)
    (hy : ∀ r, (y r t).2 = r) :
    ∑ r, (teleO ctrl e co (y r) t)ᴴ * teleO ctrl e co (y r) t = 1 := by
  refine sum_liftM_conj (teleP_injective ctrl t) (sum_conjTranspose_mul_eq_one fun ψ => ?_)
  have h1 : ∀ r, vecNormSq ((fun u v => if (fun q => u (0, q)) = (y r t).2.2 ∧
      (fun q => u (1, q)) = (y r t).2.1 then teleK ctrl e co (y r) t (fun q => u (2, q)) v
        else 0 : Matrix (Fin 3 × ActReg act Q t → F2) (Fin 3 × ActReg act Q t → F2) ℂ) *ᵥ ψ) =
      vecNormSq (contract (knillEquiv _) r.2 r.1 *ᵥ (cnotMat 0 1 *ᵥ
        (pmat (fun w => (telePre ctrl e co t w).1) (fun w => (telePre ctrl e co t w).2) *ᵥ
          ψ))) := by
    intro r
    refine Eq.trans (b := vecNormSq (teleK ctrl e co (y r) t *ᵥ ψ)) ?_ ?_
    · rw [← vecNormSq_reset (y r t).2.1 (y r t).2.2]
      refine congrArg _ (funext fun u => ?_)
      rw [mulVec, dotProduct]
      split_ifs with h
      · exact sum_congr rfl fun v _ => congrArg (· * _) (ite_eq_left h)
      · exact sum_eq_zero fun v _ => (congrArg (· * _) (ite_eq_right h)).trans (zero_mul _)
    · rw [teleK, ← mulVec_mulVec, vecNormSq_pmat, ← mulVec_mulVec, ← mulVec_mulVec, hy]
  simp only [h1]
  rw [Fintype.sum_prod_type, sum_vecNormSq_contract, vecNormSq_cnotMat, vecNormSq_pmat]

end Complete

end ConstantOverheadProtocol
