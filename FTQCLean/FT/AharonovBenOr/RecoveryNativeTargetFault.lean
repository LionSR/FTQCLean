/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.RecoveryUnverifiedTarget

/-!
# Native preparation cuts for a disturbed recovery target

An arbitrary replacement can occupy the original fill or onsite
unscale location. A phase on a fill output has an exact pullback
through the remaining SUMs, with support determined by that suffix.
-/

open Matrix QuantumCircuit
open scoped Matrix

namespace FTQCLean.AharonovBenOr.RecoveryResourceBoundary

open PreparedFactory AddressedFaultSupport FeedbackGate
open JointExtractionFault JointPhaseExtractionFault RecoveryLaneFault
open RecoveryFaultLocations RecoveryFaultSets
open ZeroLabelEncoder (Outside readSeeds schedule_apply)

variable {I : Type} [Fintype I] [DecidableEq I] {p k : ℕ} [Fact p.Prime]

local notation "W" => Word I p

/-- The original fill schedule and native local replacement interface. -/
noncomputable abbrev TargetFill (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) : List (FeedbackGate I p) :=
  ZeroLabelEncoder.schedule seeds (ZeroLabelEncoder.encode α hα h₀ seeds)

/-- Replacing one unscale factor keeps every other onsite gate. -/
noncomputable def unscaleReplacement (α : W) (h₀ : ∀ i, α i ≠ 0) (i : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix W W ℂ :=
  Matrix.piKronecker (Function.update
    (fun j => Qudit.permMatrix (Equiv.divRight₀ (α j) (h₀ j))) i K)

theorem unscaleReplacement_post (α : W) (h₀ : ∀ i, α i ≠ 0) (i : I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    unscaleReplacement α h₀ i K =
      ManyBody.placeAt i (K * (Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)))ᴴ) *
        nodeUnscale α h₀ := by
  rw [unscaleReplacement, nodeUnscale, ManyBody.placeAt_eq_piKronecker, piKronecker_mul]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    have hU : (Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)))ᴴ *
        Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp
        (Qudit.permMatrix_mem_unitaryGroup (Equiv.divRight₀ (α i) (h₀ i)))
    simp only [Function.update_self]
    rw [Matrix.mul_assoc, hU, mul_one]
  · simp only [Function.update_of_ne h, one_mul]

/-- The three preparation cuts retain their original gate or
initializer; only one block is prepared by this faulty program. -/
inductive TargetFault (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) where
  | nonseed (i : Outside seeds) (a : ZMod p → ℂ)
  | fill (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
      (cut : TargetFill α hα h₀ seeds = before ++ g :: after)
      (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
  | unscale (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ)

noncomputable def TargetFault.ket {α : I → ZMod p} {hα : Function.Injective α}
    {h₀ : ∀ i, α i ≠ 0} {seeds : Fin k ↪ I} :
    TargetFault α hα h₀ seeds → W → ℂ
  | .nonseed i a => targetPrepare α hα h₀ seeds *ᵥ seedInitializationKet p i.val a
  | .fill before after g _ K =>
    nodeUnscale α h₀ *ᵥ fourthReplacement p seeds before after g K
  | .unscale i K =>
    unscaleReplacement α h₀ i K *ᵥ (fun x => FifthPreparation.preparationOp p α hα h₀ seeds x 0)

/-- A scaling replacement is exactly one local output operator.
This is the case where the prepared-target budget of #176 applies
directly, with no propagation through later fill gates. -/
theorem TargetFault.unscale_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    (TargetFault.unscale i K : TargetFault α hα h₀ seeds).ket =
      ManyBody.placeAt i (K * (Qudit.permMatrix (Equiv.divRight₀ (α i) (h₀ i)))ᴴ) *ᵥ
        syndromeTarget (reedSolomon α k).toAddSubgroup := by
  rw [TargetFault.ket, unscaleReplacement_post, ← Matrix.mulVec_mulVec]
  congr 1
  rw [show (fun x => FifthPreparation.preparationOp p α hα h₀ seeds x 0) =
      FifthPreparation.preparationOp p α hα h₀ seeds *ᵥ
        (Pi.single (0 : W) 1) from by rw [Matrix.mulVec_single_one]; rfl,
    Matrix.mulVec_mulVec]
  funext x
  rw [Matrix.mulVec_single_one]
  exact targetPrepare_zero α hα h₀ seeds x

private theorem seedFourier_nonseed_column (seeds : Fin k ↪ I) (i : Outside seeds)
    (b : ZMod p) (w : W) :
    (FifthPreparation.seedFourier p seeds).op w (Pi.single i.val b) =
      (FifthPreparation.seedFourier p seeds).op (w - Pi.single i.val b) 0 := by
  classical
  rw [FifthPreparation.seedFourier, UnitaryCircuit.op_onsite]
  simp only [Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i.val
  · subst j
    rw [ite_eq_right i.property]
    simp [Matrix.one_apply, sub_eq_zero]
  · simp [Pi.single_eq_of_ne hj]

private theorem nonseed_column (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds) (b : ZMod p) (x : W) :
    targetPrepare α hα h₀ seeds x (Pi.single i.val b) =
      targetPrepare α hα h₀ seeds (x - Pi.single i.val (b / α i.val)) 0 := by
  classical
  let F := schedulePerm (TargetFill α hα h₀ seeds)
  let U : Matrix W W ℂ := (FifthPreparation.seedFourier p seeds).op
  simp only [targetPrepare, nodeUnscale_eq, Qudit.permMatrix_mul_apply,
    FifthPreparation.preparationOp, FeedbackGate.eval_addressed]
  let y := scaleByNodes α h₀ x
  let q : W := Pi.single i.val b
  have hscale :
      scaleByNodes α h₀ (x - Pi.single i.val (b / α i.val)) = y - q := by
    rw [map_sub]
    congr 1
    funext j
    by_cases hj : j = i.val
    · subst j
      simp [scaleByNodes, q, mul_div_cancel₀ _ (h₀ i.val)]
    · simp [scaleByNodes, q, Pi.single_eq_of_ne hj]
  have hshift (w : W) : F (w - q) = F w - q := by
    have hread : readSeeds seeds (w - q) = readSeeds seeds w := by
      funext j
      have hne : seeds j ≠ i.val := fun h => i.property ⟨j, h⟩
      simp [readSeeds, q, Pi.single_eq_of_ne hne]
    funext j
    change (schedulePerm (TargetFill α hα h₀ seeds)) (w - q) j =
      (schedulePerm (TargetFill α hα h₀ seeds)) w j - q j
    rw [schedule_apply, schedule_apply, hread]
    by_cases hj : j ∈ Set.range seeds
    · simp [hj]
    · simp [hj]; ring
  have hv : F.symm (y - q) = F.symm y - q := by
    apply F.injective
    rw [Equiv.apply_symm_apply, hshift, Equiv.apply_symm_apply]
  exact (seedFourier_nonseed_column seeds i b (F.symm y)).trans
    ((congrArg (fun t : W => U t 0) hv).symm.trans
      (congrArg (fun t : W => U (F.symm t) 0) hscale).symm)

/-- A changed nonseed blank yields the indicated coherent sum of
single-coordinate translations of the uniform prepared target. Its
translation survives the complete native fill because that wire is
never a control. The terminal scaling rescales the displacement. -/
theorem TargetFault.nonseed_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds) (a : ZMod p → ℂ) (x : W) :
    (TargetFault.nonseed i a : TargetFault α hα h₀ seeds).ket x =
      ∑ b : ZMod p, a b *
        syndromeTarget (reedSolomon α k).toAddSubgroup (x - Pi.single i.val (b / α i.val)) := by
  classical
  have hseed : seedInitializationKet p i.val a =
      ∑ b : ZMod p, a b • (Pi.single (Pi.single i.val b : W) 1 : W → ℂ) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    by_cases hy : ∀ j ≠ i.val, y j = 0
    · have h (b : ZMod p) : y = Pi.single i.val b ↔ b = y i.val := by
        constructor
        · intro he
          exact (by simpa using (congrFun he i.val).symm)
        · rintro rfl
          funext j
          by_cases hj : j = i.val
          · subst j
            simp
          · rw [hy j hj, Pi.single_eq_of_ne hj]
      have hprod := Finset.mul_prod_erase (Finset.univ : Finset I)
        (fun j => if j = i.val then a (y j) else (Pi.single (0 : ZMod p) 1 : ZMod p → ℂ) (y j))
        (Finset.mem_univ i.val)
      rw [seedInitializationKet, ← hprod, ite_eq_left rfl]
      have h1 : (∏ j ∈ Finset.univ.erase i.val,
          if j = i.val then a (y j) else (Pi.single (0 : ZMod p) 1 : ZMod p → ℂ) (y j)) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        have hn := (Finset.mem_erase.mp hj).1
        simp [hn, hy j hn]
      rw [h1, mul_one]
      simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · push Not at hy
      obtain ⟨j, hj, hz⟩ := hy
      have hprod : seedInitializationKet p i.val a y = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hz])
      rw [hprod, eq_comm]
      apply Finset.sum_eq_zero
      intro b _
      exact ite_eq_right (fun h => hz (by simpa [Pi.single_eq_of_ne hj] using congrFun h j))
  change (targetPrepare α hα h₀ seeds *ᵥ seedInitializationKet p i.val a) x = _
  rw [hseed, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
    Matrix.col_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun b _ => by
    rw [nonseed_column α hα h₀ seeds i b x, targetPrepare_zero]

/-- The coherent nonseed sum is one actual one-dit matrix on the
prepared codeword, with the initializer amplitude at the rescaled
difference of the two computational labels. -/
theorem TargetFault.nonseed_ket_local (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (i : Outside seeds) (a : ZMod p → ℂ) :
    (TargetFault.nonseed i a : TargetFault α hα h₀ seeds).ket =
      ManyBody.placeAt i.val (Matrix.of fun u v => a ((u - v) * α i.val)) *ᵥ
        syndromeTarget (reedSolomon α k).toAddSubgroup := by
  classical
  funext x
  rw [TargetFault.nonseed_ket, ManyBody.placeAt_mulVec_apply]
  let e : Equiv.Perm (ZMod p) :=
    { toFun := fun b => x i.val - b / α i.val
      invFun := fun v => (x i.val - v) * α i.val
      left_inv := fun b => by
        change (x i.val - (x i.val - b / α i.val)) * α i.val = b
        rw [sub_sub_cancel, div_mul_cancel₀ _ (h₀ i.val)]
      right_inv := fun v => by
        change x i.val - (x i.val - v) * α i.val / α i.val = v
        rw [mul_div_cancel_right₀ _ (h₀ i.val), sub_sub_cancel] }
  conv_rhs => rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro b _
  have hword : x - Pi.single i.val (b / α i.val) = Function.update x i.val (e b) := by
    funext j
    by_cases hj : j = i.val
    · subst j
      simp [e]
    · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
  rw [hword, Matrix.of_apply]
  change _ = a ((x i.val - (x i.val - b / α i.val)) * α i.val) * _
  rw [sub_sub_cancel, div_mul_cancel₀ _ (h₀ i.val)]

/-- Prepare every actual copy target, with one marked location in
one target circuit. Its boundary ket can enter the existing recovery
without any assumption on its output support or phase. -/
noncomputable def nativeFaultBank (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : I) (f : TargetFault α hα h₀ seeds)
    (t : Raw I p) : ℂ :=
  ∏ i, if i = j then f.ket (t i) else targetPrepare α hα h₀ seeds (t i) 0

theorem nativeFaultBank_eq (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (j : I) (f : TargetFault α hα h₀ seeds) :
    nativeFaultBank α hα h₀ seeds j f = oneTargetBank (reedSolomon α k) j f.ket := by
  funext t
  simp only [nativeFaultBank, oneTargetBank, targetPrepare_zero]

/-- When the native target fault has a proved one-site output
operator, its complete physical half equals the addressed resource
replacement of the existing input-error budget. This applies to
nonseed initialization and onsite unscale by their exact ket laws. -/
theorem loadedHalf_native_local {R : Type} (s : Schedule I)
    (α : W) (hα : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I)
    (j i : I) (f : TargetFault α hα h₀ seeds) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (hK : f.ket = ManyBody.placeAt i K *ᵥ syndromeTarget (reedSolomon α k).toAddSubgroup)
    (q : ℕ) (b : W) (ψ : R × W → ℂ) :
    loadedHalf s (reedSolomon α k) q b 1 1 (nativeFaultBank α hα h₀ seeds j f) ψ =
      loadedHalf s (reedSolomon α k) q b (LoadFault.target j i K).inputOp 1
        (nativeTargetBank α hα h₀ seeds) ψ := by
  classical
  let C := reedSolomon α k
  let S := syndromeTarget C.toAddSubgroup
  rw [nativeTargetBank_eq, nativeFaultBank_eq]
  apply loadedHalf_move_target
  intro r
  funext w
  obtain ⟨⟨x, t⟩, rfl⟩ :=
    (RepeatedExtraction.wordBasis (I := I) (J := I) (p := p)).symm.surjective w
  rw [targetLoad_apply, loadTargets, Equiv.apply_symm_apply]
  let rest := ∏ l ∈ Finset.univ.erase j, S (t l)
  have hleft : oneTargetBank C j f.ket t = f.ket (t j) * rest := by
    rw [oneTargetBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ite_eq_left rfl]
    congr 1
    exact Finset.prod_congr rfl fun l hl => ite_eq_right (Finset.mem_erase.mp hl).1
  have hright (v : ZMod p) :
      uniformBank C (Function.update t j (Function.update (t j) i v)) =
        S (Function.update (t j) i v) * rest := by
    rw [uniformBank, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun l hl =>
      congrArg S (Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _)
  change ψ (r, x) * oneTargetBank C j f.ket t =
    ψ (r, x) * ∑ v, K (t j i) v * uniformBank C (Function.update t j (Function.update (t j) i v))
  rw [hleft, hK, ManyBody.placeAt_mulVec_apply, Finset.sum_mul]
  apply congrArg (ψ (r, x) * ·)
  exact Finset.sum_congr rfl fun v _ => by rw [hright, mul_assoc]

private theorem perm_mulVec (e : Equiv.Perm W) (β : W → ℂ) (x : W) :
    (Qudit.permMatrix e *ᵥ β) x = β (e.symm x) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Qudit.permMatrix_apply, ← e.symm_apply_eq, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A literal phase on the target output of the indicated fill SUM.
This is one allowed replacement on that SUM's own ports. -/
noncomputable def fillPhaseOp (g : FeedbackGate I p) (a : ZMod p) : Matrix W W ℂ :=
  ManyBody.placeAt g.target (Matrix.diagonal fun x => QuditPauli.phaseChar p (a * x))

theorem fillPhase_at_location (g : FeedbackGate I p) (a : ZMod p) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      fillPhaseOp g a * g.addressed.op = Matrix.placeOn g.ports K := by
  apply afterLocation_as_replacement p g (fillPhaseOp g a)
  exact ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr g.target_mem_ports)
    (ManyBody.placeAt_mem_supportedOperators _ _)

/-- The ideal suffix pulls the local phase back to the original
intermediate dit. This theorem uses a cut in the actual fill list
and keeps the full complex amplitude of the prepared target. -/
theorem fillPhase_ket (α : W) (hα : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (seeds : Fin k ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (cut : TargetFill α hα h₀ seeds = before ++ g :: after)
    (a : ZMod p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
    (hK : fillPhaseOp g a * g.addressed.op = Matrix.placeOn g.ports K) (x : W) :
    (TargetFault.fill before after g cut K : TargetFault α hα h₀ seeds).ket x =
      QuditPauli.phaseChar p (a * (schedulePerm after).symm (scaleByNodes α h₀ x) g.target) *
        syndromeTarget (reedSolomon α k).toAddSubgroup x := by
  classical
  let U : Matrix W W ℂ := (FifthPreparation.seedFourier p seeds).op
  let G : Matrix W W ℂ := g.addressed.op
  let B : Matrix W W ℂ := eval (before.map FeedbackGate.addressed)
  let D : Matrix W W ℂ := eval (after.map FeedbackGate.addressed)
  let β : W → ℂ := (G * B) *ᵥ (fun x => U x 0)
  let y := (schedulePerm after).symm (scaleByNodes α h₀ x)
  have hclean : syndromeTarget (reedSolomon α k).toAddSubgroup x = β y := by
    rw [← targetPrepare_zero α hα h₀ seeds x, targetPrepare, nodeUnscale_eq,
      Qudit.permMatrix_mul_apply, FifthPreparation.preparationOp]
    change (eval ((TargetFill α hα h₀ seeds).map FeedbackGate.addressed) *
      U : Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    rw [cut, List.map_append, List.map_cons, eval_append, eval]
    change ((D * G) * B * U : Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    have hm : ((D * G) * B) * U = D * ((G * B) * U) := by
      simp only [Matrix.mul_assoc]
    rw [hm]
    change (eval (after.map FeedbackGate.addressed) * ((G * B) * U) :
      Matrix W W ℂ) (scaleByNodes α h₀ x) 0 = β y
    rw [eval_addressed, Qudit.permMatrix_mul_apply]
    rfl
  have hstep :
      Matrix.placeOn g.ports K *ᵥ (B *ᵥ (fun x => U x 0)) = fillPhaseOp g a *ᵥ β := by
    rw [← hK]
    change (fillPhaseOp g a * G) *ᵥ (B *ᵥ fun x => U x 0) =
      fillPhaseOp g a *ᵥ ((G * B) *ᵥ fun x => U x 0)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  change (nodeUnscale α h₀ *ᵥ (eval (after.map FeedbackGate.addressed) *ᵥ
    (Matrix.placeOn g.ports K *ᵥ (B *ᵥ fun x => U x 0)))) x = _
  rw [hstep, nodeUnscale_eq, perm_mulVec, eval_addressed, perm_mulVec]
  change (fillPhaseOp g a *ᵥ β) y = _
  rw [fillPhaseOp, ManyBody.placeAt_diagonal, Matrix.mulVec_diagonal, hclean]

end FTQCLean.AharonovBenOr.RecoveryResourceBoundary
