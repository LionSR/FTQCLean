/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PermutationCat.Pinching

/-!
# Destructive logical Z readout with no terminal quantum recovery

After all noisy rounds, measure every data qubit in the computational
basis. Compute the last Z syndrome from those bits and correct their
X-stabilizer coset using the record. The resulting joint state of the
classical label and any reference agrees exactly with the result of
measuring the label after a hypothetical perfect terminal recovery.
The latter only appears inside the proof.
-/

open Finset Matrix AmplitudeMasks PermutationCat.Syndrome
open ClusterChannels (act act_apply)
open scoped ComplexOrder MatrixOrder

namespace PermutationCat.Quantum

noncomputable section

variable {J K Q V A R L Y : Type} {r T : ℕ} {η : ℝ}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  [Fintype A] [DecidableEq A] [Fintype R] [Fintype L] [DecidableEq L] [Fintype Y]
  {C : CSSCode Q} {D : Design C J K V r}

section Readout

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Copy the label to a classical register, retaining the old data
until it is discarded. -/
def copyLabel (f : (Q → F2) → I) (ψ : (Q → F2) × A → ℂ) :
    (Q → F2) × (I × A) → ℂ :=
  fun p => if f p.1 = p.2.1 then ψ (p.1, p.2.2) else 0

/-- Joint state of the reported classical label and the reference
when measuring all data bits and applying the map `f`. -/
def observe (f : (Q → F2) → I) (ψ : (Q → F2) × A → ℂ) :=
  ∑ x, vecMulVec (fun a => copyLabel f ψ (x, a)) (star fun a => copyLabel f ψ (x, a))

omit [DecidableEq A] in
theorem copyLabel_mass (f : (Q → F2) → I) (ψ : (Q → F2) × A → ℂ) :
    star (copyLabel f ψ) ⬝ᵥ copyLabel f ψ = star ψ ⬝ᵥ ψ := by
  simp only [dotProduct, Pi.star_apply, copyLabel, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_univ _) (fun i _ hi => ?_)]
  · simp
  · simp [Ne.symm hi]

theorem copyLabel_act {f g : (Q → F2) → I} {U : QubitOp Q}
    (h : ∀ x y, U x y ≠ 0 → f x = g y) (ψ : (Q → F2) × A → ℂ) :
    copyLabel f (act U ψ) = act U (copyLabel g ψ) := by
  funext ⟨x,i,a⟩
  simp only [copyLabel, act_apply, mulVec, dotProduct]
  split
  · next hi =>
      refine sum_congr rfl fun y _ => ?_
      by_cases he : U x y = 0
      · simp [he]
      · rw [ite_eq_left ((h x y he).symm.trans hi)]
  · next hi =>
      symm
      refine sum_eq_zero fun y _ => ?_
      by_cases he : U x y = 0
      · simp [he]
      · rw [ite_eq_right (fun hy => hi ((h x y he).trans hy)), mul_zero]

omit [Fintype A] [DecidableEq A] in
private theorem forget_complete {U : R → QubitOp Q}
    (hu : ∑ y, (U y)ᴴ * U y = 1) (ψ : (Q → F2) × A → ℂ) :
    ∑ y, ∑ x, vecMulVec (fun a => (U y *ᵥ (fun q => ψ (q, a))) x)
      (star fun a => (U y *ᵥ (fun q => ψ (q, a))) x) =
      ∑ x, vecMulVec (fun a => ψ (x, a)) (star fun a => ψ (x, a)) := by
  ext i j
  simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  change ∑ y, (U y *ᵥ (fun q => ψ (q, i))) ⬝ᵥ star (U y *ᵥ (fun q => ψ (q, j))) =
    (fun q => ψ (q, i)) ⬝ᵥ star (fun q => ψ (q, j))
  simp_rw [dotProduct_comm (v := U _ *ᵥ _), star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  rw [← dotProduct_sum, ← sum_mulVec, hu, one_mulVec, dotProduct_comm]

omit [Fintype I] in
/-- A complete instrument can be erased after a label has been copied,
including when the reference is entangled with the measured input. -/
theorem observe_complete [Finite I] {U : R → QubitOp Q} {f g : (Q → F2) → I}
    (hu : ∑ y, (U y)ᴴ * U y = 1) (h : ∀ r x y, U r x y ≠ 0 → f x = g y)
    (ψ : (Q → F2) × A → ℂ) :
    ∑ y, observe f (act (U y) ψ) = observe g ψ := by
  let _ := Fintype.ofFinite I
  simp only [observe, copyLabel_act (h _), act_apply]
  exact forget_complete hu (copyLabel g ψ)

end Readout

namespace Design

variable (D : Design C J K V r) (s : J ⊕ K → F2)

/-- The observation obtained by classical processing alone. The X decoder
sees only the noisy transcript and the bit string of the data readout. -/
def readZ (o : Record J K V r T) (x : Q → F2) : Label C :=
  label C (x + estimate D.hp D.x_safe D.a false o.x o.mz (D.B *ᵥ x))

private abbrev space := Pauli.syndromeSpace (CSSCode.checkGenerators D.A D.B) s

omit [Fintype K] [Fintype J] [DecidableEq J] [DecidableEq K] in
private theorem sector_comm (i : Label C) :
    let M := Matrix.diagonal (fun x => if label C x = i then (1 : ℂ) else 0)
    M * (D.space s).projMatrix = (D.space s).projMatrix * M := by
  intro M
  have h (j : J ⊕ K) : Pauli.toMatrix (CSSCode.checkGenerators D.A D.B j) * M =
      M * Pauli.toMatrix (CSSCode.checkGenerators D.A D.B j) := by
    ext x y
    have hx := (C.xLogicalMatrix_mulVec_eq_zero_iff _).mpr
      (CSSCode.mem_toStabCode.mp (D.check_mem j)).1
    simp only [M, Matrix.diagonal_mul, Matrix.mul_diagonal, Pauli.toMatrix_apply]
    split
    · next he =>
        rw [he, label, label, mulVec_add, hx, add_zero, mul_comm]
    · simp
  have he : (D.space s).projMatrix * (M * (D.space s).projMatrix) =
      M * (D.space s).projMatrix := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun v => ?_
    simp only [mulVecLin_apply, ← mulVec_mulVec]
    apply Submodule.projMatrix_mulVec_of_mem
    apply Pauli.mem_syndromeSpace.mpr
    intro j
    rw [mulVec_mulVec, h, ← mulVec_mulVec,
      Pauli.mem_syndromeSpace.mp ((D.space s).projMatrix_mulVec_mem v) j, mulVec_smul]
  have hM : Mᴴ = M := by
    ext x y
    by_cases hxy : x = y
    · subst y; simp [M]
    · simp [M, Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
  have he' := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
    hM, Matrix.mul_assoc] at he'
  exact he.symm.trans he'

omit [Fintype K] [Fintype J] [DecidableEq J] [DecidableEq K] in
private theorem sector_support {x y : Q → F2} (h : (D.space s).projMatrix x y ≠ 0) :
    label C x = label C y ∧ s ∘ Sum.inr = D.B *ᵥ y := by
  constructor
  · have he := congrArg (fun M => M x y) (D.sector_comm s (label C y))
    by_contra hn
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, hn] at he
    exact h he.symm
  · have hy : (D.space s).projMatrix y x ≠ 0 := by
      rw [← Submodule.conjTranspose_projMatrix, Matrix.conjTranspose_apply]
      exact star_ne_zero.mpr h
    funext k
    have hh := Pauli.mem_syndromeSpace.mp
      ((D.space s).projMatrix_mulVec_mem (Pi.single x 1)) (.inr k)
    rw [Matrix.mulVec_single_one] at hh
    have he := congrFun hh y
    change (Pauli.toMatrix (Pauli.ofZ (D.B k)) *ᵥ _) y = _ at he
    have hm : (-1 : ℂ) ^ (D.B k ⬝ᵥ y).val * (D.space s).projMatrix y x =
        (-1 : ℂ) ^ (s (.inr k)).val * (D.space s).projMatrix y x := by
      simpa [mulVec, dotProduct, Pauli.toMatrix_apply, ite_mul] using he
    have hs := mul_right_cancel₀ hy hm.symm
    rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase] at hs
    exact F2.toPhase_injective (Pauli.phaseChar_injective hs)

theorem recovery_label (o : Record J K V r T) (x y : Q → F2) (h : D.recovery o s x y ≠ 0) :
    label C x = D.readZ o y := by
  rw [recovery, ClusterChannels.correct, Matrix.mul_apply] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  obtain ⟨hl,hs⟩ := D.sector_support s h₂
  have he : x = i + (D.frame o s).x := by
    by_contra hn
    exact h₁ (by simp [ClusterChannels.mat, Pauli.toMatrix_apply, hn])
  rw [he, readZ, label, label, mulVec_add, mulVec_add, ← label, hl, frame]
  simp [hs, label]

/-- Exact identity of the joint output on the reported label and
reference. No promise on the input and no correctability assumption. -/
theorem readZ_exact (o : Record J K V r T) (ψ : (Q → F2) × A → ℂ) :
    ∑ s, observe (label C) (act (D.recovery o s) ψ) = observe (D.readZ o) ψ :=
  observe_complete (D.recovery_complete o) (fun s => D.recovery_label s o) ψ

end Design

namespace Process

variable (P : Process D T L Y η) (ψ : (Q → F2) × A → ℂ)

/-- The actual operation immediately before computational-basis readout. -/
def raw (y : Y) := P.branch (fun _ => .actual) y

/-- Actual output without terminal syndrome extraction or quantum
recovery. Only the classical label and the reference are retained. -/
def destructive := ∑ y, observe (D.readZ (P.read y)) (act (P.raw y) ψ)

theorem destructive_eq :
    P.destructive ψ = ∑ y, observe (label C) (P.vectors ψ (fun _ => .actual) y) := by
  rw [destructive, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [← D.readZ_exact]
  refine sum_congr rfl fun s _ => congrArg (observe (label C)) ?_
  funext ⟨x,a⟩
  simp only [vectors, corrected, raw, act_apply, ← mulVec_mulVec]

/-- Completeness, including all of the raw records and all outcomes
of the mathematical terminal decoder. -/
theorem complete :
    ∑ y, (P.corrected (fun _ => .actual) y)ᴴ * P.corrected (fun _ => .actual) y = 1 := by
  let U := P.corrected (fun _ => .actual)
  have h (v : (Q → F2) → ℂ) :
      star v ⬝ᵥ (∑ y, (U y)ᴴ * U y) *ᵥ v = star v ⬝ᵥ v := by
    have hm := (P.mass_vectors (fun x : (Q → F2) × Unit => v x.1) (fun _ => .actual)).eq rfl
    simp only [mass, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, Pi.star_apply,
      vectors, act_apply] at hm
    rw [sum_mulVec, dotProduct_sum]
    have he (y) : star v ⬝ᵥ ((U y)ᴴ * U y) *ᵥ v = star (U y *ᵥ v) ⬝ᵥ U y *ᵥ v := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    simp only [he, Fintype.sum_prod_type]
    exact hm
  have hM : (∑ y, (U y)ᴴ * U y).IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact sum_congr rfl fun _ _ => isHermitian_conjTranspose_mul_self _
  change (∑ y, (U y)ᴴ * U y) = 1
  refine le_antisymm (Matrix.le_iff.mpr (posSemidef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_one.sub hM, fun v => ?_⟩))
    (Matrix.le_iff.mpr (posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hM.sub isHermitian_one, fun v => ?_⟩))
  all_goals rw [sub_mulVec, one_mulVec, dotProduct_sub, h, sub_self]

end Process

section Compare

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Copy the label after a branch, then include the measured data word
in the environment along with the other measurement outcomes. -/
def recordLabel (f : (Q → F2) → I) :
    (R → (Q → F2) × A → ℂ) →ₗ[ℂ] (R × (Q → F2) → I × A → ℂ) where
  toFun v y i := copyLabel f (v y.1) (y.2, i)
  map_add' v w := by
    funext y i
    simp only [copyLabel, Pi.add_apply]
    split <;> simp
  map_smul' a v := by
    funext y i
    simp only [copyLabel, Pi.smul_apply, RingHom.id_apply]
    split <;> simp

/-- Include the measured word in the environment. The label is already
part of the extended reference in this experiment. -/
def forgetData : (R → (Q → F2) × A → ℂ) →ₗ[ℂ] (R × (Q → F2) → A → ℂ) where
  toFun v y i := v y.1 (y.2, i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq A] in
theorem forgetData_mass (v : R → (Q → F2) × A → ℂ) :
    mass (forgetData v) = mass v := by
  simp only [mass, dotProduct, Fintype.sum_prod_type]
  rfl

omit [DecidableEq A] in
theorem recordLabel_mass (f : (Q → F2) → I) (v : R → (Q → F2) × A → ℂ) :
    mass (recordLabel f v) = mass v := by
  change mass (forgetData (fun y => copyLabel f (v y))) = mass v
  rw [forgetData_mass]
  simp only [mass, copyLabel_mass]

omit [DecidableEq A] [Fintype A] [DecidableEq L] [Fintype I] in
theorem recordLabel_state (f : (Q → F2) → I) (V : Finset L → R → (Q → F2) × A → ℂ) :
    state (fun F => recordLabel f (V F)) = ∑ y, observe f ((∑ F, V F) y) := by
  rw [state, ← map_sum, Fintype.sum_prod_type]
  rfl

theorem copyLabel_fixed {U : QubitOp Q} (h : pinch C U = U) (ψ : (Q → F2) × A → ℂ) :
    copyLabel (label C) (act U ψ) = act U (copyLabel (label C) ψ) := by
  refine copyLabel_act (fun x y hn => ?_) ψ
  by_contra he
  exact hn (by rw [← h, pinch_apply, ite_eq_right he])

theorem copyLabel_encoded {ψ : (Q → F2) × A → ℂ} (hc : act C.toStabCode.projector ψ = ψ) :
    act C.toStabCode.projector (copyLabel (label C) ψ) = copyLabel (label C) ψ := by
  rw [← copyLabel_act (fun _ _ h => label_projector h), hc]

end Compare

namespace Execution

variable (P : Execution D T L R) (ψ : (Q → F2) × A → ℂ)

/-- Read the classical label after the corrected branch. -/
def lateLabel (F : Finset L) := recordLabel (label C) (P.amplitudes ψ F)

/-- Copy the initial label before applying the corrected branch. -/
def earlyLabel (F : Finset L) := forgetData (P.amplitudes (copyLabel (label C) ψ) F)

variable {ψ} {H : Matrix (Label C × A) (Label C × A) ℂ}

omit [Fintype L] [Fintype R] [DecidableEq L] in
private theorem eq_label (y : R) (F : Finset L)
    (h : ¬ D.xMismatch (P.read y) (P.last y) (F.image P.mark)) (x : Q → F2) :
    P.lateLabel ψ F (y, x) = P.earlyLabel ψ F (y, x) := by
  funext i
  exact congrFun (copyLabel_fixed (D.pinch_fixed (P.valid F y) h) ψ) (x, i)

omit [Fintype L] [Fintype R] [DecidableEq L] in
private theorem compare (ω : Paths L (R × (Q → F2)))
    (h : (weight (P.lateLabel ψ) H ω - weight (P.earlyLabel ψ) H ω) / 2 ≠ 0) :
    let y := ω.2.2.1
    (D.Possible (P.read y) (P.last y) (ω.1.image P.mark) ∧
      D.Possible (P.read y) (P.last y) (ω.2.1.image P.mark)) ∧
    (D.xMismatch (P.read y) (P.last y) (ω.1.image P.mark) ∨
      D.xMismatch (P.read y) (P.last y) (ω.2.1.image P.mark)) := by
  rcases ω with ⟨F,G,y,x⟩
  have he (B : Finset L) (hB : P.op B y = 0) :
      P.lateLabel ψ B (y, x) = 0 ∧ P.earlyLabel ψ B (y, x) = 0 := by
    constructor <;> funext i <;>
      simp [lateLabel, earlyLabel, recordLabel, forgetData, amplitudes, hB, copyLabel, act]
  simp only [weight] at h
  refine ⟨⟨D.possible (P.valid F y) ?_, D.possible (P.valid G y) ?_⟩, ?_⟩
  · intro hF
    obtain ⟨h₁,h₂⟩ := he F hF
    exact h (by simp [h₁,h₂])
  · intro hG
    obtain ⟨h₁,h₂⟩ := he G hG
    exact h (by simp [h₁,h₂])
  · by_contra! hn
    exact h (by rw [P.eq_label y F hn.1, P.eq_label y G hn.2, sub_self, zero_div])

/-- Interchange the time of the label measurement at distance cost
`d`. Only the X distance appears. The amplitudes are bounded on the
original and label-extended inputs, respectively. -/
theorem label_distance {w w' c c' k d : ℕ} {u z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (ht : mass (∑ F, P.amplitudes ψ F) = mass (∑ F, P.amplitudes (copyLabel (label C) ψ) F))
    (hv : Bounded (P.amplitudes ψ) η) (hv' : Bounded (P.amplitudes (copyLabel (label C) ψ)) η)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w' c c') k 1 u b * z) :
    traceDistance (state (P.lateLabel ψ)) (state (P.earlyLabel ψ)) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  apply traceDistance_le_of_half_difference
  · simp only [lateLabel, earlyLabel, ← map_sum, recordLabel_mass, forgetData_mass, ht]
  intro H hH
  let dec := fun y : R × (Q → F2) => sectorReport D.hp D.x_safe D.a false (P.read y.1).x
    (differences (P.read y.1).mz (P.last y.1 ∘ Sum.inr))
  have hl : Bounded (P.lateLabel ψ) η := hv.post (recordLabel (label C)) (recordLabel_mass _)
  have he : Bounded (P.earlyLabel ψ) η := hv'.post forgetData forgetData_mass
  refine sector_bound P.mark (fun ω : Paths L (R × (Q → F2)) => ω.1) (fun ω => ω.2.1)
    D.hp D.x_safe D.a false (fun ω => (P.read ω.2.2.1).x)
    (fun ω => differences (P.read ω.2.2.1).mz (P.last ω.2.2.1 ∘ Sum.inr))
    ((C.distGE_xDistProblem_iff D.hB d).mpr hd) hwA hwB hcA hcB hk
    (half_difference (hl.cylinder hη hH (near P.mark) dec)
      (he.cylinder hη hH (near P.mark) dec)) ?_ (fun ω h => (P.compare ω h).2)
    hu hu' hb hz hz' hη ha
  intro ω h
  obtain ⟨h₁,h₂⟩ := (P.compare ω h).1
  exact ⟨h₁.1,h₂.1⟩

end Execution

namespace Process

variable (P : Process D T L Y η) {ψ : (Q → F2) × A → ℂ}

private theorem actual_sum (hc : act C.toStabCode.projector ψ = ψ) :
    (∑ F, P.execution.amplitudes ψ F) = P.vectors ψ (fun _ => .actual) := by
  rw [P.amplitudes_eq hc, (P.expands ψ).sum]

theorem lateLabel_eq (hc : act C.toStabCode.projector ψ = ψ) :
    state (P.execution.lateLabel ψ) = P.destructive ψ := by
  unfold Execution.lateLabel
  rw [destructive_eq, recordLabel_state, P.actual_sum hc]

theorem earlyLabel_eq (hc : act C.toStabCode.projector ψ = ψ) :
    state (P.execution.earlyLabel ψ) = observe (label C) ψ := by
  simp only [Execution.earlyLabel, state, ← map_sum, P.actual_sum (copyLabel_encoded hc),
    Fintype.sum_prod_type]
  have he := forget_complete P.complete (copyLabel (label C) ψ)
  simpa only [Fintype.sum_prod_type, vectors, forgetData, LinearMap.coe_mk,
    AddHom.coe_mk, act_apply, observe] using he

/-- Destructive measurement with arbitrary entangled reference. The
actual output contains no ideal terminal extraction. Only the distance
against bit flips is required. -/
theorem destructive_distance {w w' c c' k d : ℕ} {u z b : ℝ} (hd : C.XDistGE d)
    (hwA : ∀ j, hammingNorm (D.A j) ≤ w) (hwB : ∀ j, hammingNorm (D.B j) ≤ w')
    (hcA : ∀ q, hammingNorm (D.A.col q) ≤ c) (hcB : ∀ q, hammingNorm (D.B.col q) ≤ c')
    (hk : ∀ i, #(near P.mark i) ≤ k)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hc : act C.toStabCode.projector ψ = ψ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hη : 0 ≤ η) (ha : η ≤ SyndromeTransfer.budget (degree w w' c c') k 1 u b * z) :
    traceDistance (P.destructive ψ) (observe (label C) ψ) ≤
      Real.exp (z ^ d * (Fintype.card (Node J K Q T) * u)) - 1 := by
  obtain ⟨_, hn, hv⟩ := P.specification hψ hc
  obtain ⟨_, hn', hv'⟩ := P.specification ((copyLabel_mass (label C) ψ).trans hψ)
    (copyLabel_encoded hc)
  rw [← P.lateLabel_eq hc, ← P.earlyLabel_eq hc]
  exact P.execution.label_distance hd hwA hwB hcA hcB hk (hn.trans hn'.symm) hv hv'
    hu hu' hb hz hz' hη ha

end Process

end

end PermutationCat.Quantum
