/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskedLayer
import FTQCLean.Machine.Transport.Spatial.LabelBoundary
import FTQCLean.Machine.Transport.Dephasing.Cumulative

/-!
# A surviving-pair bound on the actual record score

A terminal Pauli frame can choose a sign based on the whole word
and on the complementary basis readout. The resulting observables
at the data input lie in one common Pauli space. Only tested labels
in that space contribute to the transfer sum.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily Module

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

/-- The frame-corrected subchannel on a single public word. The outside
basis readout is still available to the frame. -/
noncomputable abbrev atWord (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (s : List F2) :=
  (dataFamily m g f a (univ.filter fun r => List.ofFn r = s)).unframe fun i =>
    F (List.ofFn i.1.val) i.2

namespace MaskedLayer

variable {B : Type} {C : StabCode δ} {M : B → Pauli δ} {f : δ ↪ A}

local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

private noncomputable def terminal (f : δ ↪ A) (F : List F2 → Outside f → Pauli δ)
    (P : Pauli δ) (w : List F2) : Mat :=
  ∑ b, (-1 : ℂ) ^ (Symp.form (F w b).toSymp P.toSymp).val •
    (initAncilla f (pad f b) * toMatrix P * (initAncilla f (pad f b))ᴴ)

private theorem selected_pull (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (P : Pauli δ) (S : Finset (Fin m.numMeas → F2)) :
    ((dataFamily m g f a S).unframe fun i => F (List.ofFn i.1.val) i.2).adjoint.map (toMatrix P) =
      (initAncilla g a)ᴴ *
        (∑ r ∈ S, (m.branchOp r)ᴴ * terminal f F P (List.ofFn r) * m.branchOp r) *
        initAncilla g a := by
  rw [adjoint_unframe]
  let K := fun i : S × Outside f => dataOp (m.branchOp i.1.val) g f a (pad f i.2)
  change (∑ i : S × Outside f,
    (-1 : ℂ) ^ (Symp.form (F (List.ofFn i.1.val) i.2).toSymp P.toSymp).val •
      ((K i)ᴴ * toMatrix P * K i)) = _
  rw [Fintype.sum_prod_type, ← sum_attach S]
  simp only [terminal, K, dataOp_factor, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_smul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rfl

private theorem corrected_record (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (P : Pauli δ) :
    (corrected m g f a F).adjoint.map (toMatrix P) =
      (initAncilla g a)ᴴ * recordPull m (terminal f F P) * initAncilla g a :=
  selected_pull m g f a F P univ

private theorem terminal_mem (f : δ ↪ A) (F : List F2 → Outside f → Pauli δ)
    {W : Set (Symp δ F2)} {P : Pauli δ} (hp : P.toSymp ∈ W) (s : List F2) :
    terminal f F P s ∈ pauliSpan (liftSet f W) :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (lift_mem_span _ _ hp)

private theorem mean_pull (L : List (MaskedLayer A)) (f : δ ↪ A)
    (F : List F2 → Outside f → Pauli δ) {W : Set (Symp δ F2)}
    {P : Pauli δ} (hp : P.toSymp ∈ W) :
    mix L (fun m => recordPull m (terminal f F P)) ∈ pauliSpan (origins L (liftSet f W)) :=
  mix_span L (terminal_mem f F hp)

private theorem diagonal_zero (L : List (MaskedLayer A)) (y : A → F2)
    {Z : List F2 → Mat} {W : Set (Symp A F2)}
    (hZ : ∀ s, Z s ∈ pauliSpan W) (h : ∀ v ∈ origins L W, Symp.x v ≠ 0) :
    mix L (fun m => (recordPull m Z y y).re) = 0 := by
  let e : Mat →ₗ[ℝ] ℝ :=
    { toFun := fun X => (X y y).re
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  change mix L (fun m => e (recordPull m Z)) = 0
  rw [mix_map]
  suffices hi : ∀ Y ∈ pauliSpan (origins L W), Y y y = 0 from
    congrArg Complex.re (hi _ (mix_span L hZ))
  intro X hx
  refine Submodule.span_induction (p := fun Y _ => Y y y = 0) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨Q, hq, rfl⟩
    rw [toMatrix_apply, ite_eq_right]
    simpa using h _ hq
  · intro Y Z _ _ hy hz
    rw [Matrix.add_apply, hy, hz, add_zero]
  · intro z Y _ hy
    rw [Matrix.smul_apply, hy, smul_zero]

/-- A computational input has zero expectation against a corrected Pauli
unless a path reaches its output label from some diagonal label. -/
theorem basis_eq_zero (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) {P : Pauli δ}
    (h : ∀ v ∈ origins L (liftSet f {P.toSymp}), Symp.x v ≠ 0) :
    mix L (fun m => ((corrected m g f a F).adjoint.map (toMatrix P) x x).re) = 0 := by
  simp only [corrected_record, compress_initAncilla, Matrix.submatrix_apply]
  exact diagonal_zero L _ (terminal_mem f F rfl) h

/-- Even postselection on an exact public word cannot supply a missing
Pauli direction. The subchannel is left unnormalized. -/
theorem atWord_eq_zero (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (s : List F2) {P : Pauli δ}
    (h : ∀ v ∈ origins L (liftSet f {P.toSymp}), Symp.x v ≠ 0) :
    mix L (fun m => ((atWord m g f a F s).adjoint.map (toMatrix P) x x).re) = 0 := by
  let Z (w : List F2) := if w = s then terminal f F P w else 0
  have he (m : FlatCircuit A) : (atWord m g f a F s).adjoint.map (toMatrix P) =
      (initAncilla g a)ᴴ * recordPull m Z * initAncilla g a := by
    rw [atWord, selected_pull, recordPull, sum_filter]
    simp only [Z, mul_ite, Matrix.mul_zero, ite_mul, Matrix.zero_mul]
  simp only [he, compress_initAncilla, Matrix.submatrix_apply]
  refine diagonal_zero L _ (Z := Z) ?_ h
  intro w
  unfold Z
  split
  · exact terminal_mem f F rfl _
  exact Submodule.zero_mem _

private theorem probe (g : δ ↪ A) (a : A → F2) (P : Pauli δ) (X : Mat) :
    PhaseNoise.transferProbe g a P X =
      ((initAncilla g a)ᴴ * X * initAncilla g a * (toMatrix P)ᴴ).trace.re := by
  rw [Matrix.mul_assoc _ (initAncilla g a), ← placeData_initAncilla,
    ← placeData_adjoint, ← Matrix.mul_assoc, Matrix.mul_assoc (initAncilla g a)ᴴ,
    compress_initAncilla]
  rfl

/-- A transfer coefficient from `R` to `P` vanishes if the labels cannot
be joined through the masks and the actual input and output registers.
Classical processing of the entire recorded word is unrestricted. -/
theorem transfer_eq_zero (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) {W : Set (Symp δ F2)}
    {P R : Pauli δ} (hp : P.toSymp ∈ W)
    (hz : R.toSymp ∉ compressSet g (origins L (liftSet f W))) :
    mix L (fun m => ((corrected m g f a F).transfer (toMatrix P) (toMatrix R)).re) = 0 := by
  have he (m : FlatCircuit A) :
      ((corrected m g f a F).transfer (toMatrix P) (toMatrix R)).re =
        PhaseNoise.transferProbe g a R (recordPull m (terminal f F P)) := by
    rw [KrausFamily.transfer, corrected_record, probe]
  simp only [he]
  rw [mix_map, probe, compressSet_zero _ _ hz (mean_pull L f F hp), Complex.zero_re]

private theorem absent (L : List (MaskedLayer A)) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) {W : Submodule F2 (Symp δ F2)}
    {P : Pauli δ} (hp : P.toSymp ∈ W)
    (hz : P.toSymp ∉ compressLabels g (back L (liftLabels f W))) :
    mix L (fun m => ((corrected m g f a F).transfer (toMatrix P) (toMatrix P)).re) = 0 := by
  apply transfer_eq_zero L g f a F (W := W) hp
  change P.toSymp ∉ compressSet g (origins L (liftLabels f W))
  rw [origins_eq_back]
  exact hz

theorem score_le_one (L : List (MaskedLayer A)) (M : B → Pauli δ) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    mix L (wordScore M g f a s F) ≤ 1 := by
  refine (mix_le L _ (fun _ => 1) ?_).trans_eq (mix_const L _)
  exact fun m hm => ((dataFamily_isTP hm g f a).unframe _).instrumentScore_le_one _

/-- **Surviving-pair converse.** Losing one quantum pair halves the
maximum attainable score, regardless of the classical computation
on the recorded word or which spare bits are used at the end. -/
theorem surviving_data_pairs (L : List (MaskedLayer A)) (hM : C.IsGeneratedBy M)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    2 ^ C.numLogical * mix L (wordScore M g f a s F) ≤
      2 ^ Symp.pairCount (back L (liftLabels f (Symp.dual C.hat)) ⊓ diagonalOff g) := by
  classical
  let V := Symp.dual C.hat
  let U := back L (liftLabels f V)
  let W := compressLabels g U
  let D : ℝ := Fintype.card (δ → F2)
  let d : ℝ := Fintype.card (ofSympSubmodule V)
  let S := wordScore M g f a s F
  let G := fun (P : ofSympSubmodule V) (m : FlatCircuit A) =>
    ((corrected m g f a F).transfer (toMatrix P.val) (toMatrix P.val)).re
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 < d := by unfold d; positivity
  have hs : d * D * mix L S ≤ ∑ P, mix L (G P) := by
    have he : mix L (fun m => d * D * S m) = d * D * mix L S :=
      mix_map L (LinearMap.mul ℝ ℝ (d * D)) S
    rw [← he, ← mix_sum]
    refine mix_le _ _ _ fun m _ => ?_
    rw [mul_assoc, mul_comm D]
    exact hM.subspace_test (V := V) le_rfl (corrected m g f a F)
      (fun i => s (List.ofFn i.1.val) i.2)
  have hb (P : ofSympSubmodule V) : mix L (G P) ≤ D := by
    refine (mix_le L (G P) (fun _ => D) (fun m hm => ?_)).trans_eq (mix_const L D)
    exact (Complex.re_le_norm _).trans (((dataFamily_isTP hm g f a).unframe _).norm_transfer_le
      (toMatrix_mem_unitaryGroup _) (toMatrix_mem_unitaryGroup _))
  have hz (P : ofSympSubmodule V) (hp : P.val.toSymp ∉ W) : mix L (G P) = 0 :=
    absent L g f a F (mem_ofSympSubmodule.mp P.property) hp
  have ht := (mul_le_mul_of_nonneg_left hs
    (by positivity : (0 : ℝ) ≤ 2 ^ finrank F2 V)).trans (Symp.sum_supported V W _ hD.le hb hz)
  have hv : finrank F2 V = Fintype.card δ + C.numLogical := C.finrank_dual_hat
  let W' := U ⊓ diagonalOff g
  have hw : finrank F2 W ≤ Fintype.card δ + Symp.pairCount W' :=
    (Symp.finrank_le_card_add_pairs _).trans_eq (congrArg _ (pairs_compress_eq g U))
  rw [hv, pow_add] at ht
  have he : (2 : ℝ) ^ finrank F2 W ≤ 2 ^ Fintype.card δ * 2 ^ Symp.pairCount W' := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hw
  apply le_of_mul_le_mul_left _ (show 0 < 2 ^ Fintype.card δ * d * D by positivity)
  change _ * (2 ^ C.numLogical * mix L S) ≤ _ * 2 ^ Symp.pairCount W'
  change _ ≤ d * _ at ht
  linarith only [ht, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hD.le) hd.le]

/-- Dropping the input boundary constraint gives a bound in
terms of surviving pairs on the full register. -/
theorem surviving_pairs (L : List (MaskedLayer A)) (hM : C.IsGeneratedBy M)
    (g f : δ ↪ A) (a : A → F2) (s : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    2 ^ C.numLogical * mix L (wordScore M g f a s F) ≤
      2 ^ Symp.pairCount (back L (liftLabels f (Symp.dual C.hat))) :=
  (surviving_data_pairs L hM g f a s F).trans
    (pow_le_pow_right₀ (by norm_num) (Symp.pairCount_mono inf_le_left))

end MaskedLayer

end AtomArray.Transport
