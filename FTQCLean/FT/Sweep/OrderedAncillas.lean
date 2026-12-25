/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.GatePulses
import FTQCLean.FT.Sweep.PowerLawMemory

/-!
# Fresh ancillas as an ordered medium

The ancillas of the faces are prepared in `|0⟩`, so the operators `Z u` have the value `1` for all
of them at the same time. Many weak pair terms `θ e u X_e Z_u` of one data qubit `e` with different
ancillas `u` then add up to one strong term `(∑ u, θ e u) X_e`.

* `mediumHamiltonian`: the pair Hamiltonian `∑ e u, θ e u X_e Z_u ⊗ |1⟩⟨1|` in the noise period
  after the preparations, with an environment of one qubit. There is no noise in the other periods.
* `mediumHamiltonian_U_zero_mul`: if `∑ u, θ e u = π / 2` for the data qubits `e ∈ S`, and all other
  strengths are zero, the evolution applies exactly `∏ e ∈ S, X_e`, up to a phase, if the
  environment is in `|1⟩`, and nothing if it is in `|0⟩`.
-/

open Finset Matrix PeriodAmplitudes PeriodHamiltonian PeriodEvents NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Toric.Extraction (Anc Bits Slot Wire pack prepK)

/-! ### Exponentials -/

section Exp

variable {A : Type*} [CStarAlgebra A]

/-- The exponential of an involution `M` on the range of a projection `Q`. -/
theorem stepExp_half_pi {M Q : A} (hM : M * M = Q) (hQM : Q * M = M) (hMQ : M * Q = M)
    (hQ : Q * Q = Q) : stepExp (((Real.pi / 2 : ℝ) : ℂ) • M) 1 = 1 - Q - Complex.I • M := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set p := (2 : ℂ)⁻¹ • (Q + M) with hp
  set r := (2 : ℂ)⁻¹ • (Q - M) with hr
  have hpp : p * p = p := by
    rw [hp, smul_mul_smul_comm, show (Q + M) * (Q + M) = (2 : ℂ) • (Q + M) by
      rw [two_smul, add_mul, mul_add, mul_add, hM, hQM, hMQ, hQ]; abel, smul_smul]
    norm_num
  have hrr : r * r = r := by
    rw [hr, smul_mul_smul_comm, show (Q - M) * (Q - M) = (2 : ℂ) • (Q - M) by
      rw [two_smul, sub_mul, mul_sub, mul_sub, hM, hQM, hMQ, hQ]; abel, smul_smul]
    norm_num
  have hpr : p * r = 0 := by
    rw [hp, hr, smul_mul_smul_comm, show (Q + M) * (Q - M) = 0 by
      rw [add_mul, mul_sub, mul_sub, hM, hQM, hMQ, hQ]; abel, smul_zero]
  have hrp : r * p = 0 := by
    rw [hp, hr, smul_mul_smul_comm, show (Q - M) * (Q + M) = 0 by
      rw [sub_mul, mul_add, mul_add, hM, hQM, hMQ, hQ]; abel, smul_zero]
  have hsplit : (-((1 : ℝ) : ℂ) * Complex.I) • (((Real.pi / 2 : ℝ) : ℂ) • M) =
      (-(Real.pi / 2 * Complex.I)) • p + (Real.pi / 2 * Complex.I) • r := by
    rw [hp, hr, smul_smul, smul_smul, smul_smul]
    push_cast
    module
  have hcomm : Commute ((-(Real.pi / 2 * Complex.I)) • p) ((Real.pi / 2 * Complex.I) • r) :=
    ((show Commute p r from hpr.trans hrp.symm).smul_left _).smul_right _
  rw [stepExp, hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_of_idempotent hpp,
    exp_smul_of_idempotent hrr, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I,
    mul_add, add_mul, add_mul, smul_mul_smul_comm, hpr, smul_zero, add_zero, one_mul, mul_one,
    one_mul, hp, hr]
  module

/-- Evolutions of operators with an intertwiner. -/
theorem stepExp_mul_of_intertwines {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {M : Matrix n n ℂ} {B : Matrix m m ℂ} {J : Matrix n m ℂ}
    (h : M * J = J * B) (Δ : ℝ) : stepExp M Δ * J = J * stepExp B Δ := by
  unfold stepExp
  set c := -(Δ : ℂ) * Complex.I
  have hc : (c • M) * J = J * (c • B) := by rw [Matrix.smul_mul, Matrix.mul_smul, h]
  have hpow : ∀ k : ℕ, (c • M) ^ k * J = J * (c • B) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • M)).map
    (AddMonoidHom.mk' (fun N : Matrix n n ℂ => N * J) fun _ _ => Matrix.add_mul _ _ _)
    (continuous_id.matrix_mul continuous_const)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • B)).map
    (AddMonoidHom.mk' (fun N : Matrix m m ℂ => J * N) fun _ _ => Matrix.mul_add _ _ _)
    (continuous_const.matrix_mul continuous_id)
  refine h1.unique (h2.congr_fun fun k => ?_)
  change ((k.factorial : ℂ)⁻¹ • (c • M) ^ k) * J = J * ((k.factorial : ℂ)⁻¹ • (c • B) ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hpow]

end Exp

variable {L : ℕ}

/-! ### The Hamiltonian -/

/-- The location of the data qubit `e` in the first period. -/
abbrev dataSlot (e : Toric.Edge L) : Slot L := .prep (.inr e)

/-- The location of the ancilla of the face `u` in the first period. -/
abbrev faceSlot (u : Toric.Site L) : Slot L := .prep (.inl (.inr u))

/-- `X` at the data qubit `e`. -/
noncomputable def flipData (e : Toric.Edge L) : Matrix (Bits L) (Bits L) ℂ :=
  Pauli.toMatrix (wirePauli (dataSlot e) (fun _ => 1, 0))

/-- `Z` at the ancilla of the face `u`. -/
noncomputable def signFace (u : Toric.Site L) : Matrix (Bits L) (Bits L) ℂ :=
  Pauli.toMatrix (wirePauli (faceSlot u) (0, fun _ => 1))

/-- The projection of the environment on `|1⟩`. -/
def proj : Matrix Bool Bool ℂ := diagonal fun b => if b then 1 else 0

/-- The projection of the environment on `|0⟩`. -/
def coproj : Matrix Bool Bool ℂ := diagonal fun b => if b then 0 else 1

/-- **The interaction** `θ e u X_e Z_u ⊗ |1⟩⟨1|` of a data qubit and a face ancilla. -/
noncomputable def mediumTerm (θ : Toric.Edge L → Toric.Site L → ℝ) :
    Slot L → Slot L → Matrix (Bits L × Bool) (Bits L × Bool) ℂ
  | .prep (.inr e), .prep (.inl (.inr u)) => (θ e u : ℂ) • ((flipData e * signFace u) ⊗ₖ proj)
  | _, _ => 0

theorem mediumTerm_cases (θ : Toric.Edge L → Toric.Site L → ℝ) (s s' : Slot L) :
    (∃ e u, s = dataSlot e ∧ s' = faceSlot u) ∨ mediumTerm θ s s' = 0 := by
  rcases s with (a | e) | _ | _ | _ | _
  · exact .inr rfl
  · rcases s' with ((v | u) | e') | _ | _ | _ | _
    · exact .inr rfl
    · exact .inl ⟨e, u, rfl, rfl⟩
    all_goals exact .inr rfl
  all_goals exact .inr rfl

theorem isHermitian_flipData (e : Toric.Edge L) : (flipData e).IsHermitian := by
  rw [flipData, Pauli.isHermitian_toMatrix_iff, Pauli.isHermitian_iff_phase]
  simp [wirePauli]

theorem isHermitian_signFace (u : Toric.Site L) : (signFace u).IsHermitian := by
  rw [signFace, Pauli.isHermitian_toMatrix_iff, Pauli.isHermitian_iff_phase]
  simp [wirePauli]

theorem commute_flipData_signFace (e : Toric.Edge L) (u : Toric.Site L) :
    Commute (flipData e) (signFace u) := by
  refine GenPauli.toMatrix_commute _ (GenPauli.commute_of_disjoint
    (s := {.inr e}) (t := {.inl (.inr u)}) (by simp) ?_ ?_)
  all_goals
    rw [GenPauli.mem_supportedOn]
    intro i hi
    have hi' := Set.mem_singleton_iff.not.1 hi
    exact ⟨Pi.single_eq_of_ne hi' _, Pi.single_eq_of_ne hi' _⟩

theorem isHermitian_proj : proj.IsHermitian := by
  ext i j; cases i <;> cases j <;> simp [proj]

theorem proj_mul_proj : proj * proj = proj := by
  ext i j; cases i <;> cases j <;> simp [proj]

theorem isHermitian_mediumTerm (θ : Toric.Edge L → Toric.Site L → ℝ) (s s' : Slot L) :
    (mediumTerm θ s s').IsHermitian := by
  obtain ⟨e, u, rfl, rfl⟩ | h := mediumTerm_cases θ s s'
  · change ((θ e u : ℂ) • ((flipData e * signFace u) ⊗ₖ proj))ᴴ = _
    rw [conjTranspose_smul, conjTranspose_kronecker, conjTranspose_mul, isHermitian_flipData,
      isHermitian_signFace, isHermitian_proj, ← (commute_flipData_signFace e u).eq]
    exact congrArg (· • _) (Complex.conj_ofReal _)
  · rw [h]; exact conjTranspose_zero

theorem norm_mediumTerm_le [NeZero L] {θ : Toric.Edge L → Toric.Site L → ℝ}
    (hθ : ∀ e u, 0 ≤ θ e u) (e : Toric.Edge L) (u : Toric.Site L) :
    ‖mediumTerm θ (dataSlot e) (faceSlot u)‖ ≤ θ e u := by
  change ‖(θ e u : ℂ) • ((flipData e * signFace u) ⊗ₖ proj)‖ ≤ _
  have h1 : ‖onSystem Bool (flipData e * signFace u)‖ ≤ 1 := by
    refine (CStarRing.norm_of_mem_unitary (Unitary.mem_iff.2 ?_)).le
    have hU := mul_mem (Pauli.toMatrix_mem_unitaryGroup (wirePauli (dataSlot e) (fun _ => 1, 0)))
      (Pauli.toMatrix_mem_unitaryGroup (wirePauli (faceSlot u) (0, fun _ => 1)))
    obtain ⟨h2, h3⟩ := Unitary.mem_iff.1 hU
    rw [star_eq_conjTranspose] at h2 h3 ⊢
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one,
      Matrix.one_mul]
    exact ⟨(congrArg (· ⊗ₖ 1) h2).trans one_kronecker_one,
      (congrArg (· ⊗ₖ 1) h3).trans one_kronecker_one⟩
  have h2 : ‖(1 : Matrix (Bits L) (Bits L) ℂ) ⊗ₖ proj‖ ≤ 1 := by
    set Q := (1 : Matrix (Bits L) (Bits L) ℂ) ⊗ₖ proj
    have hQ : star Q * Q = Q := by
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one, isHermitian_proj,
        ← mul_kronecker_mul, Matrix.one_mul, proj_mul_proj]
    have h3 := CStarRing.norm_star_mul_self (x := Q)
    rw [hQ] at h3
    nlinarith [norm_nonneg Q]
  have h3 : (flipData e * signFace u) ⊗ₖ proj =
      onSystem Bool (flipData e * signFace u) * ((1 : Matrix (Bits L) (Bits L) ℂ) ⊗ₖ proj) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [norm_smul, h3, Complex.norm_real, Real.norm_of_nonneg (hθ e u)]
  exact mul_le_of_le_one_right (hθ e u) ((norm_mul_le _ _).trans
    ((mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (one_mul _).le))

theorem mem_wirePauli {k : ℕ} {s : Slot L} (hs : stepOf s = k) {Φ : Finset (Slot L)} (h : s ∈ Φ)
    (a : Label) : onSystem Bool (Pauli.toMatrix (wirePauli s a)) ∈
      spanAlgebra Bool isLabelling_wirePauli (fun s => stepOf s = k) (slots L) Φ :=
  IsGatePeriod.gate_mem isLabelling_wirePauli slots_nodup
    (List.mem_toFinset.1 (by rw [slots_toFinset]; exact mem_univ s)) hs
    (Submodule.subset_span ⟨a, rfl⟩) h

/-- The interaction is a sum of errors at its two locations. -/
theorem mediumTerm_mem (θ : Toric.Edge L → Toric.Site L → ℝ) {k : ℕ} {s s' : Slot L}
    (hs : stepOf s = k) (hs' : stepOf s' = k) :
    mediumTerm θ s s' ∈ faultSpan Bool (layerOp k) {s, s'} := by
  obtain ⟨e, u, rfl, rfl⟩ | h := mediumTerm_cases θ s s'
  · have h1 := mem_wirePauli hs (mem_insert_self (dataSlot e) {faceSlot u}) (fun _ => 1, 0)
    have h2 := mem_wirePauli hs' (mem_insert_of_mem (a := faceSlot u) (b := dataSlot e)
      (mem_singleton_self _)) (0, fun _ => 1)
    have h3 := bath_mem (q := fun s => stepOf s = k) (ls := slots L) isLabelling_wirePauli
      {dataSlot e, faceSlot u} proj
    have h4 := Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 h2) h3)
      (θ e u : ℂ)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul] at h4
    exact h4
  · rw [h]; exact Submodule.zero_mem _

/-- **The noise Hamiltonian** `∑ e u, θ e u X_e Z_u ⊗ |1⟩⟨1|` in the first period. The environment
has no Hamiltonian, and there is no noise in the other periods. -/
noncomputable def mediumHamiltonian [NeZero L] {g : Slot L → Slot L → ℝ}
    (hg : ∀ s s', 0 ≤ g s s') (θ : Toric.Edge L → Toric.Site L → ℝ) (hθ : ∀ e u, 0 ≤ θ e u)
    (hθg : ∀ e u, θ e u ≤ g (dataSlot e) (faceSlot u)) : PairHamiltonian L Bool g where
  HB _ _ := 0
  H s s' _ := mediumTerm θ s s'
  HD _ _ _ := 0
  period k _ :=
    { isHermitian_bath := fun _ => conjTranspose_zero
      continuous_bath := continuous_const
      isHermitian_term := fun s _ s' _ _ => isHermitian_mediumTerm θ s s'
      continuous_term := fun _ _ _ _ => continuous_const
      mem_term := fun _ hs _ hs' _ => mediumTerm_mem θ (mem_filter.1 hs).2 (mem_filter.1 hs').2
      norm_term_le := fun s _ s' _ _ _ => by
        obtain ⟨e, u, rfl, rfl⟩ | h := mediumTerm_cases θ s s'
        · exact (norm_mediumTerm_le hθ e u).trans (hθg e u)
        · rw [h, norm_zero]; exact hg s s' }
  period_data :=
    { isHermitian_bath := fun _ => conjTranspose_zero
      continuous_bath := continuous_const
      isHermitian_term := fun _ _ _ _ _ => conjTranspose_zero
      continuous_term := fun _ _ _ _ => continuous_const
      mem_term := fun _ _ _ _ _ => Submodule.zero_mem _
      norm_term_le := fun s _ s' _ _ _ => by rw [norm_zero]; exact hg s s' }

/-! ### The evolution -/

/-- `X` at the data qubits in `S`. -/
noncomputable def flipSet (S : Finset (Toric.Edge L)) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  Pauli.toMatrix (Pauli.ofX (∑ e ∈ S, Pi.single e 1))

theorem flipSet_mul_self (S : Finset (Toric.Edge L)) : flipSet S * flipSet S = 1 := by
  rw [flipSet, ← map_mul, ← GenPauli.ofX_add, F2.vec_add_self, GenPauli.ofX_zero, map_one]

theorem signFace_mul_prepK (u : Toric.Site L) : signFace u * prepK L = prepK L := by
  ext y x
  obtain ⟨a, f, d, rfl⟩ : ∃ a f d, y = pack a f d :=
    ⟨fun v => y (.inl (.inl v)), fun v => y (.inl (.inr v)), fun e => y (.inr e), by
      funext w; rcases w with (v | v) | e <;> rfl⟩
  have hx : ∀ z : Bits L, signFace u (pack a f d) z =
      if pack a f d = z then (-1 : ℂ) ^ (z (.inl (.inr u))).val else 0 := by
    intro z
    rw [signFace, Pauli.toMatrix_apply]
    simp [wirePauli]
  rw [Matrix.mul_apply, sum_eq_single_of_mem (pack a f d) (mem_univ _) fun z _ hz => by
    rw [hx, ite_eq_right (Ne.symm hz), zero_mul], hx, ite_eq_left rfl, prepK_apply]
  by_cases hf : f = 0
  · subst hf
    simp [pack]
  · simp [hf]

theorem flipData_mul_prepK (e : Toric.Edge L) :
    flipData e * prepK L = prepK L * flipSet {e} := by
  have h2 : ∀ {ι : Type} (a b c : ι → F2), a = b + c ↔ b = a + c := by
    intro ι a b c
    constructor <;> rintro rfl <;> rw [add_assoc, F2.vec_add_self, add_zero]
  ext y x
  obtain ⟨a, f, d, rfl⟩ : ∃ a f d, y = pack a f d :=
    ⟨fun v => y (.inl (.inl v)), fun v => y (.inl (.inr v)), fun e => y (.inr e), by
      funext w; rcases w with (v | v) | e <;> rfl⟩
  have hl : ∀ z : Bits L, flipData e (pack a f d) z =
      if z = pack a f (d + Pi.single e 1) then 1 else 0 := by
    intro z
    have h3 : pack a f (d + Pi.single e 1) = pack a f d + Pi.single (.inr e) 1 := by
      funext w; rcases w with (v | v) | e' <;> simp [pack, Pi.single_apply]
    rw [flipData, Pauli.toMatrix_apply, h3]
    simp [wirePauli, h2 (pack a f d) z]
  have hr : ∀ z, flipSet {e} z x = if z = x + Pi.single e 1 then 1 else 0 := by
    intro z
    rw [flipSet, Pauli.toMatrix_apply]
    simp
  rw [Matrix.mul_apply, Matrix.mul_apply,
    sum_eq_single_of_mem (pack a f (d + Pi.single e 1)) (mem_univ _) fun z _ hz => by
      rw [hl, ite_eq_right hz, zero_mul],
    sum_eq_single_of_mem (x + Pi.single e 1) (mem_univ _) fun z _ hz => by
      rw [hr, ite_eq_right hz, mul_zero], hl, hr, ite_eq_left rfl, ite_eq_left rfl, one_mul,
    mul_one,
    prepK_apply, prepK_apply]
  simp only [h2 d x, eq_comm (a := x)]

/-- The evolution on data qubits and environment: `∏ e ∈ S, X_e`, up to a phase, if the environment
is in `|1⟩`. -/
noncomputable def controlledFlip (S : Finset (Toric.Edge L)) :
    Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ :=
  1 ⊗ₖ coproj + ((-Complex.I) ^ #S • flipSet S) ⊗ₖ proj

theorem flipSet_mul (S : Finset (Toric.Edge L)) {e : Toric.Edge L} (he : e ∉ S) :
    flipSet {e} * flipSet S = flipSet (insert e S) := by
  rw [flipSet, flipSet, ← map_mul, ← GenPauli.ofX_add, flipSet, sum_insert he, sum_singleton]

theorem commute_flipSet (S S' : Finset (Toric.Edge L)) : Commute (flipSet S) (flipSet S') := by
  change _ * _ = _ * _
  rw [flipSet, flipSet, ← map_mul, ← map_mul, ← GenPauli.ofX_add, ← GenPauli.ofX_add, add_comm]

theorem coproj_add_proj : coproj + proj = 1 := by
  ext i j; cases i <;> cases j <;> simp [proj, coproj]

theorem coproj_mul_proj : coproj * proj = 0 := by
  ext i j; cases i <;> cases j <;> simp [proj, coproj]

theorem proj_mul_coproj : proj * coproj = 0 := by
  ext i j; cases i <;> cases j <;> simp [proj, coproj]

theorem coproj_mul_coproj : coproj * coproj = coproj := by
  ext i j; cases i <;> cases j <;> simp [coproj]

theorem controlledFlip_mul (S : Finset (Toric.Edge L)) {e : Toric.Edge L} (he : e ∉ S) :
    controlledFlip {e} * controlledFlip S = controlledFlip (insert e S) := by
  unfold controlledFlip
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, coproj_mul_proj, proj_mul_coproj, coproj_mul_coproj,
    proj_mul_proj, kronecker_zero, kronecker_zero, add_zero, zero_add, Matrix.one_mul,
    smul_mul_smul_comm, flipSet_mul S he, card_insert_of_notMem he, card_singleton, pow_one,
    pow_succ']

theorem stepExp_flipSet (S : Finset (Toric.Edge L)) :
    stepExp (∑ e ∈ S, ((Real.pi / 2 : ℝ) : ℂ) • (flipSet {e} ⊗ₖ proj)) 1 = controlledFlip S := by
  have h1 : ∀ e : Toric.Edge L,
      stepExp (((Real.pi / 2 : ℝ) : ℂ) • (flipSet {e} ⊗ₖ proj)) 1 = controlledFlip {e} := by
    intro e
    rw [stepExp_half_pi (Q := 1 ⊗ₖ proj)]
    · have h2 : (1 : Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ) =
          1 ⊗ₖ coproj + 1 ⊗ₖ proj := by
        rw [← kronecker_add, coproj_add_proj, one_kronecker_one]
      rw [controlledFlip, card_singleton, pow_one, smul_kronecker, h2, add_sub_cancel_right,
        neg_smul, sub_eq_add_neg]
    all_goals
      rw [← mul_kronecker_mul, proj_mul_proj]
      simp only [flipSet_mul_self, Matrix.one_mul, Matrix.mul_one]
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, stepExp, smul_zero, NormedSpace.exp_zero, controlledFlip, card_empty, pow_zero,
      one_smul, flipSet, sum_empty, GenPauli.ofX_zero, map_one, ← kronecker_add, coproj_add_proj,
      one_kronecker_one]
  | insert e S he ih =>
    let _ : NormedAlgebra ℚ (Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℂ _
    have hc : Commute (((Real.pi / 2 : ℝ) : ℂ) • (flipSet {e} ⊗ₖ proj))
        (∑ e ∈ S, ((Real.pi / 2 : ℝ) : ℂ) • (flipSet {e} ⊗ₖ proj)) :=
      Commute.sum_right _ _ _ fun e' _ => by
        refine (Commute.smul_left ?_ _).smul_right _
        change _ * _ = _ * _
        rw [← mul_kronecker_mul, ← mul_kronecker_mul, (commute_flipSet {e} {e'}).eq]
    rw [sum_insert he, stepExp, smul_add,
      NormedSpace.exp_add_of_commute ((hc.smul_left _).smul_right _)]
    change stepExp _ 1 * stepExp _ 1 = _
    rw [ih, h1, controlledFlip_mul S he]

theorem sum_mediumTerm (θ : Toric.Edge L → Toric.Site L → ℝ) :
    ∑ s ∈ stepSet L 0, ∑ s' ∈ stepSet L 0, mediumTerm θ s s' =
      ∑ e, ∑ u, mediumTerm θ (dataSlot e) (faceSlot u) := by
  classical
  have h : stepSet L 0 = univ.image fun w => (.prep w : Slot L) := by
    ext s
    rw [stepSet, mem_filter, slots_toFinset, mem_image]
    constructor
    · rintro ⟨-, h2⟩
      cases s with
      | prep w => exact ⟨w, mem_univ _, rfl⟩
      | _ => simp [stepOf] at h2
    · rintro ⟨w, -, rfl⟩
      exact ⟨mem_univ _, rfl⟩
  have hi : ∀ a ∈ (univ : Finset (Wire L)), ∀ b ∈ (univ : Finset (Wire L)),
      (Slot.prep a : Slot L) = .prep b → a = b := fun a _ b _ h => by simpa using h
  rw [h, sum_image hi]
  simp only [sum_image hi, Fintype.sum_sum_type, mediumTerm, sum_const_zero, zero_add, add_zero]

/-- **The ordered medium acts as a strong field**: after the preparations the pair terms apply `X`
at all data qubits in `S`, if the environment is in `|1⟩`. -/
theorem mediumHamiltonian_U_zero_mul [NeZero L] {g : Slot L → Slot L → ℝ}
    (hg : ∀ s s', 0 ≤ g s s') {θ : Toric.Edge L → Toric.Site L → ℝ} (hθ : ∀ e u, 0 ≤ θ e u)
    (hθg : ∀ e u, θ e u ≤ g (dataSlot e) (faceSlot u)) (S : Finset (Toric.Edge L))
    (hS : ∀ e, ∑ u, θ e u = if e ∈ S then Real.pi / 2 else 0) :
    (mediumHamiltonian hg θ hθ hθg).U 0 * onSystem Bool (prepK L) =
      onSystem Bool (prepK L) * controlledFlip S := by
  have hU : (mediumHamiltonian hg θ hθ hθg).U 0 =
      stepExp (∑ e, ∑ u, mediumTerm θ (dataSlot e) (faceSlot u)) 1 := by
    rw [← timeOrderedExp_const _ zero_le_one]
    refine congrArg (fun H => timeOrderedExp H 1) (funext fun t => ?_)
    change (1 : Matrix (Bits L) (Bits L) ℂ) ⊗ₖ (0 : Matrix Bool Bool ℂ) + _ = _
    rw [kronecker_zero, zero_add]
    exact sum_mediumTerm θ
  rw [hU, ← stepExp_flipSet]
  refine stepExp_mul_of_intertwines ?_ 1
  have hterm : ∀ e u, mediumTerm θ (dataSlot e) (faceSlot u) * onSystem Bool (prepK L) =
      (θ e u : ℂ) • (onSystem Bool (prepK L) * (flipSet {e} ⊗ₖ proj)) := by
    intro e u
    rw [show mediumTerm θ (dataSlot e) (faceSlot u) =
      (θ e u : ℂ) • ((flipData e * signFace u) ⊗ₖ proj) from rfl, Matrix.smul_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_assoc,
      signFace_mul_prepK, flipData_mul_prepK, Matrix.mul_one, Matrix.one_mul]
  have hsum : ∀ e, ∑ u, mediumTerm θ (dataSlot e) (faceSlot u) * onSystem Bool (prepK L) =
      if e ∈ S then onSystem Bool (prepK L) *
        (((Real.pi / 2 : ℝ) : ℂ) • (flipSet {e} ⊗ₖ proj)) else 0 := by
    intro e
    simp only [hterm]
    rw [← sum_smul, ← Complex.ofReal_sum, hS e]
    split_ifs
    · rw [Matrix.mul_smul]
    · rw [Complex.ofReal_zero, zero_smul]
  simp only [Matrix.sum_mul, hsum, Matrix.mul_sum]
  rw [sum_ite_mem, univ_inter]

theorem mediumHamiltonian_U_of_ne [NeZero L] {g : Slot L → Slot L → ℝ}
    (hg : ∀ s s', 0 ≤ g s s') {θ : Toric.Edge L → Toric.Site L → ℝ} (hθ : ∀ e u, 0 ≤ θ e u)
    (hθg : ∀ e u, θ e u ≤ g (dataSlot e) (faceSlot u)) {k : ℕ} (hk : k ≠ 0) :
    (mediumHamiltonian hg θ hθ hθg).U k = 1 := by
  have h : pairHamiltonian _ (stepSet L k) ((mediumHamiltonian hg θ hθ hθg).HB k)
      (mediumHamiltonian hg θ hθ hθg).H = fun _ => 0 := by
    funext t
    change (1 : Matrix (Bits L) (Bits L) ℂ) ⊗ₖ (0 : Matrix Bool Bool ℂ) + _ = _
    rw [kronecker_zero, zero_add]
    refine sum_eq_zero fun s hs => sum_eq_zero fun s' _ => ?_
    obtain ⟨e, u, rfl, rfl⟩ | h := mediumTerm_cases θ s s'
    · exact absurd (mem_filter.1 hs).2.symm hk
    · exact h
  rw [PairHamiltonian.U, h, timeOrderedExp_const _ zero_le_one]
  simp [stepExp]

theorem mediumHamiltonian_D [NeZero L] {g : Slot L → Slot L → ℝ}
    (hg : ∀ s s', 0 ≤ g s s') {θ : Toric.Edge L → Toric.Site L → ℝ} (hθ : ∀ e u, 0 ≤ θ e u)
    (hθg : ∀ e u, θ e u ≤ g (dataSlot e) (faceSlot u)) :
    (mediumHamiltonian hg θ hθ hθg).D = 1 := by
  have h : pairHamiltonian _ (stepSet L 6) ((mediumHamiltonian hg θ hθ hθg).HB 6)
      (mediumHamiltonian hg θ hθ hθg).HD = fun _ => 0 := by
    funext t
    change (1 : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) ⊗ₖ (0 : Matrix Bool Bool ℂ) +
      ∑ _s ∈ _, ∑ _s' ∈ _, 0 = _
    rw [kronecker_zero, zero_add, sum_const_zero, sum_const_zero]
  rw [PairHamiltonian.D, h, timeOrderedExp_const _ zero_le_one]
  simp [stepExp]

end LocalDecoder.Sweep.Circuit
