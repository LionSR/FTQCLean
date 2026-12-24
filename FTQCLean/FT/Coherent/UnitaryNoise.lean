/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentDistillTower
import FTQCLean.FT.Tower.CoherentChannelNoise

/-!
# Independent coherent noise on the feed-forward tower

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.8.2 (2026 draft;
Section 15.4.1 of the earlier numbering), eqs. (15.31)-(15.33): **independent coherent errors**.
Every location of the noisy circuit performs, instead of its ideal operation, a pure operation
that is close to it: a gate is followed (or replaced) by a unitary close to the ideal one, as for
systematic over- and under-rotations `e^{-i (t + δ) H}` in place of `e^{-i t H}`; a preparation
or a measurement is a pure instrument close to the ideal one. Unlike a stochastic model, such
noise is not a mixture of the ideal operation with a faulty one: the faults add in amplitude.

This file puts that model on the feed-forward Steane tower of `FTQCLean`
(`QFF.FFNoise`, `FTQCLean/FT/Tower/CoherentFeedForward.lean`), whose threshold theorems
(`QDistill.exists_distill_ff_le`) cover Clifford + `T` circuits with the magic states distilled
inside the tower. A location `l` of the level, on the logical record `κ`, ideally applies the
pure instrument `selK lv κ l` chosen by the controller; the noisy location applies `M l K`, a
function of the location and of the chosen ideal instrument `K` only (**independence**: the
noise at a location does not depend on what happens elsewhere). The hypothesis on `M` is
eq. (15.33) for a pure location: an instrument (`∑ Mᴴ M = 1`) on the qubits of the location
with `‖M - c K‖ ≤ q` for some phase `c`, written in the Loewner form
`∑_b (M b - c K b)ᴴ (M b - c K b) ≤ q² 1`. The bath of the coherent model is idle.

## Main definitions

* `QCohU.selK`: the ideal instrument of a location on a logical record.
* `QFF.FFNoise.ofInstruments`: the coherent noise with feed-forward (`QFF.FFNoise`) given by a pure
  instrument for every location and every choice of the controller.
* `QCohU.UNoise`: independent coherent (pure) noise of amplitude `q` on a level, the class of the
  noises built in this way.
* `QCohU.UNoise.after`: every location followed by a fixed unitary within `q` of a phase.
* `QCohU.UNoise.rot`: every location followed by a `Z` rotation of its own angle.
* `QCohU.UNoise.expRot`: every location followed by `exp (-i δ h_l)` for local Hermitian `h_l`
  (the book's over-rotation example).

## Main statements

* `QCohU.UNoise.isIsometric`, `QCohU.UNoise.bathIndep`: the hypotheses of the
  coherent threshold theorems hold for the model.
* `QCohU.posSemidef_of_l2_opNorm_le`: eq. (15.33) in operator norm implies its Loewner form.
* `QCohU.isLocalMat_exp`: the exponential of an operator on the qubits `S` acts on `S` only.
* `QCohU.exp_rot_close`: `exp (-i δ h)` is unitary and within `|δ| ‖h‖ e^{|δ| ‖h‖}` of `1`.

## Restrictions

The model is that of pure locations (unitary errors, the subject of the section); independent
channels (amplitude damping) with feed-forward are not covered here (for Clifford circuits they
are `QCoh.ChanNoise`). The closeness is the amplitude form (15.33), not the diamond norm (15.31).
-/

open Matrix Finset
open scoped ComplexOrder

namespace QCohU

open CSSTower HTower STower QCoh CoherentTower MTower QFF

variable {Out : Type} {A : FCircuit Out}

/-! ### The selected ideal instrument -/

/-- **The ideal instrument of the location `l` on the logical record `κ`**: the Kraus operators
of the gate of `l` that the controller chooses on `κ` (`MTower.ILevel.slice`). -/
noncomputable def selK (lv : ILevel A) (κ : A.C.L → Bool) (l : lv.B.L) :
    Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ :=
  idealK (lv.slice κ) (l, opOf (lv.slice κ) l)

/-- The ideal instrument of a location of the program of a slice. -/
theorem selK_eq_idealK (lv : ILevel A) (κ : A.C.L → Bool) {x : lv.B.L × Op lv.B.Q}
    (hx : x ∈ (lv.slice κ).prog) : selK lv κ x.1 = idealK (lv.slice κ) x := by
  rw [selK, opOf_eq _ hx]

/-- **The choice is causal**: two logical records that agree before the location choose the same
ideal instrument there (`MTower.IGood.flags`). -/
theorem selK_eq (lv : ILevel A) (hg : IGood A lv) {κ κ' : A.C.L → Bool} (l : lv.B.L)
    (h : ∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) : selK lv κ l = selK lv κ' l := by
  obtain ⟨h1, h2⟩ := hg.flags κ κ' l h
  funext b
  simp only [selK, opOf_slice, idealK_slice lv h1 h2]

/-- The ideal instrument of a location is an instrument. -/
theorem sum_selK_conj (lv : ILevel A) (κ : A.C.L → Bool) (l : lv.B.L) :
    ∑ b, (selK lv κ l b)ᴴ * selK lv κ l b = 1 := by
  have h := sum_idealK_conj (lv.slice κ) (l, opOf (lv.slice κ) l)
  rwa [Complex.ofReal_one, one_smul] at h

/-- The ideal instrument of a location acts on the qubits of the location only. -/
theorem isLocalMat_selK (lv : ILevel A) (κ : A.C.L → Bool) (l : lv.B.L) (b : Bool) :
    IsLocalMat (opSupp (opOf lv.B l)) (selK lv κ l b) := by
  rw [← opOf_slice lv κ l]
  exact isLocalMat_skraus _ _ _ _ _ _

/-! ### Operators of a pure location -/

section Slot

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A pure location with an idle bath is a labelled location with one label. -/
theorem slotOp_id_eq_slotSum (l : L) (X : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    slotOp (H := H) l X (fun _ => ContinuousLinearMap.id ℂ H) =
      slotSum l (fun _ : Unit => X) (fun _ => LinearIsometry.id) := by
  rw [slotSum, Fintype.sum_unique]
  rfl

/-- A location with a phase on an idle bath, as the ideal part of a labelled location with one
label. -/
theorem slotOp_smul_id_eq (l : L) (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (c : ℂ) :
    slotOp (H := H) l K (fun _ => c • ContinuousLinearMap.id ℂ H) =
      slotOp l K fun _ => ∑ _k : Unit, c • (LinearIsometry.id (R := ℂ)).toContinuousLinearMap := by
  rw [Fintype.sum_unique]
  rfl

end Slot

/-! ### Pure locations on a circuit -/

section Pure

variable {Out' : Type} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {q : ℝ}

/-- **A circuit with pure noisy locations** as a coherent model (`QCoh.QNoise`): the location `l`
applies the pure instrument `X l` with an idle bath; its ideal part is the ideal instrument times
the phase `c l`. It is the purification `QCoh.QNoise.ofKraus` for a single Kraus label. -/
noncomputable def pureQNoise (D : STower.Circuit Out')
    (X : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (c : D.L → ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ b, IsLocalMat (opSupp x.2) (X x.1 b))
    (hsum : ∀ l, ∑ b, (X l b)ᴴ * X l b = 1)
    (hclose : ∀ l, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
      ∑ b, (X l b - c l • idealK D (l, opOf D l) b)ᴴ *
        (X l b - c l • idealK D (l, opOf D l) b)).PosSemidef)
    (hq : 0 ≤ q) : QNoise D H q :=
  (QNoise.ofKraus (H := H) hq (fun l _ => X l) (fun l _ _ => c l)
    (fun _ : Unit => LinearIsometry.id) (fun _ _ h => absurd rfl h) (fun x hx _ => hloc x hx)
    (fun l => by rw [Fintype.sum_unique, hsum l])
    fun x hx => by
      have h := hclose x.1
      rw [opOf_eq D hx] at h
      rwa [Fintype.sum_unique]).copy
    (fun l => slotOp l (X l) fun _ => ContinuousLinearMap.id ℂ H)
    (fun l => slotOp l (idealK D (l, opOf D l)) fun _ => c l • ContinuousLinearMap.id ℂ H)
    (funext fun l => slotOp_id_eq_slotSum l (X l))
    (funext fun l => slotOp_smul_id_eq l _ (c l))

end Pure

/-! ### The model -/

section Model

variable {lv : ILevel A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℝ}

/-- **Independent coherent noise with feed-forward from the actions of the locations**
(Section 15.8.2, eqs. (15.31)-(15.33) for pure locations): the location `l`, ideally the pure
instrument `K = selK lv κ l` chosen by the controller, applies the pure instrument `M l K`, a
function of the location and of `K` only. For every instrument that the controller can choose,
`M l K` is an instrument on the qubits of the location, within `q` of `c l K • K` in the amplitude
form of eq. (15.33). The bath is idle, and the noise of the slice `κ` is `QCohU.pureQNoise`; it is
causal because the chosen instruments are (`QCohU.selK_eq`). -/
noncomputable def _root_.QFF.FFNoise.ofInstruments (hg : IGood A lv) (hq : 0 ≤ q)
    (M : lv.B.L → (Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) → Bool →
      Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    (c : lv.B.L → (Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) → ℂ)
    (hloc : ∀ κ l b, IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) b))
    (hsum : ∀ κ l, ∑ b, (M l (selK lv κ l) b)ᴴ * M l (selK lv κ l) b = 1)
    (hclose : ∀ κ l, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) -
      ∑ b, (M l (selK lv κ l) b - c l (selK lv κ l) • selK lv κ l b)ᴴ *
        (M l (selK lv κ l) b - c l (selK lv κ l) • selK lv κ l b)).PosSemidef) :
    FFNoise lv H q where
  N κ := pureQNoise H (lv.slice κ) (fun l => M l (selK lv κ l)) (fun l => c l (selK lv κ l))
    (fun x hx b => by rw [← opOf_eq' (lv.slice κ) hx]; exact hloc κ x.1 b) (hsum κ) (hclose κ) hq
  causal κ κ' l h := by
    have e := selK_eq lv hg l h
    refine ⟨?_, ?_⟩
    · change slotOp l (M l (selK lv κ l)) (fun _ => ContinuousLinearMap.id ℂ H) =
        slotOp l (M l (selK lv κ' l)) fun _ => ContinuousLinearMap.id ℂ H
      rw [e]
    · change slotOp l (selK lv κ l) (fun _ => c l (selK lv κ l) • ContinuousLinearMap.id ℂ H) =
        slotOp l (selK lv κ' l) fun _ => c l (selK lv κ' l) • ContinuousLinearMap.id ℂ H
      rw [e]

/-- **Monotonicity in the amplitude** of coherent noise with feed-forward. -/
def _root_.QFF.FFNoise.mono (N : FFNoise lv H q) {q' : ℝ} (h : q ≤ q') : FFNoise lv H q' where
  N κ := (N.N κ).mono h
  causal := N.causal

/-- **Independent coherent noise of amplitude `q` on a level**, as a class of coherent noise with
feed-forward (`QFF.FFNoise`): every location applies a pure instrument on its own qubits, a
function of the location and of the ideal instrument that the controller chooses, within `q` of
that instrument up to a phase (Section 15.8.2, eqs. (15.31)-(15.33) for pure locations;
`QFF.FFNoise.ofInstruments`). -/
abbrev UNoise (lv : ILevel A) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℝ) : Type _ :=
  {N : FFNoise lv H q // ∃ hg hq M c hloc hsum hclose,
    N = .ofInstruments hg hq M c hloc hsum hclose}

namespace UNoise

/-- **Independent coherent noise from the actions of the locations**
(`QFF.FFNoise.ofInstruments`). -/
noncomputable def ofInstruments (hg : IGood A lv) (hq : 0 ≤ q)
    (M : lv.B.L → (Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) → Bool →
      Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    (c : lv.B.L → (Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) → ℂ)
    (hloc : ∀ κ l b, IsLocalMat (opSupp (opOf lv.B l)) (M l (selK lv κ l) b))
    (hsum : ∀ κ l, ∑ b, (M l (selK lv κ l) b)ᴴ * M l (selK lv κ l) b = 1)
    (hclose : ∀ κ l, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) -
      ∑ b, (M l (selK lv κ l) b - c l (selK lv κ l) • selK lv κ l b)ᴴ *
        (M l (selK lv κ l) b - c l (selK lv κ l) • selK lv κ l b)).PosSemidef) :
    UNoise lv H q :=
  ⟨.ofInstruments hg hq M c hloc hsum hclose, hg, hq, M, c, hloc, hsum, hclose, rfl⟩

/-- **The noise is isometric**: every noisy location preserves the norm of the states whose cell
is clear. -/
theorem isIsometric (N : UNoise lv H q) (κ : A.C.L → Bool) : (N.val.N κ).IsIsometric := by
  obtain ⟨N, hg, hq, M, c, hloc, hsum, hclose, rfl⟩ := N
  exact fun l _ hΨ => norm_slotOp_eq (L := (lv.slice κ).L) (Q := (lv.slice κ).Q) l
    (M := M l (selK lv κ l)) (by rw [hsum κ l, Complex.ofReal_one, one_smul]) hΨ

/-- **The ideal parts act on the bath independently of the outcome** (by the phase). -/
theorem bathIndep (N : UNoise lv H q) (κ : A.C.L → Bool) : (N.val.N κ).BathIndep := by
  obtain ⟨N, hg, hq, M, c, hloc, hsum, hclose, rfl⟩ := N
  refine fun x hx => ⟨c x.1 (selK lv κ x.1) • ContinuousLinearMap.id ℂ H, ?_⟩
  rw [← selK_eq_idealK lv κ hx]
  rfl

/-- **Monotonicity in the amplitude.** -/
def mono (N : UNoise lv H q) {q' : ℝ} (hqq : q ≤ q') : UNoise lv H q' :=
  ⟨N.val.mono hqq, by
    obtain ⟨N, hg, hq, M, c, hloc, hsum, hclose, rfl⟩ := N
    refine ⟨hg, hq.trans hqq, M, c, hloc, hsum, fun κ l => ?_, rfl⟩
    have h : (((q' ^ 2 - q ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)).PosSemidef :=
      PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr (pow_le_pow_left₀ hq hqq 2))
    have e := h.add (hclose κ l)
    rwa [← add_sub_assoc, ← add_smul, ← Complex.ofReal_add, sub_add_cancel] at e⟩

end UNoise

end Model

/-! ### Instances -/

section Instances

variable {lv : ILevel A} {q : ℝ} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The closeness of eq. (15.33) for a location followed by a unitary: if
`(W - c)ᴴ (W - c) ≤ q² 1`, then `∑_b (W K b - c K b)ᴴ (W K b - c K b) ≤ q² 1` for every
instrument `K`. -/
theorem close_after {n : Type} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} {c : ℂ}
    (hW : (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - (W - c • 1)ᴴ * (W - c • 1)).PosSemidef)
    {K : Bool → Matrix n n ℂ} (hK : ∑ b, (K b)ᴴ * K b = 1) :
    (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
      ∑ b, (W * K b - c • K b)ᴴ * (W * K b - c • K b)).PosSemidef := by
  have e : ∀ b, W * K b - c • K b = (W - c • 1) * K b := fun b => by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have e2 : ∑ b, (K b)ᴴ * (((q ^ 2 : ℝ) : ℂ) • 1 - (W - c • 1)ᴴ * (W - c • 1)) * K b =
      ((q ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) -
        ∑ b, (W * K b - c • K b)ᴴ * (W * K b - c • K b) := by
    conv_rhs => rw [← hK, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [e, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← e2]
  exact posSemidef_sum _ fun b _ => hW.conjTranspose_mul_mul_same (K b)

/-- **Every location followed by a unitary close to a phase** (Section 15.8.2): the location `l`
applies its ideal instrument and then the unitary `W l` on its own qubits, with
`(W l - c l)ᴴ (W l - c l) ≤ q² 1`, i.e. `‖W l - c l‖ ≤ q`. -/
noncomputable def UNoise.after (hg : IGood A lv) (hq : 0 ≤ q)
    (W : lv.B.L → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    (c : lv.B.L → ℂ) (hW : ∀ l, (W l)ᴴ * W l = 1)
    (hloc : ∀ l, IsLocalMat (opSupp (opOf lv.B l)) (W l))
    (hc : ∀ l, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) -
      (W l - c l • 1)ᴴ * (W l - c l • 1)).PosSemidef) : UNoise lv H q :=
  .ofInstruments hg hq (fun l K b => W l * K b) (fun l _ => c l)
    (fun κ l b => (hloc l).mul (isLocalMat_selK lv κ l b))
    (fun κ l => by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc (W l)ᴴ, hW, Matrix.one_mul]
      exact sum_selK_conj lv κ l)
    fun κ l => close_after (hc l) (sum_selK_conj lv κ l)

/-- `2 - 2 cos θ ≤ θ²`. -/
theorem two_sub_two_cos_le_sq (θ : ℝ) : 2 - 2 * Real.cos θ ≤ θ ^ 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := θ)
  linarith

/-- **Every location followed by an over-rotation of its own angle** (Section 15.8.2, "a `δ` that
varies in some deterministic way from gate to gate"): the location `l` is followed by
`exp (-i θ_l Z)` on its first qubit, `|θ_l| ≤ θ₀`. -/
noncomputable def UNoise.rot (hg : IGood A lv) {θ₀ : ℝ} (hθ0 : 0 ≤ θ₀) (θ : lv.B.L → ℝ)
    (hθ : ∀ l, |θ l| ≤ θ₀) : UNoise lv H θ₀ :=
  UNoise.after H hg hθ0 (fun l => zRot (θ l) (opQ (opOf lv.B l))) (fun _ => 1)
    (fun l => zRot_conj_mul _ _) (fun l => isLocalMat_zRot _ (opQ_mem _)) fun l => by
      rw [one_smul, zRot_sub_conj_mul, ← sub_smul, ← Complex.ofReal_sub]
      refine PosSemidef.one.smul ?_
      have h1 := two_sub_two_cos_le_sq (θ l)
      have h2 : θ l ^ 2 ≤ θ₀ ^ 2 := by
        rw [← sq_abs (θ l)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hθ l) 2
      exact_mod_cast sub_nonneg.mpr (h1.trans h2)

/-- The squared Euclidean norm of a complex vector: `v* v = ‖v‖²`. -/
theorem star_dotProduct_self_eq_norm_sq {n : Type} [Fintype n] (v : n → ℂ) :
    star v ⬝ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

open scoped Matrix.Norms.L2Operator in
/-- **Eq. (15.33) in operator norm**: `‖X‖ ≤ q` (the operator norm on `ℓ²`) gives
`Xᴴ X ≤ q² 1`. -/
theorem posSemidef_of_l2_opNorm_le {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : ‖X‖ ≤ q) : (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ((IsHermitian.smul isHermitian_one
    (Complex.conj_ofReal _)).sub (isHermitian_conjTranspose_mul_self X)) fun v => ?_
  have e : star v ⬝ᵥ ((((q ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - Xᴴ * X) *ᵥ v) =
      ((q ^ 2 * ‖WithLp.toLp 2 v‖ ^ 2 - ‖WithLp.toLp 2 (X *ᵥ v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, ← mulVec_mulVec,
      dotProduct_mulVec, ← star_mulVec, star_dotProduct_self_eq_norm_sq,
      star_dotProduct_self_eq_norm_sq]
    push_cast
    rfl
  rw [e, Complex.zero_le_real, sub_nonneg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((X.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
      (mul_le_mul_of_nonneg_right hX (norm_nonneg _))) 2

/-- Powers of a matrix on the qubits `S` act on the qubits `S` only. -/
theorem isLocalMat_pow {Q : Type} [Fintype Q] [DecidableEq Q] {S : Finset Q}
    {h : Matrix (Q → F2) (Q → F2) ℂ} (hh : IsLocalMat S h) (k : ℕ) : IsLocalMat S (h ^ k) := by
  induction k with
  | zero => simpa using isLocalMat_one S
  | succ k ih => simpa [pow_succ] using ih.mul hh

/-- A limit of matrices on the qubits `S` acts on the qubits `S` only (entrywise convergence). -/
theorem isLocalMat_of_tendsto {Q : Type} {S : Finset Q} {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Matrix (Q → F2) (Q → F2) ℂ} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hf : Filter.Tendsto f l (nhds M)) (h : ∀ᶠ i in l, IsLocalMat S (f i)) :
    IsLocalMat S M := by
  have he : ∀ x y, Filter.Tendsto (fun i => f i x y) l (nhds (M x y)) := fun x y =>
    ((continuous_id.matrix_elem x y).tendsto M).comp hf
  refine ⟨fun x y hxy => ?_, fun x y z hz => ?_⟩
  · exact tendsto_nhds_unique (he x y)
      (tendsto_const_nhds.congr' (h.mono fun i hi => (hi.1 x y hxy).symm))
  · exact tendsto_nhds_unique (he (x + z) (y + z))
      ((he x y).congr' (h.mono fun i hi => (hi.2 x y z hz).symm))

/-- The exponential of a matrix on the qubits `S` acts on the qubits `S` only. -/
theorem isLocalMat_exp {Q : Type} [Fintype Q] [DecidableEq Q] {S : Finset Q}
    {h : Matrix (Q → F2) (Q → F2) ℂ} (hh : IsLocalMat S h) :
    IsLocalMat S (NormedSpace.exp h) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  beta_reduce
  by_cases hs : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹) • h ^ k
  · exact isLocalMat_of_tendsto hs.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N =>
      isLocalMat_sum _ fun k _ => (isLocalMat_pow hh k).smul _)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact isLocalMat_zero S

/-- `e^a - 1 ≤ a e^a`. -/
theorem exp_sub_one_le_mul_exp (a : ℝ) : Real.exp a - 1 ≤ a * Real.exp a := by
  have h1 := Real.add_one_le_exp (-a)
  have h2 : Real.exp (-a) * Real.exp a = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos a]

open scoped Matrix.Norms.L2Operator in
/-- **An over-rotation is close to the identity**: for Hermitian `h`, `exp (-i δ h)` is unitary
and within `|δ| ‖h‖ e^{|δ| ‖h‖}` of `1` in operator norm. -/
theorem exp_rot_close {n : Type} [Fintype n] [DecidableEq n] {h : Matrix n n ℂ}
    (hh : h.IsHermitian) (δ : ℝ) :
    (NormedSpace.exp (-((δ : ℂ) * Complex.I) • h))ᴴ *
        NormedSpace.exp (-((δ : ℂ) * Complex.I) • h) = 1 ∧
      ‖NormedSpace.exp (-((δ : ℂ) * Complex.I) • h) - (1 : ℂ) • 1‖ ≤
        |δ| * ‖h‖ * Real.exp (|δ| * ‖h‖) := by
  set x := -((δ : ℂ) * Complex.I) • h with hx
  have hxs : xᴴ = -x := by
    rw [hx, conjTranspose_smul, hh.eq, ← neg_smul]
    congr 1
    simp [Complex.conj_ofReal]
  refine ⟨?_, ?_⟩
  · rw [← Matrix.exp_conjTranspose, hxs, ← Matrix.exp_add_of_commute _ _
      ((Commute.refl x).neg_left), neg_add_cancel, NormedSpace.exp_zero]
  · rw [one_smul]
    rcases isEmpty_or_nonempty n with hn | hn
    · rw [Subsingleton.elim (NormedSpace.exp x - 1) 0, norm_zero]
      positivity
    · have e : ‖x‖ = |δ| * ‖h‖ := by
        rw [hx, norm_smul, norm_neg, Complex.norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
      refine (FaultPathExpansion.norm_exp_sub_one_le x).trans ?_
      rw [e]
      exact exp_sub_one_le_mul_exp _

open scoped Matrix.Norms.L2Operator in
/-- **Systematic over- and under-rotations** (Section 15.8.2: the gate `e^{-i t H}` performed as
`e^{-i (t + δ) H} = e^{-i δ H} e^{-i t H}`): every location `l` is followed by `exp (-i δ_l h_l)`
for a Hermitian `h_l` on its own qubits, `|δ_l| ‖h_l‖ ≤ a`. The amplitude is `a e^a = O(δ ‖H‖)`,
the book's bound `‖I - e^{-i δ H}‖ ≤ O(δ ‖H‖)`. -/
noncomputable def UNoise.expRot (hg : IGood A lv)
    (h : lv.B.L → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ) (hh : ∀ l, (h l).IsHermitian)
    (hloc : ∀ l, IsLocalMat (opSupp (opOf lv.B l)) (h l))
    (δ : lv.B.L → ℝ) {a : ℝ} (ha0 : 0 ≤ a) (ha : ∀ l, |δ l| * ‖h l‖ ≤ a) :
    UNoise lv H (a * Real.exp a) :=
  UNoise.after H hg (by positivity)
    (fun l => NormedSpace.exp (-((δ l : ℂ) * Complex.I) • h l)) (fun _ => 1)
    (fun l => (exp_rot_close (hh l) (δ l)).1)
    (fun l => isLocalMat_exp (((hloc l).smul _))) fun l => by
      refine posSemidef_of_l2_opNorm_le ((exp_rot_close (hh l) (δ l)).2.trans ?_)
      have h0 : 0 ≤ |δ l| * ‖h l‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      exact mul_le_mul (ha l) (Real.exp_le_exp.mpr (ha l)) (Real.exp_pos _).le (h0.trans (ha l))

end Instances

end QCohU
