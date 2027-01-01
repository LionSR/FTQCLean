/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.IndependentClose
import FTQCLean.FT.Generic.Kit.MeasShapes

/-!
# Independent noise given by channels into the systems and the visible outcomes

Of the outcomes of a location only a part is visible to the classical computer
(`HilbertMB.Kit.Alphabet`): a preparation finds a bit that it does not report. A noisy preparation
is a channel on its qubit alone. If such a channel is close to the ideal preparation in diamond
norm, then it has Kraus operators with a fictitious record of the invisible bit that are close to
those of the ideal location, so the threshold theorems for independent coherent errors (Gottesman,
Section 15.8.2) hold for it.

## Main definitions

* `DiamondKraus.visFamily`: the channel of an instrument into the system and the visible part of the
  outcome.
* `DiamondKraus.recordFamily`: a channel into the system and the visible outcome as a channel into
  the system and an outcome with this visible part.
* `Kit.ACircuit.visChans`: channels into the systems and the visible outcomes as channels of the
  locations of a circuit.

## Main statements

* `Kit.ACircuit.noisy_out_congr`: the outcome distribution of a noisy circuit depends on the
  visible outcomes of the locations only.
* `DiamondKraus.exists_recorded_of_prep`: a channel close to a preparation has a record close to the
  ideal one.
* `SteaneKit.exists_recorded`: a channel close to a location of the qubit alphabet has a record of
  the invisible outcomes within the amplitude `q` of the ideal location.
* `Kit.ACircuit.CutClose.statDist_visChans`: **a bound for all coherent families holds for
  independent noise close to the ideal locations as channels into the systems and the visible
  outcomes.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Section 15.8.2, eqs. (15.31)-(15.34).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace DiamondKraus

open StinespringContinuity
open IndependentNoise (choiState)

variable {k O Ov : Type} [Fintype k] [DecidableEq k] [Fintype O] [DecidableEq Ov]

/-! ### Channels into the visible outcomes -/

/-- **The channel of an instrument into the system and the visible part of the outcome**. -/
def visFamily (J : O → Matrix k k ℂ) (vis : O → Ov) : KrausFamily k (k × Ov) where
  Index := O
  op b := Matrix.of fun (y : k × Ov) (a : k) => if y.2 = vis b then J b y.1 a else 0

/-- A channel into the system and the visible outcome as a channel into the system and an outcome:
the outcome recorded for the visible part `v` is `rep v`. -/
def recordFamily (vis : O → Ov) (rep : Ov → O) [DecidableEq O] (R : KrausFamily k (k × Ov)) :
    KrausFamily k (k × O) where
  Index := R.Index
  op a := Matrix.of fun (y : k × O) (x : k) =>
    if y.2 = rep (vis y.2) then R.op a (y.1, vis y.2) x else 0

omit [Fintype k] [DecidableEq k] in
/-- **The recorded outcomes with a given visible part**: a sum over them is the term of the visible
outcome. -/
theorem sum_outcomeOp_recordFamily [DecidableEq O] {vis : O → Ov} {rep : Ov → O}
    (h : ∀ v, vis (rep v) = v) (R : KrausFamily k (k × Ov)) (a : R.Index) (v : Ov) {E : Type*}
    [AddCommMonoid E] (f : Matrix k k ℂ → E) (hf : f 0 = 0) :
    ∑ o with vis o = v, f (outcomeOp (recordFamily vis rep R) a o) = f (outcomeOp R a v) := by
  rw [sum_eq_single_of_mem (rep v) (mem_filter.2 ⟨mem_univ _, h v⟩) fun o ho hne => ?_]
  · refine congrArg f (Matrix.ext fun y x => ?_)
    change (if rep v = rep (vis (rep v)) then R.op a (y, vis (rep v)) x else 0) = _
    rw [h, ite_eq_left rfl]
    rfl
  · have h1 : outcomeOp (recordFamily vis rep R) a o = 0 := by
      ext y x
      refine ite_eq_right fun ho' => hne ?_
      rw [(mem_filter.1 ho).2] at ho'
      exact ho'
    rw [h1, hf]

omit [DecidableEq Ov] in
theorem recordFamily_isTP [DecidableEq O] [Fintype Ov] {vis : O → Ov} {rep : Ov → O}
    (h : ∀ v, vis (rep v) = v) {R : KrausFamily k (k × Ov)} (hR : R.IsTP) :
    (recordFamily vis rep R).IsTP := by
  classical
  refine Eq.trans ?_ (sum_outcomeOp_conj hR)
  change ∑ a : R.Index, _ = _
  refine sum_congr rfl fun a _ => ?_
  have h1 : (∑ v, ∑ o with vis o = v, (outcomeOp (recordFamily vis rep R) a o)ᴴ *
      outcomeOp (recordFamily vis rep R) a o) = ∑ v, (outcomeOp R a v)ᴴ * outcomeOp R a v :=
    sum_congr rfl fun v _ => sum_outcomeOp_recordFamily h R a v (fun N => Nᴴ * N)
      (by rw [Matrix.mul_zero])
  rw [sum_fiberwise univ vis] at h1
  rw [← h1]
  ext x x'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, outcomeOp, of_apply]
  rw [Fintype.sum_prod_type, sum_comm]

/-- **A channel close to a preparation has a record close to the ideal one**: let `ψ` be a
normalized state and let the outcomes label the basis states that the ideal preparation `|ψ⟩⟨e o|`
finds. A channel within `ε` of the preparation of `ψ` in diamond norm has Kraus operators with a
record `o` within the amplitude `q` of the operators `|ψ⟩⟨e o|`, if `d ε ≤ q ^ 2`. -/
theorem exists_recorded_of_prep [Nonempty k] [Unique Ov] (e : O ≃ k) {ψ : k → ℂ}
    (hψ : ∑ y, ψ y * star (ψ y) = 1)
    {R : KrausFamily k (k × Ov)} (hR : R.IsTP) {ε q : ℝ}
    (h : IndependentNoise.diamondNorm (R.map -
      (visFamily (fun o => Matrix.of fun y x => if x = e o then ψ y else 0)
        fun _ => (default : Ov)).map) ≤ ε)
    (hq : (Fintype.card k : ℝ) * ε ≤ q ^ 2) :
    ∃ T : KrausFamily k (k × O), T.IsTP ∧
      AmpClose T (fun o => Matrix.of fun y x => if x = e o then ψ y else 0) q ∧
      ∀ X, ∑ a, ∑ o, outcomeOp T a o * X * (outcomeOp T a o)ᴴ =
        ∑ a, outcomeOp R a default * X * (outcomeOp R a default)ᴴ := by
  classical
  set J : O → Matrix k k ℂ := fun o => Matrix.of fun y x => if x = e o then ψ y else 0 with hJ
  set V := visFamily J fun _ => (default : Ov) with hV
  -- the operators of the ideal preparation
  have hsqrt : ∀ e' : (k × Ov) × k, instrKraus V e' default =
      star (ψ e'.1.1) • J (e.symm e'.2) := by
    set d : ℝ := (Fintype.card k : ℝ) with hd
    have hd0 : 0 < d := Nat.cast_pos.2 (Fintype.card_pos (α := k))
    set P : Matrix ((k × Ov) × k) ((k × Ov) × k) ℂ := Matrix.of fun p p' =>
      if p.2 = p'.2 then ψ p.1.1 * star (ψ p'.1.1) else 0 with hP
    have hPP : P * P = P := by
      ext p p'
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [hP, of_apply]
      by_cases hp : p.2 = p'.2
      · rw [ite_eq_left hp]
        calc ∑ y, ∑ v : Ov, ∑ x, (if p.2 = x then ψ p.1.1 * star (ψ y) else 0) *
              (if x = p'.2 then ψ y * star (ψ p'.1.1) else 0)
            = ∑ y, (ψ y * star (ψ y)) * (ψ p.1.1 * star (ψ p'.1.1)) := by
              refine sum_congr rfl fun y _ => ?_
              rw [Fintype.sum_unique, sum_eq_single p.2 (fun x _ hx => by
                rw [ite_eq_right (Ne.symm hx), zero_mul]) fun h => absurd (mem_univ _) h,
                ite_eq_left rfl, ite_eq_left hp]
              ring
          _ = _ := by rw [← sum_mul, hψ, one_mul]
      · rw [ite_eq_right hp]
        refine sum_eq_zero fun y _ => sum_eq_zero fun v _ => sum_eq_zero fun x _ => ?_
        by_cases hx : p.2 = x
        · rw [ite_eq_right fun h' => hp (hx.trans h'), mul_zero]
        · rw [ite_eq_right hx, zero_mul]
    have hPH : Pᴴ = P := by
      ext p p'
      simp only [hP, conjTranspose_apply, of_apply]
      by_cases hp : p.2 = p'.2
      · rw [ite_eq_left hp, ite_eq_left hp.symm, star_mul', star_star, mul_comm]
      · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp), star_zero]
    have hP0 : P.PosSemidef := by
      have := posSemidef_conjTranspose_mul_self P
      rwa [hPH, hPP] at this
    have hs : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) =
        ((d : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hd0.le, Complex.ofReal_inv]
    have hchoi : choiState V.map = ((Real.sqrt d)⁻¹ • P) * ((Real.sqrt d)⁻¹ • P) := by
      ext p p'
      rw [choiState_map_apply, smul_mul_smul_comm, hPP, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_mul, hs]
      refine congrArg₂ (· * ·) (by rw [hd, Complex.ofReal_natCast]) ?_
      have h1 : ∀ o : O, V.op o p.1 p.2 * star (V.op o p'.1 p'.2) =
          if o = e.symm p.2 then P p p' else 0 := fun o => by
        have h2 : ∀ p : (k × Ov) × k, V.op o p.1 p.2 =
            if o = e.symm p.2 then ψ p.1.1 else 0 := by
          intro p
          change (if p.1.2 = default then (if p.2 = e o then ψ p.1.1 else 0) else 0) = _
          rw [ite_eq_left (Subsingleton.elim _ _)]
          exact if_congr ⟨fun h => by rw [h, e.symm_apply_apply], fun h => by
            rw [h, e.apply_symm_apply]⟩ rfl rfl
        rw [h2, h2]
        by_cases ho : o = e.symm p.2
        · rw [ite_eq_left ho, ite_eq_left ho]
          by_cases hp : p.2 = p'.2
          · rw [ite_eq_left (by rw [ho, hp])]
            exact (ite_eq_left hp).symm
          · rw [ite_eq_right fun h' => hp (e.symm.injective (ho.symm.trans h')), star_zero,
              mul_zero]
            exact (ite_eq_right hp).symm
        · rw [ite_eq_right ho, ite_eq_right ho, zero_mul]
      exact (sum_congr rfl fun o _ => h1 o).trans ((sum_ite_eq' univ _ _).trans
        (ite_eq_left (mem_univ _)))
    have hcfc : CFC.sqrt (choiState V.map) = (Real.sqrt d)⁻¹ • P :=
      CFC.sqrt_unique hchoi.symm
        (Matrix.nonneg_iff_posSemidef.2 (hP0.smul (inv_nonneg.2 (Real.sqrt_nonneg d))))
    intro e'
    ext y x
    change (Real.sqrt (Fintype.card k) : ℂ) * CFC.sqrt (choiState V.map) ((y, default), x) e' = _
    rw [hcfc, Matrix.smul_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 hd0), Complex.ofReal_one, one_mul, Matrix.smul_apply]
    simp only [hP, hJ, of_apply, e.apply_symm_apply, smul_eq_mul]
    split_ifs
    · exact mul_comm _ _
    · exact (mul_zero _).symm
  -- the record of the noisy preparation
  set T : KrausFamily k (k × O) := ⟨(k × Ov) × k, fun e' => Matrix.of fun y x =>
    if y.2 = e.symm e'.2 then instrKraus R e' default y.1 x else 0⟩ with hT
  have hT0 : ∀ (e' : (k × Ov) × k) o, o ≠ e.symm e'.2 → outcomeOp T e' o = 0 :=
    fun e' o ho => by
    ext y x
    exact ite_eq_right ho
  have hT1 : ∀ e' : (k × Ov) × k, outcomeOp T e' (e.symm e'.2) = instrKraus R e' default :=
    fun e' => by
      ext y x
      exact ite_eq_left rfl
  refine ⟨T, ?_, ?_, ?_⟩
  · refine Eq.trans ?_ (sum_instrKraus_conj hR)
    change ∑ e' : (k × Ov) × k, _ = _
    refine sum_congr rfl fun e' _ => ?_
    rw [Fintype.sum_unique (ι := Ov)]
    ext x x'
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => ?_
    have h2 : ∀ x : k, T.op e' (y, e.symm e'.2) x = instrKraus R e' default y x :=
      fun x => ite_eq_left rfl
    simp only [conjTranspose_apply]
    rw [sum_eq_single (e.symm e'.2) (fun o _ ho => by
      rw [show T.op e' (y, o) x' = 0 from ite_eq_right ho, mul_zero])
      fun h => absurd (mem_univ _) h, h2, h2]
  · refine ⟨fun e' o => if o = e.symm e'.2 then star (ψ e'.1.1) else 0, ?_⟩
    have h1 : ∑ e' : (k × Ov) × k, ∑ o,
        (outcomeOp T e' o - (if o = e.symm e'.2 then star (ψ e'.1.1) else 0) • J o)ᴴ *
          (outcomeOp T e' o - (if o = e.symm e'.2 then star (ψ e'.1.1) else 0) • J o) =
        (stinespring R - stinespring V)ᴴ * (stinespring R - stinespring V) := by
      rw [← sum_blocks_conj]
      refine sum_congr rfl fun e' _ => ?_
      rw [Fintype.sum_unique (ι := Ov), sum_eq_single (e.symm e'.2) (fun o _ ho => by
        rw [hT0 e' o ho, ite_eq_right ho, zero_smul, sub_zero, Matrix.mul_zero])
        fun h => absurd (mem_univ _) h, hT1, ite_eq_left rfl, ← hsqrt]
      rfl
    exact h1 ▸ posSemidef_smul_one_sub_conjTranspose_mul_self _
      ((norm_stinespring_sub_sq_le R V).trans
        ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans hq))
  · intro X
    rw [← sum_outcomeOp_choiKraus]
    change ∑ e' : (k × Ov) × k, _ = ∑ e' : (k × Ov) × k, _
    refine sum_congr rfl fun e' _ => ?_
    rw [sum_eq_single (e.symm e'.2) (fun o _ ho => by
      rw [hT0 e' o ho, Matrix.zero_mul, Matrix.zero_mul]) fun h => absurd (mem_univ _) h, hT1]
    rfl

end DiamondKraus

namespace HilbertMB

open HilbertStrip CMCircuit DiamondKraus

/-! ### Locations of the qubit alphabet -/

namespace SteaneKit

open MemEC MemTower BlockCode

variable {u : Prop}

namespace SSh

instance instFintypeOv : ∀ σ : SSh u, Fintype σ.Ov
  | prep => inferInstanceAs (Fintype Unit)
  | had => inferInstanceAs (Fintype Unit)
  | cx => inferInstanceAs (Fintype Unit)
  | measZ => inferInstanceAs (Fintype F2)
  | measX => inferInstanceAs (Fintype F2)
  | pauli => inferInstanceAs (Fintype Unit)
  | phase => inferInstanceAs (Fintype Unit)
  | inj _ => inferInstanceAs (Fintype Unit)

instance instDecEqOv : ∀ σ : SSh u, DecidableEq σ.Ov
  | prep => inferInstanceAs (DecidableEq Unit)
  | had => inferInstanceAs (DecidableEq Unit)
  | cx => inferInstanceAs (DecidableEq Unit)
  | measZ => inferInstanceAs (DecidableEq F2)
  | measX => inferInstanceAs (DecidableEq F2)
  | pauli => inferInstanceAs (DecidableEq Unit)
  | phase => inferInstanceAs (DecidableEq Unit)
  | inj _ => inferInstanceAs (DecidableEq Unit)

end SSh

/-- A preparation of the state `ψ` of a qubit as an operator on the systems of its location. -/
theorem place1_prep (ψ : F2 → ℂ) (x : F2) :
    place1 (0 : Fin 1) (Matrix.of fun a b => if b = x then ψ a else 0) =
      Matrix.of fun (y y' : Fin 1 → F2) => if y' = (Equiv.funUnique (Fin 1) F2).symm x then ψ (y 0)
        else 0 := by
  ext y y'
  rw [CompiledEC.place1_apply, ite_eq_left fun c hc => absurd (Subsingleton.elim c 0) hc]
  refine if_congr ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩ rfl rfl
  rw [Subsingleton.elim i 0, h]
  rfl

/-- The magic state is normalized. -/
theorem sum_magicAmp : ∑ a, magicAmp a * star (magicAmp a) = 1 := by
  refine (Fin.sum_univ_two (f := fun a : F2 => magicAmp a * star (magicAmp a))).trans ?_
  exact (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)).trans magicAmp_norm

/-- **A channel close to a location has a record of the invisible outcomes close to the ideal one**
(Gottesman, eqs. (15.31), (15.33)): if a channel of a location into its qubits and the visible
outcome is within `q ^ 2 / d` of the ideal location in diamond norm, `d` the dimension of the
qubits, then it has Kraus operators with a record of the outcome within the amplitude `q` of the
ideal ones. -/
theorem exists_recorded (σ : SSh u) (p : σ.P)
    {R : KrausFamily (Fin σ.ar → F2) ((Fin σ.ar → F2) × σ.Ov)} (hR : R.IsTP) {q : ℝ}
    (h : Fintype.card (Fin σ.ar → F2) * IndependentNoise.diamondNorm
      (R.map - (visFamily (SSh.gate σ p) σ.vis).map) ≤ q ^ 2) :
    ∃ T : KrausFamily (Fin σ.ar → F2) ((Fin σ.ar → F2) × σ.O), T.IsTP ∧
      AmpClose T (SSh.gate σ p) q ∧ ∀ v X,
        ∑ a, ∑ o with σ.vis o = v, outcomeOp T a o * X * (outcomeOp T a o)ᴴ =
          ∑ a, outcomeOp R a v * X * (outcomeOp R a v)ᴴ := by
  -- the locations with a visible outcome
  have h1 : ∀ {k O : Type} [Fintype k] [DecidableEq k] [Nonempty k] [Fintype O] [DecidableEq O]
      {J : O → Matrix k k ℂ} {R : KrausFamily k (k × O)}, R.IsTP → Fintype.card k *
        IndependentNoise.diamondNorm (R.map - (visFamily J id).map) ≤ q ^ 2 →
      ∃ T : KrausFamily k (k × O), T.IsTP ∧ AmpClose T J q ∧ ∀ v X,
        ∑ a, ∑ o with id o = v, outcomeOp T a o * X * (outcomeOp T a o)ᴴ =
          ∑ a, outcomeOp R a v * X * (outcomeOp R a v)ᴴ := by
    intro k O _ _ _ _ _ J R hR h
    refine ⟨choiKraus R, choiKraus_isTP hR, ampClose_choiKraus le_rfl h, fun v X => ?_⟩
    rw [← sum_outcomeOp_choiKraus]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_filter]
    exact (sum_ite_eq' univ v _).trans (ite_eq_left (mem_univ _))
  -- the preparations
  have h2 : ∀ {ψ : F2 → ℂ} {J : F2 → Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
      {R : KrausFamily (Fin 1 → F2) ((Fin 1 → F2) × Unit)}, ∑ a, ψ a * star (ψ a) = 1 →
      (∀ x, J x = place1 (0 : Fin 1) (Matrix.of fun a b => if b = x then ψ a else 0)) →
      R.IsTP → Fintype.card (Fin 1 → F2) *
        IndependentNoise.diamondNorm (R.map - (visFamily J fun _ => ()).map) ≤ q ^ 2 →
      ∃ T : KrausFamily (Fin 1 → F2) ((Fin 1 → F2) × F2), T.IsTP ∧ AmpClose T J q ∧
        ∀ (v : Unit) X, ∑ a, ∑ o : F2 with () = v, outcomeOp T a o * X * (outcomeOp T a o)ᴴ =
          ∑ a, outcomeOp R a v * X * (outcomeOp R a v)ᴴ := by
    intro ψ J R hψ hJ hR h
    obtain rfl : J = fun x => Matrix.of fun (y y' : Fin 1 → F2) =>
        if y' = (Equiv.funUnique (Fin 1) F2).symm x then ψ (y 0) else 0 := funext fun x => (hJ
          x).trans (place1_prep ψ x)
    obtain ⟨T, h3, h4, h5⟩ := exists_recorded_of_prep (Ov := Unit) (Equiv.funUnique (Fin 1) F2).symm
      (ψ := fun y : Fin 1 → F2 => ψ (y 0))
      ((Fintype.sum_equiv (Equiv.funUnique (Fin 1) F2).symm.symm _ _ fun _ => rfl).trans hψ) hR
        le_rfl h
    refine ⟨T, h3, h4, fun v X => ?_⟩
    rw [filter_true_of_mem fun _ _ => rfl]
    exact h5 X
  cases σ with
  | prep => exact h2 (ψ := fun a => if a = 0 then 1 else 0) (by simp) (fun x => by
      refine congrArg (place1 (0 : Fin 1)) (Matrix.ext fun a b => ?_)
      have hk := Matrix.single_zero_one_apply
      rw [hk]
      simp only [of_apply]
      by_cases ha : a = 0 <;> by_cases hb : b = x <;> simp [ha, hb]) hR h
  | inj _ => exact h2 (ψ := magicAmp) sum_magicAmp (fun x => rfl) hR h
  | _ => exact h1 hR h

end SteaneKit

/-! ### Channels into the visible outcomes at the locations of a circuit -/

namespace Kit.ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M] {C : ACircuit A n B M Out}

variable (C) in
/-- **Independent noise given by channels into the systems and the visible outcomes**: the outcome
recorded for a visible outcome is the one chosen by the alphabet, which the classical computer
cannot tell from another. -/
def visChans [∀ σ, DecidableEq (A.Ov σ)]
    (R : ∀ i : Fin (n + 2), M → KrausFamily (C.LocY i) (C.LocY i × A.Ov (C.prog.sh i))) : C.Chans :=
  fun i m => recordFamily (A.vis _) (A.rep _) (R i m)

omit [Fintype M] [DecidableEq M] in
theorem visChans_isTP [∀ σ, Fintype (A.Ov σ)] [∀ σ, DecidableEq (A.Ov σ)]
    {R : ∀ i : Fin (n + 2), M → KrausFamily (C.LocY i) (C.LocY i × A.Ov (C.prog.sh i))}
    (hR : ∀ i m, (R i m).IsTP) (i : Fin (n + 2)) (m : M) : (C.visChans R i m).IsTP :=
  recordFamily_isTP (A.vis_rep _) (hR i m)

/-- **The states of a noisy circuit depend on the visible outcomes only**: two families of channels
of the locations with the same operations for every visible outcome give the same states. -/
theorem noisy_state_congr [∀ σ, DecidableEq (A.Ov σ)] {T T' : C.Chans}
    (hT : ∀ i m, (T i m).IsTP) (hT' : ∀ i m, (T' i m).IsTP)
    (h : ∀ i m v X, ∑ a, ∑ o with A.vis _ o = v, outcomeOp (T i m) a o * X *
      (outcomeOp (T i m) a o)ᴴ = ∑ a, ∑ o with A.vis _ o = v, outcomeOp (T' i m) a o * X *
        (outcomeOp (T' i m) a o)ᴴ) :
    ∀ (k : ℕ) (m : M), (noisy T hT).state k m = (noisy T' hT').state k m
  | 0, _ => rfl
  | k + 1, m' => by
    have ih := noisy_state_congr hT hT' h k
    have : ∀ σ, Fintype (A.Ov σ) := fun σ =>
      Fintype.ofSurjective (A.vis σ) fun v => ⟨A.rep σ v, A.vis_rep σ v⟩
    rw [CMCircuit.Realization.state_succ, CMCircuit.Realization.state_succ]
    by_cases hk : k < n + 2
    swap
    · rw [show (noisy T hT).locN k = CKFam.one from dite_eq_right hk,
        show (noisy T' hT').locN k = CKFam.one from dite_eq_right hk, CKFam.step_one,
        CKFam.step_one]
      exact ih m'
    rw [show (noisy T hT).locN k = (noisy T hT).loc ⟨k, hk⟩ from dite_eq_left hk,
      show (noisy T' hT').locN k = (noisy T' hT').loc ⟨k, hk⟩ from dite_eq_left hk]
    set i : Fin (n + 2) := ⟨k, hk⟩
    -- the step as a sum over the visible outcomes
    have h1 : ∀ (S : C.Chans) (hS : ∀ i m, (S i m).IsTP)
        (ρ : M → Matrix ((B → Lb) × Unit) ((B → Lb) × Unit) ℂ),
        ((noisy S hS).loc i).step ρ m' = ∑ m, ∑ v, if C.prog.upd i m v = m' then
          (∑ p : (S i m).Index × A.O (C.prog.sh i), lift (C.prog.pos i)
            (if A.vis _ p.2 = v then outcomeOp (S i m) p.1 p.2 else 0) *
              (Matrix.of fun x y => ρ m (x, ()) (y, ())) * (lift (C.prog.pos i)
            (if A.vis _ p.2 = v then outcomeOp (S i m) p.1 p.2 else 0))ᴴ) ⊗ₖ
              (1 : Matrix Unit Unit ℂ) else 0 := by
      intro S hS ρ
      refine sum_congr rfl fun m _ => ?_
      have h3 : ∀ L : Matrix (B → Lb) (B → Lb) ℂ, (L ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ρ m *
          (L ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ =
            (L * (Matrix.of fun x y => ρ m (x, ()) (y, ())) * Lᴴ) ⊗ₖ 1 := by
        intro L
        have h4 : ρ m = (Matrix.of fun x y => ρ m (x, ()) (y, ())) ⊗ₖ
            (1 : Matrix Unit Unit ℂ) := by
          ext ⟨x, _⟩ ⟨y, _⟩
          exact (mul_one _).symm
        conv_lhs => rw [h4]
        rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_one]
      calc ∑ p : (S i m).Index × A.O (C.prog.sh i), (if C.prog.upd i m (A.vis _ p.2) = m' then
            (lift (C.prog.pos i) (outcomeOp (S i m) p.1 p.2) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * ρ m *
              (lift (C.prog.pos i) (outcomeOp (S i m) p.1 p.2) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ
            else 0)
          = ∑ p : (S i m).Index × A.O (C.prog.sh i), ∑ v, if C.prog.upd i m v = m' then
              (lift (C.prog.pos i) (if A.vis _ p.2 = v then outcomeOp (S i m) p.1 p.2 else 0) *
                (Matrix.of fun x y => ρ m (x, ()) (y, ())) * (lift (C.prog.pos i)
                  (if A.vis _ p.2 = v then outcomeOp (S i m) p.1 p.2 else 0))ᴴ) ⊗ₖ
                (1 : Matrix Unit Unit ℂ) else 0 := by
            refine sum_congr rfl fun p _ => ?_
            rw [sum_eq_single (A.vis _ p.2) (fun v _ hv => ?_) fun h => absurd (mem_univ _) h,
              h3, ite_eq_left (rfl : A.vis _ p.2 = A.vis _ p.2)]
            rw [ite_eq_right (Ne.symm hv), lift_zero, Matrix.zero_mul, Matrix.zero_mul,
              zero_kronecker, ite_self]
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun v _ => ?_
            split_ifs
            · exact IndependentNoise.sum_kronecker_one _ _
            · exact sum_const_zero
    refine (h1 T hT _).trans (Eq.trans ?_ (h1 T' hT' _).symm)
    refine sum_congr rfl fun m _ => sum_congr rfl fun v _ => ?_
    rw [ih m]
    refine if_congr Iff.rfl (congrArg (· ⊗ₖ (1 : Matrix Unit Unit ℂ)) ?_) rfl
    refine sum_lift_conj _ (fun X => ?_) _
    have h2 : ∀ S : C.Chans, ∑ p : (S i m).Index × A.O (C.prog.sh i),
        (if A.vis _ p.2 = v then outcomeOp (S i m) p.1 p.2 else 0) * X *
          (if A.vis _ p.2 = v then outcomeOp (S i m) p.1 p.2 else 0)ᴴ =
        ∑ a, ∑ o with A.vis _ o = v, outcomeOp (S i m) a o * X *
          (outcomeOp (S i m) a o)ᴴ := by
      intro S
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun o _ => ?_
      split_ifs
      · rfl
      · rw [Matrix.zero_mul, Matrix.zero_mul]
    rw [h2, h2]
    exact h _ _ _ _

variable [DecidableEq Out]

/-- **The outcome distribution of a noisy circuit depends on the visible outcomes only.** -/
theorem noisy_out_congr [∀ σ, DecidableEq (A.Ov σ)] {T T' : C.Chans}
    (hT : ∀ i m, (T i m).IsTP) (hT' : ∀ i m, (T' i m).IsTP)
    (h : ∀ i m v X, ∑ a, ∑ o with A.vis _ o = v, outcomeOp (T i m) a o * X *
      (outcomeOp (T i m) a o)ᴴ = ∑ a, ∑ o with A.vis _ o = v, outcomeOp (T' i m) a o * X *
        (outcomeOp (T' i m) a o)ᴴ) : (noisy T hT).out = (noisy T' hT').out := by
  funext x
  refine sum_congr rfl fun m _ => sum_congr rfl fun y _ => sum_congr rfl fun e _ => ?_
  exact congrArg Complex.re (congrFun (congrFun (noisy_state_congr hT hT' h (n + 2) m) _) _)

variable [Fintype Out] {q ε : ℝ} {τ : Out → ℝ}

/-- **Independent noise given by channels into the systems and the visible outcomes** (Gottesman,
Section 15.8.2 and eq. (15.31)): if every location has Kraus operators with a record of the
outcome that are within the amplitude `q` of the ideal ones and have the operations of the given
channels for every visible outcome, then a bound for all coherent families of the rate `q` holds for
the noisy circuit. -/
theorem CutClose.statDist_visChans [∀ σ, Fintype (A.Ov σ)] [∀ σ, DecidableEq (A.Ov σ)] {k : ℕ}
    (h : CutClose.{0} C k q τ ε) (hk : k ≤ n + 2) (hq : 0 ≤ q)
    {R : ∀ i : Fin (n + 2), M → KrausFamily (C.LocY i) (C.LocY i × A.Ov (C.prog.sh i))}
    (hR : ∀ i m, (R i m).IsTP)
    (hT : ∀ i m, ∃ T : KrausFamily (C.LocY i) (C.LocY i × A.O (C.prog.sh i)), T.IsTP ∧
      DiamondKraus.AmpClose T (A.gate (C.prog.sh i) (C.prog.sel i m)) q ∧ ∀ v X,
        ∑ a, ∑ o with A.vis _ o = v, outcomeOp T a o * X * (outcomeOp T a o)ᴴ =
          ∑ a, outcomeOp (R i m) a v * X * (outcomeOp (R i m) a v)ᴴ) :
    statDist (noisy (C.visChans R) (visChans_isTP hR)).out τ ≤ ε := by
  choose T hT1 hT2 hT3 using hT
  rw [noisy_out_congr (T := C.visChans R) (T' := T) _ hT1 fun i m v X => ?_]
  · exact h.statDist_noisy_of_ampClose hk hq hT1 hT2 hT1 fun _ _ _ _ => rfl
  · rw [hT3]
    exact sum_congr rfl fun a _ => sum_outcomeOp_recordFamily (A.vis_rep _) (R i m) a v
      (fun N => N * X * Nᴴ) (by rw [Matrix.zero_mul, Matrix.zero_mul])

end Kit.ACircuit

end HilbertMB
