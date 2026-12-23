/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Preparation
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialCSS

/-!
# The parity ancilla for polynomial-code syndrome extraction

The coordinate Fourier layer sends the normalized repetition cat to the
normalized uniform ket of the zero-sum code. A phase fault at a specified
cat output wire shifts the entire Fourier output onto one nonzero-sum
fiber. A complete computational read of this output is a destructive
diagnostic of that fault model.
-/

open Matrix ManyBody QuantumCircuit

namespace FTQCLean.AharonovBenOr.Cat

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

/-- Total coordinate sum, used as a classical parity readout. -/
def parity : Word I p →+ ZMod p where
  toFun x := ∑ s, x s
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

def parityCode : AddSubgroup (Word I p) := (parity p).ker

omit [DecidableEq I] in
@[simp] theorem mem_parityCode (x : Word I p) :
    x ∈ parityCode p ↔ parity p x = 0 := Iff.rfl

omit [DecidableEq I] in
private def parityFree : parityCode (I := I) p ≃ (I → ZMod p) where
  toFun x i := x.val (some i)
  invFun w := ⟨fun s => s.elim (-∑ i, w i) w, by simp [parity, Fintype.sum_option]⟩
  left_inv x := by
    apply Subtype.ext
    funext s
    cases s with
    | none =>
      have h : parity p x.val = 0 := x.prop
      let total := Finset.sum (M := ZMod p) Finset.univ (fun i : I => x.val (some i))
      have he : x.val none + total = 0 := by
        simpa only [parity, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Fintype.sum_option (M := ZMod p), total] using h
      change -total = x.val none
      exact (eq_neg_of_add_eq_zero_left he).symm
    | some i => rfl
  right_inv _ := rfl

omit [DecidableEq I] in
theorem parityCode_card :
    Nat.card (parityCode (I := I) p) = p ^ Fintype.card I := by
  classical
  rw [Nat.card_congr (parityFree (I := I) p), Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- The second physical Fourier layer, applied at every cat output wire. -/
noncomputable def parityFourier : UnitaryCircuit (geometry I) (System I p) :=
  UnitaryCircuit.onsite (fun _ => weightedFourier p 1) fun _ => weightedFourier_unitary p 1

theorem parityFourier_entry (x y : Word I p) :
    (parityFourier p).op y x =
      amplitude p ^ (Fintype.card I + 1) *
        QuditPauli.phaseChar p (∑ s, y s * x s) := by
  rw [parityFourier, UnitaryCircuit.op_onsite, piKronecker_apply]
  simp only [weightedFourier_apply, Units.val_one, one_mul, amplitude, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_option, AddChar.map_sum_eq_prod]

private def constant (a : ZMod p) : Word I p := fun _ => a

private theorem catSupport (x : Word I p) :
    onSupport p Finset.univ x ↔ x = constant p (x none) := by
  simp only [onSupport, Finset.mem_univ, ite_true]
  constructor
  · intro h
    funext s
    cases s with
    | none => rfl
    | some i => exact h i
  · intro h i
    exact congrFun h (some i)

/-- A phase at any cat output wire acts on a constant word by the same
character of its root value. The location remains explicit. -/
noncomputable def shiftedCat (s : Site I) (z : ZMod p) (x : Word I p) : ℂ :=
  QuditPauli.phaseChar p (z * x s) * catKet p x

private theorem shiftedCat_sum (s : Site I) (z : ZMod p) (x : Word I p) :
    shiftedCat p s z x =
      ∑ a : ZMod p, if x = constant p a then
        QuditPauli.phaseChar p (z * a) * amplitude p else 0 := by
  have cond (a : ZMod p) : x = constant p a ↔ x = constant p (x none) ∧ a = x none := by
    constructor
    · intro h
      have hx : x none = a := congrFun h none
      exact ⟨by rw [hx]; exact h, hx.symm⟩
    · rintro ⟨h, rfl⟩
      exact h
  by_cases hx : x = constant p (x none)
  · have hs : x s = x none := congrFun hx s
    have entry (a : ZMod p) : (x = constant p a) ↔ a = x none :=
      (cond a).trans (and_iff_right hx)
    simp only [shiftedCat, catKet, partialCat, catSupport, hs, entry,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have he (a : ZMod p) : ¬ x = constant p a := fun h => hx ((cond a).mp h).1
    simp only [shiftedCat, catKet, partialCat, catSupport, ite_eq_right hx, mul_zero,
      ite_eq_right (he _), Finset.sum_const_zero]

private theorem amplitude_sq_mul :
    amplitude p ^ 2 * (p : ℂ) = 1 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h : amplitude p ^ 2 = (p : ℂ)⁻¹ := by
    rw [amplitude, pow_two, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  rw [h, inv_mul_cancel₀ hp]

/-- Exact amplitudes before any record selection. A phase of exponent
`z` at one physical cat output site makes the parity equal to `-z`. -/
theorem fourier_shiftedCat (s : Site I) (z : ZMod p) (y : Word I p) :
    ((parityFourier p).op *ᵥ shiftedCat p s z) y =
      if parity p y = -z then amplitude p ^ Fintype.card I else 0 := by
  classical
  rw [mulVec, dotProduct]
  simp only [shiftedCat_sum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have entry (a : ZMod p) :
      (parityFourier p).op y (constant p a) *
        (QuditPauli.phaseChar p (z * a) * amplitude p) =
      (amplitude p ^ (Fintype.card I + 1) * amplitude p) *
        QuditPauli.phaseChar p (a * (parity p y + z)) := by
    rw [parityFourier_entry]
    have hsum : (Finset.sum (M := ZMod p) Finset.univ (fun s : Site I =>
        y s * constant p a s)) = parity p y * a := by
      exact (Finset.sum_mul (R := ZMod p) _ y a).symm
    rw [hsum]
    have hchar : QuditPauli.phaseChar p (parity p y * a) *
        QuditPauli.phaseChar p (z * a) = QuditPauli.phaseChar p (a * (parity p y + z)) := by
      rw [← AddChar.map_add_eq_mul, ← add_mul, mul_comm]
    rw [← hchar]
    ring
  simp only [entry, ← Finset.mul_sum]
  rw [AddChar.sum_mulShift _ (QuditPauli.isPrimitive_phaseChar p), ZMod.card]
  simp only [add_eq_zero_iff_eq_neg]
  split_ifs
  · rw [pow_succ, mul_assoc (amplitude p ^ Fintype.card I), ← pow_two,
      mul_assoc, amplitude_sq_mul, mul_one]
  · rw [Nat.cast_zero, mul_zero]

theorem shiftedCat_zero (s : Site I) : shiftedCat p s 0 = catKet p := by
  funext x
  simp [shiftedCat]

omit [DecidableEq I] in
private theorem parityAmplitude :
    syndromeAmplitude (parityCode (I := I) p) = amplitude p ^ Fintype.card I := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hs (n : ℕ) : Real.sqrt ((p : ℝ) ^ n) = (Real.sqrt p) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hp _), ih, pow_succ]
  rw [syndromeAmplitude, parityCode_card, Nat.cast_pow, hs, amplitude,
    Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]

/-- The exact target used by the existing coherent syndrome instrument. -/
theorem fourier_catKet :
    (parityFourier (I := I) p).op *ᵥ catKet p = syndromeTarget (parityCode p) := by
  funext y
  rw [← shiftedCat_zero p (none : Site I), fourier_shiftedCat, neg_zero]
  simp only [syndromeTarget, mem_parityCode, parityAmplitude]

/-- The physical zero-sum ancilla preparation before the ancilla is used. -/
noncomputable abbrev parityPreparation (js : List I) :
    Circuit (geometry I) KrausGate (EmptySystem I) (System I p) :=
  (preparation p js).comp (parityFourier p).toCircuit

theorem parityFourier_kraus (q : (parityFourier (I := I) p).toCircuit.Index) :
    (parityFourier p).toCircuit.kraus KrausGate.ev q = (parityFourier p).op := by
  rw [UnitaryCircuit.kraus_eq_smul_op]
  change star (1 : ℂ) • _ = _
  rw [star_one, one_smul]

theorem parityPreparation_kraus (js : List I) (hn : js.Nodup) (hall : ∀ i, i ∈ js)
    (q : (parityPreparation p js).Index) (x : Word I p) (u : Config (EmptySystem I)) :
    (parityPreparation p js).kraus KrausGate.ev q x u = syndromeTarget (parityCode p) x := by
  rw [Circuit.kraus_comp, parityFourier_kraus, Matrix.mul_apply]
  simp only [preparation_kraus p js hn hall]
  exact congrFun (fourier_catKet (I := I) p) x

end FTQCLean.AharonovBenOr.Cat
