/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Clifford
import FTQCLean.Quantum.BoundMagic.Clifford

/-!
# A Wigner-negative state in the qudit set `B_1`

The example of arXiv:2611.41046 (Section 4), for one qudit of odd dimension `d ≥ 5`. The Weyl
channel `λ` with error rates `p(0, b) = (1 + cos(2πb/d))/(2d)`, `p(±1, b) = 1/(4d)` acts in the
computational basis as

  `λ(M)_{xy} = P(x - y) M_{xy} + [x = y] (M_{x-1,x-1} + M_{x+1,x+1}) / 4`,

with `P(0) = 1/2`, `P(±1) = 1/4` and `P = 0` otherwise (`weylChannel_lam`). Its composition with
the transposition has the Kraus operators `½|z⟩⟨z|` (twice) and `½(|z⟩⟨z+1| + |z+1⟩⟨z|)`, so `λ`
is a PPT Weyl channel (`isPPTWeyl_lam`). Applied to `|g⟩⟨g|`, `g = (|r⟩ - |r+1⟩)/√2` with
`r = (d-1)/2`, it gives a state `σ ∈ B_1` with `W_σ(0) = -1/(4d)` (`wigner_sigma`).

The paper then twirls `σ`; that step is not needed for the negativity, and is not formalised.

## Main statements

* `BoundMagicQudit.isPPTWeyl_lam`: `λ` is a PPT Weyl channel whenever `2 ≠ 0` in `ZMod d`.
* `BoundMagicQudit.wigner_sigma`: `W_σ(0) = -1/(4d)`.
* `BoundMagicQudit.exists_wigner_neg_mem_boundSet`: for odd `d ≥ 5`, `B_1` contains a state with
  negative Wigner function.

## Not proved here

That the states of `B_n` are undistillable by stabilizer operations (the closure of `B_n` under
stabilizer operations and the fact that its pure states are stabilizer states); together with
this file that would give the counterexample to the converse of Veitch–Ferrie–Gross–Emerson.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagicQudit

variable {d : ℕ} [NeZero d]

/-- The conjugation of a matrix by a Weyl operator, entrywise. -/
theorem weyl_conj_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Lab d ι) (M : Op d ι)
    (t s : ι → ZMod d) :
    (weyl v * M * (weyl v)ᴴ) t s = chi (v.2 ⬝ᵥ (t - s)) * M (t - v.1) (s - v.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s - v.1)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (t - v.1)]
    · simp only [weyl_apply, conjTranspose_apply, sub_add_cancel, ite_true, star_chi]
      rw [mul_comm (chi _) (M _ _), mul_assoc, ← chi_add, mul_comm]
      congr 2
      simp only [dotProduct_sub]
      ring
    · intro b _ hb
      rw [weyl_apply, ite_eq_right_of_eq_false _ _
        (eq_false fun h => hb (by rw [h, add_sub_cancel_right])), zero_mul]
    · simp
  · intro b _ hb
    rw [conjTranspose_apply, weyl_apply,
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (by rw [h, add_sub_cancel_right])),
      star_zero, mul_zero]
  · simp


/-- The character sum `∑_b χ(b c) = d [c = 0]`. -/
theorem sum_chi_mul (c : ZMod d) : ∑ b : ZMod d, chi (b * c) = if c = 0 then (d : ℂ) else 0 := by
  have := AddChar.sum_mulShift (ψ := ZMod.stdAddChar) c (ZMod.isPrimitive_stdAddChar d)
  simpa [chi, ZMod.card] using this

/-! ### One qudit -/

/-- The computational-basis label `x` of one qudit. -/
def k (x : ZMod d) : Unit → ZMod d := fun _ => x

omit [NeZero d] in
@[simp] theorem k_apply (x : ZMod d) (u : Unit) : k x u = x := rfl

omit [NeZero d] in
@[simp] theorem k_inj {x y : ZMod d} : k x = k y ↔ x = y :=
  ⟨fun h => congrFun h (), fun h => h ▸ rfl⟩

omit [NeZero d] in
theorem k_sub (x y : ZMod d) : k x - k y = k (x - y) := rfl

omit [NeZero d] in
theorem eq_k (s : Unit → ZMod d) : s = k (s ()) := funext fun _ => rfl

theorem sum_k {M : Type*} [AddCommMonoid M] (f : (Unit → ZMod d) → M) :
    ∑ s, f s = ∑ x, f (k x) :=
  Fintype.sum_equiv (Equiv.funUnique Unit (ZMod d)) _ _ fun _ => rfl

omit [NeZero d] in
theorem ext_k {A B : Op d Unit} (h : ∀ x y, A (k x) (k y) = B (k x) (k y)) : A = B := by
  ext s t; rw [eq_k s, eq_k t]; exact h _ _

theorem sum_lab {M : Type*} [AddCommMonoid M] (f : Lab d Unit → M) :
    ∑ v, f v = ∑ a, ∑ b, f (k a, k b) := by
  rw [Fintype.sum_prod_type, sum_k]
  exact Finset.sum_congr rfl fun a _ => sum_k _

/-! ### The channel -/

/-- The error rates of the PPT Weyl channel of arXiv:2611.41046 (Section 4): `p(0,b) =
(1 + cos(2π b/d))/(2d)`, `p(±1,b) = 1/(4d)`, and `p = 0` otherwise. -/
noncomputable def lam (v : Lab d Unit) : ℝ :=
  if v.1 () = 0 then (1 + (chi (v.2 ())).re) / (2 * d)
  else if v.1 () = 1 ∨ v.1 () = -1 then 1 / (4 * d) else 0

/-- The Fourier transform of `p(0, ·)`. -/
noncomputable def P (c : ZMod d) : ℂ :=
  (if c = 0 then 1 / 2 else 0) + (if c + 1 = 0 then 1 / 4 else 0) +
    (if c - 1 = 0 then 1 / 4 else 0)

theorem re_chi (b : ZMod d) : ((chi b).re : ℂ) = (chi b + chi (-b)) / 2 := by
  rw [Complex.re_eq_add_conj, ← star_chi]; rfl

theorem sum_lam_zero (c : ZMod d) :
    ∑ b : ZMod d, ((1 + (chi b).re) / (2 * d) : ℝ) * chi (b * c) = P c := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have e : ∀ b : ZMod d, (((1 + (chi b).re) / (2 * d) : ℝ) : ℂ) * chi (b * c) =
      (1 / (2 * d)) * chi (b * c) + (1 / (4 * d)) * chi (b * (c + 1)) +
        (1 / (4 * d)) * chi (b * (c - 1)) := by
    intro b
    have h1 : chi (b * (c + 1)) = chi (b * c) * chi b := by rw [mul_add, mul_one, chi_add]
    have h2 : chi (b * (c - 1)) = chi (b * c) * chi (-b) := by
      rw [show b * (c - 1) = b * c + -b by ring, chi_add]
    push_cast
    rw [re_chi, h1, h2]
    field_simp
    ring
  simp_rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_chi_mul, P]
  split_ifs <;> field_simp <;> ring

omit [NeZero d] in
theorem one_ne_zero_of_two (h2 : (2 : ZMod d) ≠ 0) : (1 : ZMod d) ≠ 0 := fun h =>
  h2 (by rw [show (2 : ZMod d) = 1 + 1 by norm_num, h, add_zero])

omit [NeZero d] in
theorem one_ne_neg_one_of_two (h2 : (2 : ZMod d) ≠ 0) : (1 : ZMod d) ≠ -1 := fun h =>
  h2 (by rw [show (2 : ZMod d) = 1 + 1 by norm_num]; nth_rw 2 [h]; rw [add_neg_cancel])

theorem sum_lam (h2 : (2 : ZMod d) ≠ 0) (a c : ZMod d) :
    ∑ b : ZMod d, (lam (k a, k b) : ℂ) * chi (b * c) =
      (if a = 0 then P c else 0) + (if a = 1 then (if c = 0 then 1 / 4 else 0) else 0) +
        (if a = -1 then (if c = 0 then 1 / 4 else 0) else 0) := by
  have h1 := one_ne_zero_of_two h2
  have h1' := one_ne_neg_one_of_two h2
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hq : ∑ b : ZMod d, ((1 / (4 * d) : ℝ) : ℂ) * chi (b * c) =
      if c = 0 then 1 / 4 else 0 := by
    rw [← Finset.mul_sum, sum_chi_mul]
    split_ifs
    · push_cast; field_simp
    · simp
  by_cases ha0 : a = 0
  · subst ha0
    have hl : ∀ b : ZMod d, lam (k 0, k b) = (1 + (chi b).re) / (2 * d) := fun b => by simp [lam]
    simp_rw [hl, sum_lam_zero]
    simp [Ne.symm h1, (by simpa [eq_comm] using h1 : (0 : ZMod d) ≠ -1)]
  · by_cases ha1 : a = 1
    · subst ha1
      have hl : ∀ b : ZMod d, lam (k 1, k b) = 1 / (4 * d) := fun b => by simp [lam, h1]
      simp_rw [hl, hq]
      simp [h1', h1]
    · by_cases ha2 : a = -1
      · subst ha2
        have hl : ∀ b : ZMod d, lam (k (-1), k b) = 1 / (4 * d) := fun b => by simp [lam, h1]
        simp_rw [hl, hq]
        simp [Ne.symm h1', h1]
      · simp [lam, ha0, ha1, ha2]

/-- **The channel in the computational basis**: `E(M)_{xy} = P(x - y) M_{xy} +
[x = y] (M_{x-1,x-1} + M_{x+1,x+1}) / 4`. -/
theorem weylChannel_lam (h2 : (2 : ZMod d) ≠ 0) (M : Op d Unit) (x y : ZMod d) :
    weylChannel lam M (k x) (k y) = P (x - y) * M (k x) (k y) +
      if x = y then (M (k (x - 1)) (k (x - 1)) + M (k (x + 1)) (k (x + 1))) / 4 else 0 := by
  have e : ∀ a b : ZMod d, ((lam (k a, k b) : ℂ) • (weyl (k a, k b) * M * (weyl (k a, k b))ᴴ))
      (k x) (k y) = (lam (k a, k b) : ℂ) * chi (b * (x - y)) * M (k (x - a)) (k (y - a)) := by
    intro a b
    rw [Matrix.smul_apply, weyl_conj_apply, k_sub, k_sub, smul_eq_mul, mul_assoc]
    congr 2
    simp [dotProduct, k]
  simp only [weylChannel, Matrix.sum_apply]
  rw [sum_lab]
  simp only [e, ← Finset.sum_mul, sum_lam h2, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero, sub_neg_eq_add, sub_eq_zero]
  split_ifs with hxy
  · subst hxy; ring
  · ring

/-- The Kraus operators of `T ∘ E`: `½|z⟩⟨z|` twice and `½(|z⟩⟨z+1| + |z+1⟩⟨z|)`. -/
noncomputable def kraus (r : Fin 3 × ZMod d) : Op d Unit :=
  if r.1 = 2 then single (k r.2) (k (r.2 + 1)) (1 / 2) + single (k (r.2 + 1)) (k r.2) (1 / 2)
  else single (k r.2) (k r.2) (1 / 2)

theorem transpose_weylChannel_lam (h2 : (2 : ZMod d) ≠ 0) (M : Op d Unit) :
    (weylChannel lam M)ᵀ = ∑ r, kraus r * M * (kraus r)ᴴ := by
  apply ext_k
  intro x y
  rw [transpose_apply, weylChannel_lam h2, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [kraus, Fin.reduceEq, ite_false, ite_true, conjTranspose_add, conjTranspose_single,
    add_mul, mul_add, single_mul_mul_single, Matrix.sum_apply, Matrix.add_apply, single_apply,
    k_inj, ite_and, Finset.sum_add_distrib, ← eq_sub_iff_add_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_add_cancel]
  have h1 := one_ne_zero_of_two h2
  have ha : x ≠ x + 1 := fun h => h1 (by linear_combination -h)
  have hb : x ≠ x - 1 := fun h => h1 (by linear_combination h)
  have hc : x + 1 ≠ x - 1 := fun h => h2 (by linear_combination h)
  have hP : P (y - x) = (if y = x then 1 / 2 else 0) + (if y = x - 1 then 1 / 4 else 0) +
      (if y = x + 1 then 1 / 4 else 0) := by
    simp only [P, sub_eq_zero, show ∀ z, y - x + 1 = z ↔ y = z + x - 1 from fun z => by
      constructor <;> intro h <;> linear_combination h,
      show y - x - 1 = 0 ↔ y = x + 1 from by constructor <;> intro h <;> linear_combination h]
    simp
  rw [hP]
  by_cases e0 : y = x
  · subst e0; simp [ha, hb, Ne.symm hb]; ring
  by_cases e1 : y = x + 1
  · subst e1
    simp [ha, hc, Ne.symm ha, h1, Ne.symm hc]
    ring
  by_cases e2 : y = x - 1
  · subst e2
    have : x ≠ x - 1 - 1 := fun h => h2 (by linear_combination h)
    simp [hb, Ne.symm hc, Ne.symm hb, this]
    ring
  have e3 : x ≠ y - 1 := fun h => e1 (by linear_combination -h)
  have e4 : x - 1 ≠ y := fun h => e2 (by linear_combination -h)
  simp [e0, e1, e2, e3, e4, Ne.symm e0]

theorem norm_chi (b : ZMod d) : ‖chi b‖ = 1 := by
  simp [chi, ZMod.stdAddChar_apply]

theorem lam_nonneg (v : Lab d Unit) : 0 ≤ lam v := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  unfold lam
  split_ifs
  · have := (abs_le.1 ((Complex.abs_re_le_norm (chi (v.2 ()))).trans (norm_chi _).le)).1
    exact div_nonneg (by linarith) (by positivity)
  · positivity
  · exact le_rfl

/-- **The channel `λ` is a PPT Weyl channel** (arXiv:2611.41046, Section 4), for every `d`
with `2 ≠ 0` in `ZMod d`. -/
theorem isPPTWeyl_lam (h2 : (2 : ZMod d) ≠ 0) : IsPPTWeyl (lam (d := d)) where
  nonneg := lam_nonneg
  sum_eq_one := by
    have h1 := one_ne_zero_of_two h2
    have h1' := one_ne_neg_one_of_two h2
    have e := fun a : ZMod d => sum_lam h2 a 0
    simp only [mul_zero, chi_zero, mul_one] at e
    apply Complex.ofReal_injective
    rw [sum_lab]
    push_cast
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, P]
    simp [h1]
    norm_num
  ppt := BoundMagic.IsKraus.of_fintype kraus (transpose_weylChannel_lam h2)

/-! ### The discrete Wigner function -/

section Wigner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The parity operator `A_0 |s⟩ = |-s⟩`. -/
def parity : Op d ι := Matrix.of fun t s => if t = -s then 1 else 0

/-- The phase-point operators `A_u = W_u A_0 W_u†` of Gross's discrete Wigner function
(Gross, J. Math. Phys. 47, 122107 (2006); arXiv:2611.41046, eq. (2)). -/
noncomputable def phasePoint (u : Lab d ι) : Op d ι := weyl u * parity * (weyl u)ᴴ

/-- The discrete Wigner function `W_ρ(u) = Tr(A_u ρ) / d^n`. -/
noncomputable def wigner (ρ : Op d ι) (u : Lab d ι) : ℂ :=
  (phasePoint u * ρ).trace / (d : ℂ) ^ Fintype.card ι

omit [DecidableEq ι] in
theorem weyl_zero : weyl (0 : Lab d ι) = 1 := by
  ext t s
  simp [weyl_apply, Matrix.one_apply]

theorem wigner_zero (ρ : Op d ι) :
    wigner ρ 0 = (∑ s, ρ (-s) s) / (d : ℂ) ^ Fintype.card ι := by
  rw [wigner, phasePoint, weyl_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single (-t)]
  · simp [parity]
  · intro b _ hb
    have : t ≠ -b := fun h => hb (by rw [h, neg_neg])
    simp [parity, this]
  · simp

end Wigner

/-! ### The Wigner-negative state -/

/-- The unnormalised vector `|r⟩ - |r+1⟩`. -/
def gvec (r : ZMod d) : (Unit → ZMod d) → ℂ := Pi.single (k r) 1 - Pi.single (k (r + 1)) 1

/-- The input state `|g⟩⟨g|` with `g = (|r⟩ - |r+1⟩)/√2`. -/
noncomputable def omega (r : ZMod d) : Op d Unit := (1 / 2 : ℂ) • vecMulVec (gvec r) (star (gvec r))

/-- The state `σ = λ(|g⟩⟨g|)` of arXiv:2611.41046, Section 4. -/
noncomputable def sigma (r : ZMod d) : Op d Unit := weylChannel lam (omega r)

omit [NeZero d] in
theorem omega_apply (r a b : ZMod d) : omega r (k a) (k b) =
    1 / 2 * (((if a = r then 1 else 0) - if a = r + 1 then 1 else 0) *
      ((if b = r then 1 else 0) - if b = r + 1 then 1 else 0)) := by
  simp [omega, gvec, vecMulVec_apply, Pi.single_apply, eq_comm]

theorem isState_omega (h1 : (1 : ZMod d) ≠ 0) (r : ZMod d) : IsState (omega r) := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num [Complex.le_def]), ?_⟩
  have hr : r ≠ r + 1 := fun h => h1 (by linear_combination -h)
  rw [Matrix.trace, sum_k]
  simp only [diag_apply, omega_apply]
  simp [mul_sub, hr, Ne.symm hr, Finset.sum_sub_distrib]
  norm_num

/-- `σ ∈ B_1`. -/
theorem sigma_mem_pptOutputs (h2 : (2 : ZMod d) ≠ 0) (r : ZMod d) :
    sigma r ∈ pptOutputs d Unit :=
  ⟨lam, omega r, isPPTWeyl_lam h2, isState_omega (one_ne_zero_of_two h2) r, rfl⟩

omit [NeZero d] in
theorem P_one (h2 : (2 : ZMod d) ≠ 0) : P (1 : ZMod d) = 1 / 4 := by
  have h1 := one_ne_zero_of_two h2
  simp [P, h1, show (1 : ZMod d) + 1 = 2 by norm_num, h2]

omit [NeZero d] in
theorem P_neg_one (h2 : (2 : ZMod d) ≠ 0) : P (-1 : ZMod d) = 1 / 4 := by
  have h1 := one_ne_zero_of_two h2
  have : (-1 : ZMod d) - 1 ≠ 0 := fun h => h2 (by linear_combination -h)
  simp [P, h1, this]

/-- The anti-diagonal of `σ`. -/
theorem sigma_neg_apply {r : ZMod d} (hr : 2 * r + 1 = 0) (h3 : (3 : ZMod d) ≠ 0) (x : ZMod d) :
    sigma r (k (-x)) (k x) =
      (if x = r then -1 / 8 else 0) + (if x = r + 1 then -1 / 8 else 0) := by
  have h1 : (1 : ZMod d) ≠ 0 := fun h => h3 (by linear_combination 3 * h)
  have h2 : (2 : ZMod d) ≠ 0 := fun h => h1 (by linear_combination hr - r * h)
  have hneg : -r = r + 1 := by linear_combination -hr
  have hrr : r + 1 ≠ r := fun h => h1 (by linear_combination h)
  rw [sigma, weylChannel_lam h2]
  simp only [omega_apply]
  by_cases hx : x = r
  · subst hx
    rw [hneg, show x + 1 - x = 1 by ring, P_one h2]
    simp [hrr, h1]
    norm_num
  by_cases hx' : x = r + 1
  · subst hx'
    rw [show -(r + 1) = r by linear_combination -hr, show r - (r + 1) = -1 by ring, P_neg_one h2]
    simp [hrr, h1]
    norm_num
  by_cases h0 : x = 0
  · subst h0
    have a1 : (0 : ZMod d) ≠ r := fun h => h1 (by linear_combination hr + 2 * h)
    have a2 : (0 : ZMod d) ≠ r + 1 := fun h => h1 (by linear_combination -hr - 2 * h)
    have a3 : (-1 : ZMod d) ≠ r := fun h => h1 (by linear_combination -hr - 2 * h)
    have a4 : (-1 : ZMod d) ≠ r + 1 := fun h => h3 (by linear_combination -hr - 2 * h)
    have a5 : (1 : ZMod d) ≠ r := fun h => h3 (by linear_combination hr + 2 * h)
    have a6 : (1 : ZMod d) ≠ r + 1 := fun h => h1 (by linear_combination hr + 2 * h)
    simp [a1, a2, a3, a4, a5, a6]
  have b1 : -x ≠ x := fun h => h0 (by linear_combination r * h + x * hr)
  have b2 : -x ≠ r := fun h => hx' (by linear_combination -h + hneg)
  have b3 : -x ≠ r + 1 := fun h => hx (by linear_combination -h + hneg)
  simp [b1, b2, b3, hx, hx']

/-- **The Wigner function of `σ` is negative at the origin**: `W_σ(0) = -1/(4d)`
(arXiv:2611.41046, Section 4), for every `r` with `2r + 1 = 0` in `ZMod d` and `3 ≠ 0`. -/
theorem wigner_sigma {r : ZMod d} (hr : 2 * r + 1 = 0) (h3 : (3 : ZMod d) ≠ 0) :
    wigner (sigma r) 0 = -1 / (4 * d) := by
  have h1 : (1 : ZMod d) ≠ 0 := fun h => h3 (by linear_combination 3 * h)
  have hrr : r ≠ r + 1 := fun h => h1 (by linear_combination -h)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [wigner_zero, sum_k]
  simp only [Fintype.card_unit, pow_one]
  have e : ∀ x : ZMod d, sigma r (-k x) (k x) = sigma r (k (-x)) (k x) := fun _ => rfl
  simp only [e, sigma_neg_apply hr h3, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  field_simp
  norm_num

/-- The output of a PPT Weyl channel on a state is a state. -/
theorem IsState.weylChannel {ι : Type*} [Fintype ι] [DecidableEq ι] {p : Lab d ι → ℝ}
    (hp : IsPPTWeyl p) {ω : Op d ι} (hω : IsState ω) : IsState (weylChannel p ω) :=
  ⟨posSemidef_sum _ fun v _ => (hω.1.mul_mul_conjTranspose_same (weyl v)).smul
      (Complex.zero_le_real.2 (hp.nonneg v)),
    by rw [trace_weylChannel, hp.sum_eq_one, hω.2]; simp⟩

/-- **A Wigner-negative state in `B_1`** (arXiv:2611.41046, Section 4): for every odd `d ≥ 5`
there is a single-qudit state in the set `B_1` (the convex hull of the outputs of PPT Weyl
channels) whose discrete Wigner function is negative at the origin, `W_σ(0) = -1/(4d)`. -/
theorem exists_wigner_neg_mem_boundSet (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ ∈ boundSet d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) := by
  obtain ⟨m, rfl⟩ := hodd
  have hr : 2 * (m : ZMod (2 * m + 1)) + 1 = 0 := by
    have := ZMod.natCast_self (2 * m + 1)
    push_cast at this
    exact this
  have h3 : (3 : ZMod (2 * m + 1)) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod (2 * m + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h1 : (1 : ZMod (2 * m + 1)) ≠ 0 := fun h => h3 (by linear_combination 3 * h)
  have h2 : (2 : ZMod (2 * m + 1)) ≠ 0 := fun h =>
    h1 (by linear_combination hr - (m : ZMod (2 * m + 1)) * h)
  exact ⟨sigma (m : ZMod (2 * m + 1)), subset_boundSet (sigma_mem_pptOutputs h2 _),
    (isState_omega h1 _).weylChannel (isPPTWeyl_lam h2), wigner_sigma hr h3⟩

end BoundMagicQudit
