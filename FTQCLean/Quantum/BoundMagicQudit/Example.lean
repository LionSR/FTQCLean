/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Clifford
import FTQCLean.Quantum.BoundMagic.Clifford

/-!
# A Wigner-negative state in the qudit set `B_1`

Test file.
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
      rw [weyl_apply, ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (by rw [h, add_sub_cancel_right])),
        zero_mul]
    · simp
  · intro b _ hb
    rw [conjTranspose_apply, weyl_apply,
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (by rw [h, add_sub_cancel_right])), star_zero,
      mul_zero]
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

end BoundMagicQudit
