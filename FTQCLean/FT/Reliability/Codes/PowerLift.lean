/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Interpolation modulo powers of two

A polynomial whose partial derivatives are multiples of two to the
power n can be interpolated modulo two to the power n + 1 from the
corresponding vanishing criterion in the residue field. The statement
is uniform in the number of variables and the lifts of the points.
-/

open MvPolynomial Finsupp

namespace Reliability.PowerLift

variable {A K σ ι : Type*} [CommRing A]

/-- Divisibility imposed on the formal partial derivatives. -/
def smoothAt (n : ℕ) (F : MvPolynomial σ A) : Prop :=
  ∀ i, C ((2 : A) ^ n) ∣ pderiv i F

private theorem index_coeff {F : MvPolynomial σ A} {n : ℕ} (h : smoothAt n F)
    (m : σ →₀ ℕ) (i : σ) : (2 : A) ^ n ∣ F.coeff m * (m i : A) := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hle : single i 1 ≤ m := single_le_iff.mpr (Nat.pos_of_ne_zero hi)
  have hc := (C_dvd_iff_dvd_coeff _ _).mp (h i) (m - single i 1)
  have he : (m - single i 1 : σ →₀ ℕ) i + 1 = m i := by
    simpa using congrArg (fun u : σ →₀ ℕ ↦ u i) (tsub_add_cancel_of_le hle)
  rw [coeff_pderiv, tsub_add_cancel_of_le hle, ← Nat.cast_succ, Nat.succ_eq_add_one, he] at hc
  exact hc

private theorem cancel_two {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} {a : R} (h : (2 : R) ^ (n + 1) ∣ 2 * a) : (2 : R) ^ n ∣ a := by
  obtain ⟨b, hb⟩ := h
  rw [pow_succ', mul_assoc] at hb
  exact ⟨b, mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) hb⟩

variable [IsDomain A] [CharZero A] [Field K] [CharP K 2]
  (π : A →+* K) (hπ : ∀ a : A, π a = 0 ↔ 2 ∣ a)
include hπ

private theorem index_dvd {a : A} (ha : π a ≠ 0) (n b : ℕ)
    (h : (2 : A) ^ n ∣ a * (b : A)) : 2 ^ n ∣ b := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    have hv : (2 : A) ∣ a * (b : A) := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
    have hz := (hπ _).mpr hv
    rw [map_mul, map_natCast] at hz
    obtain ⟨c, rfl⟩ := (CharP.cast_eq_zero_iff K 2 b).mp ((mul_eq_zero.mp hz).resolve_left ha)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih c (cancel_two h))

/-- The exponents of every surviving monomial are divisible by the prescribed power. -/
theorem multiplicity {F : MvPolynomial σ A} {n : ℕ} (h : smoothAt n F)
    (m : σ →₀ ℕ) (hm : m ∈ (MvPolynomial.map π F).support) :
    ∃ u : σ →₀ ℕ, m = 2 ^ n • u := by
  rw [MvPolynomial.mem_support_iff, coeff_map] at hm
  refine ⟨m.mapRange (· / 2 ^ n) (Nat.zero_div _), ?_⟩
  ext i
  simp only [Finsupp.smul_apply, smul_eq_mul, mapRange_apply]
  exact (Nat.mul_div_cancel' (index_dvd π hπ hm n (m i) (index_coeff h m i))).symm

variable [Finite K] (surj : Function.Surjective π)
include surj

/-- Extract the first power, keeping the degree bound before lifting back to A. -/
theorem first_power {F : MvPolynomial σ A} {n D : ℕ} (h : smoothAt n F)
    (hD : F.totalDegree ≤ D) :
    ∃ G : MvPolynomial σ A, G.totalDegree ≤ D / 2 ^ n ∧ C (2 : A) ∣ F - G ^ 2 ^ n := by
  classical
  let p := MvPolynomial.map π F
  have hp : p.totalDegree ≤ D := by
    rw [totalDegree] at hD ⊢
    exact (Finset.sup_mono (support_map_subset π F)).trans hD
  have hf := Finite.surjective_of_injective (iterateFrobenius K 2 n).injective
  have root : ∀ m ∈ p.support, ∃ U : MvPolynomial σ A, U.totalDegree ≤ D / 2 ^ n ∧
      (MvPolynomial.map π U) ^ 2 ^ n = monomial m (p.coeff m) := by
    intro m hm
    obtain ⟨u, rfl⟩ := multiplicity π hπ h m hm
    obtain ⟨b, hb⟩ := hf (p.coeff (2 ^ n • u))
    obtain ⟨a, rfl⟩ := surj b
    refine ⟨monomial u a, (totalDegree_monomial_le _ _).trans ?_, ?_⟩
    · apply (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide : 0 < 2))).mpr
      have hv := (le_totalDegree hm).trans hp
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)] at hv
      simpa [Finsupp.sum, Finset.sum_mul, mul_comm (2 ^ n : ℕ)] using hv
    · rw [map_monomial, monomial_pow]
      exact congrArg (monomial (2 ^ n • u)) hb
  choose! U hU hcoeff using root
  refine ⟨∑ m ∈ p.support, U m, totalDegree_finsetSum_le hU, ?_⟩
  rw [C_dvd_iff_map_hom_eq_zero π 2 hπ, map_sub, map_pow, map_sum,
    sum_pow_char_pow 2 n, sub_eq_zero]
  exact p.as_sum.trans (Finset.sum_congr rfl fun m hm ↦ (hcoeff m hm).symm)

omit hπ surj [IsDomain A] [CharZero A] [CharP K 2] [Finite K] in
private theorem compatibility (p : MvPolynomial σ A) (v : σ → A) :
    π (eval v p) = eval (π ∘ v) (MvPolynomial.map π p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a i ha => simp [ha]

omit surj [IsDomain A] [CharZero A] [CharP K 2] [Finite K] in
private theorem power_test (n : ℕ) {x : A} (h : 2 ∣ x ^ 2 ^ n) :
    (2 : A) ^ (n + 1) ∣ x ^ 2 ^ n := by
  have hx : (2 : A) ∣ x := by
    have hh := (hπ _).mpr h
    rw [map_pow] at hh
    exact (hπ x).mp (eq_zero_of_pow_eq_zero hh)
  exact (pow_dvd_pow 2 n.lt_two_pow_self).trans (pow_dvd_pow_of_dvd hx _)

omit hπ surj [IsDomain A] [CharZero A] in
private theorem power_derivative (n : ℕ) (G : MvPolynomial σ A) :
    smoothAt n (G ^ 2 ^ n) := by
  intro i
  rw [pderiv_pow, Nat.cast_pow, Nat.cast_ofNat, map_pow, map_ofNat, mul_assoc]
  exact dvd_mul_right _ _

omit hπ surj in
private theorem quotient {n D : ℕ} {F G U : MvPolynomial σ A}
    (hd : smoothAt (n + 1) F) (e : F - G ^ 2 ^ (n + 1) = C 2 * U)
    (hF : F.totalDegree ≤ D) (hG : G.totalDegree ≤ D / 2 ^ (n + 1)) :
    smoothAt n U ∧ U.totalDegree ≤ D := by
  constructor
  · intro i
    have hw := dvd_sub (hd i) (power_derivative (n + 1) G i)
    rw [← map_sub, e, pderiv_C_mul, map_pow, map_ofNat] at hw
    rw [map_pow, map_ofNat]
    exact cancel_two hw
  · have leFG : (F - G ^ 2 ^ (n + 1)).totalDegree ≤ D := by
      apply (totalDegree_sub _ _).trans
      refine max_le hF ((totalDegree_pow G _).trans ?_)
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2))).mp hG
    apply le_trans _ leFG
    apply totalDegree_le_of_support_subset
    intro m hm
    rw [e, MvPolynomial.mem_support_iff, coeff_C_mul]
    exact mul_ne_zero (by norm_num) (MvPolynomial.mem_support_iff.mp hm)

/-- Every ordinary point is given as a tuple in A. In the hypothesis only
the reductions of those tuples and of the reserved point are tested. -/
def detects (D : ℕ) (v : ι → σ → A) (w : σ → A) : Prop :=
  ∀ P : MvPolynomial σ K, P.totalDegree ≤ D →
    (∀ i, eval (π ∘ v i) P = 0) → eval (π ∘ w) P = 0

omit surj [IsDomain A] [CharZero A] [CharP K 2] [Finite K] in
private theorem transfer_one {D : ℕ} {v : ι → σ → A} {w : σ → A}
    (H : detects π D v w) {F : MvPolynomial σ A} (hD : F.totalDegree ≤ D)
    (ord : ∀ i, 2 ∣ eval (v i) F) : 2 ∣ eval w F := by
  have hp : (MvPolynomial.map π F).totalDegree ≤ D := by
    rw [totalDegree] at hD ⊢
    exact (Finset.sup_mono (support_map_subset π F)).trans hD
  rw [← hπ, compatibility]
  exact H _ hp fun i ↦ by rw [← compatibility, hπ]; exact ord i

/-- Interpolation of relations modulo a power of two by divisibility
of the formal partial derivatives. No lift of a curve is used. -/
theorem propagate {D : ℕ} {v : ι → σ → A} {w : σ → A}
    (H : detects π D v w) (n : ℕ) (F : MvPolynomial σ A) (hF : F.totalDegree ≤ D)
    (hd : smoothAt n F) (ord : ∀ i, 2 ^ (n + 1) ∣ eval (v i) F) :
    2 ^ (n + 1) ∣ eval w F := by
  induction n generalizing F with
  | zero =>
    simp only [zero_add, pow_one] at ord ⊢
    exact transfer_one π hπ H hF ord
  | succ n ih =>
    obtain ⟨G, hG, U, hu⟩ := first_power π hπ surj hd hF
    have point (a : σ → A) :
        eval a F - eval a G ^ 2 ^ (n + 1) = 2 * eval a U := by
      simpa using congrArg (eval a) hu
    have h2 := transfer_one π hπ H hF
      (fun i ↦ (dvd_pow_self _ (Nat.succ_ne_zero (n + 1))).trans (ord i))
    have step (a : σ → A) (hh : 2 ∣ eval a F) :
        (2 : A) ^ (n + 1 + 1) ∣ eval a G ^ 2 ^ (n + 1) := by
      apply power_test π hπ
      rw [← sub_sub_cancel (eval a F) (eval a G ^ 2 ^ (n + 1)), point]
      exact dvd_sub hh (dvd_mul_right _ _)
    obtain ⟨hU, dU⟩ := quotient hd hu hF hG
    have hw : (2 : A) ^ (n + 1) ∣ eval w U := by
      apply ih U dU hU
      intro i
      apply cancel_two
      rw [← point]
      exact dvd_sub (ord i) (step _ ((dvd_pow_self _ (Nat.succ_ne_zero (n + 1))).trans (ord i)))
    rw [sub_eq_iff_eq_add.mp (point w)]
    apply dvd_add _ (step w h2)
    rw [pow_succ']
    exact mul_dvd_mul_left _ hw


/-- A weighted relation of powers at ordinary points gives the same
relation at the reserved point. This is the polynomial used for the
individual phase requests at arbitrary level. -/
theorem sum_powers {v : ι → σ → A} {w : σ → A} (n : ℕ)
    (H : detects π (2 ^ n) v w) (s : Finset σ) (z : σ → A)
    (ord : ∀ i, 2 ^ (n + 1) ∣ ∑ a ∈ s, z a * (v i a) ^ 2 ^ n) :
    2 ^ (n + 1) ∣ ∑ a ∈ s, z a * (w a) ^ 2 ^ n := by
  let F : MvPolynomial σ A := ∑ a ∈ s, C (z a) * X a ^ 2 ^ n
  have d : F.totalDegree ≤ 2 ^ n := by
    refine totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul _ _).trans ?_
    simp
  have sm : smoothAt n F := by
    intro i
    dsimp [F]
    rw [map_sum]
    apply Finset.dvd_sum
    intro j _
    rw [pderiv_C_mul]
    exact dvd_mul_of_dvd_right (power_derivative n (X j) i) _
  have g : ∀ i, 2 ^ (n + 1) ∣ eval (v i) F := by simpa [F] using ord
  simpa [F] using propagate π hπ surj H n F d sm g

omit hπ surj [IsDomain A] [CharZero A] [Finite K] in
private theorem cube_sum [Fintype σ] [DecidableEq σ] (P : MvPolynomial σ K)
    (h : P.totalDegree < Fintype.card σ) :
    ∑ x : σ → Bool, eval (fun i ↦ if x i then (1 : K) else 0) P = 0 := by
  classical
  rw [P.as_sum]
  simp only [map_sum, eval_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨i, hi⟩ := exists_degree_lt P 1 (by simpa using h) hm
  let change (x : σ → Bool) := fun j ↦ if j = i then !(x j) else x j
  refine Finset.sum_involution (fun x _ ↦ change x) ?_ ?_ (fun _ _ ↦ Finset.mem_univ _)
    (fun x _ ↦ ?_)
  · intro x _
    have eq : (m.prod fun j k ↦ (if change x j then (1 : K) else 0) ^ k) =
        m.prod fun j k ↦ (if x j then (1 : K) else 0) ^ k := by
      unfold Finsupp.prod
      apply Finset.prod_congr rfl
      intro j hj
      have ne : j ≠ i := fun e ↦ Finsupp.mem_support_iff.mp hj (e.symm ▸ Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ hi))
      simp [change, ne]
    rw [eq, ← two_mul]
    simp [show (2 : K) = 0 by simpa using (CharP.cast_eq_zero K 2)]
  · intro x _ _ eq
    have e := congrFun eq i
    cases hx : x i <;> simp [change, hx] at e
  · funext j
    by_cases hj : j = i <;> simp [change, hj]

omit hπ surj [IsDomain A] [CharZero A] [Finite K] in
/-- A family with a genuinely missing point. Degrees below the dimension
of a binary cube are determined at any vertex by the other vertices. -/
theorem cube [Fintype σ] (d : ℕ) (hd : d < Fintype.card σ) (y : σ → Bool) :
    detects π d
      (fun x : {x : σ → Bool // x ≠ y} ↦ fun i ↦ if x.val i then (1 : A) else 0)
      (fun i ↦ if y i then (1 : A) else 0) := by
  classical
  intro P hP he
  have hs := cube_sum P (lt_of_le_of_lt hP hd)
  rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ _) (fun x _ hx ↦ ?_)] at hs
  · simpa [Function.comp_def, apply_ite π] using hs
  · simpa [Function.comp_def, apply_ite π] using he ⟨x, hx⟩

omit hπ surj in
private theorem int_ker (a : ℤ) :
    (Int.castRingHom (ZMod 2)) a = 0 ↔ 2 ∣ a := by
  change (a : ZMod 2) = 0 ↔ 2 ∣ a
  simpa only [Nat.cast_ofNat] using ZMod.intCast_zmod_eq_zero_iff_dvd a 2

omit hπ surj in
private theorem int_onto : Function.Surjective (Int.castRingHom (ZMod 2)) := by
  intro x
  refine ⟨(x.val : ℤ), ?_⟩
  change ((x.val : ℤ) : ZMod 2) = x
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- At every order, the other vertices of a sufficiently large cube
suffice for detecting a relation at the omitted vertex. -/
theorem cube_propagate [Fintype σ] (n D : ℕ) (hd : D < Fintype.card σ)
    (y : σ → Bool) (F : MvPolynomial σ A) (hF : F.totalDegree ≤ D) (hdF : smoothAt n F)
    (ord : ∀ x : σ → Bool, x ≠ y →
      2 ^ (n + 1) ∣ eval (fun i ↦ if x i then (1 : A) else 0) F) :
    2 ^ (n + 1) ∣ eval (fun i ↦ if y i then (1 : A) else 0) F :=
  propagate π hπ surj (cube π D hd y) n F hF hdF (fun x ↦ ord _ x.property)

omit hπ surj in
/-- Order eight with integer lifts and a quartic polynomial. -/
theorem fourth_cube [Fintype σ] (hd : 4 < Fintype.card σ) (y : σ → Bool)
    (F : MvPolynomial σ ℤ) (hF : F.totalDegree ≤ 4) (hdF : smoothAt 2 F)
    (ord : ∀ x : σ → Bool, x ≠ y → 8 ∣ eval (fun i ↦ if x i then (1 : ℤ) else 0) F) :
    8 ∣ eval (fun i ↦ if y i then (1 : ℤ) else 0) F := by
  have H := cube_propagate (K := ZMod 2) (π := Int.castRingHom (ZMod 2)) (hπ := int_ker)
    (surj := int_onto) 2 4 hd y F hF hdF
  rw [show (2 : ℤ) ^ (2 + 1 : ℕ) = 8 by decide] at H
  exact H ord

end Reliability.PowerLift
