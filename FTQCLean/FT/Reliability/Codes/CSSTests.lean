/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Assumptions.DephasingStorageCliffordExtra
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A comparison of two binary Fourier tests

The transform used here has no normalization. The tests may have different
parameters. Short words contribute a sum of discrepancies. On the long
words at the upper end one needs only a bound on a weighted sum.
-/

open DephasingStorageClifford Finset

namespace Reliability.CSSTests

abbrev Word (n : ℕ) := Fin n → ZMod 2
abbrev Mass (n : ℕ) := Word n → ℝ

variable {n : ℕ}

/-- Counting measure on the binary cube. -/
def pair (f g : Mass n) : ℝ := ∑ x, f x * g x

theorem adjoint (f g : Mass n) : pair (hat f) g = pair f (hat g) := by
  unfold pair hat
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by
    unfold walsh
    rw [binDot_comm y x]
    ring

theorem inversion (f : Mass n) (x : Word n) : hat (hat f) x = 2 ^ n * f x := by
  unfold hat
  simp only [sum_mul]
  rw [sum_comm]
  have term (y : Word n) : (∑ z, f y * walsh z y * walsh x z) =
      if y = x then 2 ^ n * f x else 0 := by
    have same : y + x = 0 ↔ y = x := by
      constructor
      · intro h
        exact add_right_cancel (h.trans (zmod2_add_self x).symm)
      · rintro rfl
        exact zmod2_add_self y
    have step (z : Word n) : f y * walsh z y * walsh x z = f y * walsh (y + x) z := by
      have hh : walsh (y + x) z = walsh z (y + x) := by
        unfold walsh
        rw [binDot_comm (y + x) z]
      rw [hh, walsh_add_right, mul_assoc]
      have h' : walsh x z = walsh z x := by
        unfold walsh
        rw [binDot_comm x z]
      rw [h']
    simp_rw [step]
    rw [← mul_sum, sum_walsh]
    simp only [same]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero]
  simp_rw [term]
  simp

/-- Per-word enumerators on one side of the code. -/
structure Side (n : ℕ) where
  a : Mass n
  b : Mass n
  m : ℝ
  pos : 0 < m
  trivial : a 0 = 1
  nonneg : ∀ x, 0 ≤ a x
  le : ∀ x, a x ≤ b x

/-- MacWilliams relation, with the dimension on the first side. -/
def Related (P Q : Side n) : Prop := ∀ x, 2 ^ n * P.b x = P.m * hat Q.a x

theorem duality {P Q : Side n} (r : Related P Q) (f : Mass n) :
    2 ^ n * pair P.b f = P.m * pair Q.a (hat f) := by
  rw [← adjoint]
  unfold pair
  rw [mul_sum, mul_sum]
  exact sum_congr rfl fun x _ ↦ by rw [← mul_assoc, r, mul_assoc]

theorem cost {P Q : Side n} {K : ℝ} (r : Related P Q) (s : Related Q P)
    (size : P.m * Q.m = 2 ^ n * K) (f : Mass n) (h : ∀ x, 0 ≤ hat f x) :
    pair P.b f ≤ K * pair P.a f := by
  have cmp : pair Q.a (hat f) ≤ pair Q.b (hat f) :=
    sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (Q.le x) (h x)
  have h2 : (2 : ℝ) ^ n * pair Q.b (hat f) = Q.m * (2 ^ n * pair P.a f) := by
    rw [duality s]
    simp only [pair, inversion, mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  have eq : pair Q.b (hat f) = Q.m * pair P.a f := by
    rw [mul_left_comm Q.m] at h2
    exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) h2
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ n)
  rw [duality r, ← mul_assoc, ← size, mul_assoc, ← eq]
  exact mul_le_mul_of_nonneg_left cmp P.pos.le


/-- The entries used to correct the test in the other direction. -/
structure Test (n : ℕ) where
  ν : Mass n
  g : Mass n
  h : Mass n
  c : ℝ
  u : ℝ
  pos : 0 < c
  slack : 0 < u
  mass : ∀ x, 0 ≤ ν x
  fourier : ∀ x, 0 ≤ hat ν x
  lower : ∀ x, u * ν x ≤ g x
  positive : ∀ x, 0 < g x
  upper : ∀ x, 2 * h x ≤ 3 * g x
  major : ∀ x, hat g x ≤ hat h x
  nonneg : ∀ x, 0 ≤ hat h x

/-- Add a multiple of the correcting function on the other side. -/
def cross (S T : Test n) : Mass n := fun x ↦ hat S.g x + S.c * T.h x

theorem transform (S T : Test n) (x : Word n) :
    hat (cross S T) x = 2 ^ n * S.g x + S.c * hat T.h x := by
  rw [← inversion S.g]
  simp only [hat, cross, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem test_pos (S T : Test n) (x : Word n) : 0 < hat (cross S T) x := by
  rw [transform]
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (S.positive x))
    (mul_nonneg S.pos.le (T.nonneg x))

theorem diagonal (P : Side n) (S T : Test n) :
    hat (cross S T) 0 ≤ pair P.a (hat (cross S T)) := by
  have cmp := single_le_sum (s := (univ : Finset (Word n))) (f := fun x ↦ P.a x *
    hat (cross S T) x) (fun x _ ↦ mul_nonneg (P.nonneg x) (test_pos S T x).le)
    (mem_univ 0)
  rw [P.trivial, one_mul] at cmp
  exact cmp

theorem pointwise {S T : Test n} (scale : 3 * S.c * T.c ≤ 2 * 2 ^ n) (x : Word n) :
    T.c * cross S T x ≤ hat (cross T S) x := by
  rw [transform, cross, mul_add, add_comm]
  apply add_le_add _ (mul_le_mul_of_nonneg_left (S.major x) T.pos.le)
  linarith only [mul_le_mul_of_nonneg_left (T.upper x) (mul_pos S.pos T.pos).le,
    mul_le_mul_of_nonneg_right scale (T.positive x).le]



/-- The extra contribution of nontrivial words on a prescribed set. -/
def error (P : Side n) (L : Finset (Word n)) : ℝ :=
  ∑ x ∈ L, (P.b x - P.a x)

/-- A possible positive correction on the highest shells. -/
def tail (P : Side n) (T : Test n) (H : Finset (Word n)) : ℝ :=
  ∑ x ∈ H, P.b x * max (T.h x) 0

/-- Conditions needed on the short, intermediate and long words, respectively. -/
structure Bounds (P : Side n) (S T : Test n) (L H : Finset (Word n)) (C ε : ℝ) : Prop where
  constant : 0 ≤ C
  margin : 0 ≤ ε
  short : ∀ x ∈ L, hat (cross T S) x ≤ C * hat (cross T S) 0
  middle : ∀ x, x ∉ L → x ∉ H → cross S T x ≤ 0
  long : ∀ x ∈ H, hat S.g x ≤ 0
  weighted : tail P T H ≤ ε * pair P.b T.ν

variable {P Q : Side n} {S T : Test n} {L H : Finset (Word n)} {C ε K τ : ℝ}

theorem separate (h : Bounds P S T L H C ε) (scale : 3 * S.c * T.c ≤ 2 * 2 ^ n) :
    T.c * pair P.b (cross S T) ≤ (1 + C * error P L) * pair P.a (hat (cross T S)) +
      S.c * T.c * tail P T H := by
  let A := pair P.a (hat (cross T S))
  have short (x : Word n) (hx : x ∈ L) :
      T.c * cross S T x ≤ C * A :=
    (pointwise scale x).trans ((h.short x hx).trans
      (mul_le_mul_of_nonneg_left (diagonal P T S) h.constant))
  have rhs : (1 + C * error P L) * A + S.c * T.c * tail P T H =
      ∑ x, (P.a x * hat (cross T S) x +
        (if x ∈ L then (P.b x - P.a x) * (C * A) else 0) +
        (if x ∈ H then S.c * T.c * (P.b x * max (T.h x) 0) else 0)) := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [filter_mem_eq_inter, univ_inter, ← sum_mul, ← mul_sum, error, tail]
    change (1 + C * _) * A + _ = A + _ + _
    ring
  change _ ≤ (1 + C * error P L) * A + _
  rw [rhs, pair, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have base := mul_le_mul_of_nonneg_left (pointwise scale x) (P.nonneg x)
  have hab := sub_nonneg.mpr (P.le x)
  have hb := (P.nonneg x).trans (P.le x)
  have bonus := mul_nonneg (mul_pos S.pos T.pos).le (mul_nonneg hb (le_max_right (T.h x) 0))
  by_cases hx : x ∈ L
  · rw [ite_eq_left hx]
    have diff := mul_le_mul_of_nonneg_left (short x hx) hab
    split <;> linarith only [base, diff, bonus]
  rw [ite_eq_right hx, add_zero]
  split
  next hy =>
    have ub : cross S T x ≤ S.c * max (T.h x) 0 :=
      (add_le_of_nonpos_left (h.long x hy)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) S.pos.le)
    have diff := mul_le_mul_of_nonneg_left ub (mul_nonneg T.pos.le hab)
    have rem := mul_nonneg (mul_pos S.pos T.pos).le
      (mul_nonneg (P.nonneg x) (le_max_right (T.h x) 0))
    linarith only [base, diff, rem]
  next hy =>
    have diff := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg T.pos.le hab) (h.middle x hx hy)
    linarith only [base, diff]

theorem absorb (r : Related P Q) (s : Related Q P) (size : P.m * Q.m = 2 ^ n * K)
    (h : Bounds P S T L H C ε) (ht : 0 ≤ τ)
    (small : S.c * T.c * ε * K ≤ τ * (2 ^ n * T.u)) :
    S.c * T.c * tail P T H ≤ τ * pair P.a (hat (cross T S)) := by
  have cmp (x : Word n) : 2 ^ n * T.u * T.ν x ≤ hat (cross T S) x := by
    rw [mul_assoc, transform]
    exact (mul_le_mul_of_nonneg_left (T.lower x) (by positivity : 0 ≤ (2 : ℝ) ^ n)).trans
      (le_add_of_nonneg_right (mul_nonneg T.pos.le (S.nonneg x)))
  have mono : 2 ^ n * T.u * pair P.a T.ν ≤ pair P.a (hat (cross T S)) := by
    unfold pair
    rw [mul_sum]
    exact sum_le_sum fun x _ ↦ by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cmp x) (P.nonneg x)
  have ha : 0 ≤ pair P.a T.ν := sum_nonneg fun x _ ↦ mul_nonneg (P.nonneg x) (T.mass x)
  calc
      _ ≤ S.c * T.c * (ε * (K * pair P.a T.ν)) :=
        mul_le_mul_of_nonneg_left (h.weighted.trans
          (mul_le_mul_of_nonneg_left (cost r s size T.ν T.fourier) h.margin))
            (mul_pos S.pos T.pos).le
      _ = S.c * T.c * ε * K * pair P.a T.ν := by ring
      _ ≤ τ * (2 ^ n * T.u) * pair P.a T.ν := mul_le_mul_of_nonneg_right small ha
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left mono ht


/-- Transfer a single pairing, allowing discrepancies at both extremes. -/
theorem transfer (r : Related P Q) (s : Related Q P) (size : P.m * Q.m = 2 ^ n * K)
    (h : Bounds P S T L H C ε) (scale : 3 * S.c * T.c ≤ 2 * 2 ^ n) (ht : 0 ≤ τ)
    (small : S.c * T.c * ε * K ≤ τ * (2 ^ n * T.u)) :
    T.c * P.m * pair Q.a (hat (cross S T)) ≤
      2 ^ n * (1 + C * error P L + τ) * pair P.a (hat (cross T S)) := by
  have cmp := (separate h scale).trans
    (add_le_add le_rfl (absorb r s size h ht small))
  rw [← add_mul] at cmp
  rw [mul_assoc, ← duality r (cross S T), mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left cmp (by positivity)

/-- The finite inequality for the product of the dimensions and the scales. -/
theorem combined {L' H' : Finset (Word n)} {C' ε' τ' : ℝ} (r : Related P Q) (s : Related Q P)
    (size : P.m * Q.m = 2 ^ n * K) (h : Bounds P S T L H C ε)
    (h' : Bounds Q T S L' H' C' ε') (scale : 3 * S.c * T.c ≤ 2 * 2 ^ n)
    (ht : 0 ≤ τ) (ht' : 0 ≤ τ')
    (small : S.c * T.c * ε * K ≤ τ * (2 ^ n * T.u))
    (small' : T.c * S.c * ε' * K ≤ τ' * (2 ^ n * S.u)) :
    P.m * Q.m * S.c * T.c ≤ (2 ^ n : ℝ) ^ 2 *
      (1 + C * error P L + τ) * (1 + C' * error Q L' + τ') := by
  have p := transfer r s size h scale ht small
  have q := transfer s r ((mul_comm _ _).trans size) h'
    (by rwa [mul_right_comm]) ht' small'
  have a := (test_pos T S 0).trans_le (diagonal P T S)
  have b := (test_pos S T 0).trans_le (diagonal Q S T)
  have cmp := mul_le_mul p q (mul_pos (mul_pos S.pos Q.pos) a).le
    ((mul_pos (mul_pos T.pos P.pos) b).le.trans p)
  apply le_of_mul_le_mul_right _ (mul_pos a b)
  linarith only [cmp]



/-- Multiplication by a character translates the Fourier transform. -/
theorem modulate (μ : Mass n) (z y : Word n) :
    hat (fun x ↦ μ x * walsh z x) y = hat μ (z + y) := by
  refine sum_congr rfl fun x _ ↦ ?_
  have symm (u v : Word n) : walsh u v = walsh v u := by
    unfold walsh
    rw [binDot_comm]
  rw [symm (z + y), walsh_add_right, symm x z, symm x y, mul_assoc]

theorem translate (μ : Mass n) (z y : Word n) :
    hat (fun x ↦ μ (x + z)) y = hat μ y * walsh y z := by
  unfold hat
  rw [sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x ↦ ?_
  change μ (x + z) * walsh y x = μ (x + z) * walsh y (x + z) * walsh y z
  rw [mul_assoc, ← walsh_add_right, add_assoc, zmod2_add_self, add_zero]

theorem product (B μ : Mass n) : pair (hat B) (hat μ) = 2 ^ n * pair B μ := by
  rw [adjoint]
  simp only [pair, inversion, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

/-- Translations cannot increase the unshifted pairing. -/
theorem translated_le {B μ : Mass n} (hb : ∀ x, 0 ≤ hat B x) (hm : ∀ x, 0 ≤ hat μ x)
    (z : Word n) : pair B (fun x ↦ μ (x + z)) ≤ pair B μ := by
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ n)
  rw [← product, ← product]
  refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hb x)
  rw [translate]
  exact mul_le_of_le_one_right (hm x) ((le_abs_self _).trans (walsh_abs x z).le)

/-- The product measure has a nonnegative Fourier transform. -/
theorem product_nonneg {B μ : Mass n} (hb : ∀ x, 0 ≤ hat B x) (hm : ∀ x, 0 ≤ hat μ x)
    (z : Word n) : 0 ≤ hat (fun x ↦ B x * μ x) z := by
  have cmp : 0 ≤ pair (hat B) (hat (fun x ↦ μ x * walsh z x)) :=
    sum_nonneg fun x _ ↦ mul_nonneg (hb x) (by rw [modulate]; exact hm _)
  rw [product] at cmp
  simp only [hat, pair, mul_assoc] at cmp ⊢
  exact nonneg_of_mul_nonneg_right cmp (by positivity : (0 : ℝ) < 2 ^ n)

/-- Hamming weight as a real number. -/
def weight (x : Word n) : ℝ := ∑ i, if x i = 0 then (0 : ℝ) else 1

private theorem signs (x : Word n) :
    ∑ i, walsh (Pi.single i 1) x = n - 2 * weight x := by
  have step (i : Fin n) : walsh (Pi.single i 1) x = 1 - 2 * (if x i = 0 then 0 else 1) := by
    have eq : binDot (Pi.single i 1) x = x i := by
      simp [binDot, Pi.single_apply, ite_mul]
    rw [walsh, eq]
    have hi : x i = 0 ∨ x i = 1 := by
      generalize x i = a
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hi with hi | hi <;> norm_num [hi]
  simp_rw [step]
  rw [sum_sub_distrib, ← mul_sum]
  simp [weight]

/-- Every single-site sign has nonnegative mean in the product measure. -/
theorem first_moment {B μ : Mass n} (hb : ∀ x, 0 ≤ hat B x) (hm : ∀ x, 0 ≤ hat μ x) :
    0 ≤ ∑ x, B x * μ x * (n - 2 * weight x) := by
  simp_rw [← signs, mul_sum]
  rw [sum_comm]
  exact sum_nonneg fun i _ ↦ product_nonneg hb hm (Pi.single i 1)

/-- Biasing towards smaller weights loses at most the bias at the mean. -/
theorem bias {B μ : Mass n} (hb : ∀ x, 0 ≤ hat B x) (hm : ∀ x, 0 ≤ hat μ x)
    (hB : ∀ x, 0 ≤ B x) (hμ : ∀ x, 0 ≤ μ x) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * n / 2) * pair B μ ≤
      ∑ x, B x * μ x * Real.exp (-t * weight x) := by
  let a := Real.exp (-t * n / 2)
  have cmp (x : Word n) :
      a * (t / 2 * (n - 2 * weight x) + 1) ≤ Real.exp (-t * weight x) := by
    have aux := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t / 2 * (n - 2 * weight x)))
      (Real.exp_pos (-t * n / 2)).le
    rw [← Real.exp_add, show -t * n / 2 + t / 2 * (n - 2 * weight x) = -t * weight x by
      ring] at aux
    exact aux
  have ha : 0 ≤ a * (t / 2) := mul_nonneg (Real.exp_pos _).le (by positivity)
  have reserve := mul_nonneg ha (first_moment hb hm)
  apply (le_add_of_nonneg_right reserve).trans
  unfold pair
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ ↦ by
    have p := mul_le_mul_of_nonneg_left (cmp x) (mul_nonneg (hB x) (hμ x))
    change a * _ + _ ≤ _
    linarith only [p]



/-! ## A concrete instance in every length

With all binary words allowed and only the origin trivial, the two
tests below have a common scale of one quarter. Their corrected value
at every nonzero word is exactly zero.
-/

def origin (x : Word n) : ℝ := if x = 0 then 1 else 0

def full (n : ℕ) : Side n where
  a := origin
  b := fun _ ↦ 1
  m := 2 ^ n
  pos := by positivity
  trivial := by simp [origin]
  nonneg := fun x ↦ by unfold origin; split <;> norm_num
  le := fun x ↦ by unfold origin; split <;> norm_num

theorem full_related (n : ℕ) : Related (full n) (full n) := by
  intro x
  have hz : walsh x 0 = 1 := by simp [walsh, binDot]
  simp [full, hat, origin, ite_mul, hz]

private theorem uniform_hat (x : Word n) :
    hat (fun _ ↦ 1) x = if x = 0 then (2 : ℝ) ^ n else 0 := by
  simpa [hat] using sum_walsh x

private theorem adjusted_hat (x : Word n) :
    hat (fun y ↦ 1 - origin y / 4) x = (if x = 0 then (2 : ℝ) ^ n else 0) - 1 / 4 := by
  have hz : walsh x 0 = 1 := by simp [walsh, binDot]
  simp [hat, sub_mul, sum_sub_distrib, sum_walsh, origin, ite_mul, hz, ite_div]

noncomputable def flat (n : ℕ) : Test n where
  ν := fun _ ↦ 1
  g := fun x ↦ 1 - origin x / 4
  h := fun _ ↦ 1
  c := 1 / 4
  u := 3 / 4
  pos := by norm_num
  slack := by norm_num
  mass := fun _ ↦ zero_le_one
  fourier := fun x ↦ by rw [uniform_hat]; split <;> positivity
  lower := fun x ↦ by unfold origin; split <;> norm_num
  positive := fun x ↦ by unfold origin; split <;> norm_num
  upper := fun x ↦ by unfold origin; split <;> norm_num
  major := fun x ↦ by rw [adjusted_hat, uniform_hat]; linarith
  nonneg := fun x ↦ by rw [uniform_hat]; split <;> positivity

theorem flat_cross (x : Word n) :
    cross (flat n) (flat n) x = if x = 0 then 2 ^ n else 0 := by
  change hat (fun y ↦ 1 - origin y / 4) x + 1 / 4 * 1 = _
  rw [adjusted_hat, mul_one, sub_add_cancel]

theorem flat_bounds (n : ℕ) :
    Bounds (full n) (flat n) (flat n) {0} ∅ 1 0 where
  constant := zero_le_one
  margin := le_rfl
  short := by simp
  middle := by
    intro x h _
    rw [flat_cross, ite_eq_right (by simpa using h)]
  long := by simp
  weighted := by simp [tail]

theorem applied (n : ℕ) :
    (full n).m * (full n).m * (flat n).c * (flat n).c ≤ (2 ^ n : ℝ) ^ 2 := by
  have step : 3 * (flat n).c * (flat n).c ≤ 2 * 2 ^ n := by
    have low : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    change 3 * (1 / 4 : ℝ) * (1 / 4) ≤ _
    linarith only [low]
  have h := combined (K := 2 ^ n) (full_related n) (full_related n) rfl
    (flat_bounds n) (flat_bounds n) step (le_refl 0) (le_refl 0) (by simp) (by simp)
  simpa [error, full, origin] using h


end Reliability.CSSTests
