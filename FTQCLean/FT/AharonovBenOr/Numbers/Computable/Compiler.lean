/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Numbers
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Printing
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# Compilation with polynomial-time matrix entries

Reciprocals, roots and a transcendental number in polynomial time, and Theorem 8 for gate sets with
polynomial-time entries.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

/-!
## Polynomial-time computation of reciprocals
-/

theorem PolyNumber.fixed {F : ℂ → ℂ} (hf : F z = z)
    (hd : HasDerivAt F 0 z) (hc : Evaluates F) : PolyNumber z := by
  have he := hd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp he
  apply contract hr _ hc
  intro w hw
  have ht : w ∈ Metric.ball z r := by rwa [Metric.mem_ball, dist_eq_norm]
  have hm : ‖F w - F z - (w - z) • (0 : ℂ)‖ ≤ 1 / 4 * ‖w - z‖ := h ht
  simpa only [hf, smul_zero, sub_zero] using hm

/-- The initial precision and initial dyadic are constants of the
machine. Each iteration computes one more bit using the same program. -/
theorem PolyNumber.inv (h : PolyNumber z) : PolyNumber z⁻¹ := by
  by_cases hz : z = 0
  · rw [hz, _root_.inv_zero]
    exact zero
  apply fixed (F := fun w => w * (2 - z * w))
  · rw [mul_inv_cancel₀ hz, show (2 : ℂ) - 1 = 1 by norm_num, mul_one]
  · have hw := hasDerivAt_id' z⁻¹
    have hd := hw.mul ((hw.const_mul z).const_sub 2)
    have e : (1 : ℂ) * (2 - z * z⁻¹) + z⁻¹ * -(z * 1) = 0 := by
      rw [mul_inv_cancel₀ hz, mul_one, mul_neg, inv_mul_cancel₀ hz]
      norm_num
    rw [e] at hd
    exact hd
  intro P w
  exact w.mul ((two.const _ _).sub ((h.const _ _).mul w))

/-!
## Extracting any fixed branch of an integral root in polynomial time
-/

theorem root_derivative {n : ℕ} (hn : 0 < n) (hz : z ≠ 0) :
    HasDerivAt (fun w : ℂ => w + w * (n : ℂ)⁻¹ * (1 - w ^ n * (z ^ n)⁻¹)) 0 z := by
  have hw := hasDerivAt_id' z
  have hd := hw.add ((hw.mul_const (n : ℂ)⁻¹).mul
    (((hw.pow n).mul_const (z ^ n)⁻¹).const_sub 1))
  have hp : z ^ n ≠ 0 := pow_ne_zero n hz
  have he : z * (n : ℂ)⁻¹ * (n * z ^ (n - 1) * (z ^ n)⁻¹) = 1 := by
    calc
      _ = (n : ℂ)⁻¹ * n * (z * z ^ (n - 1)) * (z ^ n)⁻¹ := by ring
      _ = 1 := by
        rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul, ← pow_succ',
          Nat.sub_add_cancel hn, mul_inv_cancel₀ hp]
  have hc : 1 + (1 * (n : ℂ)⁻¹ * (1 - z ^ n * (z ^ n)⁻¹) +
      z * (n : ℂ)⁻¹ * -(n * z ^ (n - 1) * 1 * (z ^ n)⁻¹)) = 0 := by
    rw [mul_inv_cancel₀ hp, sub_self, mul_zero, zero_add, mul_one, mul_neg, he, add_neg_cancel]
  simp only [Pi.pow_apply, hc] at hd
  exact hd

theorem PolyNumber.of_pow (hn : 0 < n) (h : PolyNumber (z ^ n)) : PolyNumber z := by
  by_cases hz : z = 0
  · rw [hz]
    exact zero
  refine fixed ?_ (root_derivative hn hz) ?_
  · rw [mul_inv_cancel₀ (pow_ne_zero _ hz), sub_self, mul_zero, add_zero]
  intro P w
  exact w.add ((w.mul ((natCast n).inv.const _ _)).mul
    ((one.const _ _).sub ((w.pow n).mul (h.inv.const _ _))))

/-!
## Clipping is unnecessary with two guard bits and balanced digits
-/

theorem small_round {j k : ℕ} (h : j ≤ 2 ^ (k + 2) + 3) :
    j * 2 ^ k / 2 ^ (k + 2) ≤ 2 ^ k := by
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
  rw [pow_add]
  have h₁ : 0 < 2 ^ k := by positivity
  nlinarith

def roundUnit (k : ℕ) (v : Digit) := rescaleDigit k (k + 2) (reduceDigit v)

theorem roundUnit_size (hz : ‖z‖ ≤ 1) {v : Digit} (h : Accurate (k + 2) v z 3) :
    Within (roundUnit k v) (2 ^ k) := by
  have hb : ‖Digit.value v‖ ≤ ((2 ^ (k + 2) + 3 : ℕ) : ℝ) := by
    apply (norm_le_norm_sub_add _ ((2 : ℂ) ^ (k + 2) * z)).trans
    rw [norm_mul, norm_pow, Complex.norm_ofNat, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_ofNat, add_comm ((2 : ℝ) ^ (k + 2)) 3]
    exact add_le_add (accurate_iff.mp h) (mul_le_of_le_one_right (by positivity) hz)
  obtain ⟨ha, hb, hc, hd⟩ := reduced_within v hb
  exact ⟨small_round ha, small_round hb, small_round hc, small_round hd⟩

theorem roundUnit_error {v : Digit} (h : Accurate (k + 2) v z 3) :
    Accurate k (roundUnit k v) z 3 := by
  apply rescale_to
  rw [value_reduced]
  apply le_trans h
  rw [radius_step, radius_step]
  linarith [radius_pos k]

theorem PolyNumber.unit (h : PolyNumber z) (hz : ‖z‖ ≤ 1) :
    ∃ v : ℕ → Digit, Fast unary digitCode v ∧
      ∀ k, ‖Digit.value (v k) - (2 : ℂ) ^ k * z‖ ≤ 3 ∧ Within (v k) (2 ^ k) := by
  obtain ⟨v, hv, he⟩ := h
  have hk : Fast unary unary (fun k => k + 2) :=
    Fast₂.add.comp (Fast.identity unary) (Fast.const _)
  exact ⟨fun k => roundUnit k (v (k + 2)),
    rescale_fast (Fast.identity _) hk (reduce_fast.comp (hv.comp hk)), fun k =>
      ⟨accurate_iff.mp (roundUnit_error (he _)), roundUnit_size hz (he _)⟩⟩

/-!
## Polynomial-time matrix entries and a complete grid at every scale
-/

section

open PolynomialDensity

variable {E F N : Type}

def PolyEntries (U : Matrix E F ℂ) := ∀ i j, PolyNumber (U i j)

theorem PolyNumber.neg (h : PolyNumber z) : PolyNumber (-z) := by
  simpa only [zero_sub] using zero.sub h

theorem Algebraic.polynomial {U : Matrix E F ℂ} (h : Algebraic U) : PolyEntries U :=
  fun i j => PolyNumber.algebraic (h i j)

theorem PolyEntries.mul [Fintype N] {U : Matrix E N ℂ} {V : Matrix N F ℂ}
    (h : PolyEntries U) (g : PolyEntries V) : PolyEntries (U * V) := by
  intro i j
  rw [Matrix.mul_apply]
  exact PolyNumber.sum _ fun k => (h i k).mul (g k j)

theorem PolyEntries.scale {U : Matrix E F ℂ} (h : PolyEntries U) (g : PolyNumber z) :
    PolyEntries (z • U) :=
  fun i j => g.mul (h i j)

variable [Fintype E] [DecidableEq E]

theorem PolyEntries.reindex [Fintype F] [DecidableEq F] (e : F ≃ E)
    {U : Matrix.unitaryGroup E ℂ} (h : PolyEntries U.val) : PolyEntries (relabel e U).val := by
  rw [relabel_apply]
  exact fun i j => h (e i) (e j)

theorem PolyEntries.det {U : Matrix E E ℂ} (h : PolyEntries U) : PolyNumber U.det := by
  rw [Matrix.det_apply]
  apply PolyNumber.sum
  intro σ
  have hp := PolyNumber.prod (f := fun i => U (σ i) i) univ (fun i => h (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he | he
  · simpa [he] using hp
  simpa [he] using hp.neg

theorem PolyEntries.names {U : Matrix.specialUnitaryGroup (Fin d) ℂ} (h : PolyEntries U.val) :
    ∃ v : ℕ → Grid d, Fast unary (grid d) v ∧ Names v U.val ∧ ∀ k, Small (v k) (2 ^ k) := by
  choose t ht he using fun i j => (h i j).unit (entry_bound U i j)
  exact ⟨fun k i j => t i j k, Fast.make_grid ht, fun k i j => (he i j k).1,
    fun k i j => (he i j k).2⟩

end

/-!
## The polynomial-time subfield of the complex numbers
-/

def polyField : Subfield ℂ where
  carrier := {z | PolyNumber z}
  zero_mem' := PolyNumber.zero
  one_mem' := PolyNumber.one
  add_mem' := fun h g => PolyNumber.add h g
  mul_mem' := fun h g => PolyNumber.mul h g
  neg_mem' := fun h => PolyNumber.neg h
  inv_mem' := fun _ h => PolyNumber.inv h

theorem polyField_star : ∀ z ∈ polyField, star z ∈ polyField :=
  fun _ h => PolyNumber.starred h

theorem algebraicField_le : algebraicField ≤ polyField :=
  fun _ h => PolyNumber.algebraic h

/-!
## Computing a factorial capped at the requested precision
-/

def cap (k i : ℕ) := min (k + 1) i.factorial

theorem cap_succ (k i : ℕ) : cap k (i + 1) =
    min (k + 1) ((i + 1) * cap k i) := by
  rw [cap, Nat.factorial_succ, cap]
  rcases le_total i.factorial (k + 1) with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h, min_eq_left (h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))),
    min_eq_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))]

theorem Fast₂.minimum : Fast₂ unary unary unary (min : ℕ → ℕ → ℕ) := by
  apply Fast₂.mk
  apply (Fast₂.sub.comp Fast.fst (Fast₂.sub.comp Fast.fst Fast.snd)).of_eq
  intro p
  change p.1 - (p.1 - p.2) = min p.1 p.2
  omega

theorem cap_fast : Fast₂ unary unary unary cap := by
  let s (x : Pair) (i : ℕ) := cap x.1 i
  let f (x : Pair) (v : Pair) := min (x.1 + 1) ((v.1 + 1) * v.2)
  have hf : Fast₂ (both unary unary) (both unary unary) unary f :=
    Fast₂.minimum.comp (Fast.succ.comp (Fast.fst.comp Fast.fst))
      (Fast₂.mul.comp (Fast.succ.comp (Fast.fst.comp Fast.snd)) (Fast.snd.comp Fast.snd))
  have hk : Fast (both unary unary) unary Prod.fst := Fast.fst
  apply Fast₂.mk
  refine Fast.recurse (s := s) Fast.snd ?_ hf (fun x i _ => (cap_succ x.1 i).symm)
    hk.unary_bound.succ ?_
  · apply (Fast.const 1).of_eq
    intro x
    simp [s, cap]
  intro x i _
  rw [unary_length]
  exact min_le_left _ _

def binaryTerm (k i : ℕ) := if i.factorial ≤ k then 2 ^ (k - i.factorial) else 0

theorem binaryTerm_fast : Fast₂ unary unary binary binaryTerm := by
  apply Fast₂.mk
  have hd := Fast.isZero.comp (Fast₂.sub.comp cap_fast Fast.fst)
  have hw := Fast.power.comp (Fast₂.sub.comp Fast.fst cap_fast)
  apply (hd.cond hw (Fast.const 0)).of_eq
  rintro ⟨k, i⟩
  change (if decide (cap k i - k = 0) then 2 ^ (k - cap k i) else 0) = binaryTerm k i
  by_cases hi : i.factorial ≤ k
  · simp [binaryTerm, cap, hi, min_eq_right (hi.trans (Nat.le_succ _))]
  have h : k + 1 ≤ i.factorial := by omega
  simp [binaryTerm, cap, hi, min_eq_left h]

/-!
## Polynomial-size binary accumulation of factorial digits
-/

def seriesBits (k j : ℕ) := ∑ i ∈ range j, binaryTerm k i

theorem binaryTerm_size (k i : ℕ) : (binaryTerm k i).size ≤ k + 1 := by
  have h : binaryTerm k i ≤ 2 ^ k := by
    unfold binaryTerm
    split
    · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact Nat.zero_le _
  exact (Nat.size_le_size h).trans_eq Nat.size_pow

theorem seriesBits_size (k j : ℕ) : (seriesBits k j).size ≤ j * (k + 2) := by
  induction j with
  | zero => simp [seriesBits]
  | succ i ih =>
    rw [seriesBits, sum_range_succ, Nat.succ_mul]
    apply (size_add _ _).trans
    change (seriesBits k i).size + (binaryTerm k i).size + 1 ≤ _
    have h := binaryTerm_size k i
    omega

theorem seriesBits_fast : Fast unary binary fun k => seriesBits k (k + 1) := by
  let f (k : ℕ) (q : Pair) := q.2 + binaryTerm k q.1
  have hf : Fast₂ unary (both unary binary) binary f :=
    Fast₂.binary_add.comp (Fast.snd.comp Fast.snd)
      (binaryTerm_fast.comp Fast.fst (Fast.fst.comp Fast.snd))
  have h := (Fast.identity unary).unary_bound
  have hr := ((Bound.const _ 4).mul (h.succ.mul h.succ.succ)).succ
  refine Fast.recurse (s := seriesBits) Fast.succ ?_ hf ?_ hr ?_
  · simpa [seriesBits] using (Fast.const (a := unary) (b := binary) 0)
  · intro k i _
    exact (sum_range_succ (binaryTerm k) i).symm
  intro k i hi
  rw [binary_length]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _
    ((seriesBits_size k i).trans (Nat.mul_le_mul_right _ hi)))

def seriesDigit (k : ℕ) : Digit := ((seriesBits k (k + 1), 0), 0)

theorem seriesDigit_fast : Fast unary digitCode seriesDigit :=
  (seriesBits_fast.pair (Fast.const 0)).pair (Fast.const 0)

/-!
## Liouville's series from above and below at a specified precision
-/

section

open LiouvilleNumber

theorem term_error (k i : ℕ) :
    |radius k * (binaryTerm k i : ℝ) - 1 / 2 ^ i.factorial| ≤ radius k := by
  unfold binaryTerm
  split
  next h =>
    have he : radius k * ((2 ^ (k - i.factorial) : ℕ) : ℝ) = 1 / 2 ^ i.factorial := by
      rw [Nat.cast_pow, Nat.cast_ofNat, radius, pow_sub₀ _ (by norm_num) h]
      field_simp
    rw [he, sub_self, abs_zero]
    exact (radius_pos _).le
  next h =>
    rw [Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [one_div]
    exact radius_anti (le_of_not_ge h)

theorem partial_error (k : ℕ) :
    |radius k * (seriesBits k (k + 1) : ℝ) - partialSum 2 k| ≤
      (k + 1 : ℝ) * radius k := by
  rw [seriesBits, Nat.cast_sum, Finset.mul_sum, partialSum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => term_error k i)).trans
  simp

theorem tail_error (k : ℕ) : remainder 2 k ≤ radius k := by
  have he := remainder_lt k (m := 2) le_rfl
  rw [← pow_mul, one_div] at he
  exact he.le.trans (radius_anti (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)))

theorem series_error (k : ℕ) :
    |radius k * (seriesBits k (k + 1) : ℝ) - liouvilleNumber 2| ≤
      (k + 2 : ℝ) * radius k := by
  rw [← partialSum_add_remainder (show (1 : ℝ) < 2 by norm_num) k, ← sub_sub]
  rw [sub_eq_add_neg _ (remainder _ _)]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  rw [abs_of_pos (remainder_pos (by norm_num) k)]
  exact (add_le_add (partial_error k) (tail_error k)).trans_eq (by ring)

end

/-!
## A polynomial-time transcendental scalar
-/

theorem series_scale (k : ℕ) :
    ((k + (k + 4) : ℕ) + 2 : ℝ) * radius (k + (k + 4)) ≤ radius k := by
  have ha : ((k + (k + 4) : ℕ) + 2 : ℝ) ≤ (2 : ℝ) ^ (k + 4) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ + 4 = k + 4 + 1 by omega, pow_succ]
      push_cast at ih ⊢
      linarith
  apply (mul_le_mul_of_nonneg_right ha (radius_pos _).le).trans
  rw [radius_add, mul_left_comm, radius_cancel, mul_one]

theorem seriesDigit_value (k : ℕ) :
    dyad k (seriesDigit k) = ((radius k * (seriesBits k (k + 1) : ℝ) : ℝ) : ℂ) := by
  rw [dyad, Complex.ofReal_mul]
  congr 1
  apply Complex.ext
  · simp [seriesDigit, Digit.value, Signed.value]
  simp [seriesDigit, Digit.value, Signed.value]

theorem liouville_poly : PolyNumber (liouvilleNumber 2 : ℂ) := by
  have h := Fast.identity unary
  have hs : Fast unary unary (fun k => k + (k + 4)) :=
    Fast₂.add.comp h (Fast₂.add.comp h (Fast.const 4))
  refine ⟨_, rescale_fast h hs (seriesDigit_fast.comp hs), fun k => ?_⟩
  apply rescale_to
  rw [seriesDigit_value, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (series_error _).trans (series_scale k)

theorem liouville_transcendental : ¬IsAlgebraic ℤ (liouvilleNumber 2 : ℂ) := by
  intro h
  have ht := transcendental_liouvilleNumber (m := 2) le_rfl
  rw [Nat.cast_ofNat] at ht
  exact ht (cast_algebraic.mp h)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k l : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

open BitTime Turing

/-!
## Effective control of the phase in the special-unitary compiler
-/

def PolySet (S : Set Un) := ∀ U ∈ S, PolyEntries U.val

theorem AlgebraicSet.poly (h : AlgebraicSet S) : PolySet S :=
  fun U hu => (h U hu).polynomial

theorem poly_lift [Nonempty (Fin d)] {U : SU} {V : FMat} {z : ℂ}
    (h : U.val = z • V) (hv : PolyEntries V) : PolyEntries U.val := by
  have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.property).2
  rw [h, Matrix.det_smul] at hd
  have he : z ^ Fintype.card (Fin d) = V.det⁻¹ := eq_inv_of_mul_eq_one_left hd
  rw [h]
  apply hv.scale
  apply PolyNumber.of_pow (Fintype.card_pos (α := Fin d))
  rw [he]
  exact hv.det.inv

theorem Addresses.poly [Nonempty E] (ha : Addresses S e g A on)
    (hs : PolySet S) : ∀ i, PolyEntries (g i).val := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  intro i
  obtain ⟨z, _, he⟩ := ha.letter i
  apply poly_lift he
  apply PolyEntries.reindex
  cases hi : on i with
  | false =>
    rw [ha.idle i hi]
    exact (Algebraic.one _).polynomial
  | true => exact hs _ (ha.active i hi)

theorem lift_poly [Nonempty E] (e : Fin d ≃ E) {V : Un} (h : PolyEntries V.val) :
    ∃ (U : SU) (μ : ℂ), ‖μ‖ = 1 ∧ μ • U.val = (relabel e V).val ∧ PolyEntries U.val := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  obtain ⟨μ, hμ, hV⟩ := exists_phase_mem_specialUnitaryGroup (relabel e V)
  let U : Matrix.specialUnitaryGroup (Fin d) ℂ := ⟨_, hV⟩
  have hm : μ ≠ 0 := fun h => by simp [h] at hμ
  exact ⟨U, μ, hμ, smul_inv_smul₀ hm _, poly_lift (z := μ⁻¹) rfl (h.reindex e)⟩

/-!
## Computing the full compiler tape from names of scalar entries
-/

theorem describe_poly {U : SU} (q : Data (Fin m) d)
    (hg : ∀ i, PolyEntries (g i).val) (hu : PolyEntries U.val) :
    ∃ t : ℕ → Tape m d, Fast unary (tape m d) t ∧
      ∀ k, (t k).1 = k ∧ Valid q g U (t k) := by
  choose v hv hv' hb using fun i => (hg i).names
  obtain ⟨y, hy, hy', hc⟩ := hu.names
  let x : Input (Fin m) d := fun k i => v i k
  refine ⟨_, packet_fast (x := x) (Fast.array hv) hy q, fun k => ⟨rfl, ?_⟩⟩
  constructor
  · exact List.length_ofFn
  · exact List.length_ofFn
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [packet_x _ _ _ hi]
    exact hv' a i
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [packet_y _ _ _ hi]
    exact hy' i
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [packet_x _ _ _ hi]
    exact hb a i
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [packet_y _ _ _ hi]
    exact hc i

theorem Addresses.tape_poly [Nonempty E] (ha : Addresses S e g A on)
    (q : Data (Fin m) d) (hs : PolySet S) {V : Un} (h : PolyEntries V.val) :
    ∃ t : ℕ → Tape m d, Fast unary (tape m d) t ∧
      ∀ k, (t k).1 = k ∧ ValidFor q e g V (t k) := by
  obtain ⟨U, μ, hμ, he, hu⟩ := lift_poly (V := V) e h
  obtain ⟨t, ht, hv⟩ := describe_poly q (ha.poly hs) hu
  exact ⟨t, ht, fun k => ⟨(hv k).1, U, μ, hμ, he, (hv k).2⟩⟩

/-!
## Theorem 8 for arbitrary polynomial-time entries, up to phase
-/

def CompilesPoly (S : Set Un) (A : Fin m → Un) (B f : ℕ) :=
  ∀ {l : ℕ} (V : Fin l → Un), (∀ i, PolyEntries (V i).val) →
    ∃ (w : Fin l → ℕ → List (Fin m)) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (word m) w ∧
      ∀ i k, Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word m (w i k))) (p.eval k)) ∧
        (∀ u ∈ (w i k).map A, u ∈ S) ∧
        (w i k).length ≤ B * (k + 1) ^ f ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((w i k).map A).prod.val - (V i).val‖ < radius k

theorem Addresses.compiles_poly [Nonempty E] (ha : Addresses S e g A on)
    (hq : Ready q g) (hs : PolySet S) : CompilesPoly S A q.baseline (3 * q.fan + 1) := by
  intro l V hv
  choose t ht hv' using fun i => ha.tape_poly q hs (V := V i) (hv i)
  have h : Fast unary (array l (tape m d)) (fun k i => t i k) := Fast.array ht
  have hh : Fast₂ (index l) unary (tape m d) t :=
    (Fast₂.apply _ _).comp (h.comp Fast.snd) Fast.fst
  have hf := (emit_fast hq.offset.pos on).comp hh
  obtain ⟨M, p, hp⟩ := hf.budget (query_bound l)
  refine ⟨fun i k => emit q on (t i k), M, p, hf, fun i k => ?_⟩
  obtain ⟨hk, hV⟩ := hv' i k
  refine ⟨hp (i, k), ha.mem _, ?_, ?_⟩
  · have hl := (clean_length on (machine q (t i k))).trans (hq.machine_length _)
    rw [hk] at hl
    exact hl
  have he := ha.correct hq hV
  rw [hk] at he
  exact he

theorem theorem8_polytime [Nonempty E] (hu : Universal S) (hs : PolySet S) :
    ∃ (m : ℕ) (A : Fin m → Un) (B f : ℕ), CompilesPoly S A B f := by
  obtain ⟨m, q, _, A, _, hq, ha⟩ := install hu (Fintype.equivFin E).symm
  exact ⟨m, A, _, _, ha.compiles_poly hq hs⟩

end

/-!
## Polynomial-time entries on a larger gate register
-/

section

open PolynomialDensity BitTime

variable {N A B : Type} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]

theorem poly_placed (e : N ≃ A × B) {U : Matrix.unitaryGroup A ℂ}
    (h : PolyEntries U.val) : PolyEntries (located e U).val := by
  intro i j
  change PolyNumber (factor e U.val i j)
  rw [factor_entry]
  split
  · exact h _ _
  exact PolyNumber.zero

theorem PolySet.relabeling (e : N ≃ A) {S : Set (Matrix.unitaryGroup A ℂ)}
    (h : PolySet S) : PolySet (relabel e '' S) := by
  rintro _ ⟨u, hu, rfl⟩
  exact (h u hu).reindex e

theorem PolySet.placed {Q : Type} [Fintype Q] [DecidableEq Q]
    {S : Set (Matrix.unitaryGroup (A → Q) ℂ)} (h : PolySet S) :
    PolySet (placements N B S) := by
  rintro _ ⟨e, u, hu, rfl⟩
  exact poly_placed _ (h _ hu)

end

end

end FTQCLean.AharonovBenOr.FinitePrecision

/-!
## Effective Stinespring dilation for a fixed Kraus presentation
-/

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open FinitePrecision FinitePrecision.BitTime

variable {Q : Ports} {G : Alphabet Q} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

def PolyKraus (T : KrausFamily X Y) := ∀ i, PolyEntries (T.op i)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem AlgebraicKraus.poly {T : KrausFamily X Y} (h : AlgebraicKraus T) : PolyKraus T :=
  fun i => (h i).polynomial

theorem poly_environment (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : PolyEntries A)
    (et : PolyKraus T) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, PolyEntries U.val ∧ realizes P R U = T.map :=
  field_environment polyField_star P R ha hp hr T ht ea et j

end

end FTQCLean.AharonovBenOr.LevelReduction.Program

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Program

/-!
## Emitting the timed approximation from scalar-entry algorithms
-/

section

variable {Z : Type} [Fintype Z] [DecidableEq Z] {L : Layout Q Z}
    {S : Set (Matrix.unitaryGroup Z ℂ)}

def PolyUnitaries (G : Alphabet Q) (L : Layout Q Z) :=
  ∀ U : Matrix.unitaryGroup Z ℂ, PolyEntries U.val →
    Generates G L L (KrausFamily.single U.val).map

theorem print_poly_unitaries [Nonempty Z] (B : Builder G L S w) (hw : 0 < w)
    (hs : PolySet S) : PolyUnitaries G L := by
  intro V hv
  obtain ⟨t, ht, h⟩ := B.book.tape_poly B.q hs (V := V) hv
  let p k := t (k + 1)
  have hf : Fast unary (word B.m) (fun k => emit B.q B.on (p k)) :=
    ((emit_fast B.ready.offset.pos B.on).comp ht).comp Fast.succ
  let r := B.q.baseline * 2 ^ B.degree + 1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨w * r, B.degree, fun k => B.compile (p k), Nat.mul_pos hw hr, print_assemble B hf,
    fun k => ?_⟩
  have hl := (clean_length B.on (machine B.q (p k))).trans (B.ready.machine_length _)
  have hk : (p k).1 = k + 1 := (h _).1
  rw [hk] at hl
  have ho : w * ((emit B.q B.on (p k)).length + 1) ≤ clock (w * r) B.degree k :=
    overhead (t := k) (d := B.degree) hl
  refine ⟨(B.assemble_cost _).mono (Nat.le_mul_of_pos_right _ hr) ho, ?_⟩
  apply (B.diamond (h (k + 1)).2).mono
  rw [(h (k + 1)).1, FinitePrecision.radius_step]
  linarith

end

/-!
## Adding and releasing the work register in the bit compiler
-/

section

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

theorem PolyUnitaries.dilate (h : PolyUnitaries G M) (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : PolyEntries A)
    (et : PolyKraus T) (j : T.Index ↪ Z) : Generates G L N T.map := by
  obtain ⟨U, hu, he⟩ := poly_environment P R ha hp hr T ht ea et j
  rw [← he]
  exact Generates.frame P R (h U hu)

omit [Fintype X] [DecidableEq X] in
theorem PolyUnitaries.shrink (h : PolyUnitaries G M) (P : Program G N M) (R : Program G M N)
    {A : Matrix (Y × Z) Y ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (ea : PolyEntries A) (z : Z) : PolyUnitaries G N := by
  intro V hv
  exact h.dilate P R ha hp hr (KrausFamily.single V.val)
    (KrausFamily.isUnitary_single V.property).isTP ea (fun _ => hv)
    ⟨fun _ => z, fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
