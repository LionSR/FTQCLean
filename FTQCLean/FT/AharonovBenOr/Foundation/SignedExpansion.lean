/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.RecursionDepth
import FTQCLean.FT.Location.RecordChronology
import FTQCLean.ForMathlib.Probability.BooleanMoebius

/-!
# Signed inclusive fault expansions

Inclusive bounds from differences at single locations, their recursion over the levels, and the
resulting output error and threshold constants.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

section

open RecordChronology PhysicalClock

/-!
## Signed inclusive bounds on a shared physical clock

Aharonov–Ben-Or, SIAM §8. The fields below are finite group-valued
weights, never probabilities. To push an event through a shared address
map one needs an *equality* of physical events. To push through a
rectangle flag one needs inclusion–exclusion on its restricted clock.
The estimate deliberately sacrifices the numerical constant.
-/

section

variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup V]

/-- Every inclusive sum has a bound relative to the same input gauge.
Individual exclusive weights need not be small or positive. -/
def Bounded (g : Gauge V) (W : Finset A → V) (b q : ℝ) : Prop :=
  ∀ S : Finset A, g.size (∑ F with S ⊆ F, W F) ≤ q ^ S.card * b

def push (mark : Finset A → Finset B) (W : Finset A → V) (S : Finset B) : V :=
  ∑ F with mark F = S, W F

omit [DecidableEq A] in
theorem push_sum (mark : Finset A → Finset B) (W : Finset A → V)
    (P : Finset B → Prop) [DecidablePred P] :
    (∑ S with P S, push mark W S) = ∑ F with P (mark F), W F := by
  unfold push
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext F
  simp

variable {g : Gauge V} {W : Finset A → V} {b q : ℝ}

/-- If a request includes no padding, the event is exactly that all
requested *physical* occurrences were marked. The stochastic subset
bound alone would be unsound for signed weights. -/
theorem Bounded.pull (wire : B → Option A) {μ : ℕ} (hm : ReuseLE wire μ)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (h : Bounded g W b (q ^ μ)) :
    Bounded g (push (PhysicalClock.pull wire) W) b q := by
  intro S
  rw [push_sum]
  by_cases hs : ∃ F, S ⊆ PhysicalClock.pull wire F
  · obtain ⟨G, hG⟩ := hs
    have he (F : Finset A) : S ⊆ PhysicalClock.pull wire F ↔ requests wire S ⊆ F := by
      refine ⟨requests_subset wire, fun hr i hi => ?_⟩
      obtain ⟨a, _, hw⟩ := (mem_pull _ _ _).mp (hG hi)
      exact (mem_pull _ _ _).mpr ⟨a, hr ((mem_requests _ _ _).mpr ⟨i, hi, hw⟩), hw⟩
    simp_rw [he]
    apply (h _).trans
    rw [← pow_mul]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq hq1 (card_le_requests wire hm hG)) hb
  · have he (F : Finset A) : ¬ S ⊆ PhysicalClock.pull wire F := fun hf => hs ⟨F, hf⟩
    simpa [he] using mul_nonneg (pow_nonneg hq S.card) hb

/-- Boolean Möbius inversion, valid for a trace gauge even when it is
not the default norm of the matrix type. -/
theorem Bounded.exact_trace (h : Bounded g W b q) (C X : Finset A) :
    g.size (∑ F with F ∩ C = X, W F) ≤ ∑ Y ∈ Icc X C, q ^ Y.card * b := by
  rw [sum_inter_eq_eq_sum_Icc]
  refine (g.sum_le _ _).trans (sum_le_sum fun Y _ => ?_)
  refine (g.zsmul_le _ _).trans ?_
  simpa using h Y

/-- A local event depending only on the intersection with C and
requiring at least t occurrences. The factor 4^|C| counts possible
exact intersections and their inclusion–exclusion supersets. -/
theorem Bounded.restricted (h : Bounded g W b q) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (C : Finset A) (t : ℕ) (P : Finset A → Prop) [DecidablePred P]
    (hP : ∀ F, P F ↔ P (F ∩ C)) (ht : ∀ F, P F → t ≤ F.card) :
    g.size (∑ F with P F, W F) ≤ 4 ^ C.card * q ^ t * b := by
  have he : (∑ X ∈ C.powerset with P X, ∑ F with F ∩ C = X, W F) =
      ∑ F with P F, W F := by
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext F
    simp [← hP F]
  have hc : ((C.powerset.filter P).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
    exact_mod_cast (card_filter_le C.powerset P).trans (card_powerset C).le
  rw [← he]
  refine (g.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _X ∈ C.powerset with P _X, 2 ^ C.card * (q ^ t * b) := by
      apply sum_le_sum
      intro X hx
      apply (h.exact_trace C X).trans
      have hY : ((Icc X C).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
        have hsub : Icc X C ⊆ C.powerset := fun Y hy => mem_powerset.mpr (mem_Icc.mp hy).2
        exact_mod_cast (card_le_card hsub).trans (card_powerset C).le
      calc
        _ ≤ ∑ _Y ∈ Icc X C, q ^ t * b := sum_le_sum fun Y hy =>
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq hq1
            ((ht X (mem_filter.mp hx).2).trans (card_le_card (mem_Icc.mp hy).1))) hb
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hY (by positivity)
    _ ≤ (2 : ℝ) ^ C.card * (2 ^ C.card * (q ^ t * b)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num; ring

/-- Inclusion–exclusion over the failed top-level rectangles. -/
theorem Bounded.nonempty (h : Bounded g W b q) :
    g.size (∑ F with F.Nonempty, W F) ≤ ((1 + q) ^ Fintype.card A - 1) * b := by
  let z (S : Finset A) := (-1 : ℤ) ^ S.card • ∑ F with S ⊆ F, W F
  have hempty : univ.filter (fun S : Finset A => ¬ S.Nonempty) = {∅} := by
    ext S
    simp [not_nonempty_iff_eq_empty]
  have split (f : Finset A → V) : (∑ S with S.Nonempty, f S) + f ∅ = ∑ S, f S := by
    simpa only [hempty, sum_singleton] using
      sum_filter_add_sum_filter_not univ (fun S : Finset A => S.Nonempty) f
  have hid : W ∅ = ∑ S, z S := by
    simpa [z] using eq_sum_superset_neg_one_pow_smul W ∅
  have he : (∑ S with S.Nonempty, W S) = (-1 : ℤ) • (∑ S with S.Nonempty, z S) := by
    have hs := split z
    have hz : z ∅ = ∑ S, W S := by simp [z]
    rw [hz, ← hid, ← split W] at hs
    rw [neg_smul, one_smul]
    have hh : (∑ S with S.Nonempty, W S) + (∑ S with S.Nonempty, z S) + W ∅ =
        0 + W ∅ := by
      rw [add_comm (∑ S with S.Nonempty, W S), add_assoc, hs, zero_add]
    exact eq_neg_of_add_eq_zero_left (add_right_cancel hh)
  have hc : (∑ S : Finset A with S.Nonempty, q ^ S.card) = (1 + q) ^ Fintype.card A - 1 := by
    have hall : (∑ S : Finset A, q ^ S.card) = (1 + q) ^ Fintype.card A := by
      have hprod := prod_add (s := (univ : Finset A)) (fun _ => q) (fun _ => (1 : ℝ))
      simpa [add_comm, prod_const] using hprod.symm
    have ht := sum_filter_add_sum_filter_not univ (fun S : Finset A => S.Nonempty)
      (fun S => q ^ S.card)
    rw [hempty, sum_singleton, hall, card_empty, pow_zero] at ht
    exact eq_sub_of_add_eq ht
  rw [he, ← hc, sum_mul]
  refine (g.zsmul_le _ _).trans ?_
  simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul]
  refine (g.sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  unfold z
  exact (g.zsmul_le _ _).trans (by simpa using h S)

end

noncomputable section

/-!
## Recursive signed reduction for the actual forest of flags

The conclusion bounds the gauge of a sum of signed histories. It is
obtained by recursively pushing those same histories, rather than by
assuming a bound on coarse histories or a probability law for amplitudes.
At each level the restricted region contains just the children of the
requested parents. Overlap in the original physical clock is paid once.
-/

section

variable {A B C V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [AddCommGroup V] {m r k : ℕ}

omit [DecidableEq A] [Fintype C] in
theorem push_comp (u : Finset A → Finset B) (v : Finset B → Finset C)
    (W : Finset A → V) : push v (push u W) = push (fun F => v (u F)) W :=
  funext fun S => push_sum u W (fun T => v T = S)

def row (F : Finset (B × Fin m)) (i : B) : Finset (Fin m) :=
  univ.filter fun j => (i, j) ∈ F

def promote (k : ℕ) (F : Finset (B × Fin m)) : Finset B :=
  univ.filter fun i => k < (row F i).card

theorem promote_region (T : Finset B) (F : Finset (B × Fin m)) :
    T ⊆ promote k F ↔ T ⊆ promote k (F ∩ (T ×ˢ univ)) := by
  have he (i : B) (hi : i ∈ T) : row (F ∩ (T ×ˢ univ)) i = row F i := by
    ext j
    simp [row, hi]
  constructor <;> intro h i hi <;> simpa only [promote, mem_filter, he i hi] using h hi

theorem promote_card (T : Finset B) (F : Finset (B × Fin m)) (h : T ⊆ promote k F) :
    (k + 1) * T.card ≤ F.card := by
  have hc (i : B) : (row F i).card = (F.filter fun x => x.1 = i).card := by
    let e : Fin m ↪ B × Fin m := ⟨Prod.mk i, fun _ _ he => congrArg Prod.snd he⟩
    have he (j : Fin m) : e j = (i, j) := rfl
    rw [← card_map e]
    congr 1
    ext ⟨a, j⟩
    by_cases ha : a = i
    · subst a
      simp [row, he]
    · simp [row, he, ha, Ne.symm ha]
  calc
    _ = ∑ _i ∈ T, (k + 1) := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ T, (F.filter fun x => x.1 = i).card :=
      sum_le_sum fun i hi => by rw [← hc]; exact (mem_filter.mp (h hi)).2
    _ ≤ F.card := by
      rw [sum_card_fiberwise_eq_card_filter F T Prod.fst]
      exact card_filter_le _ _

variable {g : Gauge V} {b q : ℝ}

/-- The one-level estimate applies simultaneously to every queried
set of parents, even when the underlying weights have arbitrary signs. -/
theorem Bounded.promote {W : Finset (B × Fin m) → V} (h : Bounded g W b q)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    Bounded g (push (SignedClock.promote k) W) b (4 ^ m * q ^ (k + 1)) := by
  intro T
  rw [push_sum]
  apply (h.restricted hb hq hq1 (T ×ˢ univ) ((k + 1) * T.card)
    (fun F => T ⊆ SignedClock.promote k F) (promote_region T) (promote_card T)).trans
  rw [card_product, card_univ, Fintype.card_fin, Nat.mul_comm T.card m, pow_mul,
    pow_mul, mul_pow]

/-- Pull out one level of the physical address. -/
def regroup (B : Type) (m r : ℕ) :
    ((B × Fin m) × Address m r) → Option (B × Address m (r + 1)) :=
  fun x => some (x.1.1, (x.1.2, x.2))

theorem regroup_reuse (B : Type) [Fintype B] [DecidableEq B] (m r : ℕ) :
    ReuseLE (regroup B m r) 1 := by
  apply reuseLE_one
  rintro ⟨⟨b, i⟩, a⟩ ⟨⟨c, j⟩, d⟩ _ hu hv
  have h := Option.some.inj (hu.trans hv.symm)
  change (b, (i, a)) = (c, (j, d)) at h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

theorem classify_succ (F : Finset (B × Address m (r + 1))) :
    classify k F = promote k (classify k (pull (regroup B m r) F)) := by
  have hl (i : B) (j : Fin m) :
      Address.faultLabels (slot m r (i, j)) (pull (regroup B m r) F) =
        (Address.faultLabels (slot m (r + 1) i) F) j := by
    change Address.label (fun a => decide (slot m r (i, j) a ∈ pull (regroup B m r) F)) =
      Address.label (fun a => decide (slot m (r + 1) i (j, a) ∈ F))
    congr 1
    funext a
    change decide (((i, j), a) ∈ pull (regroup B m r) F) =
      decide (((i, (j, a)) : B × Address m (r + 1)) ∈ F)
    simp [mem_pull, regroup]
  ext i
  simp only [classify, promote, mem_filter, mem_univ, true_and, Labels.bad, decide_eq_true_eq,
    tally_eq_filter_card, row]
  simp only [hl]

def rate (m k : ℕ) (q : ℝ) (r : ℕ) : ℝ := (fun x : ℝ => 4 ^ m * x ^ (k + 1))^[r] q

theorem rate_eq (m k : ℕ) (q : ℝ) (r : ℕ) :
    rate m k q r = q * (4 ^ m * q ^ k) ^ (∑ j ∈ range r, (k + 1) ^ j) := by
  rw [rate, iterate_mul_pow]

theorem rate_bounds (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) (r : ℕ) :
    0 ≤ rate m k q r ∧ rate m k q r ≤ 1 := by
  rw [rate_eq]
  exact ⟨by positivity, (mul_le_of_le_one_right hq
    (pow_le_one₀ (by positivity) hc)).trans hq1⟩

theorem Bounded.classify {W : Finset (B × Address m r) → V} (h : Bounded g W b q)
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) :
    Bounded g (push (PhysicalClock.classify k) W) b (rate m k q r) := by
  induction r generalizing B with
  | zero =>
    let e : B → Option (B × Address m 0) := fun i => some (i, ())
    have hm : ReuseLE e 1 := reuseLE_one _ fun _ _ _ hi hj =>
      congrArg Prod.fst (Option.some.inj (hi.trans hj.symm))
    have he : PhysicalClock.classify (B := B) (m := m) (r := 0) k = PhysicalClock.pull e := by
      funext F
      ext i
      rw [PhysicalClock.classify, mem_filter, mem_pull]
      change (i ∈ univ ∧ decide (((i, ()) : B × Address m 0) ∈ F) = true) ↔
        ∃ a ∈ F, some (i, ()) = some a
      constructor
      · intro hi
        exact ⟨(i, ()), of_decide_eq_true hi.2, rfl⟩
      · rintro ⟨a, ha, he⟩
        have ha' : ((i, ()) : B × Address m 0) = a := Option.some.inj he
        subst a
        exact ⟨mem_univ _, decide_eq_true ha⟩
    rw [he, rate, Function.iterate_zero_apply]
    exact Bounded.pull e hm hb hq hq1 (by simpa only [pow_one] using h)
  | succ r ih =>
    have h' : Bounded g (push (PhysicalClock.pull (regroup B m r)) W) b q :=
      Bounded.pull _ (regroup_reuse B m r) hb hq hq1 (by simpa only [pow_one] using h)
    have hq' := rate_bounds hq hq1 hc r
    have hu := (ih h').promote hb hq'.1 hq'.2 k
    rw [push_comp, push_comp] at hu
    have he : PhysicalClock.classify (B := B) (m := m) (r := r + 1) k =
        fun F => SignedClock.promote k
          (PhysicalClock.classify k (PhysicalClock.pull (regroup B m r) F)) :=
      funext classify_succ
    rw [he, rate, Function.iterate_succ_apply']
    exact hu

theorem Bounded.coarse {W : Finset A → V} (wire : B × Address m r → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) (h : Bounded g W b (q ^ μ))
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) :
    Bounded g (push (PhysicalClock.coarse wire k) W) b (rate m k q r) := by
  have hh := (Bounded.pull wire hm hb hq hq1 h).classify hb hq hq1 hc
  rw [push_comp] at hh
  exact hh

/-- Bad-evolution bound with the actual number of top-level locations.
The factor for this number cannot be dropped. -/
theorem bad_le {W : Finset A → V} (wire : B × Address m r → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) (h : Bounded g W b (q ^ μ))
    (hb : 0 ≤ b) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hc : 4 ^ m * q ^ k ≤ 1) :
    g.size (∑ F with (PhysicalClock.coarse wire k F).Nonempty, W F) ≤
      ((1 + rate m k q r) ^ Fintype.card B - 1) * b := by
  rw [← push_sum _ _ Finset.Nonempty]
  exact (Bounded.coarse wire hm h hb hq hq1 hc).nonempty

end

/-!
## Signed threshold constants with the final location count

The gauge is charged for all nonempty sets of bad roots jointly. The
cardinality factor is retained, including in the level chosen before
the device errors are specified. The factor two below is a geometric
series estimate valid when the aggregate rate is at most one half.
-/

section

def limit (m : ℕ) : ℝ := 1 / (2 * 4 ^ m)

def depth (k v : ℕ) (ε : ℝ) : ℕ := PhysicalClock.depth k v (min (ε / 2) (1 / 2))

theorem limit_pos (m : ℕ) : 0 < limit m := by unfold limit; positivity

theorem limit_le (m : ℕ) : limit m ≤ 1 := by
  rw [limit, div_le_iff₀ (by positivity)]
  linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := m)]

theorem limit_gain (m : ℕ) {k : ℕ} (hk : 0 < k) : 4 ^ m * limit m ^ k ≤ 1 / 2 := by
  have he : limit m ^ k ≤ limit m := by
    simpa only [pow_one] using pow_le_pow_of_le_one (limit_pos m).le (limit_le m) hk
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (4 : ℝ) ^ m)).trans
  rw [limit, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem bernoulli (v : ℕ) {q : ℝ} (hq : 0 ≤ q) :
    (1 + q) ^ v * (1 - (v : ℝ) * q) ≤ 1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    apply le_trans _ ih
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (sq_nonneg q)]

theorem nonempty_estimate (v : ℕ) {q : ℝ} (hq : 0 ≤ q) (hv : (v : ℝ) * q ≤ 1 / 2) :
    (1 + q) ^ v - 1 ≤ 2 * ((v : ℝ) * q) := by
  have h := bernoulli v hq
  have hp : (1 : ℝ) ≤ (1 + q) ^ v := one_le_pow₀ (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]

theorem rate_at_depth (m v : ℕ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    (1 + rate m k (limit m) (depth k v ε)) ^ v - 1 ≤ ε := by
  have hp := limit_pos m
  have hc := limit_gain m hk
  have ht : (v : ℝ) * rate m k (limit m) (depth k v ε) ≤ min (ε / 2) (1 / 2) := by
    rw [rate_eq, ← mul_assoc, depth]
    apply le_trans _ (geometric_at_depth v hk (by positivity))
    exact mul_le_mul
      ((mul_le_of_le_one_right (Nat.cast_nonneg v) (limit_le m)).trans
        (le_add_of_nonneg_right zero_le_one))
      (pow_le_pow_left₀ (by positivity) hc _) (by positivity) (by positivity)
  have he := rate_bounds hp.le (limit_le m) (hc.trans (by norm_num)) (depth k v ε)
  apply (nonempty_estimate v he.1 (ht.trans (min_le_right _ _))).trans
  linarith [ht.trans (min_le_left _ _)]

variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup V] {m k : ℕ} {ε b : ℝ} {g : Gauge V} {W : Finset A → V}

/-- Works for the gauge of a signed superoperator evaluated at an
input state, or for a signed classical observation. -/
theorem signed_bad_at_depth (hk : 0 < k) (hε : 0 < ε)
    (wire : B × Address m (depth k (Fintype.card B) ε) → Option A)
    {μ : ℕ} (hm : ReuseLE wire μ) (h : Bounded g W b (limit m ^ μ)) (hb : 0 ≤ b) :
    g.size (∑ F with (PhysicalClock.coarse wire k F).Nonempty, W F) ≤ ε * b :=
  (bad_le wire hm h hb (limit_pos m).le (limit_le m)
    ((limit_gain m hk).trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (rate_at_depth m (Fintype.card B) hk hε) hb)

end

end

end

/-!
## Exact mixed differences of an executed circuit

The set function is a measured output for every hybrid choice of
devices. Its coefficients are determined by the identity that the
sum over all subdraws of F equals the actual hybrid at F. Hence
summing all coefficients gives exactly the all-physical output.
No sign, trace or independence hypothesis is needed here.
-/

noncomputable section

variable {A V : Type} [DecidableEq A] [AddCommGroup V]

private theorem proper {F G : Finset A} (h : G ∈ F.powerset.erase F) : G ⊂ F :=
  (mem_powerset.mp (mem_erase.mp h).2).ssubset_of_ne (mem_erase.mp h).1

def coefficients (T : Finset A → V) (F : Finset A) : V :=
  T F - ∑ G ∈ (F.powerset.erase F).attach, coefficients T G.val
termination_by F.card
decreasing_by exact card_lt_card (proper G.property)

theorem coefficients_eq (T : Finset A → V) (F : Finset A) :
    coefficients T F = T F - ∑ G ∈ F.powerset.erase F, coefficients T G := by
  rw [coefficients, sum_attach]

theorem subdraws (T : Finset A → V) (F : Finset A) :
    ∑ G ∈ F.powerset, coefficients T G = T F := by
  rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : F ⊆ F)), coefficients_eq T F]
  abel

omit [DecidableEq A] in
theorem subdraw_unique (D E : Finset A → V) (F : Finset A)
    (h : ∀ S ⊆ F, ∑ G ∈ S.powerset, D G = ∑ G ∈ S.powerset, E G) :
    D F = E F := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have he := h F Subset.rfl
    have hm : F ∈ F.powerset := mem_powerset.mpr Subset.rfl
    rw [← sum_erase_add _ D hm, ← sum_erase_add _ E hm,
      sum_congr (s₂ := F.powerset.erase F) (g := E) rfl
        (fun G hG => ih G (proper hG) fun S hS => h S (hS.trans (proper hG).1))] at he
    exact add_left_cancel he

theorem coefficients_congr {F : Finset A} {T U : Finset A → V}
    (h : ∀ G ⊆ F, T G = U G) : coefficients T F = coefficients U F :=
  subdraw_unique _ _ _ fun S hS => by rw [subdraws, subdraws, h S hS]

theorem coefficients_empty (T : Finset A → V) : coefficients T ∅ = T ∅ := by
  simpa using subdraws T ∅

theorem coefficients_zero {T : Finset A → V} {F : Finset A} (hF : F.Nonempty)
    (h : ∀ G ⊆ F, T G = T ∅) : coefficients T F = 0 := by
  let E (G : Finset A) := if G = ∅ then T ∅ else 0
  have he : coefficients T F = E F := by
    refine subdraw_unique _ _ _ fun S hS => ?_
    rw [subdraws, h S hS]
    simp [E]
  simpa [E, hF.ne_empty] using he

/-- An insensitive coordinate contributes no term containing it. -/
theorem coefficients_idle (T : Finset A → V) (i : A) (hi : ∀ G, T G = T (G.erase i))
    {F : Finset A} (hF : i ∈ F) : coefficients T F = 0 := by
  let E (G : Finset A) := if i ∈ G then 0 else coefficients T G
  have he : coefficients T F = E F := by
    refine subdraw_unique _ _ _ fun S _ => ?_
    have hfilter : S.powerset.filter (fun G => i ∉ G) = (S.erase i).powerset := by
      ext G
      rw [mem_filter, mem_powerset, mem_powerset]
      exact ⟨fun h a ha => mem_erase.mpr ⟨fun he => h.2 (he ▸ ha), h.1 ha⟩,
        fun h => ⟨fun _ ha => (mem_erase.mp (h ha)).2,
          fun ha => (mem_erase.mp (h ha)).1 rfl⟩⟩
    rw [subdraws, hi S, ← subdraws T (S.erase i), ← hfilter, sum_filter]
    refine sum_congr rfl fun G _ => ?_
    simp only [E, ite_not]
  simpa [E, hF] using he

theorem coefficients_affine [Module ℝ V] (T U P N : Finset A → V) (δ : ℝ)
    (h : ∀ F, T F - U F = δ • (P F - N F)) (F : Finset A) :
    coefficients T F - coefficients U F = δ • (coefficients P F - coefficients N F) := by
  refine subdraw_unique (fun G => coefficients T G - coefficients U G)
    (fun G => δ • (coefficients P G - coefficients N G)) F fun S _ => ?_
  rw [sum_sub_distrib, ← smul_sum, sum_sub_distrib, subdraws, subdraws, subdraws, subdraws]
  exact h S

variable [Fintype A]

def inclusive (D : Finset A → V) (S : Finset A) : V := ∑ F with S ⊆ F, D F

theorem inclusive_empty (T : Finset A → V) :
    inclusive (coefficients T) ∅ = T univ := by
  simpa [inclusive] using subdraws T univ

end

end FTQCLean.AharonovBenOr.SignedClock

end

/-!
## Signed inclusive bounds from single-location differences

The device at a physical port can be ideal, actual, or one of two
normalized comparison channels. A local perturbation is represented
by δ times the difference of the two comparison channels. The same
local identity must hold with all the other operations fixed. Applying
it recursively on the requested coordinates proves the inclusive
bound, without sampling a positive distribution of fault paths.
-/

section

open Finset Function

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology

noncomputable section

inductive Mode where
  | ideal
  | actual
  | plus
  | minus
  deriving DecidableEq, Fintype

variable {A V : Type} [DecidableEq A] [AddCommGroup V] [Module ℝ V]

def mask (x : A → Mode) (F : Finset A) (i : A) := if i ∈ F then x i else Mode.ideal

def Difference (T : (A → Mode) → V) (δ : A → ℝ) : Prop :=
  ∀ (i : A) (x : A → Mode),
    T (update x i .actual) - T (update x i .ideal) =
      δ i • (T (update x i .plus) - T (update x i .minus))

variable (T : (A → Mode) → V) {δ : A → ℝ}

def paths (x : A → Mode) : Finset A → V := coefficients fun F => T (mask x F)

theorem mask_update (x : A → Mode) (i : A) (a : Mode) (F : Finset A) :
    mask (update x i a) F = update (mask x F) i (if i ∈ F then a else .ideal) := by
  funext j
  by_cases h : j = i
  · subst j; simp [mask]
  · simp [mask, update_of_ne h]

theorem path_split (h : Difference T δ) (i : A) (x : A → Mode) (F : Finset A) :
    paths T (update x i .actual) F - paths T (update x i .ideal) F =
      δ i • (paths T (update x i .plus) F - paths T (update x i .minus) F) := by
  apply coefficients_affine
  intro S
  by_cases hi : i ∈ S
  · simp only [mask_update, ite_eq_left hi, h i]
  · simp [mask_update, hi]

omit [Module ℝ V] in
theorem path_insert (i : A) (x : A → Mode) (S F : Finset A) :
    (if insert i S ⊆ F then paths T x F else 0) =
      if S ⊆ F then paths T x F - paths T (update x i .ideal) F else 0 := by
  simp only [insert_subset_iff]
  by_cases hi : i ∈ F
  · have hh : paths T (update x i .ideal) F = 0 := by
      refine coefficients_idle _ i (fun G => ?_) hi
      apply congrArg T
      funext j
      by_cases hj : j = i
      · subst j; simp [mask]
      · simp [mask, hj]
    simp [hi, hh]
  · have hh : paths T x F = paths T (update x i .ideal) F := by
      refine coefficients_congr fun G hG => ?_
      apply congrArg T
      funext j
      by_cases hj : j = i
      · subst j; simp [mask, show i ∉ G from fun h => hi (hG h)]
      · simp [mask, hj]
    simp [hi, hh]

variable [Fintype A]

theorem inclusive_insert (h : Difference T δ) (i : A) (x : A → Mode) (S : Finset A)
    (hi : x i = .actual) :
    inclusive (paths T x) (insert i S) =
      δ i • (inclusive (paths T (update x i .plus)) S -
        inclusive (paths T (update x i .minus)) S) := by
  unfold inclusive
  rw [← sum_sub_distrib, smul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  rw [path_insert]
  have he := path_split T h i x F
  rw [← hi, update_eq_self] at he
  split <;> simp [he]

omit [Module ℝ V] in
theorem total (x : A → Mode) : inclusive (paths T x) ∅ = T x := by
  have he : mask x univ = x := by ext; simp [mask]
  rw [paths, inclusive_empty, he]

variable (g : Gauge V)

/-- Positive comparison channels allow a norm bound by the sum of
their individual masses. -/
theorem inclusive_le (h : Difference T δ) {q b : ℝ} (hd : ∀ i, 0 ≤ δ i)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hδ : ∀ i, 2 * δ i ≤ q)
    (hs : ∀ (a : ℝ) (u v : V), 0 ≤ a →
      g.size (a • (u - v)) ≤ a * (g.size u + g.size v))
    (ht : ∀ x, g.size (T x) ≤ b)
    (S : Finset A) (x : A → Mode) (hx : ∀ i ∈ S, x i = .actual) :
    g.size (inclusive (paths T x) S) ≤ q ^ S.card * b := by
  induction S using Finset.induction_on generalizing x with
  | empty => simpa [total] using ht x
  | @insert i S hi ih =>
    rw [inclusive_insert T h i x S (hx i (mem_insert_self _ _)), card_insert_of_notMem hi]
    have he (a : Mode) : g.size (inclusive (paths T (update x i a)) S) ≤ q ^ S.card * b :=
      ih _ fun j hj => by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hx j (mem_insert_of_mem hj)
    apply (hs _ _ _ (hd i)).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (he .plus) (he .minus)) (hd i)).trans
    calc
      _ = 2 * δ i * (q ^ S.card * b) := by ring
      _ ≤ q * (q ^ S.card * b) := mul_le_mul_of_nonneg_right (hδ i) (by positivity)
      _ = _ := by ring

theorem bounded_of_difference (h : Difference T δ) {q b : ℝ} (hd : ∀ i, 0 ≤ δ i)
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hδ : ∀ i, 2 * δ i ≤ q)
    (hs : ∀ (a : ℝ) (u v : V), 0 ≤ a →
      g.size (a • (u - v)) ≤ a * (g.size u + g.size v))
    (ht : ∀ x, g.size (T x) ≤ b) :
    Bounded g (paths T (fun _ => .actual)) b q :=
  fun S => inclusive_le T g h hd hq hb hδ hs ht S _ (fun _ _ => rfl)

end

end FTQCLean.AharonovBenOr.SignedClock

end

/-!
## Signed output error after recursive physical reduction

The bad contribution is an equality of signed outputs. Every nonempty
good coefficient vanishes, since all its subdraws deliver the same
state. Only the normalized output of an executed circuit is treated
as a probability distribution.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

noncomputable section

def variation (O : Type) [Fintype O] : Gauge (O → ℝ) where
  size x := ∑ o, |x o|
  nonneg _ := sum_nonneg fun _ _ => abs_nonneg _
  zero := by simp
  add_le x y := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    exact fun o _ => abs_add_le _ _
  zsmul_le z x := by
    simp [zsmul_eq_mul, abs_mul, mul_sum]

variable {O : Type} [Fintype O]

theorem variation_le (a : ℝ) (x y : O → ℝ) (ha : 0 ≤ a) :
    (variation O).size (a • (x - y)) ≤ a * ((variation O).size x + (variation O).size y) := by
  simp only [variation, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, abs_mul, abs_of_nonneg ha,
    ← mul_sum, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun o _ => abs_sub _ _) ha

theorem variation_prob {x : O → ℝ} (h : IsProbDist x) : (variation O).size x = 1 := by
  simp only [variation, abs_of_nonneg (h.nonneg _), h.sum_eq_one]

variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup V] {m r k : ℕ}

theorem classify_mono {F G : Finset (B × Address m r)} (h : F ⊆ G) :
    classify k F ⊆ classify k G := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have he : Labels.Contained (Address.faultLabels (slot _ _ i) F)
      (Address.faultLabels (slot _ _ i) G) := by
    rw [Address.contained_iff]
    simp only [Address.faultLabels, Address.get_label, decide_eq_true_eq]
    exact fun _ ha => h ha
  exact he.bad_mono (mem_filter.mp hi).2

theorem error_expansion (T : (A → Mode) → V) (x : A → Mode)
    (bad : Finset A → Prop) [DecidablePred bad] (hm : ∀ F G, F ⊆ G → bad F → bad G)
    (h₀ : ¬bad ∅) (u : V) (hg : ∀ F, ¬bad F → T (mask x F) = u) :
    T x - u = ∑ F with bad F, paths T x F := by
  have he : (∑ F, paths T x F) = T x := by simpa [inclusive] using total T x
  have hc : ∑ F with ¬bad F, paths T x F = u := by
    rw [sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨mem_univ _, h₀⟩)]
    · exact (coefficients_empty _).trans (hg ∅ h₀)
    · intro F hF hn
      refine coefficients_zero (ne_empty_iff_nonempty.mp hn) fun G hG => ?_
      exact (hg G (fun hb => (mem_filter.mp hF).2 (hm G F hG hb))).trans (hg ∅ h₀).symm
  rw [← he, ← sum_filter_add_sum_filter_not univ bad, hc, add_sub_cancel_right]

theorem readout_le (T : (B × Address m r → Mode) → O → ℝ) (hk : 0 < k)
    {δ : B × Address m r → ℝ} (h : Difference T δ) (hd : ∀ i, 0 ≤ δ i)
    (hδ : ∀ i, 2 * δ i ≤ limit m) (ht : ∀ x, IsProbDist (T x))
    (h₀ : classify k (∅ : Finset (B × Address m r)) = ∅)
    (u : O → ℝ) (hg : ∀ F, classify k F = ∅ → T (mask (fun _ => .actual) F) = u) :
    totalVariationDistance (T (fun _ => .actual)) u ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card B - 1) := by
  have hw := bounded_of_difference T (variation O) h hd (limit_pos m).le zero_le_one hδ
    variation_le (fun x => (variation_prob (ht x)).le)
  have he := error_expansion T (fun _ => .actual) (fun F => (classify k F).Nonempty)
    (fun _ _ hFG hh => hh.mono (classify_mono hFG)) (by simp [h₀]) u
    (fun F hF => hg F (not_nonempty_iff_eq_empty.mp hF))
  rw [totalVariationDistance_eq_half_mul]
  change (1 / 2 : ℝ) * (variation O).size (T (fun _ => .actual) - u) ≤ _
  rw [he, ← push_sum _ _ Finset.Nonempty]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_one] using (hw.classify zero_le_one (limit_pos m).le (limit_le m)
    ((limit_gain m hk).trans (by norm_num))).nonempty

end

end FTQCLean.AharonovBenOr.SignedClock

end
