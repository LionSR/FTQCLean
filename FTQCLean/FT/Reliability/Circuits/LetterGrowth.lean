/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Growth of the counts of three Pauli letters

For each of two sites, select a letter and increase its count by
the sum of the two unselected counts on the other site. This is the
rule of separate propagation through an entangling two-qubit Clifford,
up to permutations. The quadratic costs summed over the sites can
increase by a factor at most ρ², where ρ³ = ρ² + ρ + 1 and ρ > 0.
The variables are real and no integrality assumption is needed.
-/

namespace Reliability.LetterGrowth

noncomputable section

/-- Reciprocal of the growth rate. -/
structure Root (r : ℝ) : Prop where
  pos : 0 < r
  cubic : r + r ^ 2 + r ^ 3 = 1

variable {r : ℝ}

theorem root_exists : ∃ r : ℝ, Root r := by
  let f := fun x : ℝ ↦ x + x ^ 2 + x ^ 3
  have hc : ContinuousOn f (Set.Icc 0 1) := by unfold f; fun_prop
  have h : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by norm_num [Set.mem_Icc, f]
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one hc h
  refine ⟨x, ?_, he⟩
  exact lt_of_le_of_ne hx.1 (by rintro rfl; norm_num [f] at he)

theorem Root.bounds (h : Root r) :
    0.54368 < r ∧ r < 0.54370 ∧ 0.29558 < r ^ 2 ∧ r ^ 2 < 0.29561 := by
  have hc := h.cubic
  have hp := h.pos
  have lo : 0.54368 < r := by
    by_contra! hle
    have hs := mul_self_le_mul_self hp.le hle
    have ht := mul_le_mul hs hle hp.le (by norm_num)
    nlinarith
  have hi : r < 0.54370 := by
    by_contra! hge
    have hs := mul_self_le_mul_self (by norm_num) hge
    have ht := mul_le_mul hs hge (by norm_num) (mul_self_nonneg r)
    nlinarith
  refine ⟨lo, hi, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- One step multiplies counts in a certain positive linear combination by
this number when no two descendants meet. -/
def rate (r : ℝ) : ℝ := 1 + r + r ^ 2

theorem Root.rate_mul (h : Root r) : rate r * r = 1 := by
  unfold rate
  linarith [h.cubic]

theorem Root.rate_sq (h : Root r) : rate r ^ 2 = rate r + 1 + r := by
  calc
    _ = rate r * (1 + r + r ^ 2) := by rw [pow_two]; rfl
    _ = rate r + rate r * r + rate r * r * r := by ring
    _ = _ := by rw [h.rate_mul]; ring

theorem Root.cubic_rate (h : Root r) : rate r ^ 3 = rate r ^ 2 + rate r + 1 := by
  calc
    _ = rate r * rate r ^ 2 := by ring
    _ = _ := by rw [h.rate_sq]; nlinarith [h.rate_mul, h.rate_sq]

theorem Root.growth (h : Root r) (a b c : ℝ) :
    a + b + c + (rate r - 1) * a + r * b =
      rate r * (a + (rate r - 1) * b + r * c) := by
  have hm := h.rate_mul
  have eq := h.rate_sq
  calc
    _ = rate r * a + (rate r ^ 2 - rate r) * b + rate r * r * c := by rw [eq, hm]; ring
    _ = _ := by ring

/-- A quadratic evaluated on an ordered triple. Sorting comes later. -/
def form (r a b c : ℝ) : ℝ :=
  (4 + 3 * r - r ^ 2) * (a ^ 2 + c ^ 2) + (6 - 4 * r + 6 * r ^ 2) * b ^ 2 +
    6 * a * b + 2 * (5 - 5 * r - r ^ 2) * a * c + 2 * b * c

private theorem powers (h : Root r) :
    r ^ 3 = -r ^ 2 - r + 1 ∧ r ^ 4 = 2 * r - 1 ∧ r ^ 5 = 2 * r ^ 2 - r ∧
    r ^ 6 = -3 * r ^ 2 - 2 * r + 2 ∧ r ^ 7 = r ^ 2 + 5 * r - 3 ∧
    r ^ 8 = 4 * r ^ 2 - 4 * r + 1 ∧ r ^ 9 = -8 * r ^ 2 - 3 * r + 4 ∧
    r ^ 10 = 5 * r ^ 2 + 12 * r - 8 := by
  have e3 : r ^ 3 = -r ^ 2 - r + 1 := by linarith [h.cubic]
  have e4 : r ^ 4 = 2 * r - 1 := by rw [pow_succ, e3]; nlinarith
  have e5 : r ^ 5 = 2 * r ^ 2 - r := by rw [pow_succ, e4]; ring
  have e6 : r ^ 6 = -3 * r ^ 2 - 2 * r + 2 := by rw [pow_succ, e5]; nlinarith
  have e7 : r ^ 7 = r ^ 2 + 5 * r - 3 := by rw [pow_succ, e6]; nlinarith
  have e8 : r ^ 8 = 4 * r ^ 2 - 4 * r + 1 := by rw [pow_succ, e7]; nlinarith
  have e9 : r ^ 9 = -8 * r ^ 2 - 3 * r + 4 := by rw [pow_succ, e8]; nlinarith
  have e10 : r ^ 10 = 5 * r ^ 2 + 12 * r - 8 := by rw [pow_succ, e9]; nlinarith
  exact ⟨e3, e4, e5, e6, e7, e8, e9, e10⟩

private theorem squares (d t p q k l A B C : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hk : 0 < k) (hl : 0 ≤ l)
    (h : p * q * k * d = q * k * A ^ 2 + k * B ^ 2 + p * C ^ 2 + p * q * l * t ^ 2) :
    0 ≤ d := by
  have hd : 0 ≤ p * q * k * d := by rw [h]; positivity
  exact nonneg_of_mul_nonneg_right hd (by positivity)

set_option maxHeartbeats 2400000 in
-- Normalize the degree-ten polynomial in the certificate of nonnegativity.
/-- The selected entry is third at the input and first at the output.
The four real arguments may have either sign in this comparison. -/
theorem first (h : Root r) (a b c t : ℝ) :
    form r (c + t) a b + 9 * (a + b) ^ 2 ≤ rate r ^ 2 * form r a b c + 9 * t ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds
  apply sub_nonneg.mp
  apply squares _ t (r ^ 2 + 15 * r - 5) (35 * r ^ 2 + 12 * r - 1)
    (408 * r ^ 2 - 176 * r + 108) 0
    ((r ^ 2 + 15 * r - 5) * a + (3 * r ^ 2 + 6 * r - 4) * b + (5 * r + 1) * c - 3 * t)
    ((35 * r ^ 2 + 12 * r - 1) * b + (37 * r ^ 2 - 84 * r + 39) * c +
      (54 * r ^ 2 - 100 * r + 32) * t)
    ((408 * r ^ 2 - 176 * r + 108) * c + (646 * r ^ 2 - 284 * r - 62) * t)
  · linarith
  · linarith
  · linarith
  · exact le_rfl
  · obtain ⟨e3, e4, e5, e6, e7, e8, e9, e10⟩ := powers h
    rw [h.rate_sq]
    unfold form rate
    ring_nf
    simp only [e3, e4, e5, e6, e7, e8, e9, e10]
    ring

set_option maxHeartbeats 2400000 in
-- Normalize the degree-ten polynomial in the certificate of nonnegativity.
/-- The increased entry finishes in second place. -/
theorem second (h : Root r) (a b c t : ℝ) :
    form r a (c + t) b + 9 * (a + b) ^ 2 ≤ rate r ^ 2 * form r a b c + 9 * t ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds
  apply sub_nonneg.mp
  apply squares _ t (8 * r ^ 2 + 8 * r - 3) (6 * r ^ 2 + 209 * r - 99)
    (2676 * r ^ 2 - 924 * r - 184) (15820 * r ^ 2 - 8320 * r - 148)
    ((8 * r ^ 2 + 8 * r - 3) * a + (4 * r ^ 2 + 11 * r - 8) * b + (5 * r + 1) * c - 3 * t)
    ((6 * r ^ 2 + 209 * r - 99) * b + (-42 * r ^ 2 + 43 * r + 1) * c +
      (4 * r ^ 2 + 25 * r - 21) * t)
    ((2676 * r ^ 2 - 924 * r - 184) * c + (2624 * r ^ 2 - 416 * r - 572) * t)
  · linarith
  · linarith
  · linarith
  · linarith
  · obtain ⟨e3, e4, e5, e6, e7, e8, e9, e10⟩ := powers h
    rw [h.rate_sq]
    unfold form rate
    ring_nf
    simp only [e3, e4, e5, e6, e7, e8, e9, e10]
    ring

set_option maxHeartbeats 2400000 in
-- Normalize the degree-ten polynomial in the certificate of nonnegativity.
/-- The increased entry finishes in third place. -/
theorem third (h : Root r) (a b c t : ℝ) :
    form r a b (c + t) + 9 * (a + b) ^ 2 ≤ rate r ^ 2 * form r a b c + 9 * t ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds
  apply sub_nonneg.mp
  apply squares _ t (8 * r ^ 2 + 8 * r - 3) (72 * r ^ 2 - 82 * r + 36)
    (1692 * r ^ 2 + 2592 * r - 1908) (9972 * r ^ 2 + 18684 * r - 13104)
    ((8 * r ^ 2 + 8 * r - 3) * a + (3 * r ^ 2 + 6 * r - 6) * b + (r ^ 2 + 10 * r - 1) * c +
      (r ^ 2 + 5 * r - 5) * t)
    ((72 * r ^ 2 - 82 * r + 36) * b + (-18 * r ^ 2 + 90 * r - 26) * c +
      (4 * r ^ 2 + 67 * r - 45) * t)
    ((1692 * r ^ 2 + 2592 * r - 1908) * c + (1800 * r ^ 2 + 1404 * r - 1296) * t)
  · linarith
  · linarith
  · linarith
  · linarith
  · obtain ⟨e3, e4, e5, e6, e7, e8, e9, e10⟩ := powers h
    rw [h.rate_sq]
    unfold form rate
    ring_nf
    simp only [e3, e4, e5, e6, e7, e8, e9, e10]
    ring

/-- Decreasing rearrangement of a triple whose unselected entries a and b
are already in decreasing order. -/
def energy (r a b c : ℝ) : ℝ :=
  if a ≤ c then form r c a b else if b ≤ c then form r a c b else form r a b c

private theorem swap_last (h : Root r) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hbc : b ≤ c) : form r a b c ≤ form r a c b := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds
  have hp : 0 ≤ 2 - 7 * r + 7 * r ^ 2 := by linarith
  have hq : 0 ≤ -4 + 10 * r + 2 * r ^ 2 := by linarith
  apply sub_nonneg.mp
  have he : form r a c b - form r a b c =
      (c - b) * ((2 - 7 * r + 7 * r ^ 2) * (b + c) + (-4 + 10 * r + 2 * r ^ 2) * a) := by
    unfold form
    ring
  rw [he]
  have hc := hb.trans hbc
  exact mul_nonneg (sub_nonneg.mpr hbc)
    (add_nonneg (mul_nonneg hp (add_nonneg hb hc)) (mul_nonneg hq ha))

private theorem swap_outer (r : ℝ) {a b c : ℝ} (hb : 0 ≤ b)
    (hac : a ≤ c) : form r a b c ≤ form r c b a := by
  unfold form
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hac)]

theorem le_energy (h : Root r) {a b c : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) : form r a b c ≤ energy r a b c := by
  unfold energy
  split_ifs with hac hbc
  · exact (swap_outer r hb hac).trans (swap_last h (hb.trans (hba.trans hac)) hb hba)
  · exact swap_last h (hb.trans hba) hb hbc
  · exact le_rfl

/-- Each site pays the square of the outgoing count, with a credit of
the same size for the incoming count. -/
theorem one_site (h : Root r) {a b : ℝ} (hb : 0 ≤ b)
    (hba : b ≤ a) (c t : ℝ) :
    energy r a b (c + t) + 9 * (a + b) ^ 2 ≤ rate r ^ 2 * energy r a b c + 9 * t ^ 2 := by
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (le_energy h (c := c) hb hba) (sq_nonneg _)) _)
  unfold energy
  split_ifs
  · exact first h a b c t
  · exact second h a b c t
  · exact third h a b c t

/-- The two sites together grow in quadratic cost by at most ρ².
The counts on each site other than its selected entry are named in
decreasing order. -/
theorem gate (h : Root r) {a b x y : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hy : 0 ≤ y) (hyx : y ≤ x) (c z : ℝ) :
    energy r a b (c + (x + y)) + energy r x y (z + (a + b)) ≤
      rate r ^ 2 * (energy r a b c + energy r x y z) := by
  linarith [one_site h hb hba c (x + y), one_site h hy hyx z (a + b)]

/-- The nonzero counts 1,r,r² attain equality at every site when
identical triples meet and the smallest count receives the increase. -/
theorem attain (h : Root r) :
    0 < energy r 1 r (r ^ 2) ∧
    energy r 1 r (r ^ 2 + (1 + r)) = rate r ^ 2 * energy r 1 r (r ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds
  have e : energy r 1 r (r ^ 2) = form r 1 r (r ^ 2) := by
    rw [energy, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rw [e]
  constructor
  · have ha : 0 < 4 + 3 * r - r ^ 2 := by linarith
    have hb : 0 < 6 - 4 * r + 6 * r ^ 2 := by linarith
    have hc : 0 < 5 - 5 * r - r ^ 2 := by linarith
    have hr := h.pos
    unfold form
    positivity
  · rw [energy, ite_eq_left (by linarith)]
    have mul : rate r * r ^ 2 = r := by rw [pow_two, ← mul_assoc, h.rate_mul, one_mul]
    calc
      _ = form r (rate r) (rate r * r) (rate r * r ^ 2) := by
        rw [mul, h.rate_mul, show r ^ 2 + (1 + r) = rate r by unfold rate; ring]
      _ = _ := by unfold form; ring

/-- On nonnegative counts the form dominates the square of the sum. -/
theorem sum_sq (h : Root r) {a b c : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hc : 0 ≤ c) :
    (a + b + c) ^ 2 ≤ energy r a b c := by
  refine le_trans ?_ (le_energy h hb hba)
  have ha := hb.trans hba
  obtain ⟨h1, h2, h3, h4⟩ := h.bounds
  have hp : 1 ≤ 4 + 3 * r - r ^ 2 := by linarith
  have hq : 1 ≤ 6 - 4 * r + 6 * r ^ 2 := by linarith
  have hs : 1 ≤ 5 - 5 * r - r ^ 2 := by linarith
  unfold form
  linarith [mul_le_mul_of_nonneg_right hp (add_nonneg (sq_nonneg a) (sq_nonneg c)),
      mul_le_mul_of_nonneg_right hq (sq_nonneg b),
      mul_le_mul_of_nonneg_right hs (mul_nonneg ha hc), mul_nonneg ha hb]

end

end Reliability.LetterGrowth
