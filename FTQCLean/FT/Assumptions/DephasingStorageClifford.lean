/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.JensenTelescope

/-!
# The classical core of the Clifford storage problem under dephasing

Ben-Or, Gottesman and Hassidim (*Quantum refrigerator*, arXiv:1301.1995, Section 7) ask how
long half of an EPR pair can be stored in `n` qubits when every step is a unitary followed by
dephasing of every qubit, without fresh qubits. `FTQCLean.FT.Assumptions.DephasingStorage`
proves `T = O(n / p)`; a repetition code gives `T = Ω(n / (p log (n / ε)))`.

For Clifford protocols (stabilizer initial state, Clifford unitaries, any final decoder) the
state at every time is a mixture of the stabilizer states with a fixed set of generators and a
random sign vector, the *frame*, in `F₂ʳ`. Dephasing adds `M F` to the frame with `F` i.i.d.
Bernoulli(`p`), and a logical Pauli of the reference shifts it by a fixed vector `t`
(`docs/new-results/bgh-log-clifford.tex`, Theorem `thm:frame`). That reduction is proved on
paper only. This file formalizes the classical facts about frames that the note uses. The frame
space is any finite additive group `V`; where the shift by `t` must be an involution we assume
`t + t = 0`.

For a distribution `P` on `V` and a direction `t`:

* `lam t P = ½ ∑ min (P y) (P (y + t))` is the Bayes error for guessing a fair bit `b` from
  `Y + b t`; the note shows that the entanglement infidelity is at least `lam`.
* `tv t P = ½ ∑ |P y - P (y + t)|` is the bias, `tv = 1 - 2 lam` (`tv_eq_one_sub_two_lam`).
* `leCam t P = ½ ∑ (P y - P (y + t))² / (P y + P (y + t))` is the second moment of the
  posterior bias (the triangular discrimination of `P` and its shift), with
  `2 lam ≤ 1 - leCam ≤ 4 lam` (`two_lam_le_one_sub_leCam`, `one_sub_leCam_le_four_lam`).

## Main statements

* `lam_colNoise_ge`, `leCam_colNoise_le`: data processing. Adding an independent column `c`
  with probability `p` cannot lower the Bayes error or raise `leCam`.
* `lam_colNoise_self`, `leCam_colNoise_self`: the logical column. Adding `t` itself with
  probability `p` raises `lam` by exactly `p (1 - 2 lam)` and multiplies `leCam` by `(1 - 2p)²`.
* `tv_conv_le`, `leCam_conv_le`: product rules for independent sums,
  `tv (P * Q) ≤ tv P · tv Q` and `leCam (P * Q) ≤ leCam P · leCam Q`. Applied to the blocks of
  a protocol they give the "genie" bound of the note (Theorem `thm:genie`).
* `storage_bound_of_step`, `storage_bound_of_step_persp`: telescoping and the final
  optimization. If a per-step inequality `leCam' ≤ leCam · (1 - c p exp (-C e / p))` holds along
  the protocol, with entropy productions `e k` summing to at most `E`, and the final Bayes error
  is `ε < 1/8`, then `T log (c p T / (8 ε)) ≤ C E / p`. This is the conditional form of the
  `log` improvement; the per-step inequality itself is Conjecture `conj:beta` of the note and
  is not proved. Its analogue for `lam` is false (the note, Example `ex:mix`).

The real inequalities behind the proofs (Sedrakyan's lemma with zero denominators, telescoping,
Jensen and the final optimization) are in `FTQCLean.ForMathlib.Analysis.JensenTelescope`.
-/

open Finset Real

namespace DephasingStorageClifford

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Bayes error for a fair bit `b` observed through `Y + b t`, `Y ∼ P`:
`½ ∑_y min (P y) (P (y + t))`. -/
noncomputable def lam (t : V) (P : V → ℝ) : ℝ := (1 / 2) * ∑ y, min (P y) (P (y + t))

/-- The bias `½ ∑_y |P y - P (y + t)|`, the total variation distance of `P` and its shift. -/
noncomputable def tv (t : V) (P : V → ℝ) : ℝ := (1 / 2) * ∑ y, |P y - P (y + t)|

/-- The posterior second moment `½ ∑_y (P y - P (y + t))² / (P y + P (y + t))` (Le Cam's
triangular discrimination of `P` and its shift by `t`, halved). -/
noncomputable def leCam (t : V) (P : V → ℝ) : ℝ :=
  (1 / 2) * ∑ y, (P y - P (y + t)) ^ 2 / (P y + P (y + t))

/-- Adding an independent column `c` with probability `p` to the frame. -/
def colNoise (p : ℝ) (c : V) (P : V → ℝ) : V → ℝ := fun y => (1 - p) * P y + p * P (y + c)

/-- Law of the sum of two independent frames. -/
def conv (P Q : V → ℝ) : V → ℝ := fun y => ∑ x, P x * Q (y - x)

lemma sum_shift (f : V → ℝ) (c : V) : ∑ y, f (y + c) = ∑ y, f y :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

omit [Fintype V] in
lemma colNoise_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P : V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (c : V) (y : V) : 0 ≤ colNoise p c P y := by
  unfold colNoise
  have := hP y; have := hP (y + c)
  nlinarith

lemma sum_colNoise (p : ℝ) (c : V) (P : V → ℝ) : ∑ y, colNoise p c P y = ∑ y, P y := by
  simp only [colNoise, Finset.sum_add_distrib, ← Finset.mul_sum, sum_shift]
  ring

/-- `tv = 1 - 2 lam` for a probability distribution. -/
theorem tv_eq_one_sub_two_lam {t : V} {P : V → ℝ} (hsum : ∑ y, P y = 1) :
    tv t P = 1 - 2 * lam t P := by
  have h : ∀ y, |P y - P (y + t)| = P y + P (y + t) - 2 * min (P y) (P (y + t)) := by
    intro y
    rcases le_total (P y) (P (y + t)) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold tv lam
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_shift,
    hsum]
  ring

/-- **Data processing for the Bayes error.** Adding an independent column cannot lower `lam`. -/
theorem lam_colNoise_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t c : V) (P : V → ℝ) :
    lam t P ≤ lam t (colNoise p c P) := by
  unfold lam colNoise
  have key : ∀ y, (1 - p) * min (P y) (P (y + t)) + p * min (P (y + c)) (P (y + c + t)) ≤
      min ((1 - p) * P y + p * P (y + c)) ((1 - p) * P (y + t) + p * P (y + t + c)) := by
    intro y
    rw [show y + t + c = y + c + t by abel]
    have h1 : 0 ≤ 1 - p := by linarith
    refine le_min ?_ ?_
    · have := min_le_left (P y) (P (y + t)); have := min_le_left (P (y + c)) (P (y + c + t))
      nlinarith
    · have := min_le_right (P y) (P (y + t)); have := min_le_right (P (y + c)) (P (y + c + t))
      nlinarith
  have hs : ∑ y, min (P (y + c)) (P (y + c + t)) = ∑ y, min (P y) (P (y + t)) :=
    sum_shift (fun y => min (P y) (P (y + t))) c
  have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => key y)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs] at this
  nlinarith

/-- **Single-column identity.** If the added column is the logical direction itself, the Bayes
error grows by exactly `p (1 - 2 lam)`. -/
theorem lam_colNoise_self {p : ℝ} (hp1 : p ≤ 1 / 2) {t : V} (ht : t + t = 0)
    {P : V → ℝ} (hsum : ∑ y, P y = 1) :
    lam t (colNoise p t P) = lam t P + p * (1 - 2 * lam t P) := by
  rw [← tv_eq_one_sub_two_lam hsum]
  have key : ∀ y, min ((1 - p) * P y + p * P (y + t))
      ((1 - p) * P (y + t) + p * P (y + t + t)) =
      min (P y) (P (y + t)) + p * |P y - P (y + t)| := by
    intro y
    rw [add_assoc, ht, add_zero]
    rcases le_total (P y) (P (y + t)) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith), min_eq_left (by nlinarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith), min_eq_right (by nlinarith)]; ring
  unfold lam tv colNoise
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-! ### The posterior second moment `leCam` -/

/-- **Data processing for `leCam`.** Adding an independent column cannot raise the posterior
second moment. -/
theorem leCam_colNoise_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t c : V) {P : V → ℝ}
    (hP : ∀ y, 0 ≤ P y) : leCam t (colNoise p c P) ≤ leCam t P := by
  have hab : ∀ y, |P y - P (y + t)| ≤ P y + P (y + t) := fun y => by
    rw [abs_le]; constructor <;> linarith [hP y, hP (y + t)]
  have key : ∀ y, (colNoise p c P y - colNoise p c P (y + t)) ^ 2 /
      (colNoise p c P y + colNoise p c P (y + t)) ≤
      (1 - p) * ((P y - P (y + t)) ^ 2 / (P y + P (y + t))) +
      p * ((P (y + c) - P (y + c + t)) ^ 2 / (P (y + c) + P (y + c + t))) := by
    intro y
    have e1 : colNoise p c P y - colNoise p c P (y + t) =
        (1 - p) * (P y - P (y + t)) + p * (P (y + c) - P (y + c + t)) := by
      unfold colNoise; rw [show y + t + c = y + c + t by abel]; ring
    have e2 : colNoise p c P y + colNoise p c P (y + t) =
        (1 - p) * (P y + P (y + t)) + p * (P (y + c) + P (y + c + t)) := by
      unfold colNoise; rw [show y + t + c = y + c + t by abel]; ring
    rw [e1, e2]
    exact sq_add_div_le (by linarith) hp0 (hab y) (hab (y + c))
  have hs := sum_shift (fun y => (P y - P (y + t)) ^ 2 / (P y + P (y + t))) c
  have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => key y)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  rw [hs] at this
  unfold leCam
  nlinarith

/-- **Single-column identity for `leCam`.** If the added column is the logical direction,
`leCam` contracts by exactly `(1 - 2 p)²`. -/
theorem leCam_colNoise_self (p : ℝ) {t : V} (ht : t + t = 0) (P : V → ℝ) :
    leCam t (colNoise p t P) = (1 - 2 * p) ^ 2 * leCam t P := by
  have htt : ∀ y, y + t + t = y := fun y => by rw [add_assoc, ht, add_zero]
  have e1 : ∀ y, colNoise p t P y - colNoise p t P (y + t) = (1 - 2 * p) * (P y - P (y + t)) :=
    fun y => by unfold colNoise; rw [htt]; ring
  have e2 : ∀ y, colNoise p t P y + colNoise p t P (y + t) = P y + P (y + t) :=
    fun y => by unfold colNoise; rw [htt]; ring
  unfold leCam
  simp only [e1, e2, mul_pow, mul_div_assoc, ← Finset.mul_sum]
  ring

omit [AddCommGroup V] [Fintype V] in
lemma pair_bounds {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    2 * min x z ≤ (x + z) - (x - z) ^ 2 / (x + z) ∧
      (x + z) - (x - z) ^ 2 / (x + z) ≤ 4 * min x z := by
  rcases (add_nonneg hx hz).eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hz0 : z = 0 := by linarith
    subst hx0; subst hz0; simp
  have e : (x + z) - (x - z) ^ 2 / (x + z) = 4 * x * z / (x + z) := by
    field_simp; ring
  rw [e]
  rcases le_total x z with hxz | hxz
  · rw [min_eq_left hxz, le_div_iff₀ h, div_le_iff₀ h]
    constructor <;> nlinarith
  · rw [min_eq_right hxz, le_div_iff₀ h, div_le_iff₀ h]
    constructor <;> nlinarith

lemma one_sub_leCam_eq {t : V} {P : V → ℝ} (hsum : ∑ y, P y = 1) :
    1 - leCam t P = (1 / 2) * ∑ y, ((P y + P (y + t)) - (P y - P (y + t)) ^ 2 /
      (P y + P (y + t))) := by
  unfold leCam
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_shift (fun y => P y) t, hsum]
  ring

/-- `2 lam ≤ 1 - leCam`: a small posterior second moment forces a large Bayes error. -/
theorem two_lam_le_one_sub_leCam {t : V} {P : V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hsum : ∑ y, P y = 1) : 2 * lam t P ≤ 1 - leCam t P := by
  rw [one_sub_leCam_eq hsum]
  unfold lam
  have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => (pair_bounds (hP y) (hP (y + t))).1)
  rw [← Finset.mul_sum] at this
  linarith

/-- `1 - leCam ≤ 4 lam`, so `lam ≥ (1 - leCam) / 4`. -/
theorem one_sub_leCam_le_four_lam {t : V} {P : V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hsum : ∑ y, P y = 1) : 1 - leCam t P ≤ 4 * lam t P := by
  rw [one_sub_leCam_eq hsum]
  unfold lam
  have := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => (pair_bounds (hP y) (hP (y + t))).2)
  rw [← Finset.mul_sum] at this
  linarith

/-! ### Product rules for independent sums -/

/-- The three shifted sums that appear in `conv_sub_shift` and `conv_add_shift`. -/
lemma conv_shift_sums {t : V} (ht : t + t = 0) (P Q : V → ℝ) (y : V) :
    ∑ x, P (x + t) * Q (y - x) = ∑ x, P x * Q (y - x + t) ∧
      ∑ x, P (x + t) * Q (y - x + t) = ∑ x, P x * Q (y - x) ∧
        conv P Q (y + t) = ∑ x, P x * Q (y - x + t) := by
  refine ⟨?_, ?_, Finset.sum_congr rfl fun x _ => by congr 2; abel⟩
  · rw [← sum_shift (fun x => P x * Q (y - x + t)) t]
    exact Finset.sum_congr rfl fun x _ => by congr 2; abel
  · rw [← sum_shift (fun x => P x * Q (y - x)) t]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 2
    calc y - x + t = y - (x + t) + (t + t) := by abel
      _ = y - (x + t) := by rw [ht, add_zero]

/-- The odd part of a convolution: `(P * Q) - (P * Q)(· + t) = ½ (P - P(· + t)) * (Q - Q(· + t))`
when `t + t = 0`. -/
lemma conv_sub_shift {t : V} (ht : t + t = 0) (P Q : V → ℝ) (y : V) :
    conv P Q y - conv P Q (y + t) =
      (1 / 2) * ∑ x, (P x - P (x + t)) * (Q (y - x) - Q (y - x + t)) := by
  obtain ⟨h1, h2, h3⟩ := conv_shift_sums ht P Q y
  rw [h3]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2, conv]
  ring

/-- The symmetric part of a convolution, the companion of `conv_sub_shift`. -/
lemma conv_add_shift {t : V} (ht : t + t = 0) (P Q : V → ℝ) (y : V) :
    conv P Q y + conv P Q (y + t) =
      (1 / 2) * ∑ x, (P x + P (x + t)) * (Q (y - x) + Q (y - x + t)) := by
  obtain ⟨h1, h2, h3⟩ := conv_shift_sums ht P Q y
  rw [h3]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, h1, h2, conv]
  ring

lemma sum_sub_shift (f : V → ℝ) (x : V) : ∑ y, f (y - x) = ∑ y, f y := by
  simpa [sub_eq_add_neg] using sum_shift f (-x)

/-- **Product rule for the bias.** For independent frames `X ∼ P`, `Y ∼ Q`,
`tv t (P * Q) ≤ tv t P · tv t Q`: the bias of a sum is at most the product of the biases (the
decoder of `X + Y + b t` knows less than one that sees `X + b₁ t` and `Y + b₂ t` with
`b = b₁ + b₂`). -/
theorem tv_conv_le {t : V} (ht : t + t = 0) (P Q : V → ℝ) :
    tv t (conv P Q) ≤ tv t P * tv t Q := by
  unfold tv
  simp only [conv_sub_shift ht]
  have hpt : ∀ y, |(1 / 2 : ℝ) * ∑ x, (P x - P (x + t)) * (Q (y - x) - Q (y - x + t))| ≤
      (1 / 2) * ∑ x, |P x - P (x + t)| * |Q (y - x) - Q (y - x + t)| := by
    intro y
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [abs_mul]
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hpt y)
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have hinner : ∀ x, ∑ y, |P x - P (x + t)| * |Q (y - x) - Q (y - x + t)| =
      |P x - P (x + t)| * ∑ y, |Q y - Q (y + t)| := by
    intro x
    rw [← Finset.mul_sum, sum_sub_shift (fun z => |Q z - Q (z + t)|) x]
  simp only [hinner, ← Finset.sum_mul] at hsum
  nlinarith

/-- **Product rule for `leCam`.** For independent frames, `leCam t (P * Q) ≤ leCam t P ·
leCam t Q` (the posterior second moment is multiplicative for the XOR of two independent
binary symmetric tests, and can only drop when the two outputs are merged). -/
theorem leCam_conv_le {t : V} (ht : t + t = 0) {P Q : V → ℝ} (hP : ∀ y, 0 ≤ P y)
    (hQ : ∀ y, 0 ≤ Q y) : leCam t (conv P Q) ≤ leCam t P * leCam t Q := by
  set EP : V → ℝ := fun x => P x - P (x + t)
  set SP : V → ℝ := fun x => P x + P (x + t)
  set EQ : V → ℝ := fun x => Q x - Q (x + t)
  set SQ : V → ℝ := fun x => Q x + Q (x + t)
  have hP' : ∀ x, |EP x| ≤ SP x := fun x => by
    simp only [EP, SP]; rw [abs_le]; constructor <;> linarith [hP x, hP (x + t)]
  have hQ' : ∀ x, |EQ x| ≤ SQ x := fun x => by
    simp only [EQ, SQ]; rw [abs_le]; constructor <;> linarith [hQ x, hQ (x + t)]
  have hterm : ∀ y, (conv P Q y - conv P Q (y + t)) ^ 2 / (conv P Q y + conv P Q (y + t)) ≤
      (1 / 2) * ∑ x, (EP x ^ 2 / SP x) * (EQ (y - x) ^ 2 / SQ (y - x)) := by
    intro y
    rw [conv_sub_shift ht, conv_add_shift ht]
    have cs := Finset.sq_sum_div_le_sum_sq_div_of_abs_le Finset.univ (fun x => EP x * EQ (y - x))
      (fun x => SP x * SQ (y - x)) (fun x _ => by
        rw [abs_mul]
        exact mul_le_mul (hP' x) (hQ' (y - x)) (abs_nonneg _) ((abs_nonneg _).trans (hP' x)))
    have e1 : ((1 / 2 : ℝ) * ∑ x, EP x * EQ (y - x)) ^ 2 / ((1 / 2) * ∑ x, SP x * SQ (y - x)) =
        (1 / 2) * ((∑ x, EP x * EQ (y - x)) ^ 2 / (∑ x, SP x * SQ (y - x))) := by
      rcases eq_or_ne (∑ x, SP x * SQ (y - x)) 0 with h | h
      · rw [h]; simp
      · field_simp
    have e2 : ∀ x, (EP x * EQ (y - x)) ^ 2 / (SP x * SQ (y - x)) =
        (EP x ^ 2 / SP x) * (EQ (y - x) ^ 2 / SQ (y - x)) := fun x => by
      rw [mul_pow, div_mul_div_comm]
    simp only [EP, SP, EQ, SQ] at cs e1 e2 ⊢
    rw [e1]
    simp only [e2] at cs
    linarith
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hterm y)
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have hinner : ∀ x, ∑ y, (EP x ^ 2 / SP x) * (EQ (y - x) ^ 2 / SQ (y - x)) =
      (EP x ^ 2 / SP x) * ∑ y, EQ y ^ 2 / SQ y := by
    intro x
    rw [← Finset.mul_sum, sum_sub_shift (fun z => EQ z ^ 2 / SQ z) x]
  simp only [hinner, ← Finset.sum_mul] at hsum
  unfold leCam
  simp only [EP, SP, EQ, SQ] at hsum
  nlinarith

/-! ### Telescoping and the final optimization -/

/-- **Conditional storage bound (telescoping and final optimization).** Let `β k ∈ [0, 1]` be
the posterior second moment `leCam` of the frame after `k` damaged steps and `e k ≥ 0` the
entropy produced at step `k`. Suppose every step contracts `β` by the factor
`1 - c p exp (-C e k / p)`, the entropies sum to at most `E` (for a Clifford protocol on
`n + 1` qubits, `E = (n + 1) log 2 - S (ρ₀)`), and the final Bayes error, which is at least
`(1 - β T) / 4` (`one_sub_leCam_le_four_lam`), is `ε < 1 / 8`. Then
`T log (c p T / (8 ε)) ≤ C E / p`.

This is the deduction of the target inequality `T log (p T / ε) = O(n / p)` from a per-step
inequality. The per-step inequality (Conjecture `conj:beta` of
`docs/new-results/bgh-log-clifford.tex`) is a hypothesis here and is not proved. The windowed
form of the note (Conjecture `conj:window`) is the same statement with `p` replaced by `p K`
and `T` by the number of windows. -/
theorem storage_bound_of_step {T : ℕ} (hT : 0 < T) {β e : ℕ → ℝ} {c C p E ε : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hp : 0 < p) (hcp : c * p ≤ 1) (hβ0 : β 0 ≤ 1)
    (he : ∀ k, 0 ≤ e k)
    (hstep : ∀ k < T, β (k + 1) ≤ β k * (1 - c * p * exp (-(C * e k / p))))
    (hE : ∑ k ∈ Finset.range T, e k ≤ E) (hε : (1 - β T) / 4 ≤ ε) (hε8 : ε < 1 / 8) :
    (T : ℝ) * log (c * p * T / (8 * ε)) ≤ C * E / p := by
  have hcp : 0 < c * p := mul_pos hc hp
  have heq : ∀ k, C * e k / p = C / p * e k := fun k => by ring
  simp only [heq] at hstep
  have hx1 : ∀ k, c * p * exp (-(C / p * e k)) ≤ 1 := fun k => by
    have : exp (-(C / p * e k)) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]; exact mul_nonneg (div_nonneg hC hp.le) (he k)
    nlinarith [exp_pos (-(C / p * e k))]
  have htel := le_exp_neg_sum_of_le_mul_one_sub hβ0 hx1 hstep
  set S := ∑ k ∈ Finset.range T, c * p * exp (-(C / p * e k)) with hS
  have hSpos : 0 < S := Finset.sum_pos (fun k _ => by positivity) (Finset.nonempty_range_iff.mpr
    hT.ne')
  -- the final error forces `S ≤ 1` and then `S ≤ 8 ε`.
  have hS1 : S ≤ 1 := by
    by_contra h
    push Not at h
    have : exp (-S) ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    have he1 : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      have := add_one_le_exp (1 : ℝ); norm_num at this ⊢; linarith
    linarith
  have hS8 : S ≤ 8 * ε := by linarith [half_le_one_sub_exp_neg hSpos.le hS1]
  have h := mul_log_le_of_sum_exp_le hT hcp (div_nonneg hC hp.le) (by linarith) hS8 hE
  rwa [div_mul_eq_mul_div] at h

/-- **Conditional storage bound, perspective form.** As `storage_bound_of_step`, with the
per-step inequality in the mixture-stable form
`β (k + 1) ≤ β k - c p β k exp (-C e k / (p β k))`, the perspective form of Conjecture
`conj:beta` of the note. Since the final error is below `1 / 8`, every `β k ≥ 1 / 2`, and the
conclusion holds with `2 C`. -/
theorem storage_bound_of_step_persp {T : ℕ} (hT : 0 < T) {β e : ℕ → ℝ} {c C p E ε : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hp : 0 < p) (hcp : c * p ≤ 1) (hβ0 : β 0 ≤ 1)
    (hβ : ∀ k, 0 ≤ β k) (he : ∀ k, 0 ≤ e k)
    (hstep : ∀ k < T, β (k + 1) ≤ β k - c * p * β k * exp (-(C * e k / (p * β k))))
    (hE : ∑ k ∈ Finset.range T, e k ≤ E) (hε : (1 - β T) / 4 ≤ ε) (hε8 : ε < 1 / 8) :
    (T : ℝ) * log (c * p * T / (8 * ε)) ≤ (2 * C) * E / p := by
  -- `β` is non-increasing, so `β k ≥ β T ≥ 1 - 4 ε > 1 / 2` for `k ≤ T`.
  have hmono : ∀ k ≤ T, β T ≤ β k := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact le_refl _
    | of_succ k hk ih =>
      refine ih.trans ?_
      have := hstep k hk
      have : 0 ≤ c * p * β k * exp (-(C * e k / (p * β k))) := by
        have := hβ k; positivity
      linarith
  have hβT : 1 / 2 ≤ β T := by linarith
  refine storage_bound_of_step hT hc (by linarith) hp hcp hβ0 he (fun k hk => ?_) hE hε hε8
  have hk2 : 1 / 2 ≤ β k := hβT.trans (hmono k hk.le)
  have hβk : 0 < β k := by linarith
  have hexp : exp (-(2 * C * e k / p)) ≤ exp (-(C * e k / (p * β k))) := by
    apply exp_le_exp.mpr
    rw [neg_le_neg_iff, div_le_div_iff₀ (mul_pos hp hβk) hp]
    have := mul_nonneg hC (he k)
    nlinarith [mul_nonneg (mul_nonneg this hp.le) (by linarith : 0 ≤ 2 * β k - 1)]
  have := hstep k hk
  have : c * p * β k * exp (-(2 * C * e k / p)) ≤ c * p * β k * exp (-(C * e k / (p * β k))) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  nlinarith

end DephasingStorageClifford
