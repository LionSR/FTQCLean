/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Exponential

/-!
# Expected duration with input-independent randomness

Each seed may change the layout, the schedule, the carrier injections, the initialized
bits and the classical report. No seed is allowed to change the measured code.
In particular no assumption of a common pair of witnessing regions is needed.
-/

open Finset

namespace AtomArray.Transport

variable {I : Type} [Fintype I]

/-- A seed beating a given score threshold whose time can be charged to the mean.
This is useful even when the witness to poor performance varies with the seed. -/
theorem exists_seed (p score dur : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (hscore : ∀ i, score i ≤ 1) (hdur : ∀ i, 0 ≤ dur i) {q : ℝ}
    (hq : q < ∑ i, p i * score i) :
    ∃ i, q < score i ∧ ((∑ j, p j * score j) - q) * dur i ≤
      (1 - q) * ∑ j, p j * dur j := by
  classical
  let good := univ.filter fun i => q < score i
  have hn : good.Nonempty := by
    by_contra h
    have hb : ∀ i, score i ≤ q := fun i => le_of_not_gt fun hi =>
      h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    exact hq.not_ge ((sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hb i) (hp i)).trans_eq (by rw [← sum_mul, hp', one_mul]))
  obtain ⟨i, hi, hmin⟩ := good.exists_min_image dur hn
  have hi' := (mem_filter.mp hi).2
  have hq' := hi'.le.trans (hscore i)
  have h (j : I) : (score j - q) * dur i ≤ (1 - q) * dur j := by
    by_cases hj : q < score j
    · exact mul_le_mul (sub_le_sub_right (hscore j) _)
        (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩)) (hdur i) (sub_nonneg.mpr hq')
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp hj)) (hdur i)).trans
      (mul_nonneg (sub_nonneg.mpr hq') (hdur j))
  refine ⟨i, hi', ?_⟩
  have hs := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j)
  simp only [← mul_assoc, mul_sub, mul_comm (p _) (1 - q), ← sum_mul,
    sum_sub_distrib, hp', one_mul] at hs
  simpa only [Finset.mul_sum, ← mul_assoc] using hs

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {d u v e R : ℕ} {M : B → Pauli δ} {C : StabCode δ}

private theorem mean_power {a b t k : ℕ} (h : a ≤ b * t ^ k) {η T : ℝ}
    (hη : 0 ≤ η) (ht : η * t ≤ T) : (a : ℝ) * η ^ k ≤ (b : ℝ) * T ^ k := by
  have hc : (a : ℝ) ≤ (b : ℝ) * (t : ℝ) ^ k := by exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hc (pow_nonneg hη k)).trans ?_
  rw [mul_assoc, ← mul_pow, mul_comm (t : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht k) (by positivity)

/-- **Randomized expected-time converse.** With mean score `s > 1/2`, the same
lower bounds on time hold after multiplication by `2s - 1`. The weights can
represent a private random seed chosen before the computation. -/
theorem randomized_time_bound (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (c : I → Conf A) (σ : I → List (Op A)) (tr : I → Trace (Machine params A))
    (g f : I → δ ↪ A) (a : I → A → F2)
    (report : ∀ i, Reporter B (tr i).moments.flatten (f i))
    (hc : ∀ i, Function.Injective (c i).pos) (hs : 0 < params.minSep)
    (hr : ∀ i, Schedule.run (Machine params A) (c i) (σ i) = some (tr i))
    (hM : C.IsGeneratedBy M)
    (hscore : 1 / 2 < ∑ i, p i *
      syndromeScore M (tr i).moments.flatten (g i) (f i) (a i) (report i))
    (hd : C.DistGE d) (hk : 0 < C.numLogical) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : ∀ i, MovesWithin params (c i) (σ i) u (fun t => v * t ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e) :
    let η := 2 * (∑ i, p i *
      syndromeScore M (tr i).moments.flatten (g i) (f i) (a i) (report i)) - 1
    let T := ∑ i, p i * (tr i).totalDur
    ((u ^ 2 * d ^ 2 : ℕ) : ℝ) * η ^ (2 * e) ≤
        ((32 * Fintype.card δ * v ^ 2 : ℕ) : ℝ) * T ^ (2 * e) ∧
      ((u ^ 4 * (C.numLogical * d ^ 2) : ℕ) : ℝ) * η ^ (4 * e) ≤
        ((512 * Fintype.card δ * v ^ 4 : ℕ) : ℝ) * T ^ (4 * e) := by
  let s := fun i => syndromeScore M (tr i).moments.flatten (g i) (f i) (a i) (report i)
  have h1 (i : I) : s i ≤ 1 :=
    (dataFamily_isTP (run_causal (hr i)).hermitian (g i) (f i) (a i)).instrumentScore_le_one _
  obtain ⟨i, hi, ht⟩ := exists_seed p s (fun i => (tr i).totalDur) hp hp' h1
    (fun _ => Nat.cast_nonneg _) hscore
  obtain ⟨h₂, h₄⟩ := robust_time_bound (hc i) hs (hr i) hM (report := report i) hi
    hd hk hd' he (hm i) hR hg
  dsimp only [s] at ht
  refine ⟨mean_power h₂ ?_ ?_, mean_power h₄ ?_ ?_⟩ <;> linarith only [hscore, ht]

/-- **Expected time at arbitrary success scales.** For mean pass probability `s`
above `q = 2^(-(t+1))`, multiply the deterministic time bound at this threshold by
`(s-q)/(1-q)`. Each seed may use a different layout and a different schedule. -/
theorem randomized_exponential_time {t b : ℕ}
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (c : I → Conf A) (σ : I → List (Op A)) (tr : I → Trace (Machine params A))
    (g f : I → δ ↪ A) (a : I → A → F2)
    (report : ∀ i, Reporter B (tr i).moments.flatten (f i))
    (hc : ∀ i, Function.Injective (c i).pos) (hs : 0 < params.minSep)
    (hr : ∀ i, Schedule.run (Machine params A) (c i) (σ i) = some (tr i))
    (hM : C.IsGeneratedBy M)
    (hscore : 1 / 2 ^ (t + 1) < ∑ i, p i *
      syndromeScore M (tr i).moments.flatten (g i) (f i) (a i) (report i))
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : ∀ i, MovesWithin params (c i) (σ i) u (fun t => v * t ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hb : 0 < b) (hf : ∀ i, g i = f i ∨ 2 ≤ b) :
    let q := 1 / (2 : ℝ) ^ (t + 1)
    let η := (∑ i, p i *
      syndromeScore M (tr i).moments.flatten (g i) (f i) (a i) (report i)) - q
    let T := (1 - q) * ∑ i, p i * (tr i).totalDur
    let a := min (2 * Fintype.card δ) (d * C.checkWeightBound)
    ((u ^ 2 * (d * C.numLogical - a * (b * t)) : ℕ) : ℝ) * η ^ (2 * e) ≤
      ((8 * v ^ 2 * Fintype.card δ : ℕ) : ℝ) * T ^ (2 * e) := by
  let s := fun i => syndromeScore M (tr i).moments.flatten (g i) (f i) (a i) (report i)
  have h1 (i : I) : s i ≤ 1 :=
    (dataFamily_isTP (run_causal (hr i)).hermitian (g i) (f i) (a i)).instrumentScore_le_one _
  obtain ⟨i, hi, ht⟩ := exists_seed p s (fun i => (tr i).totalDur) hp hp' h1
    (fun _ => Nat.cast_nonneg _) hscore
  refine mean_power ?_ (sub_nonneg.mpr hscore.le) ht
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add', mul_right_comm (8 * v ^ 2)]
  by_contra! h
  have h' := exponential_time_bound (hc i) hs (hr i) hM hd hd' he (hm i) hR hg
    hb (hf i) h (a := a i) (report i)
  exact hi.not_ge ((le_div_iff₀' (by positivity)).mpr h')

end AtomArray.Transport
