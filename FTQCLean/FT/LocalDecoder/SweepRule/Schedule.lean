/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Threshold

/-!
# A threshold for the sweep rule with slowly changing directions

The setting of `SweepRule.sweep_threshold`, but the sweep direction changes in time: every direction
is used for at least `τ` rounds before it changes (`Slow`). There is no upper limit for the length
of a block and no condition on the order of the directions.

* `slow_threshold`: **below a constant rate the failure probability after `T` noisy rounds is at
  most `T L³ (p / slowThreshold)^(min (τ, ⌊L/4⌋) / 56000)`**.
* `slow_threshold_log`: so blocks of `C log (T L³ / ε)` rounds are enough for a failure probability
  of at most `ε`.

## The proof

The proof for a fixed direction uses explanations with four functions that depend on the direction,
`lam * length + β * (sum of the functions) ≤ α (n - 1)`. After a change of the direction the same
holds for the new functions with `5 α` in place of `α` (`Reg.change`, by a permutation of the four
points). In every round the sum of the functions improves. This gain is used to make `α` smaller,
as long as there are few noise points on short walks (`reg_step`). After `m` rounds `α` has its old
value, and the next change can come (`reg_age`).

## Comparison

* `SweepRule.Balanced.no_threshold_periodic`: for the eight directions in turn with the period `τ`
  the life time is at most `p^(-(32 τ + 8)) (2 log L + log (1/ε))` for some local stochastic noise.
  So there a constant period has no threshold, and a period of order `log L` is necessary and
  sufficient for life times that are powers of `L`.
* M. Vasmer, D. E. Browne and A. Kubica, arXiv:2004.07247, use the eight directions in turn, change
  the direction after about `log L` rounds, and see a threshold in simulations with independent
  noise. They have no proof for noisy measurements. Their lattices have boundaries or are rhombic
  dodecahedral; here the lattice is cubic and periodic.

## Limits

* The first block also has to have at least `τ` rounds.
* For blocks of logarithmic length the bound is a power of `L`, not exponentially small in `L`.
* The constants are extremely small. They show only that a threshold exists.
* The other limits are those of `FTQCLean.FT.LocalDecoder.SweepRule.Threshold`.
-/

open Finset

namespace SweepRule

variable {L : ℕ}

/-! ### A change of the direction -/

/-- **Two directions are compared by a permutation of the four points.** If the sum of the functions
for the direction `o` is at most `ε` for all permutations of the points, their sum for any
direction `o'` is at most `5 ε` in absolute value. -/
theorem exists_perm (o o' : Fin 3 → Bool) (u : Option (Fin 3) → Fin 3 → ℤ) :
    ∃ σ : Option (Fin 3) → Option (Fin 3), Function.Surjective σ ∧
      |∑ k, height o' k (u k)| ≤ 5 * ∑ k, height o k (u (σ k)) := by
  classical
  obtain ⟨σ, hσ, hmax⟩ := exists_max_image
    (univ.filter fun σ : Option (Fin 3) → Option (Fin 3) => Function.Surjective σ)
    (fun σ => ∑ k, height o k (u (σ k))) ⟨id, mem_filter.2 ⟨mem_univ _, Function.surjective_id⟩⟩
  refine ⟨σ, (mem_filter.1 hσ).2, ?_⟩
  generalize ∑ k, height o k (u (σ k)) = ε at hmax ⊢
  have key : ∀ a b c d : Option (Fin 3), (∀ k, k = a ∨ k = b ∨ k = c ∨ k = d) →
      -(F2.boolSpin ℤ (o 0) * u a 0 + F2.boolSpin ℤ (o 1) * u a 1 + F2.boolSpin ℤ (o 2) * u a 2) +
        (F2.boolSpin ℤ (o 0) * u b 0 +
        F2.boolSpin ℤ (o 1) * u c 1 + F2.boolSpin ℤ (o 2) * u d 2) ≤ ε := by
    intro a b c d h
    have := hmax (fun k => k.elim a ![b, c, d]) (mem_filter.2 ⟨mem_univ _, fun k => by
      rcases h k with rfl | rfl | rfl | rfl
      exacts [⟨none, rfl⟩, ⟨some 0, rfl⟩, ⟨some 1, rfl⟩, ⟨some 2, rfl⟩]⟩)
    simpa [Fintype.sum_option, Fin.sum_univ_three, height] using this
  have e1 := key none (some 0) (some 2) (some 1) (by decide)
  have e2 := key none (some 1) (some 0) (some 2) (by decide)
  have e3 := key none (some 2) (some 1) (some 0) (by decide)
  have e4 := key (some 0) none (some 1) (some 2) (by decide)
  have e5 := key (some 0) (some 1) none (some 2) (by decide)
  have e6 := key (some 0) (some 1) (some 2) none (by decide)
  have e7 := key (some 0) (some 2) (some 1) none (by decide)
  have e8 := key (some 1) none (some 2) (some 0) (by decide)
  have e9 := key (some 1) (some 0) (some 2) none (by decide)
  have e10 := key (some 1) (some 2) none (some 0) (by decide)
  have e11 := key (some 2) none (some 0) (some 1) (by decide)
  have e12 := key (some 2) (some 0) none (some 1) (by decide)
  have e13 := key (some 2) (some 1) (some 0) none (by decide)
  clear key hmax hσ
  rw [Fintype.sum_option, Fin.sum_univ_three]
  simp only [height, Fin.sum_univ_three]
  have hs : ∀ b b' : Bool, F2.boolSpin ℤ b' = F2.boolSpin ℤ b ∨ F2.boolSpin ℤ b' =
    -F2.boolSpin ℤ b := by decide
  rcases hs (o 0) (o' 0) with h0 | h0 <;> rcases hs (o 1) (o' 1) with h1 | h1 <;>
    rcases hs (o 2) (o' 2) with h2 | h2 <;> rw [h0, h1, h2, abs_le] <;> constructor <;> linarith

theorem Reg.mono_const {P ι : Type} [Fintype ι] {G : SimpleGraph P} {ℓ : ι → P → ℤ}
    {lam α α' β : ℤ} {R B : Set P} (h : Reg G ℓ lam α β R B) (hα : α ≤ α') :
    Reg G ℓ lam α' β R B := fun u hu => by
  obtain ⟨a, w, F, h1, h2, h3, h4⟩ := h u hu
  have : (1 : ℤ) ≤ #F := by exact_mod_cast card_pos.2 h3
  exact ⟨a, w, F, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right hα (by linarith))⟩

/-- **Explanations for one direction give explanations for every other direction**, with a constant
that is `5` times larger. -/
theorem Reg.change {G : SimpleGraph (ℕ × (Fin 3 → ℤ))} {o : Fin 3 → Bool} {lam α β : ℤ}
    {R B : Set (ℕ × (Fin 3 → ℤ))} (h : Reg G (fun k z => height o k z.2) lam α β R B)
    (hlam : 0 ≤ lam) (hβ : 0 ≤ β) (o' : Fin 3 → Bool) :
    Reg G (fun k z => height o' k z.2) lam (5 * α) β R B := fun u hu => by
  obtain ⟨σ, hσ, h5⟩ := exists_perm o o' fun k => (u k).2
  obtain ⟨a, w, F, h1, h2, h3, h4⟩ := h (fun k => u (σ k)) fun k => hu _
  refine ⟨a, w, F, fun k => ?_, h2, h3, ?_⟩
  · obtain ⟨j, rfl⟩ := hσ k
    exact h1 j
  · have h6 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h5) hβ
    have h7 : 0 ≤ lam * (w.length : ℤ) := by positivity
    beta_reduce at h4 h6 ⊢
    linarith

/-! ### Explanations for a slowly changing direction -/

/-- Every direction is used for at least `τ` rounds before it changes. -/
def Slow (ω : ℕ → Fin 3 → Bool) (τ : ℕ) : Prop :=
  ∀ t, ω (t + 1) ≠ ω t → ∀ i < τ, i ≤ t ∧ ω (t - i) = ω t

variable {ω : ℕ → Fin 3 → Bool} {φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2}
  {N M : ℕ → Cell L → F2} {m : ℕ}

/-- The constant in the explanations, `j` rounds after a change of the direction. -/
def age (m j : ℕ) : ℤ := max (98 * m) (490 * m - 392 * j)

theorem age_le (m j : ℕ) : 98 * m ≤ age m j ∧ age m j ≤ 490 * m ∧ age m j - age m (j + 1) ≤ 392 ∧
    age m (j + 1) ≤ age m j := by
  unfold age
  push_cast
  omega

theorem age_eq : age m m = 98 * m := by
  unfold age
  omega

/-- Without a crowded walk there are few noise points on short walks. -/
theorem card_lt (hm : 0 < m) (hL : 2 * m ≤ L) (hB : ¬ Crowded (noiseSet ω N M) 1000 m)
    {a : ℕ × (Fin 3 → ℤ)} (w : nearGraph.Walk a a) {F : Finset (ℕ × (Fin 3 → ℤ))}
    (hF : ∀ p ∈ F, p ∈ w.support ∧ proj L p.2 ∈ noiseSet ω N M p.1)
    (hw : (w.length : ℤ) ≤ 1000 * (#F - 1)) : 1000 * ((#F : ℤ) - 1) < m := by
  by_contra! h
  exact hB (crowded_of_walk hm hL w hF (by omega) (by omega))

/-- **One round lowers the constant**, if there is no crowded walk. -/
theorem reg_step (hφ : ∀ t, IsSweep (ω t) (φ t)) (hm : 0 < m) (hL : 2 * m ≤ L)
    (hB : ¬ Crowded (noiseSet ω N M) 1000 m) {t j : ℕ}
    (ih : ∀ x ∈ (sweepSystem N M hφ).occ t, Reg nearGraph (fun k z => height (ω t) k z.2) m
      (age m j) (16 * m) ((sweepSystem N M hφ).cluster t x) ((sweepSystem N M hφ).noiseBelow t x)) :
    ∀ x ∈ (sweepSystem N M hφ).occ (t + 1), Reg nearGraph (fun k z => height (ω t) k z.2) m
      (age m (j + 1)) (16 * m) ((sweepSystem N M hφ).cluster (t + 1) x)
        ((sweepSystem N M hφ).noiseBelow (t + 1) x) := by
  intro x hx
  obtain ⟨a1, a2, a3, a4⟩ := age_le m j
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine System.reg_succ_drop (explains hφ t) (by positivity) (by linarith) ih ?_ hx
  intro v hv a w F hF hne hw
  obtain ⟨σ, -, h5⟩ := exists_perm (ω t) (ω t) v
  obtain ⟨a', w', F', hF', hne', hw'⟩ := hv σ
  have c1 : (1 : ℤ) ≤ #F := by exact_mod_cast card_pos.2 hne
  have c1' : (1 : ℤ) ≤ #F' := by exact_mod_cast card_pos.2 hne'
  have h0 := abs_le.1 h5
  set S := ∑ k, height (ω t) k (v k)
  set ε := ∑ k, height (ω t) k (v (σ k))
  have hε : 0 ≤ ε := by linarith [abs_nonneg S]
  -- the walk for the permutation is short
  have b1 : (w'.length : ℤ) + 16 * ε ≤ 490 * (#F' - 1) := by
    refine le_of_mul_le_mul_left ?_ hm'
    have := mul_le_mul_of_nonneg_right a2 (show (0 : ℤ) ≤ #F' - 1 by linarith)
    linarith
  have b2 := card_lt hm hL hB w' hF' (by linarith)
  -- so the walk for `v` is short
  have b3 : (w.length : ℤ) - 80 * ε ≤ 490 * (#F - 1) := by
    refine le_of_mul_le_mul_left ?_ hm'
    have h1 := mul_le_mul_of_nonneg_right a2 (show (0 : ℤ) ≤ #F - 1 by linarith)
    have h2 := mul_le_mul_of_nonneg_left h0.1 hm'.le
    linarith
  have b4 : 49 * ((#F : ℤ) - 1) ≤ m := by
    by_contra! h
    have := card_lt hm hL hB w hF (by linarith [Int.natCast_nonneg w'.length])
    linarith
  have h1 := mul_le_mul_of_nonneg_right a3 (show (0 : ℤ) ≤ #F - 1 by linarith)
  rw [show ((Fintype.card (Option (Fin 3)) : ℕ) : ℤ) = 4 from rfl]
  linarith

/-- **All clusters have explanations**, `j` rounds after a change of the direction. -/
theorem reg_age (hφ : ∀ t, IsSweep (ω t) (φ t)) (hm : 0 < m) (hL : 2 * m ≤ L) (hω : Slow ω m)
    (hB : ¬ Crowded (noiseSet ω N M) 1000 m) (t : ℕ) : ∀ j ≤ t, (∀ i ≤ j, ω (t - i) = ω t) →
      ∀ x ∈ (sweepSystem N M hφ).occ t, Reg nearGraph (fun k z => height (ω t) k z.2) m
        (age m j) (16 * m) ((sweepSystem N M hφ).cluster t x)
          ((sweepSystem N M hφ).noiseBelow t x) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  induction t with
  | zero =>
    intro j _ _ x hx
    exact System.reg_noise (by positivity) (fun x => (sum_height _ x).le)
      ((sweepSystem N M hφ).occ_zero hx)
  | succ t ih =>
    intro j hj hc x hx
    cases j with
    | zero =>
      by_cases h : ω (t + 1) = ω t
      · rw [h]
        refine (reg_step hφ hm hL hB (ih 0 t.zero_le fun i hi => ?_) x hx).mono_const
          (age_le m 0).2.2.2
        rw [Nat.le_zero.1 hi, Nat.sub_zero]
      · have h1 := hω t h
        have h2 := reg_step hφ hm hL hB (ih (m - 1) (h1 (m - 1) (by omega)).1 fun i hi =>
          (h1 i (by omega)).2) x hx
        rw [show m - 1 + 1 = m by omega, age_eq] at h2
        refine (h2.change hm'.le (by positivity) (ω (t + 1))).mono_const (le_of_eq ?_)
        unfold age
        push_cast
        omega
    | succ j =>
      have h : ω t = ω (t + 1) := hc 1 (by omega)
      rw [← h]
      refine reg_step hφ hm hL hB (ih j (by omega) fun i hi => ?_) x hx
      rw [h, ← hc (i + 1) (by omega), Nat.add_sub_add_right]

/-- Without a crowded walk all components are small and young. -/
theorem short_walk_of_slow (hφ : ∀ t, IsSweep (ω t) (φ t)) (hm : 0 < m) (hL : 2 * m ≤ L)
    (hω : Slow ω m) (hB : ¬ Crowded (noiseSet ω N M) 1000 m) {t : ℕ} {x y : Fin 3 → ℤ}
    (hx : x ∈ active ω φ N M t)
    (h : Relation.ReflTransGen (Next (active ω φ N M t)) x y) (i : Fin 3) :
    8 * |x i - y i| < m ∧ ∃ s, (noiseSet ω N M s).Nonempty ∧ t < s + m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  obtain ⟨a, w, F, ⟨p, hp, hpt⟩, hF, ⟨q, hq⟩, hc⟩ := exists_walk_of_path hφ (lam := m)
    (α := age m 0) (β := 16 * m) (by positivity) (by linarith [(age_le m 0).1])
    (reg_age hφ hm hL hω hB t 0 t.zero_le fun i hi => by rw [Nat.le_zero.1 hi, Nat.sub_zero]) hx h i
  have hF1 : (1 : ℤ) ≤ #F := by exact_mod_cast card_pos.2 ⟨q, hq⟩
  have h0 := abs_nonneg (x i - y i)
  have b1 : (w.length : ℤ) + 16 * |x i - y i| ≤ 490 * (#F - 1) := by
    refine le_of_mul_le_mul_left ?_ hm'
    have := mul_le_mul_of_nonneg_right (age_le m 0).2.1 (show (0 : ℤ) ≤ #F - 1 by linarith)
    linarith
  have b2 := card_lt hm hL hB w hF (by linarith)
  refine ⟨by linarith [Int.natCast_nonneg w.length], q.1, ⟨_, (hF q hq).2⟩, ?_⟩
  have := time_le_add_length w hp (hF q hq).1
  omega

/-! ### The threshold -/

variable [NeZero L]

open Classical in
/-- **The sweep rule with slowly changing directions is a memory.** The bound for a window of `m`
rounds, if every direction is used for at least `m` rounds. -/
theorem slow_memory {T R m : ℕ} (hm : 0 < m) (hL : 4 * m ≤ L) (hL' : 7 < L) (hR : m ≤ R)
    (hω : Slow ω m) (hφ : ∀ t, IsSweep (ω t) (φ t)) {P : Finset (Loc T L) → ℝ} {p : ℝ}
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hq : 126 * p ^ (1 / 28 : ℝ) ≤ 1) :
    ∑ Φ with ¬ ∃ C, errors ω φ (newErrors Φ) (measurementErrors Φ) (T + R) = cubeBoundary C, P Φ ≤
        T * L ^ 3 * (750 * (126 * p ^ (1 / 28 : ℝ)) ^ (1 / 2000 : ℝ)) ^ m := by
  have h := sum_crowded_le hP hp hq ω (A := 1000) (by norm_num) m
  rw [show (2 * ((1000 : ℕ) : ℝ)) = 2000 by norm_num] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hP.nonneg Φ) h
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hB
  refine (mem_filter.1 hΦ).2 (isBoundary_iff.1 (isBoundary_errors hφ hL hL' hR
    (fun t ht => ⟨?_, ?_⟩) fun t x y hx hxy i =>
      short_walk_of_slow hφ hm (by omega) hω hB hx hxy i))
  · funext c
    exact ite_eq_right fun ⟨h, _⟩ => absurd h (not_lt.2 ht)
  · funext c
    exact ite_eq_right fun ⟨h, _⟩ => absurd h (not_lt.2 ht)

/-- The threshold for slowly changing directions, `(126 · 750^2000)^(-28)`. -/
noncomputable def slowThreshold : ℝ := ((126 * 750 ^ 2000 : ℝ) ^ 28)⁻¹

theorem Slow.mono {τ m : ℕ} (h : Slow ω τ) (hm : m ≤ τ) : Slow ω m :=
  fun t ht i hi => h t ht i (hi.trans_le hm)

/-- Blocks of `τ` rounds, with any sequence `w` of directions. -/
theorem slow_blocks (w : ℕ → Fin 3 → Bool) {τ : ℕ} (hτ : 0 < τ) : Slow (fun t => w (t / τ)) τ := by
  intro t h i hi
  have h1 : (t + 1) / τ ≠ t / τ := fun h' => h (congrArg w h')
  have h2 : τ ∣ t + 1 := by
    by_contra h3
    exact h1 (Nat.succ_div_of_not_dvd h3)
  obtain ⟨k, hk⟩ := h2
  cases k with
  | zero => simp at hk
  | succ k =>
    rw [mul_add, mul_one] at hk
    have h3 : ∀ j < τ, (t - j) / τ = k := fun j hj => by
      rw [show t - j = τ * k + (τ - 1 - j) by omega, Nat.mul_add_div hτ,
        Nat.div_eq_of_lt (by omega), add_zero]
    refine ⟨by omega, ?_⟩
    beta_reduce
    rw [h3 i hi, show t / τ = k from h3 0 hτ]

open Classical in
/-- **A threshold for slowly changing directions.** Every direction is used for at least `τ` rounds,
`L ≥ 8`. After `T` rounds with faults of the rate `p ≤ slowThreshold` and `L` rounds without faults
the errors are not a stabilizer with a probability of at most
`T L³ (p / slowThreshold)^(min (τ, ⌊L/4⌋) / 56000)`. The distribution `P` is one for all new errors
and all measurement errors of all rounds together. The last `L` rounds may also contain changes of
the direction. -/
theorem slow_threshold {T τ : ℕ} (hL : 8 ≤ L) (hτ : 0 < τ) (hω : Slow ω τ)
    (hφ : ∀ t, IsSweep (ω t) (φ t)) {P : Finset (Loc T L) → ℝ} {p : ℝ}
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hp0 : p ≤ slowThreshold) :
    ∑ Φ with ¬ ∃ C, errors ω φ (newErrors Φ) (measurementErrors Φ) (T + L) = cubeBoundary C, P Φ ≤
        T * L ^ 3 * (p / slowThreshold) ^ (((min τ (L / 4) : ℕ) : ℝ) / 56000) := by
  obtain ⟨hq, h1⟩ := rate_eq (a := 750) (b := 750 ^ 2000) (θ := slowThreshold)
    (k := 2000) (one_le_pow₀ (by norm_num)) (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num) rfl hp hp0
  rw [show (28 * 2000 : ℝ) = 56000 by norm_num] at h1
  have h2 : 0 ≤ p / slowThreshold := div_nonneg hp.le (hp.le.trans hp0)
  refine (slow_memory (m := min τ (L / 4)) (by omega) (by omega) (by omega) (by omega)
    (hω.mono (min_le_left _ _)) hφ hP hp hq).trans (le_of_eq ?_)
  rw [h1, ← Real.rpow_natCast ((p / slowThreshold) ^ (1 / 56000 : ℝ)), ← Real.rpow_mul h2,
    one_div_mul_eq_div]

theorem div_le_of_le_mul_exp {p θ : ℝ} (hp : 0 < p) (h : p ≤ θ * Real.exp (-1)) :
    0 ≤ p / θ ∧ p / θ ≤ Real.exp (-1) ∧ p ≤ θ := by
  have hθ : 0 < θ := pos_of_mul_pos_left (hp.trans_le h) (Real.exp_pos _).le
  exact ⟨by positivity, (div_le_iff₀' hθ).2 h,
    h.trans (mul_le_of_le_one_right hθ.le (Real.exp_le_one_iff.2 (by norm_num)))⟩

theorem mul_rpow_le {A r x ε : ℝ} (hA : 0 < A) (hε : 0 < ε) (hr0 : 0 ≤ r) (hr : r ≤ Real.exp (-1))
    (hx : 0 ≤ x) (h : Real.log (A / ε) ≤ x) : A * r ^ x ≤ ε := by
  calc _ ≤ A * Real.exp (-1) ^ x := by gcongr
    _ = A * Real.exp (-x) := by rw [← Real.exp_mul, neg_one_mul]
    _ ≤ A * Real.exp (-Real.log (A / ε)) := by gcongr
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp

open Classical in
/-- **A period of logarithmic length is enough.** The directions are any sequence `w`, each used for
`τ` rounds, for example the eight directions in turn. If `p ≤ slowThreshold / e` and both `τ` and
`⌊L/4⌋` are at least `56000 log (T L³ / ε)`, the errors after `T` noisy rounds and `L` rounds
without noise are a stabilizer, except with a probability of at most `ε`.

Compare `SweepRule.Balanced.no_threshold_periodic`: for the eight directions in turn with a
*constant* period `τ`, for every rate `p > 0` some local stochastic noise destroys the memory within
a time of order `log L`. -/
theorem slow_threshold_log {T τ : ℕ} (hT : 0 < T) (hL : 8 ≤ L) (hτ : 0 < τ)
    (w : ℕ → Fin 3 → Bool) (hφ : ∀ t, IsSweep (w (t / τ)) (φ t)) {P : Finset (Loc T L) → ℝ}
    {p ε : ℝ} (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hp0 : p ≤ slowThreshold * Real.exp (-1)) (hε : 0 < ε)
    (h : 56000 * Real.log (T * L ^ 3 / ε) ≤ (min τ (L / 4) : ℕ)) :
    ∑ Φ with ¬ ∃ C, errors (fun t => w (t / τ)) φ (newErrors Φ) (measurementErrors Φ) (T + L) =
      cubeBoundary C, P Φ ≤ ε := by
  obtain ⟨h0, h1, h4⟩ := div_le_of_le_mul_exp hp hp0
  have hA : (0 : ℝ) < T * L ^ 3 := by
    have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    positivity
  refine (slow_threshold hL hτ (slow_blocks w hτ) hφ hP hp h4).trans ?_
  have h2 : Real.log (T * L ^ 3 / ε) ≤ ((min τ (L / 4) : ℕ) : ℝ) / 56000 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  exact mul_rpow_le hA hε h0 h1 (by positivity) h2

end SweepRule
