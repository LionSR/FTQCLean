/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.LogicalClass
import FTQCLean.FT.LocalDecoder.SweepRule.Probability
import FTQCLean.FT.LocalDecoder.SweepRule.Size

/-!
# A threshold for the sweep rule with measurement errors

The three-dimensional toric code on the periodic cubic lattice with qubits on faces, `Z` errors, and
`X` checks on edges. In every round there are new errors, every check is measured once with errors,
and the sweep rule is applied once. The rule has no memory.

* `isBoundary_errors`: without a crowded walk the errors after `T` noisy and `R` clean rounds are a
  stabilizer.
* `sweep_memory`, `sweep_threshold`: **the memory fails with a probability that decreases
  exponentially with `L`**, below a constant error rate.

## Sources

M. Vasmer, D. E. Browne and A. Kubica, arXiv:2004.07247, ask for this: "we would like to prove the
existence of a non-zero error threshold when measurements are unreliable". Their Theorem 1, and
Theorem 3 of A. Kubica and J. Preskill, arXiv:1809.10145, are for perfect measurements.
D. Ponarovsky, arXiv:2610.38847, Theorem 6.3, claims a threshold at the level of the circuit and
with logical gates, for toric codes with qubits on `d'`-cells in dimension `d` with `d' ≥ 2` and
`d - d' ≥ 2`. This does not include dimension three, but the method probably applies. The proof
here follows the version of Toom's argument by P. Gács, arXiv:2105.05968.

## Limits

* Only the `Z` errors, whose syndrome consists of loops. The syndrome of the `X` errors of this code
  is point-like and has no sweep rule.
* The periodic cubic lattice with a fixed sweep direction, not the rhombic dodecahedral lattice and
  the boundaries of arXiv:2004.07247. Changing directions are in
  `FTQCLean.FT.LocalDecoder.SweepRule.Schedule`.
* Errors of qubits and of measurements, not of the gates of the syndrome extraction.
* The constant is extremely small, about `10^(-8110)`. It shows only that a threshold exists.
-/

open Finset

namespace SweepRule

variable {L : ℕ} {ω : Fin 3 → Bool} {φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2}

/-! ### Walks in time -/

theorem getVert_time_le {a b : ℕ × (Fin 3 → ℤ)} (w : nearGraph.Walk a b) (n k : ℕ) :
    (w.getVert n).1 ≤ (w.getVert (n + k)).1 + k ∧ (w.getVert (n + k)).1 ≤ (w.getVert n).1 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = n + k + 1 from rfl]
    rcases getVert_next w (n + k) with h | h
    · rw [← h]; omega
    · have := h.2.1
      omega

theorem time_le_add_length {a : ℕ × (Fin 3 → ℤ)} (w : nearGraph.Walk a a)
    {p q : ℕ × (Fin 3 → ℤ)} (hp : p ∈ w.support) (hq : q ∈ w.support) :
    p.1 ≤ q.1 + w.length := by
  obtain ⟨n, rfl, hn⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hp
  obtain ⟨k, rfl, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hq
  rcases le_total n k with h | h
  · have := (getVert_time_le w n (k - n)).1
    rw [show n + (k - n) = k by omega] at this
    omega
  · have := (getVert_time_le w k (n - k)).2
    rw [show k + (n - k) = n by omega] at this
    omega

/-! ### Without a crowded walk -/

theorem exists_lift (x : Vertex L) : ∃ x' : Fin 3 → ℤ, proj L x' = x := by
  choose f hf using fun i => ZMod.intCast_surjective (x i)
  exact ⟨f, funext hf⟩

/-- A path on the torus can be lifted. -/
theorem exists_lift_path {U : Set (Vertex L)} {x y : Vertex L}
    (h : Relation.ReflTransGen (Nb U) x y) {x' : Fin 3 → ℤ} (hx : proj L x' = x) :
    ∃ y', proj L y' = y ∧ Relation.ReflTransGen (Next {z | proj L z ∈ U}) x' y' := by
  induction h with
  | refl => exact ⟨x', hx, .refl⟩
  | tail _ hbc ih =>
    obtain ⟨y', hy, hp⟩ := ih
    obtain ⟨hb, hc, d, hd, rfl⟩ := hbc
    have hproj : proj L (y' + d) = proj L y' + proj L d := by
      funext i; simp [proj]
    refine ⟨y' + d, by rw [hproj, hy], hp.tail ⟨?_, ?_, fun i => ?_⟩⟩
    · rw [Set.mem_ofPred_eq, hy]; exact hb
    · rw [Set.mem_ofPred_eq, hproj, hy]; exact hc
    · simpa using hd i

variable {N M : ℕ → Cell L → F2}

/-- Without a crowded walk there is a walk that is short. -/
theorem exists_short_walk (hφ : ∀ t, IsSweep ω (φ t)) {m : ℕ} (hm : 0 < m) (hL : 2 * m ≤ L)
    (hB : ¬ Crowded (noiseSet (fun _ => ω) N M) 50 m) {t : ℕ} {x y : Fin 3 → ℤ}
    (hx : x ∈ active (fun _ => ω) φ N M t)
    (h : Relation.ReflTransGen (Next (active (fun _ => ω) φ N M t)) x y) (i : Fin 3) :
    8 * |x i - y i| < m ∧ ∃ s, (noiseSet (fun _ => ω) N M s).Nonempty ∧ t < s + m := by
  obtain ⟨a, w, F, ⟨p, hp, hpt⟩, hF, ⟨q, hq⟩, hc⟩ := exists_walk_of_path (ω := fun _ => ω)
    (lam := 1) (α := 50) (β := 8) hφ (by norm_num) (by norm_num)
    (System.reg_cluster (Y := sweepSystem N M hφ) (G := nearGraph) (ℓ := height ω) (φ := 2)
      (fun s => explains hφ s) (by norm_num) (by simp) (by norm_num) t) hx h i
  rw [one_mul] at hc
  have hF1 : 1 ≤ #F := card_pos.2 ⟨q, hq⟩
  have h0 := abs_nonneg (x i - y i)
  have hw : w.length + 50 ≤ 50 * #F := by
    zify
    linarith
  have hlt : 50 * #F < m + 50 := by
    by_contra! hge
    exact hB (crowded_of_walk hm hL w hF hge hw)
  have hlt' : (50 * #F : ℤ) < m + 50 := by exact_mod_cast hlt
  refine ⟨by linarith [Int.natCast_nonneg w.length], q.1, ⟨_, (hF q hq).2⟩, ?_⟩
  have := time_le_add_length w hp (hF q hq).1
  omega

section

variable {ω : ℕ → Fin 3 → Bool}

/-- The corners of a changed face are active. -/
theorem corners_mem (hφ : ∀ t, IsSweep (ω t) (φ t)) (t : ℕ) (v : Vertex L) (k : Fin 3)
    (h : N t (faceAt (ω t) v k) + φ t (syndrome (errors ω φ N M t + N t) + M t) v k ≠ 0) :
    v ∈ occSet ω φ N M t ∪ occSet ω φ N M (t + 1) ∧ ∀ j ≠ k,
      v + st (ω t) j ∈ occSet ω φ N M t ∪ occSet ω φ N M (t + 1) := by
  by_cases hT : Touched (ω t) (N t) (M t) v
  · refine ⟨.inr (.inr ⟨∅, by simp, by simpa [shift] using hT⟩), fun j _ =>
      .inr (.inr ⟨{j}, by simp, by simpa [shift] using hT⟩)⟩
  · have hN : N t (faceAt (ω t) v k) = 0 := by
      by_contra h0
      exact hT (.inr ⟨∅, k, by simp, by simpa using h0⟩)
    rw [hN, zero_add, flip_eq_one (hφ t) hT] at h
    split_ifs at h with hc
    · have m1 := marked_of_fwd (hc.2.2.1 ▸ one_ne_zero :
        syndrome (errors ω φ N M t) (fwd (ω t) v (k + 1)) ≠ 0)
      have m2 := marked_of_fwd (hc.2.2.2 ▸ one_ne_zero :
        syndrome (errors ω φ N M t) (fwd (ω t) v (k + 2)) ≠ 0)
      refine ⟨.inl (.inl m1.1), fun j hj => ?_⟩
      have : j = k + 1 ∨ j = k + 2 := by clear * - hj; revert j k; decide
      rcases this with rfl | rfl
      exacts [.inl (.inl m1.2), .inl (.inl m2.2)]
    · exact absurd rfl h

theorem endsIn_occSet (t : ℕ) : EndsIn (syndrome (errors ω φ N M t))
    (occSet ω φ N M t) := fun c hc =>
  ⟨.inl ⟨c.2, .inl hc⟩, .inl ⟨c.2, .inr (by rwa [add_sub_cancel_right])⟩⟩

variable [NeZero L]

/-- **If all components are small and young, the memory works.** There are no faults after `T`
rounds, and `R` more rounds. -/
theorem isBoundary_errors (hφ : ∀ t, IsSweep (ω t) (φ t)) {m T R : ℕ} (hL : 4 * m ≤ L)
    (hL' : 7 < L) (hR : m ≤ R) (hT : ∀ t ≥ T, N t = 0 ∧ M t = 0)
    (hB : ∀ (t : ℕ) (x y : Fin 3 → ℤ), x ∈ active ω φ N M t →
      Relation.ReflTransGen (Next (active ω φ N M t)) x y → ∀ i,
        8 * |x i - y i| < m ∧ ∃ s, (noiseSet ω N M s).Nonempty ∧ t < s + m) :
    IsBoundary (errors ω φ N M (T + R)) := by
  have hnoise : ∀ s, (noiseSet ω N M s).Nonempty → s ≤ T := by
    rintro s ⟨w, hw⟩
    by_contra! h
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨I, -, ⟨i, h1⟩ | ⟨J, k, -, h1⟩⟩ := hw
    · rw [(hT s (by omega)).2] at h1
      simp at h1
    · rw [(hT s (by omega)).1] at h1
      simp at h1
  have hspread : ∀ t, Spread (occSet ω φ N M t ∪ occSet ω φ N M (t + 1))
      (m / 8) := by
    intro t x y hx hxy
    obtain ⟨x', rfl⟩ := exists_lift x
    obtain ⟨y', rfl, hp⟩ := exists_lift_path hxy rfl
    refine ⟨y' - x', fun i => ?_, by funext i; simp [proj]⟩
    have := (hB t x' y' hx hp i).1
    rw [abs_sub_comm] at this
    rw [Pi.sub_apply]
    omega
  have hind : ∀ t, Trivial (occSet ω φ N M t) (m / 8)
      (errors ω φ N M t) := by
    intro t
    induction t with
    | zero => exact trivial_zero _ _
    | succ t ih =>
      let X : Cell L → F2 := fun c => N t c +
        φ t (syndrome (errors ω φ N M t + N t) + M t) (owner (ω t) c) c.2
      have hX : errors ω φ N M (t + 1) = errors ω φ N M t + X := by
        funext c
        simp only [errors, X, Pi.add_apply, add_assoc]
      have hends := endsIn_occSet (ω := ω) (φ := φ) (N := N) (M := M) (t + 1)
      rw [hX] at hends ⊢
      refine ih.step (by omega) (ω t) (hspread t) Set.subset_union_left Set.subset_union_right
        (endsIn_occSet t) hends fun v k hv => corners_mem hφ t v k ?_
      simp only [X, owner_faceAt] at hv
      exact hv
  refine (hind (T + R)).isBoundary (by omega) ?_
  -- no syndrome is left
  funext c
  by_contra hc
  obtain ⟨x, hx⟩ := exists_lift c.1
  have hx' : x ∈ active ω φ N M (T + R) := by
    change proj L x ∈ occSet ω φ N M (T + R) ∪ occSet ω φ N M (T + R + 1)
    rw [hx]
    exact .inl ((endsIn_occSet _) c hc).1
  obtain ⟨-, s, hs, hts⟩ := hB _ _ _ hx' .refl 0
  have := hnoise s hs
  omega

end

variable [NeZero L]

/-! ### The threshold -/

open Classical in
/-- **The sweep rule with measurement errors is a memory.** The faults are a local stochastic set of
new errors on faces and measurement errors on edges, with the rate `p`, in `T` rounds. After `R`
more rounds without faults, `4 m ≤ L` and `m ≤ R`, the errors are not a stabilizer with a
probability of at most `T L³ (750 (126 p^(1/28))^(1/100))^m`. The rule may do anything at vertices
with an odd number of marked edges. -/
theorem sweep_memory {T R m : ℕ} (hm : 0 < m) (hL : 4 * m ≤ L) (hL' : 7 < L) (hR : m ≤ R)
    (hφ : ∀ t, IsSweep ω (φ t)) {P : Finset (Loc T L) → ℝ} {p : ℝ}
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hq : 126 * p ^ (1 / 28 : ℝ) ≤ 1) :
    ∑ Φ with ¬ ∃ C, errors (fun _ => ω) φ (newErrors Φ) (measurementErrors Φ) (T + R) =
      cubeBoundary C, P Φ ≤
        T * L ^ 3 * (750 * (126 * p ^ (1 / 28 : ℝ)) ^ (1 / 100 : ℝ)) ^ m := by
  have h := sum_crowded_le hP hp hq (fun _ => ω) (A := 50) (by norm_num) m
  rw [show (2 * ((50 : ℕ) : ℝ)) = 100 by norm_num] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hP.nonneg Φ) h
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hB
  refine (mem_filter.1 hΦ).2 (isBoundary_iff.1 (isBoundary_errors (ω := fun _ => ω) hφ hL hL' hR
    (fun t ht => ⟨?_, ?_⟩) fun t x y hx hxy i =>
      exists_short_walk hφ hm (by omega) hB hx hxy i))
  · funext c
    exact ite_eq_right fun ⟨h, _⟩ => absurd h (not_lt.2 ht)
  · funext c
    exact ite_eq_right fun ⟨h, _⟩ => absurd h (not_lt.2 ht)

/-- The threshold, `(126 · 750^100)^(-28)`. -/
noncomputable def sweepThreshold : ℝ := ((126 * 750 ^ 100 : ℝ) ^ 28)⁻¹

omit [NeZero L] in
/-- The arithmetic of the threshold. -/
theorem rate_eq {a b p θ k : ℝ} (hb : 1 ≤ b) (hab : b ^ (1 / k) = a)
    (hθ : θ = ((126 * b) ^ 28)⁻¹) (hp : 0 < p) (hpθ : p ≤ θ) : 126 * p ^ (1 / 28 : ℝ) ≤ 1 ∧
      a * (126 * p ^ (1 / 28 : ℝ)) ^ (1 / k) = (p / θ) ^ (1 / (28 * k)) := by
  have hb0 : 0 < b := by linarith
  set K := 126 * b with hK
  have hK0 : 0 < K := by positivity
  have hpK : p * K ^ 28 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hpθ (show 0 ≤ K ^ 28 by positivity)
    rwa [hθ, inv_mul_cancel₀ (by positivity)] at this
  have hroot : (p * K ^ 28) ^ (1 / 28 : ℝ) = p ^ (1 / 28 : ℝ) * K := by
    rw [Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast K, ← Real.rpow_mul hK0.le]
    norm_num
  have hq1 : p ^ (1 / 28 : ℝ) * K ≤ 1 :=
    hroot ▸ Real.rpow_le_one (by positivity) hpK (by norm_num)
  constructor
  · refine le_trans ?_ hq1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_mul_of_one_le_right (by norm_num) hb
  · calc _ = b ^ (1 / k) * (126 * p ^ (1 / 28 : ℝ)) ^ (1 / k) := by rw [hab]
      _ = (p ^ (1 / 28 : ℝ) * K) ^ (1 / k) := by
          rw [← Real.mul_rpow (by positivity) (by positivity), hK]
          refine congrArg (· ^ (1 / k)) ?_
          ring
      _ = _ := by
          rw [← hroot, ← Real.rpow_mul (by positivity), hθ, div_inv_eq_mul]
          rw [one_div_mul_one_div]

open Classical in
/-- **A threshold for the sweep rule with measurement errors**, for `L ≥ 8`. After `T` rounds with
faults of the rate `p ≤ sweepThreshold` and `L` rounds without faults the errors are not a
stabilizer with a probability of at most `T L³ (p / sweepThreshold)^(⌊L/4⌋ / 2800)`. A stabilizer is
a sum of boundaries of cubes. It has no syndrome (`syndrome_cubeBoundary`), so an error with a
remaining syndrome counts as a failure. The distribution `P` is one for all new errors and all
measurement errors of all rounds together. -/
theorem sweep_threshold {T : ℕ} (hL : 8 ≤ L) (hφ : ∀ t, IsSweep ω (φ t))
    {P : Finset (Loc T L) → ℝ} {p : ℝ} (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hp0 : p ≤ sweepThreshold) :
    ∑ Φ with ¬ ∃ C, errors (fun _ => ω) φ (newErrors Φ) (measurementErrors Φ) (T + L) =
      cubeBoundary C, P Φ ≤
        T * L ^ 3 * (p / sweepThreshold) ^ (((L / 4 : ℕ) : ℝ) / 2800) := by
  obtain ⟨hq, h1⟩ := rate_eq (a := 750) (b := 750 ^ 100) (θ := sweepThreshold)
    (k := 100) (one_le_pow₀ (by norm_num)) (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num) rfl hp hp0
  rw [show (28 * 100 : ℝ) = 2800 by norm_num] at h1
  have h2 : 0 ≤ p / sweepThreshold := div_nonneg hp.le (hp.le.trans hp0)
  refine (sweep_memory (m := L / 4) (by omega) (by omega) (by omega) (by omega) hφ hP hp hq).trans
    (le_of_eq ?_)
  rw [h1, ← Real.rpow_natCast ((p / sweepThreshold) ^ (1 / 2800 : ℝ)), ← Real.rpow_mul h2,
    one_div_mul_eq_div]

end SweepRule
