/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.LogicalClass
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Probability

/-!
# A threshold for local rules of Toom type with measurement errors, in dimension `d`

The toric code on `(ℤ/L)^d` with qubits on the 2-faces and checks on the edges. In every round there
are new errors, every check is measured once with errors, and a deterministic local rule without
memory of the class `IsEroding` is applied once.

* `mem_boundaries_errors`: without a crowded walk the errors after `T` noisy and `R` clean rounds
  are a stabilizer.
* `memory`, `threshold`: **the memory fails with a probability that decreases exponentially with
  `L`**, below a constant error rate.

The second sector of the four-dimensional code is in
`FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Dual`.

## Limits

* The constants are explicit and extremely small. They show only that a threshold exists.
* Errors of qubits and of measurements, not of the gates of the syndrome extraction.
* The walls move in the direction `(1, …, 1)`. Rules for other directions are not treated; they
  follow by a reflection of the lattice.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ} {φ : ℕ → (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2}
  {N M : ℕ → Cell d L → F2}

/-! ### Walks in time -/

theorem getVert_time_le {a b : ℕ × (Fin d → ℤ)} (w : (nearGraph d).Walk a b) (n k : ℕ) :
    (w.getVert n).1 ≤ (w.getVert (n + k)).1 + k ∧ (w.getVert (n + k)).1 ≤ (w.getVert n).1 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + (k + 1) = n + k + 1 from rfl]
    rcases getVert_next w (n + k) with h | h
    · rw [← h]; omega
    · have := h.2.1
      omega

theorem time_le_add_length {a : ℕ × (Fin d → ℤ)} (w : (nearGraph d).Walk a a)
    {p q : ℕ × (Fin d → ℤ)} (hp : p ∈ w.support) (hq : q ∈ w.support) :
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

theorem exists_lift (x : Vertex d L) : ∃ x' : Fin d → ℤ, proj L x' = x := by
  choose f hf using fun i => ZMod.intCast_surjective (x i)
  exact ⟨f, funext hf⟩

/-- A path on the torus can be lifted. -/
theorem exists_lift_path {U : Set (Vertex d L)} {x y : Vertex d L}
    (h : Relation.ReflTransGen (Nb U) x y) {x' : Fin d → ℤ} (hx : proj L x' = x) :
    ∃ y', proj L y' = y ∧ Relation.ReflTransGen (Next {z | proj L z ∈ U}) x' y' := by
  induction h with
  | refl => exact ⟨x', hx, .refl⟩
  | tail _ hbc ih =>
    obtain ⟨y', hy, hp⟩ := ih
    obtain ⟨hb, hc, z, hz, rfl⟩ := hbc
    have hproj : proj L (y' + z) = proj L y' + proj L z := by
      funext i; simp [proj]
    refine ⟨y' + z, by rw [hproj, hy], hp.tail ⟨?_, ?_, fun i => ?_⟩⟩
    · rw [Set.mem_ofPred_eq, hy]; exact hb
    · rw [Set.mem_ofPred_eq, hproj, hy]; exact hc
    · simpa using hz i

theorem rate_pos (d : ℕ) : 0 < rate d := by unfold rate; omega

/-- Without a crowded walk there is a walk that is short, for sets with excuses. -/
theorem Excused.exists_short_walk {O Z : ℕ → Set (Vertex d L)} (hE : Excused O Z) {m : ℕ}
    (hm : 0 < m) (hL : 2 * m ≤ L)
    (hB : ¬ Crowded Z (rate d) m) {t : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ activeOf O t) (h : Relation.ReflTransGen (Next (activeOf O t)) x y)
    (i : Fin d) :
    2 * |x i - y i| < m ∧ ∃ s, (Z s).Nonempty ∧ t < s + m := by
  obtain ⟨a, w, F, ⟨p, hp, hpt⟩, hF, ⟨q, hq⟩, hc⟩ := hE.exists_walk_of_path hx h i
  have h0 := abs_nonneg (x i - y i)
  have h1 : (0 : ℤ) ≤ 2 * d * |x i - y i| := by positivity
  rw [show (2 * (d + 1) * |x i - y i| : ℤ) = 2 * d * |x i - y i| + 2 * |x i - y i| by ring,
    mul_sub, mul_one] at hc
  have hw : w.length + rate d ≤ rate d * #F := by
    zify
    linarith
  have hlt : rate d * #F < m + rate d := by
    by_contra! hge
    exact hB (crowded_of_walk (rate_pos d) hm hL w hF hge hw)
  have hlt' : (rate d * #F : ℤ) < m + rate d := by exact_mod_cast hlt
  refine ⟨by linarith [Int.natCast_nonneg w.length], q.1, ⟨_, (hF q hq).2⟩, ?_⟩
  have := time_le_add_length w hp (hF q hq).1
  omega

/-- Without a crowded walk all connected parts are small. -/
theorem Excused.spread {O Z : ℕ → Set (Vertex d L)} (hE : Excused O Z) {m : ℕ} (hm : 0 < m)
    (hL : 2 * m ≤ L) (hB : ¬ Crowded Z (rate d) m) (t : ℕ) :
    Spread (O t ∪ O (t + 1)) (m / 2) := by
  intro x y hx hxy
  obtain ⟨x', rfl⟩ := exists_lift x
  obtain ⟨y', rfl, hp⟩ := exists_lift_path hxy rfl
  refine ⟨y' - x', fun i => ?_, by funext i; simp [proj]⟩
  have := (hE.exists_short_walk hm hL hB hx hp i).1
  rw [abs_sub_comm] at this
  rw [Pi.sub_apply]
  omega

/-- Without a crowded walk there is a walk that is short. -/
theorem exists_short_walk (hφ : ∀ t, IsEroding (φ t)) {m : ℕ} (hm : 0 < m) (hL : 2 * m ≤ L)
    (hB : ¬ Crowded (noiseSet N M) (rate d) m) {t : ℕ} {x y : Fin d → ℤ}
    (hx : x ∈ active φ N M t) (h : Relation.ReflTransGen (Next (active φ N M t)) x y)
    (i : Fin d) :
    2 * |x i - y i| < m ∧ ∃ s, (noiseSet N M s).Nonempty ∧ t < s + m :=
  (excused hφ).exists_short_walk hm hL hB hx h i

/-- The corners of a changed face are noise points, or had a syndrome before the round. The chain
`E` before the round is arbitrary. -/
theorem corners_of_ne {φ : (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2} (hφ : IsEroding φ)
    {E N M : Cell d L → F2} (hN : IsChain 2 N) {v : Vertex d L} {S : Finset (Fin d)}
    (h : (N + correction φ (boundary (E + N) + M)) (v, S) ≠ 0) :
    (noisy N M v ∨ Marked (boundary E) v) ∧
      ∀ j ∈ S, noisy N M (v + e j) ∨ Marked (boundary E) (v + e j) := by
  by_cases hT : Touched N M v
  · refine ⟨.inl ⟨∅, by simp, by simpa only [shift_empty, sub_zero] using hT⟩, fun j _ =>
      .inl ⟨{j}, by simp, by simpa only [shift_singleton, add_sub_cancel_right] using hT⟩⟩
  · have hN0 : N (v, S) = 0 := by
      by_contra h0
      refine hT (.inr ⟨S, ∅, hN _ h0, empty_subset _, ?_⟩)
      simpa only [shift_empty, sub_zero] using h0
    rw [Pi.add_apply, hN0, zero_add] at h
    unfold correction at h
    split_ifs at h with hS
    · have h1 := hφ.marked _ _ (parity_record hT) S hS h
      have h2 : ∀ j ∈ S, boundary (E) (v, {j}) ≠ 0 := fun j hj =>
        (record_eq hT j).1 ▸ h1 j hj
      have hS' : #S = 2 := hS
      obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #S by omega)
      exact ⟨.inr (marked_of_edge (h2 j hj)).1, fun j hj =>
        .inr (marked_of_edge (h2 j hj)).2⟩
    · exact absurd rfl h

/-- The corners of a changed face are active. -/
theorem corners_mem (hφ : ∀ t, IsEroding (φ t)) (hN : ∀ t, IsChain 2 (N t)) (t : ℕ)
    (v : Vertex d L) (S : Finset (Fin d))
    (h : (N t + correction (φ t) (boundary (errors φ N M t + N t) + M t)) (v, S) ≠ 0) :
    v ∈ occSet φ N M t ∪ occSet φ N M (t + 1) ∧ ∀ j ∈ S,
      v + e j ∈ occSet φ N M t ∪ occSet φ N M (t + 1) :=
  have h1 := corners_of_ne (hφ t) (hN t) h
  ⟨h1.1.elim (fun h => .inr (.inr h)) fun h => .inl (.inl h), fun j hj =>
    (h1.2 j hj).elim (fun h => .inr (.inr h)) fun h => .inl (.inl h)⟩

theorem endsIn_occSet (t : ℕ) : EndsIn (boundary (errors φ N M t)) (occSet φ N M t) :=
  fun _ _ h => ⟨.inl (marked_of_edge h).1, .inl (marked_of_edge h).2⟩

variable [NeZero L]

/-- **Without a crowded walk the memory works.** There are no faults after `T` rounds, and `R` more
rounds. -/
theorem mem_boundaries_errors (hφ : ∀ t, IsEroding (φ t)) (hN : ∀ t, IsChain 2 (N t))
    (hd : 0 < d) {m T R : ℕ} (hm : 0 < m) (hL : 4 * m ≤ L) (hL' : 7 < L) (hR : m ≤ R)
    (hT : ∀ t ≥ T, N t = 0 ∧ M t = 0) (hB : ¬ Crowded (noiseSet N M) (rate d) m) :
    errors φ N M (T + R) ∈ boundaries d L := by
  have hnoise : ∀ s, (noiseSet N M s).Nonempty → s ≤ T := by
    rintro s ⟨w, hw⟩
    by_contra! h
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨I, -, ⟨i, h1⟩ | ⟨S, J, -, -, h1⟩⟩ := hw
    · rw [(hT s (by omega)).2] at h1
      simp at h1
    · rw [(hT s (by omega)).1] at h1
      simp at h1
  have hspread : ∀ t, Spread (occSet φ N M t ∪ occSet φ N M (t + 1)) (m / 2) :=
    (excused hφ).spread hm (by omega) hB
  have hind : ∀ t, Trivial (occSet φ N M t) (m / 2) (errors φ N M t) := by
    intro t
    induction t with
    | zero => exact trivial_zero _ _
    | succ t ih =>
      have hX : errors φ N M (t + 1) = errors φ N M t +
          (N t + correction (φ t) (boundary (errors φ N M t + N t) + M t)) := add_assoc _ _ _
      have hends := endsIn_occSet (φ := φ) (N := N) (M := M) (t + 1)
      rw [hX] at hends ⊢
      exact ih.step (by omega) (isChain_errors hN t) ((hN t).add (isChain_correction _ _))
        (hspread t) Set.subset_union_left Set.subset_union_right (endsIn_occSet t) hends
          fun v S hv => corners_mem hφ hN t v S hv
  refine (hind (T + R)).isBoundary (by omega) ?_
  -- no syndrome is left
  funext ⟨v, S⟩
  by_contra hc
  obtain ⟨i, rfl⟩ := card_eq_one.1 ((isChain_errors hN (T + R)).boundary _ hc)
  obtain ⟨x, hx⟩ := exists_lift v
  have hx' : x ∈ active φ N M (T + R) := by
    change proj L x ∈ occSet φ N M (T + R) ∪ occSet φ N M (T + R + 1)
    rw [hx]
    exact .inl (endsIn_occSet _ v i hc).1
  obtain ⟨-, s, hs, hts⟩ := exists_short_walk hφ hm (by omega) hB hx' .refl ⟨0, hd⟩
  have := hnoise s hs
  omega

/-! ### The threshold -/

theorem placeCount_pos (hd : 0 < d) : 0 < placeCount d :=
  card_pos.2 ⟨(∅, ∅, {⟨0, hd⟩}), by simp [places]⟩

open Classical in
/-- **Local rules of Toom type with measurement errors are a memory.** The faults are a local
stochastic set of new errors on faces and measurement errors on edges, with the rate `p`, in `T`
rounds, then `R` rounds without faults, `4 m ≤ L` and `m ≤ R`. A failure is that the errors are not
the boundary of a chain of 3-cells; a remaining syndrome is a failure too. -/
theorem memory (hd : 0 < d) {T R m : ℕ} (hm : 0 < m) (hL : 4 * m ≤ L) (hL' : 7 < L) (hR : m ≤ R)
    (hφ : ∀ t, IsEroding (φ t)) {P : Finset (Loc T d L) → ℝ} {p : ℝ}
    (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hq : placeCount d * p ^ (1 / placeCount d : ℝ) ≤ 1) :
    ∑ Φ with ¬ ∃ C, IsChain 3 C ∧
      boundary C = errors φ (newErrors Φ) (measurementErrors Φ) (T + R), P Φ ≤
        T * L ^ d * (6 * 5 ^ d * (placeCount d * p ^ (1 / placeCount d : ℝ)) ^
          (1 / (2 * rate d) : ℝ)) ^ m := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hP.nonneg Φ)
    (sum_crowded_le (placeCount_pos hd) hP hp hq (rate_pos d) m)
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hB
  refine (mem_filter.1 hΦ).2 (mem_boundaries_errors hφ (isChain_newErrors Φ) hd hm hL hL' hR
    (fun t ht => ⟨?_, ?_⟩) hB)
  · funext c
    exact ite_eq_right fun ⟨_, h, _⟩ => absurd h (not_lt.2 ht)
  · funext c
    exact ite_eq_right fun ⟨_, h, _⟩ => absurd h (not_lt.2 ht)

/-- The threshold `(K (6 · 5^d)^(2 α))^(-K)`, `K = placeCount d`, `α = 2 + 4 d (d + 1)`. -/
noncomputable def thresholdRate (d : ℕ) : ℝ :=
  ((placeCount d * (6 * 5 ^ d) ^ (2 * rate d) : ℝ) ^ placeCount d)⁻¹

omit [NeZero L] in
/-- The arithmetic of the threshold. -/
theorem rate_arith {a b p θ : ℝ} {K n : ℕ} (hK : 0 < K) (hn : 0 < n) (ha : 1 ≤ a)
    (hb : b = a ^ n) (hθ : θ = ((K * b) ^ K)⁻¹) (hp : 0 < p) (hpθ : p ≤ θ) :
    K * p ^ (1 / K : ℝ) ≤ 1 ∧
      a * (K * p ^ (1 / K : ℝ)) ^ (1 / n : ℝ) = (p / θ) ^ (1 / (n * K) : ℝ) := by
  have ha0 : 0 < a := by linarith
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ ha
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hKb : 0 < K * b := by positivity
  have hpK : p * (K * b) ^ K ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hpθ (show 0 ≤ (K * b) ^ K by positivity)
    rwa [hθ, inv_mul_cancel₀ (by positivity)] at this
  have hroot : (p * (K * b) ^ K) ^ (1 / K : ℝ) = p ^ (1 / K : ℝ) * (K * b) := by
    rw [Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hKb.le,
      mul_one_div_cancel hK0.ne', Real.rpow_one]
  have hq1 : p ^ (1 / K : ℝ) * (K * b) ≤ 1 :=
    hroot ▸ Real.rpow_le_one (by positivity) hpK (by positivity)
  have hab : b ^ (1 / n : ℝ) = a := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, mul_one_div_cancel hn0.ne', Real.rpow_one]
  constructor
  · refine le_trans ?_ hq1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hK0.le hb1) (by positivity)
  · calc _ = b ^ (1 / n : ℝ) * (K * p ^ (1 / K : ℝ)) ^ (1 / n : ℝ) := by rw [hab]
      _ = (p ^ (1 / K : ℝ) * (K * b)) ^ (1 / n : ℝ) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          refine congrArg (· ^ (1 / n : ℝ)) ?_
          ring
      _ = _ := by
          rw [← hroot, ← Real.rpow_mul (by positivity), hθ, div_inv_eq_mul]
          refine congrArg _ ?_
          rw [one_div_mul_one_div, mul_comm (K : ℝ)]

open Classical in
/-- **A threshold for local rules of Toom type with measurement errors in dimension `d`**, for
`L ≥ 8`. The rule may be different in every round, but it has to be in the class `IsEroding`, for
example `toomRule`. After `T` rounds with faults of the rate `p ≤ thresholdRate d` and `L` rounds
without faults, the errors are not the boundary of a chain of 3-cells with a probability of at most
`T L^d (p / thresholdRate d)^(⌊L/4⌋ / (2 α K))`, `α = 2 + 4 d (d + 1)`, `K = placeCount d`. The
distribution `P` is one for all new errors and all measurement errors of all rounds together. -/
theorem threshold (hd : 0 < d) {T : ℕ} (hL : 8 ≤ L) (hφ : ∀ t, IsEroding (φ t))
    {P : Finset (Loc T d L) → ℝ} {p : ℝ} (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hp0 : p ≤ thresholdRate d) :
    ∑ Φ with ¬ ∃ C, IsChain 3 C ∧
      boundary C = errors φ (newErrors Φ) (measurementErrors Φ) (T + L), P Φ ≤
        T * L ^ d * (p / thresholdRate d) ^
          (((L / 4 : ℕ) : ℝ) / (2 * rate d * placeCount d)) := by
  have h5 : (1 : ℝ) ≤ 6 * 5 ^ d := by
    have : (1 : ℝ) ≤ 5 ^ d := one_le_pow₀ (by norm_num)
    linarith
  obtain ⟨hq, h1⟩ := rate_arith (n := 2 * rate d) (placeCount_pos hd)
    (Nat.mul_pos two_pos (rate_pos d)) h5 rfl (θ := thresholdRate d) rfl hp hp0
  have h2 : 0 ≤ p / thresholdRate d := div_nonneg hp.le (hp.le.trans hp0)
  push_cast at h1
  refine (memory (m := L / 4) hd (by omega) (by omega) (by omega) (by omega) hφ hP hp hq).trans
    (le_of_eq ?_)
  rw [h1, ← Real.rpow_natCast ((p / thresholdRate d) ^ (1 / (2 * rate d * placeCount d) : ℝ)),
    ← Real.rpow_mul h2, one_div_mul_eq_div]

end SweepRule.Dim
