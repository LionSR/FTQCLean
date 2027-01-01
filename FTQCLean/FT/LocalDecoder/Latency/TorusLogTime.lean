/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.PackingBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# On a torus local decoders need time `Ω(log L)`

The point syndromes of the toric code on the `D`-dimensional torus `(ℤ/L)^D`: edges `(x, i)` from
`x` to `x + e_i`, no open vertices. The window `window T e` of an edge is the set of vertices within
`∞`-distance `T` of an end of the edge.

* `prob_valid_le`: if `(4T + 6) K ≤ L`, a decoder with windows of radius `T` returns to the code
  space with probability at most `(1 + λ^(2T+3))^(-K^D)`, `λ = p/(1-p)`, under independent faults of
  rate `p ≤ 1/2`.
* `prob_not_valid_ge`: a decoder with windows of radius `T ≤ (L-6)/4` fails with probability at
  least `λ^(2T+3)/2`. So a decoder which stops after a fixed time `o(L)` does not have failure
  probability `exp(-Ω(L))`.
* `exists_prob_valid_le_of_le_log`: there is `c > 0` such that windows of radius at most `c log L`
  give a valid correction with probability at most `L^(-1/2)`.
* `exists_log_le_mean_time`: for every sequence `D t` of decoders with windows of radius `t`, and
  every time `τ(Φ)`, chosen with full knowledge of the faults, at which the correction is valid,
  the mean of `τ` is at least `c log L`.

E. Lake, arXiv:2506.03266, proves `Ω((log L)^(1/D))` for the last statement (the unnumbered
proposition after the proposition on "Gerrymandering") and conjectures `Ω(log L)`: "we conjecture
that log(L) is the best one can do for i.i.d noise with a local decoder". An automaton in which
signals travel `v` sites in one step has after `t` steps windows of radius `v t + O(1)`, which
changes only the constant.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Torus

variable {D L : ℕ}

/-- The ends of the edge `(x, i)` of the torus. -/
def ends (e : (Fin D → ZMod L) × Fin D) : (Fin D → ZMod L) × (Fin D → ZMod L) :=
  (e.1, e.1 + Pi.single e.2 1)

/-- There are no open vertices. -/
abbrev noOpen (_ : Fin D → ZMod L) : Prop := False

/-- The vertices `x` and `y` have `∞`-distance at most `T`. -/
def Near (T : ℕ) (x y : Fin D → ZMod L) : Prop := ∀ i, ∃ k : ℤ, |k| ≤ T ∧ y i = x i + k

/-- The vertices within `∞`-distance `T` of an end of `e`. -/
def window (T : ℕ) (e : (Fin D → ZMod L) × Fin D) : Set (Fin D → ZMod L) :=
  {v | Near T (ends e).1 v ∨ Near T (ends e).2 v}

theorem Near.symm {T : ℕ} {x y : Fin D → ZMod L} (h : Near T x y) : Near T y x := fun i => by
  obtain ⟨k, hk, h⟩ := h i
  exact ⟨-k, by rwa [abs_neg], by rw [h]; push_cast; ring⟩

theorem Near.trans {S T : ℕ} {x y z : Fin D → ZMod L} (h : Near S x y) (h' : Near T y z) :
    Near (S + T) x z := fun i => by
  obtain ⟨k, hk, h⟩ := h i
  obtain ⟨l, hl, h'⟩ := h' i
  exact ⟨k + l, (abs_add_le k l).trans (by push_cast; omega), by rw [h', h]; push_cast; ring⟩

theorem Near.mono {S T : ℕ} (hST : S ≤ T) {x y : Fin D → ZMod L} (h : Near S x y) :
    Near T x y := fun i => by
  obtain ⟨k, hk, h⟩ := h i
  exact ⟨k, hk.trans (by exact_mod_cast hST), h⟩

theorem near_ends (e : (Fin D → ZMod L) × Fin D) : Near 1 (ends e).1 (ends e).2 := fun i => by
  by_cases h : i = e.2
  · subst h; exact ⟨1, by simp, by simp [ends]⟩
  · exact ⟨0, by simp, by simp [ends, h]⟩

/-! ### The chains -/

/-- The corner of the cell `k`. -/
def corner (L T : ℕ) {K : ℕ} (k : Fin D → Fin K) : Fin D → ZMod L :=
  fun i => (((4 * T + 6) * (k i : ℕ) : ℕ) : ZMod L)

/-- The point `s` steps from the corner of the cell `k` in direction `d`. -/
def pt (L T : ℕ) (d : Fin D) {K : ℕ} (k : Fin D → Fin K) (s : ℕ) : Fin D → ZMod L :=
  corner L T k + Pi.single d (s : ZMod L)

/-- The chain of `2T + 3` edges in direction `d` from the corner of the cell `k`. -/
def chain (L T : ℕ) (d : Fin D) {K : ℕ} (k : Fin D → Fin K) :
    Finset ((Fin D → ZMod L) × Fin D) :=
  (range (2 * T + 3)).image fun s => (pt L T d k s, d)

theorem pt_zero (T : ℕ) (d : Fin D) {K : ℕ} (k : Fin D → Fin K) :
    pt L T d k 0 = corner L T k := by simp [pt]

/-- Two points of the cells at distance at most `2T + 2` lie in the same cell, and their positions
differ by at most `2T + 2`. -/
theorem eq_of_near {T K : ℕ} (hL : (4 * T + 6) * K ≤ L) {d : Fin D} {k l : Fin D → Fin K}
    {s : ℕ} (hs : s ≤ 2 * T + 3) (h : Near (2 * T + 2) (corner L T k) (pt L T d l s)) :
    k = l ∧ s ≤ 2 * T + 2 := by
  -- in every coordinate the congruence modulo `L` is an equality of integers
  have key : ∀ i, ∀ r : ℕ, r ≤ 2 * T + 3 → pt L T d l s i = corner L T l i + (r : ZMod L) →
      k i = l i ∧ r ≤ 2 * T + 2 := by
    intro i r hr hpt
    obtain ⟨n, hn, h⟩ := h i
    rw [hpt] at h
    simp only [corner] at h
    have hdvd : (L : ℤ) ∣ (4 * T + 6) * (l i : ℕ) + r - (4 * T + 6) * (k i : ℕ) - n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast at h ⊢
      rw [h]; ring
    have hk := (k i).isLt
    have hl := (l i).isLt
    obtain ⟨hn1, hn2⟩ := abs_le.1 hn
    push_cast at hn1 hn2
    have hL' : ((4 * T + 6 : ℤ)) * K ≤ L := by exact_mod_cast hL
    set a : ℤ := ((k i : ℕ) : ℤ) with ha
    set b : ℤ := ((l i : ℕ) : ℤ) with hb
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have haK : a ≤ K - 1 := by omega
    have hbK : b ≤ K - 1 := by omega
    have hr' : (r : ℤ) ≤ 2 * T + 3 := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ r := by positivity
    have hT0 : (0 : ℤ) ≤ T := by positivity
    have h1 : (4 * T + 6 : ℤ) * a ≤ (4 * T + 6) * (K - 1) := by gcongr
    have h2 : (4 * T + 6 : ℤ) * b ≤ (4 * T + 6) * (K - 1) := by gcongr
    have h3 : (0 : ℤ) ≤ (4 * T + 6) * a := by positivity
    have h4 : (0 : ℤ) ≤ (4 * T + 6) * b := by positivity
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by linarith, by linarith⟩)
    rcases lt_trichotomy a b with hab | hab | hab
    · nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 hab)
        (by positivity : (0 : ℤ) ≤ 4 * T + 6)]
    · refine ⟨Fin.ext (by rw [ha, hb] at hab; exact_mod_cast hab), ?_⟩
      rw [hab] at h0
      have : (r : ℤ) ≤ 2 * T + 2 := by linarith
      exact_mod_cast this
    · nlinarith [mul_le_mul_of_nonneg_left (Int.add_one_le_iff.2 hab)
        (by positivity : (0 : ℤ) ≤ 4 * T + 6)]
  refine ⟨funext fun i => ?_, (key d s hs (by simp [pt])).2⟩
  by_cases h : i = d
  · subst h; exact (key i s hs (by simp [pt])).1
  · exact (key i 0 (by omega) (by simp [pt, h])).1

/-- Points of one chain are determined by their position. -/
theorem pt_injOn {T K : ℕ} (hL : (4 * T + 6) * K ≤ L) (d : Fin D) (k : Fin D → Fin K) :
    Set.InjOn (pt L T d k) (range (2 * T + 3)) := by
  intro s hs t ht h
  simp only [coe_range, Set.mem_Iio] at hs ht
  have h1 := congrFun h d
  simp only [pt, Pi.add_apply, Pi.single_eq_same, add_right_inj] at h1
  have hK : 0 < K := (k d).pos
  have hL' : 4 * T + 6 ≤ L := (Nat.le_mul_of_pos_right _ hK).trans hL
  exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 h1)
    (by omega) (by omega)

variable [NeZero L]

theorem relBd_chain {T K : ℕ} (hL : (4 * T + 6) * K ≤ L) (d : Fin D) (k : Fin D → Fin K) :
    relBd ends noOpen (F2.indicator (chain L T d k)) =
      Pi.single (corner L T k) 1 + Pi.single (pt L T d k (2 * T + 3)) 1 := by
  have h1 : F2.indicator (chain L T d k) =
      ∑ s ∈ range (2 * T + 3), Pi.single (pt L T d k s, d) (1 : F2) := by
    funext e
    rw [Finset.sum_apply]
    by_cases he : e ∈ chain L T d k
    · obtain ⟨s, hs, rfl⟩ := mem_image.1 he
      rw [sum_eq_single_of_mem s hs fun t ht hts => ?_]
      · simp [F2.indicator, he]
      · refine Pi.single_eq_of_ne (fun h => hts ?_) _
        exact (pt_injOn hL d k (mem_coe.2 hs) (mem_coe.2 ht) (Prod.ext_iff.1 h).1).symm
    · rw [sum_eq_zero fun t ht => ?_]
      · simp [F2.indicator, he]
      · exact Pi.single_eq_of_ne (fun h => he (by rw [h]; exact mem_image_of_mem _ ht)) _
  have h2 : ∀ s, relBd ends noOpen (Pi.single (pt L T d k s, d) (1 : F2)) =
      Pi.single (pt L T d k s) 1 + Pi.single (pt L T d k (s + 1)) 1 := by
    intro s
    funext v
    rw [relBd_eq_ite, bd_single]
    have : pt L T d k s + Pi.single d 1 = pt L T d k (s + 1) := by
      simp [pt, add_assoc, ← Pi.single_add]
    simp [EndpointPairing.mark, ends, this]
  rw [h1, map_sum, sum_congr rfl fun s _ => h2 s, ← pt_zero (L := L) T d k]
  generalize 2 * T + 3 = n
  induction n with
  | zero => rw [sum_range_zero, F2.vec_add_self]
  | succ n ih =>
    rw [sum_range_succ, ih]
    funext v
    simp only [Pi.add_apply]
    rw [add_assoc]
    congr 1
    rw [← add_assoc, F2.add_self, zero_add]

open Classical in
/-- The ball of radius `T + 1` about the corner of the cell `k`. -/
noncomputable def region (L T : ℕ) [NeZero L] {K : ℕ} (k : Fin D → Fin K) :
    Finset (Fin D → ZMod L) := univ.filter (Near (T + 1) (corner L T k))

theorem mem_region {T K : ℕ} {k : Fin D → Fin K} {v : Fin D → ZMod L} :
    v ∈ region L T k ↔ Near (T + 1) (corner L T k) v := by simp [region]

omit [NeZero L] in
theorem near_refl (T : ℕ) (x : Fin D → ZMod L) : Near T x x := fun _ => ⟨0, by simp, by simp⟩

/-- The chains and balls are a packing for the windows of radius `T`. -/
theorem packing {T K : ℕ} (hL : (4 * T + 6) * K ≤ L) (d : Fin D) :
    Packing ends noOpen (window T) (2 * T + 3) (chain L T d (K := K)) (region L T) where
  card_le k := card_image_le.trans (card_range _).le
  disjoint k l hkl := by
    refine disjoint_left.2 fun e he he' => hkl ?_
    obtain ⟨s, hs, rfl⟩ := mem_image.1 he
    obtain ⟨t, ht, h⟩ := mem_image.1 he'
    rw [mem_range] at hs ht
    have h1 : pt L T d l t = pt L T d k s := (Prod.ext_iff.1 h).1
    have aux : ∀ (k l : Fin D → Fin K) (s t : ℕ), s ≤ t → t < 2 * T + 3 →
        pt L T d l t = pt L T d k s → k = l := by
      intro k l s t hst ht h1
      refine (eq_of_near hL (d := d) (s := t - s) (by omega) ?_).1
      have h2 : pt L T d l (t - s) = corner L T k := by
        have h3 : pt L T d l t = pt L T d l (t - s) + Pi.single d (s : ZMod L) := by
          simp [pt, add_assoc, ← Pi.single_add, ← Nat.cast_add, Nat.sub_add_cancel hst]
        rw [h3, pt] at h1
        exact add_right_cancel h1
      rw [h2]
      exact near_refl _ _
    rcases le_total s t with hst | hst
    · exact aux k l s t hst ht h1
    · exact (aux l k t s hst hs h1.symm).symm
  not_open _ _ _ := not_false
  odd k := by
    have hb : pt L T d k (2 * T + 3) ∉ region L T k := fun h => by
      have := (eq_of_near hL le_rfl ((mem_region.1 h).mono (by omega))).2
      omega
    rw [relBd_chain hL]
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', hb, mem_region.2 (near_refl _ _),
      ite_true, ite_false, add_zero]
  avoid k l hkl v hv := by
    have hv' := (mem_region.1 hv).mono (show T + 1 ≤ 2 * T + 2 by omega)
    rw [relBd_chain hL, Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
    · rintro rfl; exact hkl (eq_of_near hL le_rfl hv').1
    · rintro rfl
      rw [← pt_zero (L := L) T d l] at hv'
      exact hkl (eq_of_near hL (by omega) hv').1
  window k l e he v hv := by
    -- an end of `e` in the ball, the other outside
    obtain ⟨x, y, hxy, hx, hy, hv⟩ : ∃ x y, Near 1 x y ∧ x ∈ region L T k ∧ y ∉ region L T k ∧
        (Near T x v ∨ Near T y v) := by
      unfold Crosses at he
      by_cases h1 : (ends e).1 ∈ region L T k
      · exact ⟨_, _, near_ends e, h1, fun h2 => he ⟨fun _ => h2, fun _ => h1⟩, hv⟩
      · refine ⟨_, _, (near_ends e).symm, ?_, h1, hv.symm⟩
        by_contra h2
        exact he ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have hvk : Near (2 * T + 2) (corner L T k) v := by
      rcases hv with hv | hv
      · exact ((mem_region.1 hx).trans hv).mono (by omega)
      · exact (((mem_region.1 hx).trans hxy).trans hv).mono (by omega)
    have hne : v ≠ corner L T k := by
      rintro rfl
      refine hy (mem_region.2 ?_)
      rcases hv with hv | hv
      · exact hv.symm.trans hxy
      · exact hv.symm.mono (by omega)
    rw [relBd_chain hL, Pi.add_apply, Pi.single_eq_of_ne, Pi.single_eq_of_ne, add_zero]
    · rintro rfl
      have := (eq_of_near hL le_rfl hvk).2
      omega
    · rintro rfl
      rw [← pt_zero (L := L) T d l] at hvk
      have := (eq_of_near hL (by omega) hvk).1
      exact hne (by rw [this])

/-! ### The bounds -/

open Classical in
/-- **Local decoders on a torus.** Let `(4T + 6) K ≤ L`. Under independent faults of rate
`0 < p ≤ 1/2`, a decoder whose correction on an edge depends only on the syndrome within distance
`T` of the edge returns a correction with the right syndrome with probability at most
`(1 + (p/(1-p))^(2T+3))^(-K^D)`. -/
theorem prob_valid_le {T K : ℕ} (hD : 0 < D) (hL : (4 * T + 6) * K ≤ L)
    {𝒟 : ((Fin D → ZMod L) → F2) → (Fin D → ZMod L) × Fin D → F2} (h𝒟 : IsLocal (window T) 𝒟)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∑ Φ with Valid ends noOpen 𝒟 Φ, faultWeight (fun _ => p) Φ ≤
      ((1 + (p / (1 - p)) ^ (2 * T + 3)) ^ K ^ D)⁻¹ := by
  have h := LocalDecoder.prob_valid_le (packing hL ⟨0, hD⟩) h𝒟 hp0 hp
  simpa using h

open Classical in
/-- **A decoder that stops after a fixed time fails with probability at least `λ^(2T+3)/2`**, where
`λ = p/(1-p)`: the correction does not even have the right syndrome. -/
theorem prob_not_valid_ge {T : ℕ} (hD : 0 < D) (hL : 4 * T + 6 ≤ L)
    {𝒟 : ((Fin D → ZMod L) → F2) → (Fin D → ZMod L) × Fin D → F2} (h𝒟 : IsLocal (window T) 𝒟)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    (p / (1 - p)) ^ (2 * T + 3) / 2 ≤
      ∑ Φ with ¬ Valid ends noOpen 𝒟 Φ, faultWeight (fun _ => p) Φ := by
  have hq : 0 < 1 - p := by linarith
  have h := prob_valid_le (K := 1) hD (by omega) h𝒟 hp0 hp
  rw [one_pow, pow_one] at h
  have h1 := sum_filter_add_sum_filter_not univ (Valid ends noOpen 𝒟) (faultWeight fun _ => p)
  rw [sum_faultWeight] at h1
  have hx0 : 0 < (p / (1 - p)) ^ (2 * T + 3) := by positivity
  have hx1 : (p / (1 - p)) ^ (2 * T + 3) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hq).2 (by linarith))
  set x := (p / (1 - p)) ^ (2 * T + 3)
  have h2 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  linarith

open Classical in
/-- **Below time `c log L` a local decoder almost never returns to the code space.** -/
theorem exists_prob_valid_le_of_le_log (hD : 0 < D) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ L₀ : ℕ, ∀ (L T : ℕ) [NeZero L], L₀ ≤ L → (T : ℝ) ≤ c * Real.log L →
      ∀ 𝒟 : ((Fin D → ZMod L) → F2) → (Fin D → ZMod L) × Fin D → F2, IsLocal (window T) 𝒟 →
        ∑ Φ with Valid ends noOpen 𝒟 Φ, faultWeight (fun _ => p) Φ ≤ (√(L : ℝ))⁻¹ := by
  have hq : 0 < 1 - p := by linarith
  have hl0 : 0 < p / (1 - p) := by positivity
  have hl1 : p / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  set lam := p / (1 - p)
  set a := -Real.log lam with ha
  have ha0 : 0 ≤ a := neg_nonneg.2 (Real.log_nonpos hl0.le hl1)
  have hlam : lam = Real.exp (-a) := by rw [ha, neg_neg, Real.exp_log hl0]
  -- the logarithm is smaller than any power
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x / 2 + 6 ≤ Real.exp (-(3 * a)) * x ^ (1 / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).bound
      (show (0 : ℝ) < Real.exp (-(3 * a)) by positivity)
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop
      (12 / Real.exp (-(3 * a)))
    filter_upwards [h1, h2, Filter.eventually_ge_atTop 1] with x h1 h2 hx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨1 / (8 * (1 + a)), by positivity, ?_, max 1 ⌈x₀⌉₊, fun L T _ hL hT 𝒟 h𝒟 => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
  have hLx := hx₀ L ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL))
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hL0 : (0 : ℝ) < L := by linarith
  set K := L / (4 * T + 6) with hK
  have hKL : (4 * T + 6) * K ≤ L := Nat.mul_div_le _ _
  have hx0 : 0 < lam ^ (2 * T + 3) := by positivity
  have hx1 : lam ^ (2 * T + 3) ≤ 1 := pow_le_one₀ hl0.le hl1
  -- the probability of one chain
  have hx : Real.exp (-(3 * a)) * (L : ℝ) ^ (-(1 / 4) : ℝ) ≤ lam ^ (2 * T + 3) := by
    rw [hlam, ← Real.exp_natCast_mul, Real.rpow_def_of_pos hL0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : a * T ≤ Real.log L / 8 := by
      calc a * T ≤ a * (1 / (8 * (1 + a)) * Real.log L) := by gcongr
        _ = a / (1 + a) * (Real.log L / 8) := by field_simp
        _ ≤ 1 * (Real.log L / 8) := by
            gcongr
            rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    push_cast
    nlinarith
  have hT6 : (4 * T + 6 : ℝ) ≤ Real.log L / 2 + 6 := by
    have h1 : 1 / (8 * (1 + a)) ≤ 1 / 8 := by
      apply one_div_le_one_div_of_le <;> linarith
    have h2 := hT.trans (mul_le_mul_of_nonneg_right h1 hlog)
    linarith
  have hKr : (L : ℝ) ≤ (4 * T + 6) * (K + 1) := by
    have : L < (4 * T + 6) * (K + 1) := Nat.lt_mul_div_succ _ (by omega)
    exact_mod_cast this.le
  have hsq : √(L : ℝ) * √(L : ℝ) = L := Real.mul_self_sqrt hL0.le
  have hs : √(L : ℝ) = (L : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hsum : (L : ℝ) ^ (1 / 4 : ℝ) = √(L : ℝ) * (L : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [hs, ← Real.rpow_add hL0]; norm_num
  have hmain : √(L : ℝ) ≤ (1 + lam ^ (2 * T + 3)) ^ K ^ D := by
    have h1 : √(L : ℝ) ≤ (K + 1) * lam ^ (2 * T + 3) := by
      have hs0 : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
      have h3 : (4 * T + 6 : ℝ) ≤ √(L : ℝ) * lam ^ (2 * T + 3) := by
        calc (4 * T + 6 : ℝ) ≤ _ := hT6.trans hLx
          _ = √(L : ℝ) * (Real.exp (-(3 * a)) * (L : ℝ) ^ (-(1 / 4) : ℝ)) := by rw [hsum]; ring
          _ ≤ _ := by gcongr
      have h4 : √(L : ℝ) * √(L : ℝ) ≤ √(L : ℝ) * ((K + 1) * lam ^ (2 * T + 3)) := by
        calc √(L : ℝ) * √(L : ℝ) ≤ (4 * T + 6) * (K + 1) := hsq.le.trans hKr
          _ ≤ √(L : ℝ) * lam ^ (2 * T + 3) * (K + 1) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left h4 hs0
    calc √(L : ℝ) ≤ (K + 1) * lam ^ (2 * T + 3) := h1
      _ ≤ 1 + K * lam ^ (2 * T + 3) := by linarith
      _ ≤ (1 + lam ^ (2 * T + 3)) ^ K := one_add_mul_le_pow (by linarith) K
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (Nat.le_self_pow hD.ne' K)
  exact (prob_valid_le hD hKL h𝒟 hp0 hp).trans
    (inv_anti₀ (Real.sqrt_pos.2 hL0) hmain)

open Classical in
/-- **Local decoding takes time `Ω(log L)` on average**, in every dimension, under independent
faults of any rate `0 < p ≤ 1/2`. Here `𝒟 t` is the correction after `t` steps, with windows of
radius `t`, and `τ Φ` is any time at which the correction for the faults `Φ` is valid; `τ` may be
chosen with knowledge of `Φ`. This is the bound conjectured by Lake, arXiv:2506.03266, for i.i.d.
noise, where `Ω((log L)^(1/D))` is proved. -/
theorem exists_log_le_mean_time (hD : 0 < D) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ 𝒟 : ℕ → ((Fin D → ZMod L) → F2) → (Fin D → ZMod L) × Fin D → F2,
        (∀ t, IsLocal (window t) (𝒟 t)) →
      ∀ τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ, (∀ Φ, Valid ends noOpen (𝒟 (τ Φ)) Φ) →
        c * Real.log L ≤ ∑ Φ, faultWeight (fun _ => p) Φ * τ Φ := by
  obtain ⟨c, hc0, hc1, L₁, h⟩ := exists_prob_valid_le_of_le_log hD hp0 hp
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x + 1 ≤ 1 / 2 * √x := by
    have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop 4
    filter_upwards [h1, h2, Filter.eventually_ge_atTop 1] with x h1 h2 hx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg (by positivity)] at h1
    rw [Real.sqrt_eq_rpow]
    linarith
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨c / 2, by positivity, max L₁ (max 1 ⌈x₀⌉₊), fun L _ hL 𝒟 h𝒟 τ hτ => ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by
    exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLx := hx₀ L ((Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hs0 : 0 < √(L : ℝ) := Real.sqrt_pos.2 (by linarith)
  set w := faultWeight (Loc := (Fin D → ZMod L) × Fin D) (fun _ => p)
  have hw0 : ∀ Φ, 0 ≤ w Φ := faultWeight_nonneg (fun _ => hp0.le) (fun _ => by linarith)
  set T := ⌊c * Real.log L⌋₊ with hT
  have hTle : (T : ℝ) ≤ c * Real.log L := Nat.floor_le (by positivity)
  have hTlt : c * Real.log L < T + 1 := Nat.lt_floor_add_one _
  -- the decoder is rarely done by time `T`
  have hearly : ∑ Φ with τ Φ ≤ T, w Φ ≤ 1 / 2 := by
    calc ∑ Φ with τ Φ ≤ T, w Φ
        ≤ ∑ Φ ∈ (range (T + 1)).biUnion
            (fun t => univ.filter (Valid ends noOpen (𝒟 t))), w Φ := by
          refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw0 Φ
          exact mem_biUnion.2 ⟨τ Φ, mem_range.2 (Nat.lt_succ_iff.2 (mem_filter.1 hΦ).2),
            mem_filter.2 ⟨mem_univ _, hτ Φ⟩⟩
      _ ≤ ∑ t ∈ range (T + 1), ∑ Φ with Valid ends noOpen (𝒟 t) Φ, w Φ :=
          sum_biUnion_le_sum_of_nonneg _ _ _ hw0
      _ ≤ ∑ _t ∈ range (T + 1), (√(L : ℝ))⁻¹ := by
          refine sum_le_sum fun t ht => h L t ((le_max_left _ _).trans hL) ?_ _ (h𝒟 t)
          have : t ≤ T := Nat.lt_succ_iff.1 (mem_range.1 ht)
          exact le_trans (by exact_mod_cast this) hTle
      _ = (T + 1) * (√(L : ℝ))⁻¹ := by simp
      _ ≤ (1 / 2 * √(L : ℝ)) * (√(L : ℝ))⁻¹ := by
          gcongr
          nlinarith
      _ = 1 / 2 := by field_simp
  have hsplit := sum_filter_add_sum_filter_not univ (fun Φ => τ Φ ≤ T) w
  rw [sum_faultWeight] at hsplit
  calc c / 2 * Real.log L ≤ (T + 1) * (1 / 2) := by linarith
    _ ≤ (T + 1) * ∑ Φ with ¬ τ Φ ≤ T, w Φ := by gcongr; linarith
    _ = ∑ Φ with ¬ τ Φ ≤ T, w Φ * (T + 1) := by rw [mul_comm, sum_mul]
    _ ≤ ∑ Φ with ¬ τ Φ ≤ T, w Φ * τ Φ := by
        refine sum_le_sum fun Φ hΦ => mul_le_mul_of_nonneg_left ?_ (hw0 Φ)
        have := (mem_filter.1 hΦ).2
        exact_mod_cast not_le.1 this
    _ ≤ ∑ Φ, w Φ * τ Φ :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ =>
          mul_nonneg (hw0 Φ) (by positivity)

end LocalDecoder.Torus
