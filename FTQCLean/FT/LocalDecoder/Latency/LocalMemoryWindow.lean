/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.LocalMemory
import FTQCLean.FT.LocalDecoder.Latency.TorusOptimalTime

/-!
# Local memories: logarithmic parameters and logarithmic latency

Two consequences for the memory of `FTQCLean/FT/LocalDecoder/Latency/LocalMemory.lean`, with
`N = (T+1) L^D` space-time vertices.

* `prob_memory_fail_log_le`: for the automaton with `R = ⌈log₂ N⌉ + k` the failure probability is at
  most `N 2^(-L) + 2^(-k)`. Its latency is `2 (3R+5)(3R+1)` rounds.
* `prob_window_memory_fail_le`: in the window model, where the correction of a site for the round
  `s` may be any function of the outcomes at sites within distance `6R` in the rounds up to `s +
  6R`, the latency `6R` is enough for failure probability `N (r^L + r^(R+1))`, for noise of rate
  `p ≤ q^10`. With `R` of order `log (N / δ)` the latency is logarithmic, up to the term `N r^L`.

In the window model memory and computation are not bounded. The number of outcomes in a window is
polynomial in `R`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus Pipeline ClusterAutomaton

variable {D L T : ℕ} [NeZero L]

open Classical in
/-- **The memory with logarithmic parameters.** For local stochastic noise of rate
`p ≤ (16 e (D+1))⁻⁶` the automaton with `R = ⌈log₂ ((T+1) L^D)⌉ + k` fails with probability at most
`(T+1) L^D 2^(-L) + 2^(-k)`. -/
theorem prob_memory_fail_log_le (hD : 0 < D) (hL : 2 ≤ L) {k : ℕ} (hk : 1 ≤ k)
    {w : Finset (Fault D L T) → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p ≤ ((16 * Real.exp 1 * (D + 1))⁻¹) ^ 6) :
    ∑ Φ with Fails hD L T (Nat.clog 2 ((T + 1) * L ^ D) + k) (F2.indicator Φ), w Φ ≤
      (T + 1) * (L : ℝ) ^ D * (1 / 2) ^ L + (1 / 2) ^ k := by
  set R := Nat.clog 2 ((T + 1) * L ^ D) + k
  have hpos : (0 : ℝ) < 16 * Real.exp 1 * (D + 1) := by positivity
  have h1 := prob_memory_fail_le (R := R) hD hL (by omega) h hp0 (inv_nonneg.2 hpos.le) hp
    (mul_inv_cancel₀ hpos.ne').le
  have h2 : 8 * Real.exp 1 * (D + 1) * (16 * Real.exp 1 * (D + 1))⁻¹ = 1 / 2 := by
    field_simp; norm_num
  rw [h2, mul_add] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  have h3 : ((T + 1) * L ^ D : ℕ) ≤ 2 ^ Nat.clog 2 ((T + 1) * L ^ D) :=
    Nat.le_pow_clog (by norm_num) _
  have h4 : ((T : ℝ) + 1) * (L : ℝ) ^ D ≤ 2 ^ Nat.clog 2 ((T + 1) * L ^ D) := by exact_mod_cast h3
  calc ((T : ℝ) + 1) * (L : ℝ) ^ D * (1 / 2) ^ (R + 1)
      ≤ 2 ^ Nat.clog 2 ((T + 1) * L ^ D) * (1 / 2) ^ (R + 1) := by gcongr
    _ = (2 * (1 / 2)) ^ Nat.clog 2 ((T + 1) * L ^ D) * ((1 / 2) ^ k * (1 / 2)) := by
        rw [mul_pow]; simp only [R]; ring
    _ ≤ (1 / 2) ^ k := by
        rw [mul_one_div_cancel (two_ne_zero), one_pow, one_mul]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)

/-! ### Logarithmic latency in the window model -/

/-- The vertices within distance `ρ` of `v`, in space and in time. -/
def StNear (ρ : ℕ) (v u : Vert D L T) : Prop :=
  Near ρ v.1 u.1 ∧ (u.2 : ℕ) ≤ v.2 + ρ ∧ (v.2 : ℕ) ≤ u.2 + ρ

omit [NeZero L] in
theorem StNear.trans {ρ ρ' : ℕ} {u v x : Vert D L T} (h : StNear ρ u v) (h' : StNear ρ' v x) :
    StNear (ρ + ρ') u x :=
  ⟨h.1.trans h'.1, by have := h.2; have := h'.2; omega, by have := h.2; have := h'.2; omega⟩

omit [NeZero L] in
theorem stNear_mirror (g : Fault D L T × Bool) :
    StNear 1 (endOf stEnds (mirror g)) (endOf stEnds g) := by
  obtain ⟨(⟨e, s⟩ | ⟨x, s⟩), b⟩ := g <;> cases b
  · exact ⟨(near_ends e).symm, Nat.le_succ _, Nat.le_succ _⟩
  · exact ⟨near_ends e, Nat.le_succ _, Nat.le_succ _⟩
  · refine ⟨near_refl _ _, ?_, ?_⟩ <;> simp [endOf, mirror, stEnds]; omega
  · refine ⟨near_refl _ _, ?_, ?_⟩ <;> simp [endOf, mirror, stEnds]; omega

omit [NeZero L] in
theorem stNear_of_walk {x y : Vert D L T} {X : Finset (Fault D L T)}
    (w : (LabelledCycles.graph stEnds X).Walk x y) : StNear w.length x y := by
  induction w with
  | nil => exact ⟨near_refl _ _, le_rfl, le_rfl⟩
  | cons hadj w ih =>
    obtain ⟨g, -, h1, h2⟩ := exists_half_of_adj hadj
    subst h1 h2
    rw [SimpleGraph.Walk.length_cons, add_comm]
    exact (stNear_mirror g).trans ih

open Classical in
/-- The correction for the errors of the round `s`: `3R` rounds of union-find growth on the changes
of the outcomes within distance `6R`. -/
noncomputable def windowCorrection (D L T R : ℕ) [NeZero L] (m : ℕ → Site D L → F2)
    (s : Fin (T + 1)) (e : Site D L × Fin D) : F2 :=
  corrAt stEnds stOpen stNumber
    (fun v => if StNear (6 * R) (e.1, s) v then stSyn T (change m) v else 0) ∅ (3 * R) (.inl (e, s))

/-- **Locality and latency**: the correction on the edge `e` for the round `s` depends only on the
outcomes at sites within distance `6R` in the rounds up to `s + 6R`. -/
theorem windowCorrection_congr {R : ℕ} {m m' : ℕ → Site D L → F2} {s : Fin (T + 1)}
    {e : Site D L × Fin D}
    (h : ∀ t x, t ≤ s + 6 * R → (s : ℕ) ≤ t + 6 * R + 1 → Near (6 * R) e.1 x → m t x = m' t x) :
    windowCorrection D L T R m s e = windowCorrection D L T R m' s e := by
  unfold windowCorrection
  congr 1
  funext v
  split_ifs with hv
  · obtain ⟨h1, h2, h3⟩ := hv
    simp only at h1 h2 h3
    unfold stSyn change
    rw [h _ _ h2 (by omega) h1]
    split_ifs with h0
    · rfl
    · rw [h _ _ (by omega) (by omega) h1]
  · rfl

/-- The memory with the window decoder fails. -/
def WindowFails (D L T R : ℕ) [NeZero L] (z : Fault D L T → F2) : Prop :=
  ¬ (relBd ends noOpen
      (accum z T + ∑ s : Fin (T + 1), windowCorrection D L T R (outcome z) s) = 0 ∧
    accum z T + ∑ s : Fin (T + 1), windowCorrection D L T R (outcome z) s ∈ noWinding D L)

/-- If the window decoder differs from the union-find decoder on the whole space-time graph, there
is a dense connected set of more than `R` faults. -/
theorem exists_witness_of_window_ne {R : ℕ} (hR : 1 ≤ R) {z : Fault D L T → F2} {s : Fin (T + 1)}
    {e : Site D L × Fin D} (h : windowCorrection D L T R (outcome z) s e ≠
      Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen z) ∅ (.inl (e, s))) :
    ∃ A : Finset (Fault D L T), R + 1 ≤ #A ∧ (edgeGraph stEnds stOpen).IsConnectedFinset A ∧
      #A ≤ 10 * #(A ∩ faults z ∅) := by
  by_cases hr : rounds stEnds stOpen z ∅ ≤ 3 * R
  · have hhop : ¬ ∀ y, Hop stEnds (ufErasure stEnds stOpen (relBd stEnds stOpen z) ∅) (3 * R)
        (e.1, s) y → (LabelledCycles.graph stEnds univ).dist (e.1, s) y < 6 * R := by
      intro hall
      refine h ?_
      unfold windowCorrection Automaton.ufCorr
      rw [← Automaton.grownAt_eq_of_rounds_le hr, stSyn_change]
      refine (corrAt_congr fun y hy => ?_).symm
      have hreach : (LabelledCycles.graph (stEnds (D := D) (L := L) (T := T)) univ).Reachable
          (e.1, s) y := by
        change Hop _ _ _ (e.1, s) y at hy
        generalize 3 * R = n at hy
        generalize ((e.1, s) : Vert D L T) = x at hy
        induction hy with
        | base h => exact h.mono (graph_mono (subset_univ _))
        | step _ h _ ih =>
          exact ((h.mono (graph_mono (subset_univ _))).trans
            (endOf_reachable (mem_univ _))).trans ih
      obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      obtain ⟨h1, h2, h3⟩ := stNear_of_walk w
      have h4 := hall y hy
      have hnear : StNear (6 * R) (e.1, s) y :=
        ⟨h1.mono (by omega), by omega, by omega⟩
      rw [ite_eq_left hnear]
    push Not at hhop
    obtain ⟨y, hy, hdist⟩ := hhop
    obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_hop (fun _ => not_false) hy (by omega) (by omega)
    exact ⟨A, by omega, h2, h3⟩
  · obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_lt_rounds (not_le.1 hr)
    exact ⟨A, by omega, h2, by omega⟩

open Classical in
/-- **Logarithmic latency.** For local stochastic noise of rate `p ≤ q^10` on data and measurements,
with `r = 8 e (D+1) q ≤ 1/2`, the memory with corrections of latency `6R` and radius `6R` fails with
probability at most `(T+1) L^D (r^L + r^(R+1))`. -/
theorem prob_window_memory_fail_le (hD : 0 < D) (hL : 2 ≤ L) {R : ℕ} (hR : 1 ≤ R)
    {w : Finset (Fault D L T) → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 10) (hq : 16 * Real.exp 1 * (D + 1) * q ≤ 1) :
    ∑ Φ with WindowFails D L T R (F2.indicator Φ), w Φ ≤ (T + 1) * (L : ℝ) ^ D *
      ((8 * Real.exp 1 * (D + 1) * q) ^ L + (8 * Real.exp 1 * (D + 1) * q) ^ (R + 1)) := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set r := 8 * Real.exp 1 * (D + 1) * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hrr : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q = r := by rw [hr]; push_cast; ring
  have hq1 : q ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * (D + 1) := by nlinarith
    nlinarith
  have hr1 : 2 * Real.exp 1 * ((4 * (D + 1) : ℕ) : ℝ) * q < 1 := by rw [hrr]; linarith
  have hdeg := st_card_neighbor_le (L := L) (T := T) hD
  have hpre := prefactor_le D L T hr0 hr2
  have hfaults : ∀ Φ : Finset (Fault D L T), faults (F2.indicator Φ) ∅ ⊆ Φ := fun Φ e he => by
    by_contra h'
    have h2 : e ∉ univ.filter (F2.indicator Φ · ≠ 0) := by
      rw [mem_filter]; simp only [F2.indicator, ite_eq_right h']; simp
    exact h2 (by simpa only [faults, empty_union] using he)
  have hdense := SimpleGraph.prob_exists_fracFaulty_connected_le
    (edgeGraph (stEnds (D := D) (L := L) (T := T)) stOpen) (M := 10) (by norm_num) hdeg (by omega)
    (Nat.succ_le_succ (Nat.zero_le R)) h hp0 hq0 hq1 hpq hr1
  have hfail := Automaton.prob_run_fail_le (O := stOpen) (num := stNumber)
    (stNumber_injective (D := D) (L := L) (T := T)) hL
    (fun w hw hw' => mem_stNoWinding hw hw') hdeg (by omega) h hp0 hq0 hq1
    (hpq.trans (pow_le_pow_of_le_one hq0 hq1 (by norm_num))) hr1 0 0
  rw [hrr] at hdense hfail
  rw [mul_add]
  refine le_trans ?_ (add_le_add (hfail.trans (hpre _)) (hdense.trans (hpre _)))
  rw [← sum_union_inter]
  refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_)
    fun Φ _ _ => h.nonneg Φ) (sum_nonneg fun Φ _ => h.nonneg Φ)
  have hΦ' : WindowFails D L T R (F2.indicator Φ) := (mem_filter.1 hΦ).2
  by_cases hall : ∀ s e, windowCorrection D L T R (outcome (F2.indicator Φ)) s e =
      Automaton.ufCorr stEnds stOpen stNumber (relBd stEnds stOpen (F2.indicator Φ)) ∅ (.inl (e, s))
  · refine mem_union_left _ ?_
    simp only [mem_filter, mem_univ, true_and]
    by_contra hno
    refine hΦ' (residual_of_eq hall ?_)
    by_contra hne
    refine hno ⟨F2.indicator Φ, ∅, _, hfaults Φ, le_rfl, ?_⟩
    rwa [Automaton.run_out_final stNumber_injective 0 0 le_rfl]
  · refine mem_union_right _ ?_
    push Not at hall
    obtain ⟨s, e, hne⟩ := hall
    obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_window_ne hR hne
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨A, h1, h2, h3.trans (Nat.mul_le_mul_left _
      (card_le_card (inter_subset_inter_left (hfaults Φ))))⟩

end LocalDecoder.Memory
