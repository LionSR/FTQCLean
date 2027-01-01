/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.ToricAutomaton
import FTQCLean.FT.Decoding.UnionFind.Locality

/-!
# The optimal time of local decoding on a torus is `Θ(log L)`

In the model of the lower bound `exists_log_le_mean_time`, where the correction after `t` steps may
be any function of the syndrome within distance `t`, there is a family of decoders with mean time
`O(log L)` and failure probability `exp(-Ω(L))` below a threshold (`windowed_bounds`). So under
independent faults of a small rate the least mean time of a local decoder is of order `log L`
(`theta_log`).

The decoder `windowed D L t` decodes the syndrome in the window of radius `t` by the union-find
decoder. This is an information-theoretic statement: the memory and the computation of a processor
are not bounded. For the automaton of `FTQCLean/FT/LocalDecoder/Latency/ToricAutomaton.lean`, with
labels of `O(log L)` bits, the bound proved is `O(log² L)`.

Lake, arXiv:2506.03266, has mean time `O((log L)^η)` with `η < log_2 13` for a message-passing
decoder, and conjectures both that `log L` cannot be improved for independent faults and that
`η = 1` holds for that decoder and noise with local correlations. The first conjecture is
`exists_log_le_mean_time`. The second one, about that decoder, is not addressed here.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Torus

variable {D L : ℕ} [NeZero L]

open Classical in
/-- The union-find decoder on the window of radius `6R`, with `3R` rounds of growth. -/
noncomputable def windowCorr (D L R : ℕ) [NeZero L] (σ : (Fin D → ZMod L) → F2) :
    (Fin D → ZMod L) × Fin D → F2 := fun e =>
  corrAt ends noOpen (number D L) (fun v => if v ∈ window (6 * R) e then σ v else 0) ∅ (3 * R) e

theorem windowCorr_isLocal (R : ℕ) : IsLocal (window (6 * R)) (windowCorr D L R) := by
  intro σ σ' e h
  unfold windowCorr
  congr 1
  funext v
  split_ifs with hv
  · exact h v hv
  · rfl

/-- The parameter of the windowed decoder: `R = 3 D (log₂ L + 1)`, as for the automaton. -/
noncomputable def windowed (D L t : ℕ) [NeZero L] (σ : (Fin D → ZMod L) → F2) :
    (Fin D → ZMod L) × Fin D → F2 :=
  if t < 6 * radius D L then 0
  else if t < 6 * radius D L + L then windowCorr D L (radius D L) σ
  else UnionFind.Automaton.ufCorr ends noOpen (number D L) σ ∅

/-- After `t` steps the correction is local with windows of radius `t`. -/
theorem windowed_isLocal (t : ℕ) : IsLocal (window t) (windowed D L t) := by
  intro σ σ' e h
  unfold windowed
  split_ifs with h1 h2
  · rfl
  · refine windowCorr_isLocal _ σ σ' e fun v hv => h v ?_
    exact hv.imp (fun h => h.mono (by omega)) fun h => h.mono (by omega)
  · -- the window is the whole torus
    have : σ = σ' := funext fun v => h v (Or.inl fun i => ⟨((v i - (ends e).1 i).val : ℤ), ?_, ?_⟩)
    · rw [this]
    · have := ZMod.val_lt (v i - (ends e).1 i)
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (by omega : (v i - (ends e).1 i).val ≤ t)
    · push_cast
      rw [ZMod.natCast_zmod_val]
      ring

omit [NeZero L] in
theorem near_of_walk {x y : Fin D → ZMod L}
    {X : Finset ((Fin D → ZMod L) × Fin D)} (w : (LabelledCycles.graph ends X).Walk x y) :
    Near w.length x y := by
  induction w with
  | nil => exact near_refl _ _
  | cons hadj w ih =>
    obtain ⟨g, -, h1, h2⟩ := ClusterAutomaton.exists_half_of_adj hadj
    subst h1 h2
    have h3 : Near 1 (endOf ends (ClusterAutomaton.mirror g)) (endOf ends g) := by
      obtain ⟨e, b⟩ := g
      cases b
      · exact (near_ends e).symm
      · exact near_ends e
    rw [SimpleGraph.Walk.length_cons]
    exact (h3.trans ih).mono (by omega)

/-- If the window decoder with parameter `R` differs from the union-find decoder, there is a dense
connected set of more than `R` edges. -/
theorem exists_witness_of_window {R : ℕ} (hR : 1 ≤ R)
    {z : (Fin D → ZMod L) × Fin D → F2}
    (h : windowCorr D L R (relBd ends noOpen z) ≠
      UnionFind.Automaton.ufCorr ends noOpen (number D L) (relBd ends noOpen z) ∅) :
    ∃ T : Finset ((Fin D → ZMod L) × Fin D), R + 1 ≤ #T ∧
      (edgeGraph ends noOpen).IsConnectedFinset T ∧ #T ≤ 10 * #(T ∩ faults z ∅) := by
  by_cases hr : rounds ends noOpen z ∅ ≤ 3 * R
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    have hhop : ¬ ∀ y, Hop ends (ufErasure ends noOpen (relBd ends noOpen z) ∅) (3 * R)
        (ends e).1 y → (LabelledCycles.graph ends univ).dist (ends e).1 y < 6 * R := by
      intro hall
      refine he ?_
      unfold windowCorr Automaton.ufCorr
      rw [← Automaton.grownAt_eq_of_rounds_le hr]
      refine (corrAt_congr fun y hy => ?_).symm
      have hreach : (LabelledCycles.graph (ends (D := D) (L := L)) univ).Reachable
          (ends e).1 y := by
        generalize 3 * R = n at hy
        generalize (ends e).1 = x at hy
        induction hy with
        | base h => exact h.mono (graph_mono (subset_univ _))
        | step _ h _ ih =>
          exact ((h.mono (graph_mono (subset_univ _))).trans
            (ClusterAutomaton.endOf_reachable (mem_univ _))).trans ih
      obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      have hnear := (near_of_walk w).mono (hw ▸ (hall y hy).le)
      have hmem : y ∈ window (6 * R) e := Or.inl hnear
      rw [ite_eq_left hmem]
    push Not at hhop
    obtain ⟨y, hy, hdist⟩ := hhop
    obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_hop (fun _ => not_false) hy (by omega) (by omega)
    exact ⟨T, by omega, h2, h3⟩
  · obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_lt_rounds (not_le.1 hr)
    exact ⟨T, by omega, h2, by omega⟩

theorem faults_indicator (Φ : Finset ((Fin D → ZMod L) × Fin D)) :
    faults (F2.indicator Φ) ∅ = Φ := by
  ext e
  simp [faults, F2.indicator]

theorem relBd_ufCorr (Φ : Finset ((Fin D → ZMod L) × Fin D)) :
    relBd ends noOpen (UnionFind.Automaton.ufCorr ends noOpen (number D L)
      (relBd ends noOpen (F2.indicator Φ)) ∅) = relBd ends noOpen (F2.indicator Φ) := by
  rw [← Automaton.run_out_final number_injective 0 0 le_rfl]
  exact Automaton.relBd_run_out number_injective 0 0 le_rfl _ _

open Classical in
/-- **Local decoding in mean time `O(log L)`.** Let the faults be local stochastic with rate
`p ≤ q^10`, where `16 e D q ≤ 1`. For the family `windowed D L t`, local with windows of radius `t`,
there is a time `τ Φ` such that from this time on the correction does not change and has the right
syndrome; `τ` has mean at most `18 D (log₂ L + 1) + 1`; and the residual error winds around
the torus with probability at most `L^D (8 e D q)^L`. -/
theorem windowed_bounds (hD : 0 < D) (hL : 2 ≤ L) {w : Finset ((Fin D → ZMod L) × Fin D) → ℝ}
    {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ 10) (hq : 16 * Real.exp 1 * D * q ≤ 1) :
    ∃ τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ,
      (∀ Φ n, τ Φ ≤ n → Valid ends noOpen (windowed D L n) Φ ∧
        windowed D L n (relBd ends noOpen (F2.indicator Φ)) =
          windowed D L (τ Φ) (relBd ends noOpen (F2.indicator Φ))) ∧
      ∑ Φ, w Φ * τ Φ ≤ 18 * D * (Nat.log 2 L + 1) + 1 ∧
      ∑ Φ with F2.indicator Φ + windowed D L (τ Φ) (relBd ends noOpen (F2.indicator Φ)) ∉ noWinding
          D L, w Φ ≤
        (L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ L := by
  set R := radius D L with hR
  set uf := fun Φ => UnionFind.Automaton.ufCorr ends noOpen (number D L)
    (relBd ends noOpen (F2.indicator (ι := (Fin D → ZMod L) × Fin D) Φ)) ∅ with huf
  set bad : Finset ((Fin D → ZMod L) × Fin D) → Prop := fun Φ =>
    windowCorr D L R (relBd ends noOpen (F2.indicator Φ)) ≠ uf Φ with hbad
  set τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ := fun Φ => if bad Φ then 6 * R + L else 6 * R
    with hτ
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hq1 : q ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * D := by nlinarith
    nlinarith
  have hpq6 : p ≤ q ^ 6 := hpq.trans (pow_le_pow_of_le_one hq0 hq1 (by norm_num))
  have hR1 : 1 ≤ R := by
    rw [hR, radius]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  -- from the time `τ` on the output is that of the union-find decoder
  have hout : ∀ Φ n, τ Φ ≤ n → windowed D L n (relBd ends noOpen (F2.indicator Φ)) = uf Φ := by
    intro Φ n hn
    simp only [hτ] at hn
    unfold windowed
    split_ifs at hn with hb
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
      split_ifs
      · exact not_not.1 hb
      · rfl
  refine ⟨τ, fun Φ n hn => ⟨?_, (hout Φ n hn).trans (hout Φ _ le_rfl).symm⟩, ?_, ?_⟩
  · unfold Valid
    rw [hout Φ n hn]
    exact relBd_ufCorr Φ
  · -- mean time
    have hbadP : ∑ Φ with bad Φ, w Φ ≤ (L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ (R + 1) := by
      have hdeg := card_neighbor_le (D := D) (L := L)
      have hrr : 2 * Real.exp 1 * ((4 * D : ℕ) : ℝ) * q = 8 * Real.exp 1 * D * q := by
        push_cast; ring
      have hr2 : 8 * Real.exp 1 * D * q ≤ 1 / 2 := by linarith
      refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
        (((edgeGraph (ends (D := D) (L := L)) noOpen).prob_exists_fracFaulty_connected_le
          (M := 10) (by norm_num) hdeg (by omega) (Nat.succ_le_succ (Nat.zero_le R)) h hp0 hq0
          hq1 hpq (by rw [hrr]; linarith)).trans ?_)
      · obtain ⟨T, h1, h2, h3⟩ := exists_witness_of_window hR1 (mem_filter.1 hΦ).2
        rw [faults_indicator] at h3
        exact mem_filter.2 ⟨mem_univ _, T, h1, h2, h3⟩
      · rw [hrr]
        set r := 8 * Real.exp 1 * D * q
        have hr0 : 0 ≤ r := by positivity
        have hcardE : Fintype.card ((Fin D → ZMod L) × Fin D) = L ^ D * D := by simp
        rw [hcardE, div_le_iff₀ (by linarith)]
        have h1 : ((L ^ D * D : ℕ) : ℝ) / (Real.exp 1 * ((4 * D : ℕ) : ℝ)) ≤ (L : ℝ) ^ D / 2 := by
          rw [div_le_iff₀ (by positivity)]
          push_cast
          have : (L : ℝ) ^ D * D * 1 ≤ (L : ℝ) ^ D * D * (2 * Real.exp 1) := by gcongr; linarith
          nlinarith
        calc _ ≤ (L : ℝ) ^ D / 2 * r ^ (R + 1) := by gcongr
          _ = (L : ℝ) ^ D * r ^ (R + 1) * (1 / 2) := by ring
          _ ≤ _ := by gcongr; linarith
    have hsmall : (L : ℝ) * ((L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ (R + 1)) ≤ 1 := by
      have hr0 : 0 ≤ 8 * Real.exp 1 * D * q := by positivity
      have hr2 : 8 * Real.exp 1 * D * q ≤ 1 / 2 := by linarith
      have h5 : L ≤ 2 ^ (Nat.log 2 L + 1) := (Nat.lt_pow_succ_log_self (by norm_num) L).le
      have h6 : L * L ^ D ≤ 2 ^ R := by
        calc L * L ^ D = L ^ (D + 1) := by ring
          _ ≤ L ^ (3 * D) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ (2 ^ (Nat.log 2 L + 1)) ^ (3 * D) := Nat.pow_le_pow_left h5 _
          _ = 2 ^ R := by rw [← pow_mul, hR, radius]; congr 1; ring
      have h7 : (L : ℝ) * (L : ℝ) ^ D ≤ 2 ^ R := by exact_mod_cast h6
      calc (L : ℝ) * ((L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ (R + 1))
          = (L : ℝ) * (L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ (R + 1) := by ring
        _ ≤ 2 ^ R * (1 / 2) ^ (R + 1) := by gcongr
        _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        _ ≤ 1 := by norm_num
    have hpt : ∀ Φ, w Φ * τ Φ = w Φ * (6 * R) + L * if bad Φ then w Φ else 0 := by
      intro Φ
      simp only [hτ]
      split_ifs <;> push_cast <;> ring
    calc ∑ Φ, w Φ * τ Φ = 6 * R + L * ∑ Φ with bad Φ, w Φ := by
          rw [sum_congr rfl fun Φ _ => hpt Φ, sum_add_distrib, ← sum_mul, h.sum_eq_one, one_mul,
            ← mul_sum, sum_filter]
      _ ≤ 6 * R + 1 := by
          have := mul_le_mul_of_nonneg_left hbadP (Nat.cast_nonneg (α := ℝ) L)
          linarith
      _ = _ := by rw [hR, radius]; push_cast; ring
  · -- failure: the output is that of the automaton
    obtain ⟨τ', h1, -, h3⟩ := decoder_bounds hD hL h hp0 hq0 hpq6 hq
    refine le_of_eq_of_le (sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl) h3
    rw [hout Φ _ le_rfl]
    have h4 := (h1 Φ (max (τ' Φ) (Automaton.settle ends noOpen (number D L) (radius D L)
      (3 * radius D L) (F2.indicator Φ) ∅)) (le_max_left _ _)).2
    rw [← h4]
    unfold decoder
    rw [Automaton.run_out_settle number_injective _ _ (F2.indicator Φ) ∅ (le_max_right _ _)]

open Classical in
/-- **The optimal mean time of local decoding is of order `log L`.** For every dimension `D ≥ 1` and
every rate `0 < p ≤ (16 e D)⁻¹⁰` of independent faults there is `c > 0` such that for large `L`

* every family of decoders `𝒟 t`, local with windows of radius `t`, has mean time at least
  `c log L`, for any choice `τ` of times at which its corrections are valid;
* some family has mean time at most `18 D (log₂ L + 1) + 1`, with valid corrections, which wind
  around the torus with probability at most `L^D 2^(-L)`. -/
theorem theta_log (hD : 0 < D) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ ((16 * Real.exp 1 * D)⁻¹) ^ 10) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      (∀ 𝒟 : ℕ → ((Fin D → ZMod L) → F2) → (Fin D → ZMod L) × Fin D → F2,
        (∀ t, IsLocal (window t) (𝒟 t)) →
        ∀ τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ, (∀ Φ, Valid ends noOpen (𝒟 (τ Φ)) Φ) →
          c * Real.log L ≤ ∑ Φ, faultWeight (fun _ => p) Φ * τ Φ) ∧
      ∃ 𝒟 : ℕ → ((Fin D → ZMod L) → F2) → (Fin D → ZMod L) × Fin D → F2,
        (∀ t, IsLocal (window t) (𝒟 t)) ∧
        ∃ τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ, (∀ Φ, Valid ends noOpen (𝒟 (τ Φ)) Φ) ∧
          ∑ Φ, faultWeight (fun _ => p) Φ * τ Φ ≤ 18 * D * (Nat.log 2 L + 1) + 1 ∧
          ∑ Φ with F2.indicator Φ + 𝒟 (τ Φ) (relBd ends noOpen (F2.indicator Φ)) ∉ noWinding D L,
            faultWeight (fun _ => p) Φ ≤ (L : ℝ) ^ D * (1 / 2) ^ L := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h16 : (2 : ℝ) ≤ 16 * Real.exp 1 * D := by nlinarith
  set q := (16 * Real.exp 1 * D)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 1 / 2 := by
    rw [hq, inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have hqq : 16 * Real.exp 1 * D * q = 1 := mul_inv_cancel₀ (by positivity)
  have hp2 : p ≤ 1 / 2 := hp.trans ((pow_le_of_le_one hq0 (by linarith) (by norm_num)).trans hq2)
  obtain ⟨c, hc, L₁, hlow⟩ := exists_log_le_mean_time hD hp0 hp2
  refine ⟨c, hc, max L₁ 2, fun L _ hL => ⟨hlow L ((le_max_left _ _).trans hL), ?_⟩⟩
  have hls := isLocalStochastic_faultWeight (Loc := (Fin D → ZMod L) × Fin D)
    (p := fun _ => p) (fun _ => hp0.le) fun _ => by linarith
  obtain ⟨τ, h1, h2, h3⟩ := windowed_bounds hD ((le_max_right _ _).trans hL) hls hp0.le hq0 hp
    hqq.le
  refine ⟨fun t => windowed D L t, windowed_isLocal, τ, fun Φ => (h1 Φ _ le_rfl).1, h2, ?_⟩
  rwa [show 8 * Real.exp 1 * D * q = 1 / 2 by linarith] at h3

end LocalDecoder.Torus
