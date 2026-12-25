/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCycles
import FTQCLean.FT.Counting.MinCostDecoder
import FTQCLean.FT.Postselection.ToricCode
import FTQCLean.ForMathlib.Combinatorics.SelfAvoidingCert6

/-!
# The Dennis–Kitaev–Landahl–Preskill threshold for minimum-weight decoding of the toric code

Dennis, Kitaev, Landahl and Preskill (`quant-ph/0110143`, Sec. V.C, eqs. (65)–(67)) bound the
failure probability of minimum-weight decoding of the toric code with perfect syndromes. If the
decoder fails, the error plus the correction contains a homologically nontrivial self-avoiding
polygon, of length at least `L`, at least half of whose edges carry errors (their eq. (49)). The
polygons through a site number at most `P₂(ℓ) μ₂ ^ ℓ`, so the failure probability is at most
`Q₂(L) (4 μ₂² p̃)^(L/2)`, with `p̃ = p (1 - p)`, and the threshold is `p̃ < (4 μ₂²)⁻¹`. DKLP take
`μ₂ ≈ 2.638`, the estimated connective constant of the square lattice; this is not a proved upper
bound (see `docs/paper-gaps/dklp02_connective_constants.tex`).

Here the count of polygons is proved: the polygons of length `ℓ` through a site number at most
`4096 λ ^ ℓ` with `λ = 2.7757` (`SqWalk.card_SA_le_cert6`, a certified transfer-matrix bound). For
local stochastic noise of rate `p` the failure probability is at most
`4096 L² (2 λ √p)^L / (1 - 2 λ √p)`, so the threshold is `p < (4 λ²)⁻¹ = 0.0324...`.

## Main statements

* `Toric.half_faulty_of_fail`: a failure leaves a nontrivial simple cycle, half faulty.
* `Toric.prob_fail_le_dklp`: **the threshold theorem with the certified constant**.
* `Toric.prob_fail_le_dklp_of_le`: the same for `p ≤ 0.0324`.
* `Toric.prob_fail_le_dklp_odds`, `Toric.prob_fail_le_dklp_odds_of_le`: with the factor `1 - p`
  of DKLP eq. (66), `p ≤ 0.0335`, still for local stochastic noise.

## Not proved here

The estimate `μ₂ = 2.638` itself. Noisy syndromes (DKLP eqs. (59)–(64)) are treated in
`FTQCLean.FT.Counting.SpacetimeDKLP`.
-/

open Finset Matrix GreedyMatching

namespace Toric

variable {L : ℕ}

/-! ### Self-avoidance of simple cycles -/

theorem sa_dropLast {x : Site L} {c : List (Fin 4)} (hc : SimpleC x c) (hne : c ≠ []) :
    SqWalk.SA c.dropLast := by
  intro v hv hvne hdisp
  obtain ⟨t, hts, hvt⟩ := List.infix_iff_prefix_suffix.1 hv
  obtain ⟨a, rfl⟩ := hts
  obtain ⟨e, he⟩ := hvt
  have hc' : c = e ++ v ++ (a ++ [c.getLast hne]) := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [← he]
    simp
  refine hc e v _ hc' hvne (Or.inr (by simp)) ?_
  rw [endpt_append, endpt_eq_of_disp_eq_zero _ hdisp]

theorem card_toFinset_edges {R : Finset (Edge L)} {x : Site L} {c : List (Fin 4)}
    (h : IsCycleIn R x c) : #(edges x c).toFinset = c.length := by
  rw [List.toFinset_card_of_nodup h.2.2.2.1, length_edges]

/-! ### Minimum-weight decoders: a failure leaves a half-faulty nontrivial cycle -/

theorem cost_one (g : Edge L → F2) : F2.cost (fun _ => (1 : ℝ)) g = hammingNorm g := by
  rw [F2.cost, hammingNorm, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases h : g i = 0 <;> simp [h]

theorem isMinCost_one (hL : 2 ≤ L) {dec : Decoder (zProblem hL)} (hmin : dec.IsMinWeight) :
    dec.IsMinCost fun _ => 1 :=
  ⟨hmin.1, fun f e he => by
    rw [cost_one, cost_one]
    exact_mod_cast hmin.2 f e he⟩

/-- **A failure of minimum-weight decoding leaves a half-faulty nontrivial simple cycle**
(DKLP, eq. (49)). -/
theorem half_faulty_of_fail (hL : 2 ≤ L) {dec : Decoder (zProblem hL)} (hmin : dec.IsMinWeight)
    {Φ : Finset (Edge L)}
    (hfail : (zProblem hL).L *ᵥ (F2.indicator Φ + dec.decode ((zProblem hL).H *ᵥ
      F2.indicator Φ)) ≠ 0) :
    ∃ x c, IsCycleIn univ x c ∧ GreedyMatching.vec (edges x c) ∉ (toricCode L hL).C_Z ∧
      #(edges x c).toFinset ≤ 2 * #((edges x c).toFinset ∩ Φ) := by
  set f := F2.indicator Φ
  set z := f + dec.decode ((zProblem hL).H *ᵥ f)
  have hH : (zProblem hL).H *ᵥ z = 0 := by
    rw [show z = f + dec.decode ((zProblem hL).H *ᵥ f) from rfl, mulVec_add, hmin.1 f,
      F2.vec_add_self]
  have hz : boundary z = 0 := by
    rw [← checks_mulVec_eq_boundary hL]
    exact hH
  have hnt : z ∉ (toricCode L hL).C_Z := fun h =>
    hfail (((toricCode L hL).zDistProblem_L_mulVec_eq_zero_iff _ _).2 h)
  obtain ⟨x, c, hC, hvec⟩ := exists_nontrivial_cycle hL hz hnt
  refine ⟨x, c, ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun e _ => mem_univ e⟩, hvec, ?_⟩
  set s := (edges x c).toFinset
  have hs : ∀ i ∈ s, f i + dec.decode ((zProblem hL).H *ᵥ f) i ≠ 0 := fun i hi => by
    have := F2.mem_support.1 (hC.2.2.2.2 i (List.mem_toFinset.1 hi))
    simpa [z] using this
  have hsH : (zProblem hL).H *ᵥ F2.indicator s = 0 := by
    rw [CSSCode.zDistProblem_H, checks_mulVec_eq_boundary hL,
      ← vec_eq_indicator hC.2.2.2.1]
    exact boundary_vec_edges hC.2.1
  have key := (isMinCost_one hL hmin).cost_le_two_mul (fun _ => zero_le_one) f hs hsH
  simp only [sum_const, nsmul_eq_mul, mul_one] at key
  have hfil : s.filter (fun i => f i ≠ 0) = s ∩ Φ := by
    ext i; simp [f, F2.indicator_apply]
  rw [hfil] at key
  exact_mod_cast key

/-! ### Counting the cycles -/

/-- The certified growth constant. -/
noncomputable abbrev lam : ℝ := 27757 / 10000

theorem one_le_lam : 1 ≤ lam := by norm_num [lam]

theorem card_words_le (n : ℕ) : #(SqWalk.words n) ≤ 4 ^ n := by
  induction n with
  | zero => simp [SqWalk.words]
  | succ n ih =>
    simp only [SqWalk.words]
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin, pow_succ]
    nlinarith

/-- Self-avoiding words of length `n` number at most `1024 λ ^ n`. -/
theorem card_SA_le (n : ℕ) : (#((SqWalk.words n).filter SqWalk.SA) : ℝ) ≤ 1024 * lam ^ n := by
  have hl : 1 ≤ lam ^ n := one_le_pow₀ one_le_lam
  rcases Nat.lt_or_ge n 5 with hn | hn
  · have h1 : #((SqWalk.words n).filter SqWalk.SA) ≤ 4 ^ 4 :=
      (card_filter_le _ _).trans ((card_words_le n).trans (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
    have h2 : ((#((SqWalk.words n).filter SqWalk.SA) : ℕ) : ℝ) ≤ 256 := by exact_mod_cast h1
    nlinarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (SqWalk.card_SA_le_cert6 m).trans ?_
    have hm : lam ^ m ≤ lam ^ (5 + m) := pow_le_pow_right₀ one_le_lam (by omega)
    have h0 : 0 ≤ lam ^ m := by positivity
    change (284 : ℝ) * 3018249 / 1000000 * lam ^ m ≤ 1024 * lam ^ (5 + m)
    nlinarith

theorem card_dropLast_SA_le {s : ℕ} (hs : 1 ≤ s) :
    #((SqWalk.words s).filter fun c => SqWalk.SA c.dropLast) ≤
      #((SqWalk.words (s - 1)).filter SqWalk.SA) * 4 := by
  refine (card_le_card (t := ((SqWalk.words (s - 1)).filter SqWalk.SA ×ˢ univ).image
    fun p : List (Fin 4) × Fin 4 => p.1 ++ [p.2]) ?_).trans
    (card_image_le.trans (by rw [card_product, card_univ, Fintype.card_fin]))
  intro c hc
  rw [mem_filter, SqWalk.mem_words] at hc
  have hne : c ≠ [] := by rintro rfl; simp at hc; omega
  refine mem_image.2 ⟨(c.dropLast, c.getLast hne), ?_, List.dropLast_append_getLast hne⟩
  simp only [mem_product, mem_filter, SqWalk.mem_words, List.length_dropLast, hc.1, mem_univ,
    and_true]
  exact ⟨trivial, hc.2⟩

open Classical in
/-- The edge sets of the simple closed walks that are not `Z` stabilizers. -/
noncomputable def cycleFamily (hL : 2 ≤ L) : Finset (Finset (Edge L)) :=
  (range (2 * L ^ 2 + 1)).biUnion fun ℓ =>
    ((univ ×ˢ SqWalk.words ℓ).filter fun p : Site L × List (Fin 4) =>
      IsCycleIn univ p.1 p.2 ∧ GreedyMatching.vec (edges p.1 p.2) ∉ (toricCode L hL).C_Z).image
      fun p => (edges p.1 p.2).toFinset

theorem length_le_of_cycle {x : Site L} {c : List (Fin 4)} (h : IsCycleIn univ x c) :
    c.length ≤ 2 * L ^ 2 := by
  rw [← card_toFinset_edges h]
  refine (card_le_univ _).trans_eq ?_
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem mem_cycleFamily_of (hL : 2 ≤ L) {x : Site L} {c : List (Fin 4)} (h : IsCycleIn univ x c)
    (hv : GreedyMatching.vec (edges x c) ∉ (toricCode L hL).C_Z) :
    (edges x c).toFinset ∈ cycleFamily hL := by
  classical
  simp only [cycleFamily, mem_biUnion, mem_range, mem_image, mem_filter, mem_product, mem_univ,
    true_and, SqWalk.mem_words]
  exact ⟨c.length, by have := length_le_of_cycle h; omega, (x, c), ⟨rfl, h, hv⟩, rfl⟩

theorem le_card_of_mem_cycleFamily (hL : 2 ≤ L) {C : Finset (Edge L)} (hC : C ∈ cycleFamily hL) :
    L ≤ #C := by
  classical
  simp only [cycleFamily, mem_biUnion, mem_range, mem_image, mem_filter, mem_product, mem_univ,
    true_and, SqWalk.mem_words] at hC
  obtain ⟨ℓ, -, ⟨x, c⟩, ⟨-, h, hv⟩, rfl⟩ := hC
  by_contra hlt
  push Not at hlt
  apply hv
  refine toric_mem_of_card_lt hL _ ?_ ?_
  · rw [relBd_toricEnds]; exact boundary_vec_edges h.2.1
  · rw [vec_eq_indicator h.2.2.2.1]
    refine lt_of_le_of_lt (card_le_card fun e he => ?_) hlt
    simp only [mem_filter, mem_univ, true_and, F2.indicator_apply, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at he
    exact he

/-- **The count of nontrivial simple cycles** of the toric lattice: at most `4096 L² λ ^ s` of
length `s`. -/
theorem card_cycleFamily_le (hL : 2 ≤ L) (s : ℕ) :
    (#((cycleFamily hL).filter fun C => #C = s) : ℝ) ≤ 4096 * L ^ 2 * lam ^ s := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : (cycleFamily hL).filter (fun C => #C = 0) = ∅ := by
      refine filter_eq_empty_iff.2 fun C hC h0 => ?_
      have := le_card_of_mem_cycleFamily hL hC
      omega
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have h1 : (cycleFamily hL).filter (fun C => #C = s) ⊆
      ((univ ×ˢ ((SqWalk.words s).filter fun c => SqWalk.SA c.dropLast))).image
        fun p : Site L × List (Fin 4) => (edges p.1 p.2).toFinset := by
    intro C hC
    rw [mem_filter] at hC
    obtain ⟨hC, hcard⟩ := hC
    simp only [cycleFamily, mem_biUnion, mem_range, mem_image, mem_filter, mem_product, mem_univ,
      true_and, SqWalk.mem_words] at hC
    obtain ⟨ℓ, -, ⟨x, c⟩, ⟨-, h, -⟩, rfl⟩ := hC
    rw [card_toFinset_edges h] at hcard
    refine mem_image.2 ⟨(x, c), ?_, rfl⟩
    simp only [mem_product, mem_univ, mem_filter, SqWalk.mem_words, true_and]
    exact ⟨hcard, sa_dropLast h.2.2.1 h.1⟩
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_product, card_univ] at h2
  have h3 := card_dropLast_SA_le hs
  have h4 := card_SA_le (s - 1)
  have hcard : (Fintype.card (Site L) : ℝ) = L ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hpow : lam ^ (s - 1) ≤ lam ^ s := pow_le_pow_right₀ one_le_lam (by omega)
  have h2' : (#((cycleFamily hL).filter fun C => #C = s) : ℝ) ≤
      L ^ 2 * (#((SqWalk.words (s - 1)).filter SqWalk.SA) * 4) := by
    rw [← hcard]
    exact_mod_cast h2.trans (Nat.mul_le_mul_left _ h3)
  refine h2'.trans ?_
  have : (0 : ℝ) ≤ L ^ 2 := by positivity
  nlinarith

/-! ### The threshold theorem -/

/-- **Threshold of minimum-weight decoding of the toric code, with a certified growth constant**
(Dennis–Kitaev–Landahl–Preskill, `quant-ph/0110143`, eqs. (65)–(67), with `μ₂` replaced by the
proved bound `λ = 2.7757`). For `Z` errors from local stochastic noise of rate `p`, perfect
syndromes and any minimum-weight decoder, the logical failure probability is at most
`4096 L² (2 λ √p) ^ L / (1 - 2 λ √p)` when `2 λ √p < 1`, that is `p < 1 / (4 λ²) = 0.03245...`. -/
theorem prob_fail_le_dklp (hL : 2 ≤ L) {dec : Decoder (zProblem hL)} (hmin : dec.IsMinWeight)
    {w : Finset (Edge L) → ℝ} {p : ℝ} (h : IsLocalStochastic w fun _ => p) (hp1 : p ≤ 1)
    (hr : 2 * lam * Real.sqrt p < 1) :
    ∑ Φ with (zProblem hL).L *ᵥ (F2.indicator Φ + dec.decode ((zProblem hL).H *ᵥ
        F2.indicator Φ)) ≠ 0, w Φ ≤
      4096 * L ^ 2 * (2 * lam * Real.sqrt p) ^ L / (1 - 2 * lam * Real.sqrt p) := by
  classical
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ).trans
    (BadFamily.prob_exists_halfFaulty_le h (cycleFamily hL) hp1 (by positivity)
      (by unfold lam; norm_num) hr (fun s _ => card_cycleFamily_le hL s)
      fun C hC => le_card_of_mem_cycleFamily hL hC)
  rw [mem_filter] at hΦ ⊢
  obtain ⟨x, c, h1, h2, h3⟩ := half_faulty_of_fail hL hmin hΦ.2
  exact ⟨mem_univ _, _, mem_cycleFamily_of hL h1 h2, h3⟩

/-- **The threshold `p ≤ 0.0324`.** For local stochastic `Z` errors of rate `p ≤ 0.0324` and
perfect syndromes, minimum-weight decoding of the `L × L` toric code fails with probability at most
`4096 L² ρ ^ L / (1 - ρ)`, where `ρ = 2 λ √p ≤ 0.99926`. -/
theorem prob_fail_le_dklp_of_le (hL : 2 ≤ L) {dec : Decoder (zProblem hL)}
    (hmin : dec.IsMinWeight) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp : p ≤ 324 / 10000) :
    ∑ Φ with (zProblem hL).L *ᵥ (F2.indicator Φ + dec.decode ((zProblem hL).H *ᵥ
        F2.indicator Φ)) ≠ 0, w Φ ≤
      4096 * L ^ 2 * (2 * lam * Real.sqrt p) ^ L / (1 - 2 * lam * Real.sqrt p) := by
  refine prob_fail_le_dklp hL hmin h (by linarith) ?_
  have hs : Real.sqrt p ≤ 18 / 100 := by
    rw [show (18 : ℝ) / 100 = Real.sqrt (324 / 10000) by
      rw [show (324 : ℝ) / 10000 = (18 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hp
  unfold lam
  nlinarith [Real.sqrt_nonneg p]

/-! ### The factor `1 - p` -/

theorem prod_moment_le' {ι : Type*} [Fintype ι] [DecidableEq ι] {w : Finset ι → ℝ}
    {p : ι → ℝ} (noise : IsLocalStochastic w p) (S : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ F, w F * ∏ i ∈ S, (1 + if i ∈ F then u i else 0) ≤ ∏ i ∈ S, (1 + p i * u i) := by
  have term (F U : Finset ι) : (∏ i ∈ U, if i ∈ F then u i else 0) =
      if U ⊆ F then ∏ i ∈ U, u i else 0 := by
    by_cases H : U ⊆ F
    · rw [ite_eq_left H]
      exact prod_congr rfl fun i hi => ite_eq_left (H hi)
    · rw [ite_eq_right H]
      obtain ⟨i, hi, hn⟩ := not_subset.mp H
      exact prod_eq_zero hi (ite_eq_right hn)
  simp_rw [prod_one_add, Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro U _
  simp_rw [term, mul_ite, mul_zero]
  rw [← sum_filter, ← Finset.sum_mul, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (noise.sum_superset_le U) (prod_nonneg fun i _ => hu i)

/-- **A fixed set is half faulty with probability at most `(2 √(p (1 - p))) ^ |S|`**, for local
stochastic noise of rate `p ≤ 1/2` (an exponential moment with base `b = √((1 - p) / p)`). -/
theorem prob_half_le {ι : Type*} [Fintype ι] [DecidableEq ι] {w : Finset ι → ℝ} {p : ℝ}
    (noise : IsLocalStochastic w fun _ => p) (hp0 : 0 < p) (hp : p ≤ 1 / 2) (S : Finset ι) :
    ∑ F with #S ≤ 2 * #(S ∩ F), w F ≤ (2 * Real.sqrt (p * (1 - p))) ^ #S := by
  set b := Real.sqrt ((1 - p) / p)
  have hq : 1 ≤ (1 - p) / p := by rw [le_div_iff₀ hp0]; linarith
  have hb : 1 ≤ b := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hq
  have hb2 : b ^ 2 = (1 - p) / p := Real.sq_sqrt (by linarith)
  have hb0 : 0 < b := by linarith
  set u : ι → ℝ := fun _ => b ^ 2 - 1
  have hu : ∀ i, 0 ≤ u i := fun _ => by simp only [u]; nlinarith
  have key := prod_moment_le' noise S u hu
  have score (F : Finset ι) : (∏ i ∈ S, (1 + if i ∈ F then u i else 0)) = b ^ (2 * #(S ∩ F)) := by
    rw [pow_mul, ← filter_mem_eq_inter, ← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ F <;> simp [u, hi]
  have h1 : (∑ F with #S ≤ 2 * #(S ∩ F), w F) * b ^ #S ≤ ∏ i ∈ S, (1 + p * u i) := by
    refine le_trans ?_ key
    rw [Finset.sum_mul, sum_filter]
    refine sum_le_sum fun F _ => ?_
    rw [score]
    split
    next H => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb H) (noise.nonneg F)
    next => exact mul_nonneg (noise.nonneg F) (pow_nonneg hb0.le _)
  have h2 : ∏ i ∈ S, (1 + p * u i) = (2 * (1 - p)) ^ #S := by
    simp only [u]
    rw [prod_const, hb2]
    congr 1
    field_simp
    ring
  rw [h2] at h1
  have h3 : (2 * (1 - p)) ^ #S / b ^ #S = (2 * Real.sqrt (p * (1 - p))) ^ #S := by
    rw [← div_pow]
    congr 1
    have hs : Real.sqrt (p * (1 - p)) * b = 1 - p := by
      rw [← Real.sqrt_mul (by nlinarith), show p * (1 - p) * ((1 - p) / p) = (1 - p) ^ 2 by
        field_simp, Real.sqrt_sq (by linarith)]
    field_simp
    nlinarith [hs]
  rw [← h3, le_div_iff₀ (pow_pos hb0 _)]
  exact h1

/-- **The threshold with the factor `1 - p`** (DKLP, eqs. (65), (66), with `μ₂` replaced by the
proved `λ = 2.7757`): for local stochastic `Z` errors of rate `p ≤ 1/2` with
`2 λ √(p (1 - p)) < 1`, that is `p < 0.0336`, the failure probability of any minimum-weight
decoder is at most `4096 L² ρ ^ L / (1 - ρ)`, `ρ = 2 λ √(p (1 - p))`. -/
theorem prob_fail_le_dklp_odds (hL : 2 ≤ L) {dec : Decoder (zProblem hL)}
    (hmin : dec.IsMinWeight) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 < p) (hp : p ≤ 1 / 2)
    (hr : lam * (2 * Real.sqrt (p * (1 - p))) < 1) :
    ∑ Φ with (zProblem hL).L *ᵥ (F2.indicator Φ + dec.decode ((zProblem hL).H *ᵥ
        F2.indicator Φ)) ≠ 0, w Φ ≤
      4096 * L ^ 2 * (lam * (2 * Real.sqrt (p * (1 - p)))) ^ L /
        (1 - lam * (2 * Real.sqrt (p * (1 - p)))) := by
  classical
  calc _ ≤ ∑ Φ with ∃ C ∈ cycleFamily hL, #C ≤ 2 * #(C ∩ Φ), w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        rw [mem_filter] at hΦ ⊢
        obtain ⟨x, c, h1, h2, h3⟩ := half_faulty_of_fail hL hmin hΦ.2
        exact ⟨mem_univ _, _, mem_cycleFamily_of hL h1 h2, h3⟩
    _ ≤ ∑ C ∈ cycleFamily hL, ∑ Φ with #C ≤ 2 * #(C ∩ Φ), w Φ :=
        sum_filter_exists_le _ _ w h.nonneg
    _ ≤ _ := BadFamily.sum_cluster_le_geom _ (by positivity) (by positivity)
        (by unfold lam; norm_num) hr (fun C _ => prob_half_le h hp0 hp C)
        (fun s _ => card_cycleFamily_le hL s) fun C hC => le_card_of_mem_cycleFamily hL hC

/-- **The threshold `p ≤ 0.0335`**, with the factor `1 - p`. -/
theorem prob_fail_le_dklp_odds_of_le (hL : 2 ≤ L) {dec : Decoder (zProblem hL)}
    (hmin : dec.IsMinWeight) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w fun _ => p) (hp0 : 0 < p) (hp : p ≤ 335 / 10000) :
    ∑ Φ with (zProblem hL).L *ᵥ (F2.indicator Φ + dec.decode ((zProblem hL).H *ᵥ
        F2.indicator Φ)) ≠ 0, w Φ ≤
      4096 * L ^ 2 * (lam * (2 * Real.sqrt (p * (1 - p)))) ^ L /
        (1 - lam * (2 * Real.sqrt (p * (1 - p)))) := by
  refine prob_fail_le_dklp_odds hL hmin h hp0 (by linarith) ?_
  have h1 : Real.sqrt (p * (1 - p)) ≤ Real.sqrt (335 / 10000 * (1 - 335 / 10000)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (335 / 10000 * (1 - 335 / 10000)) < 10000 / 55514 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold lam
  nlinarith [Real.sqrt_nonneg (p * (1 - p))]

end Toric
