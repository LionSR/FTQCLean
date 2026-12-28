/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SpacetimeCycles
import FTQCLean.FT.Counting.ToricSpacetimePeierls

/-!
# The Dennis–Kitaev–Landahl–Preskill threshold with faulty syndromes

Dennis, Kitaev, Landahl and Preskill (`quant-ph/0110143`, Sec. V.C, eqs. (59)–(64)) bound the
failure probability of minimum-weight decoding of the toric code over `T` rounds of noisy syndrome
measurement. A failure leaves a homologically nontrivial self-avoiding polygon in the spacetime
lattice, at least half of whose weight is on faults; the polygons through a site number at most
`P₃(ℓ) μ₃ ^ ℓ` with `μ₃ ≈ 4.684`, an estimate of the connective constant of the cubic lattice. Their
threshold is `p̃, q̃ < (4 μ₃²)⁻¹`, that is `p, q < .0114`.

Here the polygons are counted with the proved growth constant `λ₃ = 4.8646`
(`LatWalk.card_SA_le_cert3`). For the decoder of `Toric.Spacetime` with integer costs matched to
the log-odds of the data and readout faults (rates `p` and `q`), and local stochastic noise, the
probability of a logical failure is at most `1128 (T + 1) L² (λ₃ u) ^ L / (1 - λ₃ u)` with
`u = max (2 √(p (1 - p))) (2 √(q (1 - q)))`. The threshold `λ₃ u < 1` is
`p (1 - p), q (1 - q) < (4 λ₃²)⁻¹ = 0.01056...`, that is `p, q < 0.0106`.

## Main statements

* `Toric.Spacetime.exists_cycle_witness`: a failure leaves a nontrivial simple cycle, half faulty.
* `Toric.Spacetime.prob_logicalFailure_le_dklp`: **the threshold theorem**.
* `Toric.Spacetime.prob_logicalFailure_le_dklp_of_le`: the same for `p, q ≤ 0.0105`.
-/

open Finset

namespace Toric.Spacetime

variable {L T : ℕ}

/-! ### Winding of edge vectors -/

/-- Read an edge vector of the periodic lattice back as a fault vector. -/
def pull : (E3 L T → F2) →ₗ[F2] (Location L T → F2) where
  toFun z i := z (emb i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The history of a fault vector. -/
def histOf : (Location L T → F2) →ₗ[F2] (Edge L → F2) where
  toFun x := ∑ t, fun e => x (.inl (t, e))
  map_add' x y := by
    funext e
    simp [sum_add_distrib]
  map_smul' c x := by
    funext e
    simp [mul_sum]

/-- The winding of an edge vector at the cut. -/
def windZ (cut : Site L) : (E3 L T → F2) →ₗ[F2] F2 × F2 :=
  (winding cut).comp (histOf.comp pull)

theorem pull_indicator (S : Finset (Location L T)) :
    pull (F2.indicator (S.map embE)) = F2.indicator S := by
  funext i
  simp only [pull, LinearMap.coe_mk, AddHom.coe_mk, F2.indicator_apply]
  congr 1
  apply propext
  rw [mem_map]
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [← emb_injective h]
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem windZ_indicator (cut : Site L) (S : Finset (Location L T)) :
    windZ cut (F2.indicator (S.map embE)) = winding cut (project (ofSet S)) := by
  simp only [windZ, LinearMap.coe_comp, Function.comp_apply, pull_indicator]
  congr 1

theorem bd_eq_zero_iff (hL : 2 ≤ L) (hT : 1 ≤ T) (S : Finset (Location L T)) :
    StepGraph.bd (G3 hL hT) (F2.indicator (S.map embE)) = 0 ↔ chainBoundary (ofSet S) = 0 := by
  constructor
  · intro h
    funext t v
    rw [← bd_emb hL hT]
    exact congrFun h (t, v)
  · intro h
    funext ⟨t, v⟩
    rw [bd_emb hL hT, h]
    rfl

/-! ### A failure leaves a half-faulty nontrivial simple cycle -/

open Classical in
/-- The real fault locations on the closed walk `(x, w)`. -/
noncomputable def cycSet (hL : 2 ≤ L) (hT : 1 ≤ T) (x : V3 L T) (w : List (Fin 6)) :
    Finset (Location L T) :=
  univ.filter fun i => emb i ∈ (G3 hL hT).edges x w

theorem map_cycSet (hL : 2 ≤ L) (hT : 1 ≤ T) {x : V3 L T} {w : List (Fin 6)}
    (hreal : ∀ e ∈ (G3 hL hT).edges x w, ∃ i, emb i = e) :
    (cycSet hL hT x w).map embE = ((G3 hL hT).edges x w).toFinset := by
  ext e
  simp only [mem_map, cycSet, mem_filter, mem_univ, true_and, List.mem_toFinset, embE,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro he
    obtain ⟨i, rfl⟩ := hreal e he
    exact ⟨i, he, rfl⟩

theorem card_cycSet (hL : 2 ≤ L) (hT : 1 ≤ T) {x : V3 L T} {w : List (Fin 6)}
    (hC : (G3 hL hT).IsCycleIn univ x w)
    (hreal : ∀ e ∈ (G3 hL hT).edges x w, ∃ i, emb i = e) :
    #(cycSet hL hT x w) = w.length := by
  rw [← card_map embE, map_cycSet hL hT hreal, List.toFinset_card_of_nodup hC.2.2.2.1,
    StepGraph.length_edges]

theorem vec_eq_cycSet (hL : 2 ≤ L) (hT : 1 ≤ T) {x : V3 L T} {w : List (Fin 6)}
    (hC : (G3 hL hT).IsCycleIn univ x w)
    (hreal : ∀ e ∈ (G3 hL hT).edges x w, ∃ i, emb i = e) :
    GreedyMatching.vec ((G3 hL hT).edges x w) = F2.indicator ((cycSet hL hT x w).map embE) := by
  rw [map_cycSet hL hT hreal]
  exact StepGraph.vec_eq_indicator hC.2.2.2.1

/-- The cycles that can witness a failure: simple closed walks along real edges whose fault set is
closed and has nonzero winding. -/
def IsWitness (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) (x : V3 L T) (w : List (Fin 6)) : Prop :=
  (G3 hL hT).IsCycleIn univ x w ∧ (∀ e ∈ (G3 hL hT).edges x w, ∃ i, emb i = e) ∧
    chainBoundary (ofSet (cycSet hL hT x w)) = 0 ∧
    winding cut (project (ofSet (cycSet hL hT x w))) ≠ 0

/-- **A logical failure leaves a half-faulty nontrivial simple cycle** (DKLP, eq. (49), in
spacetime). -/
theorem exists_cycle_witness (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) (h v : ℕ)
    {f c : History L T} (hc : decode h v (chainBoundary f) = some c)
    (fail : project f + project c ∉ (toricCode L hL).C_Z) :
    ∃ x w, IsWitness hL hT cut x w ∧
      setCost h v (cycSet hL hT x w) ≤
        2 * setCost h v (cycSet hL hT x w ∩ F2.support (faultVector f)) := by
  obtain ⟨S, hS, closed, logical, -, -⟩ := exists_witness_of_failure hL cut h v hc fail
  have hz : StepGraph.bd (G3 hL hT) (F2.indicator (S.map embE)) = 0 :=
    (bd_eq_zero_iff hL hT S).2 closed
  have hK : F2.indicator (S.map embE) ∉ LinearMap.ker (windZ (T := T) cut) := by
    rw [LinearMap.mem_ker, windZ_indicator]
    exact logical
  obtain ⟨x, w, hC, hvK⟩ := StepGraph.exists_nontrivial_cycle hz hK
  change (G3 hL hT).IsCycleIn (F2.support (F2.indicator (S.map embE))) x w at hC
  rw [F2.support_indicator] at hC
  have hreal : ∀ e ∈ (G3 hL hT).edges x w, ∃ i, emb i = e := fun e he => by
    obtain ⟨i, -, hi⟩ := mem_map.1 (hC.2.2.2.2 e he)
    exact ⟨i, hi⟩
  have hC' : (G3 hL hT).IsCycleIn univ x w :=
    ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun e _ => mem_univ e⟩
  have hsub : cycSet hL hT x w ⊆ S := fun i hi => by
    simp only [cycSet, mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, hj, hji⟩ := mem_map.1 (hC.2.2.2.2 _ hi)
    rwa [← emb_injective hji]
  have hvec := vec_eq_cycSet hL hT hC' hreal
  have hclosed : chainBoundary (ofSet (cycSet hL hT x w)) = 0 := by
    rw [← bd_eq_zero_iff hL hT, ← hvec]
    exact StepGraph.bd_vec_edges hC.2.1
  have hwind : winding cut (project (ofSet (cycSet hL hT x w))) ≠ 0 := by
    rw [← windZ_indicator, ← hvec]
    exact hvK
  exact ⟨x, w, ⟨hC', hreal, hclosed, hwind⟩,
    (decode_half_weight hL h v hc (hsub.trans hS) hclosed).2⟩

/-! ### Counting the witnesses -/

/-- The certified growth constant of the cubic lattice. -/
noncomputable abbrev lam3 : ℝ := 48646 / 10000

theorem one_le_lam3 : 1 ≤ lam3 := by norm_num [lam3]

theorem card_words6_le (n : ℕ) : #(LatWalk.words (k := 6) n) ≤ 6 ^ n := by
  induction n with
  | zero => simp [LatWalk.words]
  | succ n ih =>
    simp only [LatWalk.words]
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin, pow_succ]
    nlinarith

theorem card_SA3_le (n : ℕ) :
    (#((LatWalk.words n).filter (LatWalk.SA LatWalk.step3)) : ℝ) ≤ 188 * lam3 ^ n := by
  have hl : 1 ≤ lam3 ^ n := one_le_pow₀ one_le_lam3
  rcases Nat.lt_or_ge n 3 with hn | hn
  · have h1 : #((LatWalk.words n).filter (LatWalk.SA LatWalk.step3)) ≤ 6 ^ 2 :=
      (card_filter_le _ _).trans ((card_words6_le n).trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : ((#((LatWalk.words n).filter (LatWalk.SA LatWalk.step3)) : ℕ) : ℝ) ≤ 36 := by
      exact_mod_cast h1
    nlinarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    refine (LatWalk.card_SA_le_cert3 m).trans ?_
    have hm : lam3 ^ m ≤ lam3 ^ (3 + m) := pow_le_pow_right₀ one_le_lam3 (by omega)
    have h0 : 0 ≤ lam3 ^ m := by positivity
    change (150 : ℝ) * 1247825 / 1000000 * lam3 ^ m ≤ 188 * lam3 ^ (3 + m)
    have hc : (150 : ℝ) * 1247825 / 1000000 ≤ 188 := by norm_num
    exact (mul_le_mul_of_nonneg_right hc h0).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))

theorem sa_dropLast3 (hL : 2 ≤ L) (hT : 1 ≤ T) {x : V3 L T} {c : List (Fin 6)}
    (hc : (G3 hL hT).SimpleC x c) (hne : c ≠ []) : LatWalk.SA LatWalk.step3 c.dropLast := by
  intro v hv hvne hdisp
  obtain ⟨t, hts, hvt⟩ := List.infix_iff_prefix_suffix.1 hv
  obtain ⟨a, rfl⟩ := hts
  obtain ⟨e, he⟩ := hvt
  have hc' : c = e ++ v ++ (a ++ [c.getLast hne]) := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [← he]
    simp
  refine hc e v _ hc' hvne (Or.inr (by simp)) ?_
  rw [StepGraph.endpt_append, endpt_eq_of_disp hL hT _ hdisp]

theorem card_dropLast_SA3_le {s : ℕ} (hs : 1 ≤ s) :
    #((LatWalk.words s).filter fun c => LatWalk.SA LatWalk.step3 c.dropLast) ≤
      #((LatWalk.words (s - 1)).filter (LatWalk.SA LatWalk.step3)) * 6 := by
  refine (card_le_card (t := ((LatWalk.words (s - 1)).filter (LatWalk.SA LatWalk.step3) ×ˢ
    univ).image fun p : List (Fin 6) × Fin 6 => p.1 ++ [p.2]) ?_).trans
    (card_image_le.trans (by rw [card_product, card_univ, Fintype.card_fin]))
  intro c hc
  rw [mem_filter, LatWalk.mem_words] at hc
  have hne : c ≠ [] := by rintro rfl; simp at hc; omega
  refine mem_image.2 ⟨(c.dropLast, c.getLast hne), ?_, List.dropLast_append_getLast hne⟩
  simp only [mem_product, mem_filter, LatWalk.mem_words, List.length_dropLast, hc.1, mem_univ,
    and_true]
  exact ⟨trivial, hc.2⟩

open Classical in
/-- The fault sets of the witness cycles. -/
noncomputable def witnessFamily (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) :
    Finset (Finset (Location L T)) :=
  (range (Fintype.card (E3 L T) + 1)).biUnion fun ℓ =>
    ((univ ×ˢ LatWalk.words ℓ).filter fun p : V3 L T × List (Fin 6) =>
      IsWitness hL hT cut p.1 p.2).image fun p => cycSet hL hT p.1 p.2

theorem length_le_of_witness (hL : 2 ≤ L) (hT : 1 ≤ T) {x : V3 L T} {c : List (Fin 6)}
    (h : (G3 hL hT).IsCycleIn univ x c) : c.length ≤ Fintype.card (E3 L T) := by
  rw [← StepGraph.length_edges (G := G3 hL hT) x c, ← List.toFinset_card_of_nodup h.2.2.2.1]
  exact card_le_univ _

theorem mem_witnessFamily (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) {x : V3 L T}
    {c : List (Fin 6)} (h : IsWitness hL hT cut x c) :
    cycSet hL hT x c ∈ witnessFamily hL hT cut := by
  classical
  simp only [witnessFamily, mem_biUnion, mem_range, mem_image, mem_filter, mem_product, mem_univ,
    true_and, LatWalk.mem_words]
  exact ⟨c.length, by have := length_le_of_witness hL hT h.1; omega, (x, c), ⟨rfl, h⟩, rfl⟩

theorem setCost_one_zero_le (S : Finset (Location L T)) : setCost 1 0 S ≤ #S := by
  calc setCost 1 0 S ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => by cases i <;> simp [edgeCost]
    _ = #S := by simp

theorem le_card_of_mem_witnessFamily (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L)
    {C : Finset (Location L T)} (hC : C ∈ witnessFamily hL hT cut) : L ≤ #C := by
  classical
  simp only [witnessFamily, mem_biUnion, mem_range, mem_image, mem_filter, mem_product, mem_univ,
    true_and, LatWalk.mem_words] at hC
  obtain ⟨ℓ, -, ⟨x, c⟩, ⟨-, h⟩, rfl⟩ := hC
  exact (spatial_length_of_winding hL cut h.2.2.1 h.2.2.2).trans (setCost_one_zero_le _)

/-- **The count of witness cycles**: at most `1128 (T + 1) L² λ₃ ^ s` of size `s`. -/
theorem card_witnessFamily_le (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) (s : ℕ) :
    (#((witnessFamily hL hT cut).filter fun C => #C = s) : ℝ) ≤
      1128 * (T + 1) * L ^ 2 * lam3 ^ s := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : (witnessFamily hL hT cut).filter (fun C => #C = 0) = ∅ := by
      refine filter_eq_empty_iff.2 fun C hC h0 => ?_
      have := le_card_of_mem_witnessFamily hL hT cut hC
      omega
    rw [this, card_empty, Nat.cast_zero]
    positivity
  have h1 : (witnessFamily hL hT cut).filter (fun C => #C = s) ⊆
      ((univ ×ˢ ((LatWalk.words s).filter fun c => LatWalk.SA LatWalk.step3 c.dropLast))).image
        fun p : V3 L T × List (Fin 6) => cycSet hL hT p.1 p.2 := by
    intro C hC
    rw [mem_filter] at hC
    obtain ⟨hC, hcard⟩ := hC
    simp only [witnessFamily, mem_biUnion, mem_range, mem_image, mem_filter, mem_product,
      mem_univ, true_and, LatWalk.mem_words] at hC
    obtain ⟨ℓ, -, ⟨x, c⟩, ⟨-, h⟩, rfl⟩ := hC
    rw [card_cycSet hL hT h.1 h.2.1] at hcard
    refine mem_image.2 ⟨(x, c), ?_, rfl⟩
    simp only [mem_product, mem_univ, mem_filter, LatWalk.mem_words, true_and]
    exact ⟨hcard, sa_dropLast3 hL hT h.1.2.2.1 h.1.1⟩
  have h2 := (card_le_card h1).trans card_image_le
  rw [card_product, card_univ] at h2
  have h3 := card_dropLast_SA3_le hs
  have h4 := card_SA3_le (s - 1)
  have hcard : (Fintype.card (V3 L T) : ℝ) = (T + 1) * L ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hpow : lam3 ^ (s - 1) ≤ lam3 ^ s := pow_le_pow_right₀ one_le_lam3 (by omega)
  have h2' : (#((witnessFamily hL hT cut).filter fun C => #C = s) : ℝ) ≤
      (T + 1) * L ^ 2 * (#((LatWalk.words (s - 1)).filter (LatWalk.SA LatWalk.step3)) * 6) := by
    rw [← hcard]
    exact_mod_cast h2.trans (Nat.mul_le_mul_left _ h3)
  refine h2'.trans ?_
  have : (0 : ℝ) ≤ (T + 1) * L ^ 2 := by positivity
  nlinarith

/-! ### The threshold theorem -/

/-- **Threshold of the spacetime toric decoder with a certified growth constant**
(Dennis–Kitaev–Landahl–Preskill, `quant-ph/0110143`, eqs. (59)–(64), with `μ₃` replaced by the
proved bound `λ₃ = 4.8646`). Data faults of rate `p` and readout faults of rate `q`, local
stochastic, decoded with integer costs `h, v` matched to their log-odds by `b ≥ 1`. With
`u = max (2 √(p (1 - p))) (2 √(q (1 - q)))` and `λ₃ u < 1`, the probability of a logical failure
at the cut is at most `1128 (T + 1) L² (λ₃ u) ^ L / (1 - λ₃ u)`. -/
theorem prob_logicalFailure_le_dklp {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr : lam3 * max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q))) < 1) :
    ∑ F with logicalFailure cut h v F, w F ≤
      1128 * (T + 1) * L ^ 2 *
        (lam3 * max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))) ^ L /
        (1 - lam3 * max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))) := by
  classical
  set u := max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))
  have hu0 : 0 ≤ u := le_max_of_le_left (by positivity)
  set fam := witnessFamily hL hT cut
  calc ∑ F with logicalFailure cut h v F, w F
      ≤ ∑ F with ∃ C ∈ fam, setCost h v C ≤ 2 * setCost h v (C ∩ F), w F := by
        refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun F _ bad => ?_)
          fun F _ _ => noise.nonneg F
        cases hc : decode h v (chainBoundary (ofSet F)) with
        | none => simp [logicalFailure, hc] at bad
        | some c =>
          have mismatch : winding cut (project (ofSet F)) ≠ winding cut (project c) := by
            simpa [logicalFailure, hc] using bad
          have fail := mt (recovery_iff hL cut (decode_spec hL hc).1.symm).mp mismatch
          obtain ⟨x, c', hW, heavy⟩ := exists_cycle_witness hL hT cut h v hc fail
          rw [faultVector_ofSet, F2.support_indicator] at heavy
          exact ⟨_, mem_witnessFamily hL hT cut hW, heavy⟩
    _ ≤ ∑ C ∈ fam, ∑ F with setCost h v C ≤ 2 * setCost h v (C ∩ F), w F :=
        sum_filter_exists_le fam _ w noise.nonneg
    _ ≤ 1128 * (T + 1) * L ^ 2 * (lam3 * u) ^ L / (1 - lam3 * u) := by
        refine BadFamily.sum_cluster_le_geom fam hu0 (by positivity) (by positivity) hr
          (fun C _ => ?_) (fun s _ => card_witnessFamily_le hL hT cut s)
          fun C hC => le_card_of_mem_witnessFamily hL hT cut hC
        refine (half_weight_odds_bound noise h v C hb (fun i _ => noise.rate_nonneg i)
          (fun i _ => by cases i <;> assumption)).trans ?_
        calc ∏ i ∈ C, 2 * Real.sqrt (Sum.elim (fun _ => p) (fun _ => q) i *
              (1 - Sum.elim (fun _ => p) (fun _ => q) i))
            ≤ ∏ _i ∈ C, u := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => by
              cases i <;> first | exact le_max_left _ _ | exact le_max_right _ _)
          _ = u ^ #C := by simp

theorem two_sqrt_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 105 / 10000) :
    lam3 * (2 * Real.sqrt (p * (1 - p))) < 1 := by
  have h1 : Real.sqrt (p * (1 - p)) ≤ Real.sqrt (105 / 10000) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (105 / 10000) < 10000 / 97292 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold lam3
  nlinarith [Real.sqrt_nonneg (p * (1 - p))]

/-- **The threshold `p, q ≤ 0.0105`** for the spacetime toric decoder with matched costs. -/
theorem prob_logicalFailure_le_dklp_of_le {w : Finset (Location L T) → ℝ} {p q : ℝ}
    (noise : IsLocalStochastic w (Sum.elim (fun _ => p) (fun _ => q)))
    (hL : 2 ≤ L) (hT : 1 ≤ T) (cut : Site L) (h v : ℕ) {b : ℝ} (hb : 1 ≤ b)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hp0 : 0 ≤ p) (hp : p ≤ 105 / 10000) (hq0 : 0 ≤ q) (hq : q ≤ 105 / 10000) :
    ∑ F with logicalFailure cut h v F, w F ≤
      1128 * (T + 1) * L ^ 2 *
        (lam3 * max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))) ^ L /
        (1 - lam3 * max (2 * Real.sqrt (p * (1 - p))) (2 * Real.sqrt (q * (1 - q)))) := by
  refine prob_logicalFailure_le_dklp noise hL hT cut h v hb oh ov ?_
  rw [mul_max_of_nonneg _ _ (by norm_num [lam3])]
  exact max_lt (two_sqrt_le hp0 hp) (two_sqrt_le hq0 hq)

end Toric.Spacetime
