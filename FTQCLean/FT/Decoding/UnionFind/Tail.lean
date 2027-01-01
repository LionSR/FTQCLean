/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Local
import FTQCLean.FT.Counting.Peierls.FractionPeierls
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Exponential suppression and logarithmic growth time of the union-find decoder

The union-find decoder of Delfosse–Nickerson on any detector graph of bounded degree, with open
vertices, for a mixture of erasures and Pauli errors. The connected witnesses for failure and slow
growth come from `FTQCLean/FT/Decoding/UnionFind/Local.lean`; here they are counted. Let `|E|` be
the number of edges, `Δ ≥ 1` a bound on the degree of `edgeGraph`, and let every relative cycle of
weight less than `d` be a stabilizer.

* `prob_uf_fail_optimal_le`: under local stochastic noise with erasure rate at most `y` and error
  rate at most `y²`, the decoder fails with probability at most `|E|/(eΔ) · ((8eΔ)^10 y)^d`.
* `prob_uf_fail_errors_le`: under local stochastic errors of rate `p` without erasures it fails with
  probability at most `|E|/(eΔ) · ((8eΔ)^10 √p)^d`, that is `(p / p_th)^(d/2)` up to the prefactor.
  The exponent `d/2` cannot be improved for any decoder: a relative cycle of weight `d` that is
  not a stabilizer has a half that is not corrected.
* `prob_uf_fail_le`: a bound with a better threshold and a worse exponent,
  `|E|/(eΔ) · r^d / (1 - r)` with `r = 2eΔ q` for a rate at most `q^6` of erasures and errors
  together.
* `prob_uf_rounds_le`: the growth takes more than `t` rounds with probability at most
  `|E|/(eΔ) · r^(t/2 + 1) / (1 - r)`, if the rate is at most `q^3`.
* `expected_rounds_le`, `expected_rounds_le_log`: the expected number of rounds is at most
  `2 log |E| / log (1/r) + 2 + 2r / (1 - r)²`.

## Comparison with the source

Yoshida, Lake and Yamasaki, *Proof of a finite threshold for the union-find decoder*,
arXiv:2602.20238, Theorem 1, prove a logical error rate `(p/p_th)^Ω(d^(η / log log d))` for the
rotated surface code under circuit-level local stochastic noise, and Theorem 2 a mean parallel
runtime `exp O(log log n · log log log n)`. The statements here are stronger in the exponent
(`d/2`, the best possible) and in the number of growth rounds (`O(log n)`), and hold for every
bounded-degree detector graph and for errors mixed with erasures. They concern the growth by
half-edges of Algorithm 1 of Delfosse–Nickerson with all edges of the same length. The constants
are not optimized: the thresholds implied here are far below the values found by simulation. A
parallel running time is not formalized, only the number of rounds of growth.
-/

open Finset Peeling

/-! ### Counting connected sets with two kinds of faults -/

namespace SimpleGraph

variable {E : Type*} [Fintype E] [DecidableEq E]

open Classical in
/-- The triples `(T, A, B)` of a connected set `T` with two subsets `A`, `B` such that
`d ≤ |A| + 2 |B|` and `|T| ≤ 10 (|A| + |B|)`. -/
noncomputable def mixedWitnesses (G : SimpleGraph E) (d : ℕ) :
    Finset (Finset E × Finset E × Finset E) :=
  univ.filter fun x => G.IsConnectedFinset x.1 ∧ x.2.1 ⊆ x.1 ∧ x.2.2 ⊆ x.1 ∧
    d ≤ #x.2.1 + 2 * #x.2.2 ∧ #x.1 ≤ 10 * (#x.2.1 + #x.2.2)

/-- **Weighted count of connected sets with two kinds of faults.** With `a ≤ y` for each element of
`A` and `b ≤ y²` for each element of `B`, the total weight is at most
`|E|/(eΔ) · ((8eΔ)^10 y)^d`, if the base is at most `1`. -/
theorem sum_mixedWitnesses_le (G : SimpleGraph E) [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ) (hΔ1 : 1 ≤ Δ) {a b y : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hy0 : 0 ≤ y) (ha : a ≤ y) (hb : b ≤ y ^ 2)
    (hy : (8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * y ≤ 1) (d : ℕ) :
    ∑ x ∈ G.mixedWitnesses d, a ^ #x.2.1 * b ^ #x.2.2 ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        ((8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * y) ^ d := by
  classical
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  set lam : ℝ := Real.exp 1 * (Δ : ℝ) with hlam
  have hlam1 : 1 ≤ lam := one_le_mul_of_one_le_of_one_le he hΔ'
  set κ : ℝ := 8 * lam with hκ
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  set r : ℝ := κ ^ 10 * y with hr
  have hr0 : 0 ≤ r := by positivity
  -- one triple
  have hone : ∀ x ∈ G.mixedWitnesses d,
      a ^ #x.2.1 * b ^ #x.2.2 ≤ r ^ d * (κ⁻¹) ^ #x.1 := by
    intro x hx
    obtain ⟨-, -, -, -, hd, hT⟩ := mem_filter.1 hx
    calc a ^ #x.2.1 * b ^ #x.2.2 ≤ y ^ #x.2.1 * (y ^ 2) ^ #x.2.2 := by gcongr
      _ = y ^ (#x.2.1 + 2 * #x.2.2) := by rw [← pow_mul, ← pow_add]
      _ = r ^ (#x.2.1 + 2 * #x.2.2) * (κ⁻¹) ^ (10 * (#x.2.1 + 2 * #x.2.2)) := by
          rw [hr, mul_pow, ← pow_mul, inv_pow]
          field_simp
      _ ≤ r ^ d * (κ⁻¹) ^ #x.1 := by
          refine mul_le_mul (pow_le_pow_of_le_one hr0 hy hd)
            (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hκ1) (by omega))
            (by positivity) (by positivity)
  -- the triples with a given connected set
  have hfib : ∑ x ∈ G.mixedWitnesses d, (κ⁻¹) ^ #x.1 ≤
      ∑ T with G.IsConnectedFinset T, ((2 * lam)⁻¹) ^ #T := by
    calc ∑ x ∈ G.mixedWitnesses d, (κ⁻¹) ^ #x.1
        = ∑ y ∈ (G.mixedWitnesses d).image
            (fun x => (⟨x.1, x.2⟩ : Σ _ : Finset E, Finset E × Finset E)), (κ⁻¹) ^ #y.1 := by
          rw [sum_image fun x _ y _ h => ?_]
          simp only [Sigma.mk.injEq, heq_eq_eq] at h
          exact Prod.ext h.1 h.2
      _ ≤ ∑ y ∈ (univ.filter G.IsConnectedFinset).sigma
            (fun T => T.powerset ×ˢ T.powerset), (κ⁻¹) ^ #y.1 := by
          refine sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun _ _ _ => by positivity
          obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          obtain ⟨-, h1, h2, h3, -⟩ := mem_filter.1 hx
          simp [h1, h2, h3]
      _ = ∑ T with G.IsConnectedFinset T, ((2 * lam)⁻¹) ^ #T := by
          rw [sum_sigma]
          refine sum_congr rfl fun T _ => ?_
          simp only [sum_const, card_product, card_powerset, nsmul_eq_mul]
          push_cast
          rw [← mul_pow, ← mul_pow]
          congr 1
          rw [hκ]
          field_simp
          norm_num
  -- the count of connected sets
  have hconn : ∑ T with G.IsConnectedFinset T, ((2 * lam)⁻¹) ^ #T ≤
      (Fintype.card E : ℝ) / lam := by
    calc ∑ T with G.IsConnectedFinset T, ((2 * lam)⁻¹) ^ #T
        = ∑ s ∈ Ico 1 (Fintype.card E + 1),
            ∑ T ∈ (univ.filter G.IsConnectedFinset).filter (#· = s), ((2 * lam)⁻¹) ^ #T := by
          refine (sum_fiberwise_of_maps_to (fun T hT => ?_) _).symm
          exact mem_Ico.2 ⟨card_pos.2 (mem_filter.1 hT).2.nonempty,
            Nat.lt_succ_of_le (card_le_univ T)⟩
      _ ≤ ∑ s ∈ Ico 1 (Fintype.card E + 1), (Fintype.card E : ℝ) / lam * (1 / 2) ^ s := by
          refine sum_le_sum fun s hs => ?_
          have h1 := G.card_connectedFinset_le hΔ s
          have h2 : (univ.filter G.IsConnectedFinset).filter (#· = s) =
              univ.filter fun S : Finset E => #S = s ∧ G.IsConnectedFinset S := by
            ext S; simp [and_comm]
          rw [sum_congr h2 fun T hT => by rw [(mem_filter.1 hT).2.1], sum_const, nsmul_eq_mul]
          refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (le_of_eq ?_)
          obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by have := (mem_Ico.1 hs).1; omega⟩
          have hlam0 : lam ≠ 0 := by positivity
          have h3 : ((2 * lam)⁻¹ : ℝ) = 1 / 2 * lam⁻¹ := by rw [mul_inv, one_div]
          rw [Nat.add_sub_cancel, ← hlam, h3, mul_pow (1 / 2 : ℝ), inv_pow, pow_succ lam]
          generalize ((1 : ℝ) / 2) ^ (m + 1) = c
          field_simp
      _ ≤ (Fintype.card E : ℝ) / lam * 1 := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
          norm_num
      _ = _ := mul_one _
  calc ∑ x ∈ G.mixedWitnesses d, a ^ #x.2.1 * b ^ #x.2.2
      ≤ ∑ x ∈ G.mixedWitnesses d, r ^ d * (κ⁻¹) ^ #x.1 := sum_le_sum hone
    _ = r ^ d * ∑ x ∈ G.mixedWitnesses d, (κ⁻¹) ^ #x.1 := (mul_sum _ _ _).symm
    _ ≤ r ^ d * ((Fintype.card E : ℝ) / lam) :=
        mul_le_mul_of_nonneg_left (hfib.trans hconn) (by positivity)
    _ = _ := mul_comm _ _

end SimpleGraph

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

attribute [local irreducible] ufErasure grownAt

/-! ### Probabilities -/

section Probability

variable (ends O) in
/-- The union-find decoder can **fail** on the fault set `Φ`: for some error `z` and erasure `ε`
with faults in `Φ`, some spanning forest of the grown erasure and some run of the peeling loop,
the residual error is not in the stabilizer space `S`. -/
def Fails (S : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ z ε, faults z ε ⊆ Φ ∧ ∃ F₀ σ' C₀, IsForest ends O F₀ ∧
    Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀ ∧
    Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧ z + C₀ ∉ S

variable (ends O) in
/-- The number of rounds of growth by half-edges until nothing changes. -/
noncomputable def rounds (z : E → F2) (ε : Finset E) : ℕ :=
  sInf {t | grow ends O (relBd ends O z) (halves ends O (relBd ends O z) ε t) =
    halves ends O (relBd ends O z) ε t}

omit [DecidableEq V] [DecidablePred O] in
/-- While the growth continues, some cluster is active. -/
theorem exists_isActive_of_grow_ne {σ : V → F2} {ε : Finset E} {t : ℕ}
    (h : grow ends O σ (halves ends O σ ε t) ≠ halves ends O σ ε t) :
    ∃ v, IsActive O σ (cluster ends (grownAt ends O σ ε t) v) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, IsOdd ends O (halves ends O σ ε t) σ p := by
    by_contra hno
    push Not at hno
    exact h (grow_eq_of_forall_not_isOdd hno)
  obtain ⟨v, hv⟩ : ∃ v, (halfGraph ends (halves ends O σ ε t)).Reachable p (.inl v) := by
    by_contra hne
    push Not at hne
    have := hp.2
    rw [Finset.filter_false_of_mem (fun v _ => hne v), Finset.sum_empty] at this
    exact zero_ne_one this
  refine ⟨v, ?_⟩
  unfold grownAt
  exact isOdd_inl_iff.1 (isOdd_congr hv hp)

/-- If the growth takes more than `t` rounds, there is a connected set of more than `t / 2`
edges, at least a third of them faults. -/
theorem exists_witness_of_lt_rounds {z : E → F2} {ε : Finset E} {t : ℕ}
    (h : t < rounds ends O z ε) :
    ∃ T : Finset E, t / 2 + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 3 * #(T ∩ faults z ε) := by
  obtain ⟨v, hv⟩ := exists_isActive_of_grow_ne (fun h' => Nat.notMem_of_lt_sInf h h')
  obtain ⟨T, hconn, h1, h2⟩ := exists_witness_of_active hv
  have h3 := card_le_card ((sdiff_subset (s := T.filter (z · ≠ 0)) (t := ε)).trans
    (filter_subset _ _))
  exact ⟨T, by omega, hconn, h1⟩

variable [DecidableRel (edgeGraph ends O).Adj]

open Classical in
/-- **Exponential suppression for the union-find decoder**, with the better threshold. Let every
edge be adjacent to at most `Δ` others through vertices that are not open, and every relative cycle
of weight less than `d ≥ 2` be a stabilizer. Under local stochastic faults (erasures and errors
together) of rate `p ≤ q^6` with `r = 2eΔq < 1`, the union-find decoder fails with probability at
most `|E|/(eΔ) · r^d / (1 - r)`. -/
theorem prob_uf_fail_le {S : Submodule F2 (E → F2)} {d Δ : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 6) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ with Fails ends O S Φ, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 6) (by norm_num) hΔ hΔ1
      (le_trans (by norm_num) hd2) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, hsub, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, hconn, hdT, hT⟩ := exists_witness_of_fail hd2 hd hF₀ hs₀ hrun hfail
  exact mem_filter.2 ⟨mem_univ _, T, hdT, hconn,
    hT.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

open Classical in
/-- **The growth stops after `O(log n)` rounds.** Under local stochastic faults of rate
`p ≤ q^3` with `r = 2eΔq < 1`, the probability that for some error and erasure inside the fault
set the growth takes more than `t` rounds is at most `|E|/(eΔ) · r^(t/2 + 1) / (1 - r)`. -/
theorem prob_uf_rounds_le {Δ : ℕ} (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 3)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (t : ℕ) :
    ∑ Φ with ∃ z ε, faults z ε ⊆ Φ ∧ t < rounds ends O z ε, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (t / 2 + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 3) (by norm_num) hΔ hΔ1
      (Nat.succ_le_succ (Nat.zero_le _)) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, hsub, ht⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, hcard, hconn, hT⟩ := exists_witness_of_lt_rounds ht
  exact mem_filter.2 ⟨mem_univ _, T, hcard, hconn,
    hT.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

/-! ### The optimal exponent -/

variable (ends O) in
/-- The union-find decoder can **fail** on the fault set `Φ` of a circuit with an erasure location
`inl e` and an error location `inr e` for every edge `e`: some erasure `ε` inside the faulty
erasure locations and some error `z`, arbitrary on `ε` and supported on faulty error locations
outside `ε`, are not corrected by some run. -/
def FailsMixed (S : Submodule F2 (E → F2)) (Φ : Finset (E ⊕ E)) : Prop :=
  ∃ z ε, (∀ e ∈ ε, .inl e ∈ Φ) ∧ (∀ e, z e ≠ 0 → e ∈ ε ∨ .inr e ∈ Φ) ∧
    ∃ F₀ σ' C₀, IsForest ends O F₀ ∧ Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀ ∧
      Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧ z + C₀ ∉ S

open Classical in
/-- **The union-find decoder has a threshold with the optimal exponent.** Let every edge be adjacent
to at most `Δ` others through vertices that are not open, and every relative cycle of weight less
than `d ≥ 1` be a stabilizer. Under local stochastic noise with erasure rate `pₑ ≤ y` and error rate
`p ≤ y²`, where `(8eΔ)^10 y ≤ 1`, the union-find decoder fails with probability at most
`|E|/(eΔ) · ((8eΔ)^10 y)^d`: every erasure counts once and every error twice towards `d`. -/
theorem prob_uf_fail_optimal_le {S : Submodule F2 (E → F2)} {d Δ : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset (E ⊕ E) → ℝ} {pₑ p y : ℝ}
    (h : IsLocalStochastic w (Sum.elim (fun _ => pₑ) fun _ => p)) (hpₑ0 : 0 ≤ pₑ) (hp0 : 0 ≤ p)
    (hy0 : 0 ≤ y) (hpₑ : pₑ ≤ y) (hp : p ≤ y ^ 2)
    (hy : (8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * y ≤ 1) :
    ∑ Φ with FailsMixed ends O S Φ, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        ((8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * y) ^ d := by
  refine le_trans (h.sum_le_sum_of_exists_subset _
    (((edgeGraph ends O).mixedWitnesses d).image fun x => x.2.1.disjSum x.2.2) ?_) ?_
  · rintro Φ ⟨z, ε, hε, hz, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩
    obtain ⟨T, hconn, hdT, hT⟩ := exists_tight_witness_of_fail hd1 hd hF₀ hs₀ hrun hfail
    refine ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ
      (T, T ∩ ε, T.filter (z · ≠ 0) \ ε), hconn, inter_subset_left,
      sdiff_subset.trans (filter_subset _ _), hdT, hT⟩), fun l hl => ?_⟩
    rcases mem_disjSum.1 hl with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact hε e (mem_inter.1 he).2
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 he
      exact (hz e (mem_filter.1 h1).2).resolve_left h2
  · refine (sum_image_le_sum_of_nonneg _ _ _ fun B => prod_nonneg fun l _ => ?_).trans ?_
    · cases l <;> assumption
    · refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_))
        ((edgeGraph ends O).sum_mixedWitnesses_le hΔ hΔ1 hpₑ0 hp0 hy0 hpₑ hp hy d)
      simp [prod_disjSum]

open Classical in
/-- **Errors without erasures.** Under local stochastic errors of rate `p` with
`(8eΔ)^10 √p ≤ 1` the union-find decoder fails with probability at most
`|E|/(eΔ) · ((8eΔ)^10 √p)^d`, that is `(p / p_th)^(d/2)` with `p_th = (8eΔ)^(-20)` up to the
prefactor. The exponent `d/2` is that of minimum-weight decoding. -/
theorem prob_uf_fail_errors_le {S : Submodule F2 (E → F2)} {d Δ : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : (8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * √p ≤ 1) :
    ∑ Φ with ∃ z : E → F2, (∀ e, z e ≠ 0 → e ∈ Φ) ∧ ∃ F₀ σ' C₀, IsForest ends O F₀ ∧
        Spans ends O (ufErasure ends O (relBd ends O z) ∅) F₀ ∧
        Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧ z + C₀ ∉ S, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        ((8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * √p) ^ d := by
  refine le_trans (h.sum_le_sum_of_exists_subset _
    ((((edgeGraph ends O).mixedWitnesses d).filter (·.2.1 = ∅)).image (·.2.2)) ?_) ?_
  · rintro Φ ⟨z, hz, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩
    obtain ⟨T, hconn, hdT, hT⟩ := exists_tight_witness_of_fail hd1 hd hF₀ hs₀ hrun hfail
    refine ⟨_, mem_image_of_mem _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ
      (T, T ∩ ∅, T.filter (z · ≠ 0) \ ∅), hconn, inter_subset_left,
      sdiff_subset.trans (filter_subset _ _), hdT, hT⟩, inter_empty T⟩), fun e he => ?_⟩
    exact hz e (mem_filter.1 (mem_sdiff.1 he).1).2
  · refine (sum_image_le_sum_of_nonneg _ _ _ fun B => prod_nonneg fun l _ => hp0).trans ?_
    refine le_trans ?_ ((edgeGraph ends O).sum_mixedWitnesses_le hΔ hΔ1 le_rfl hp0
      (Real.sqrt_nonneg p) (Real.sqrt_nonneg p) (Real.sq_sqrt hp0).ge hp d)
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => by positivity)
    simp [(mem_filter.1 hx).2]

/-! ### The expected number of rounds -/

variable (ends O) in
open Classical in
/-- The largest number of rounds of growth over all erasures and errors inside the fault set. -/
noncomputable def maxRounds (Φ : Finset E) : ℕ :=
  ((univ : Finset ((E → F2) × Finset E)).filter fun x => faults x.1 x.2 ⊆ Φ).sup
    fun x => rounds ends O x.1 x.2

omit [DecidableRel (edgeGraph ends O).Adj] in
theorem lt_maxRounds {Φ : Finset E} {t : ℕ} :
    t < maxRounds ends O Φ ↔ ∃ z ε, faults z ε ⊆ Φ ∧ t < rounds ends O z ε := by
  simp [maxRounds, Finset.lt_sup_iff]

/-- **The expected number of growth rounds.** Under local stochastic faults of rate `p ≤ q^3` with
`r = 2eΔq < 1`, the expected number of rounds, maximal over the erasures and errors inside the fault
set, is at most `2k + 2 |E|/(eΔ) · r^(k+1) / (1 - r)²` for every `k`. -/
theorem expected_rounds_le {Δ : ℕ} (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 3)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (k : ℕ) :
    ∑ Φ, w Φ * (maxRounds ends O Φ : ℝ) ≤
      2 * k + 2 * ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ))) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (k + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) ^ 2 := by
  classical
  set r : ℝ := 2 * Real.exp 1 * (Δ : ℝ) * q with hrdef
  set A : ℝ := (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) with hA
  have hr0 : 0 ≤ r := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hr1 : 0 < 1 - r := by linarith
  set N := (univ : Finset (Finset E)).sup (maxRounds ends O) + k with hN
  -- the tail formula
  have htail : ∑ Φ, w Φ * (maxRounds ends O Φ : ℝ) =
      ∑ t ∈ range (2 * N), ∑ Φ with t < maxRounds ends O Φ, w Φ := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun Φ _ => ?_
    have h1 : (range (2 * N)).filter (· < maxRounds ends O Φ) = range (maxRounds ends O Φ) := by
      have := le_sup (f := maxRounds ends O) (mem_univ Φ)
      ext t
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, h1, sum_const, card_range, nsmul_eq_mul, mul_comm]
  -- each term
  let g : ℕ → ℝ := fun m => if m < k then 1 else A * r ^ (m + 1) / (1 - r)
  have hterm : ∀ t, ∑ Φ with t < maxRounds ends O Φ, w Φ ≤ g (t / 2) := by
    intro t
    by_cases htk : t / 2 < k
    · simp only [g, htk, ite_true]
      rw [← h.sum_eq_one]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Φ _ _ => h.nonneg Φ
    · simp only [g, htk, ite_false]
      refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl))
        (prob_uf_rounds_le (ends := ends) (O := O) hΔ hΔ1 h hp0 hq0 hq1 hpq hr t)
      ext Φ
      simp only [mem_filter, mem_univ, true_and, lt_maxRounds]
  have hpair : ∀ M, ∑ t ∈ range (2 * M), g (t / 2) = 2 * ∑ m ∈ range M, g m := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ, show (2 * M + 1) / 2 = M by omega, show 2 * M / 2 = M by omega]
      ring
  have hg : ∑ m ∈ range N, g m ≤ k + A * r ^ (k + 1) / (1 - r) ^ 2 := by
    have hkN : k ≤ N := Nat.le_add_left _ _
    rw [← sum_range_add_sum_Ico _ hkN]
    refine add_le_add ?_ ?_
    · rw [sum_congr rfl fun m hm => by
        change (if m < k then _ else _) = (1 : ℝ)
        rw [ite_eq_left (mem_range.1 hm)]]
      simp
    · calc ∑ m ∈ Ico k N, g m = ∑ m ∈ Ico k N, A * r / (1 - r) * r ^ m := by
            refine sum_congr rfl fun m hm => ?_
            change (if m < k then _ else _) = _
            rw [ite_eq_right (not_lt.2 (mem_Ico.1 hm).1)]
            ring
        _ ≤ A * r / (1 - r) * (r ^ k / (1 - r)) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr) (by positivity)
        _ = _ := by rw [pow_succ]; field_simp
  rw [htail]
  calc ∑ t ∈ range (2 * N), ∑ Φ with t < maxRounds ends O Φ, w Φ
      ≤ ∑ t ∈ range (2 * N), g (t / 2) := sum_le_sum fun t _ => hterm t
    _ = 2 * ∑ m ∈ range N, g m := hpair N
    _ ≤ 2 * (k + A * r ^ (k + 1) / (1 - r) ^ 2) := by linarith
    _ = _ := by ring

/-- **Logarithmic expected growth time.** Under local stochastic faults of rate `p ≤ q^3` with
`0 < r = 2eΔq < 1`, the expected number of rounds of growth is at most
`2 log |E| / log (1/r) + 2 + 2r / (1 - r)²`. -/
theorem expected_rounds_le_log [Nonempty E] {Δ : ℕ}
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 < q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 3)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ, w Φ * (maxRounds ends O Φ : ℝ) ≤
      2 * Real.log (Fintype.card E) / Real.log (1 / (2 * Real.exp 1 * (Δ : ℝ) * q)) + 2 +
        2 * (2 * Real.exp 1 * (Δ : ℝ) * q) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) ^ 2 := by
  set r : ℝ := 2 * Real.exp 1 * (Δ : ℝ) * q with hrdef
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have hr0 : 0 < r := by positivity
  have hr1 : 0 < 1 - r := by linarith
  have hE : (1 : ℝ) ≤ Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hlog : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).2 hr)
  set k := ⌈Real.log (Fintype.card E) / Real.log (1 / r)⌉₊ with hk
  have hk1 : (k : ℝ) ≤ Real.log (Fintype.card E) / Real.log (1 / r) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hE) hlog.le)).le
  have hk2 : (Fintype.card E : ℝ) * r ^ k ≤ 1 := by
    have h1 : Real.log (Fintype.card E) ≤ k * Real.log (1 / r) :=
      (div_le_iff₀ hlog).1 (Nat.le_ceil _)
    rw [← Real.log_pow, Real.log_le_log_iff (by linarith) (by positivity), one_div, inv_pow] at h1
    rwa [← le_div_iff₀ (by positivity), one_div]
  have hlam : (1 : ℝ) ≤ Real.exp 1 * (Δ : ℝ) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one) hΔ'
  refine (expected_rounds_le (ends := ends) (O := O) hΔ hΔ1 h hp0 hq0.le hq1 hpq hr k).trans ?_
  have h2 : 2 * ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ))) * r ^ (k + 1) / (1 - r) ^ 2 ≤
      2 * r / (1 - r) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc 2 * ((Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ))) * r ^ (k + 1)
        ≤ 2 * (Fintype.card E : ℝ) * r ^ (k + 1) := by
          gcongr
          exact div_le_self (by linarith) hlam
      _ = 2 * r * ((Fintype.card E : ℝ) * r ^ k) := by ring
      _ ≤ 2 * r * 1 := by gcongr
      _ = 2 * r := mul_one _
  have h3 : 2 * (k : ℝ) ≤ 2 * Real.log (Fintype.card E) / Real.log (1 / r) + 2 := by
    rw [mul_div_assoc]; linarith
  linarith

end Probability

end UnionFind
