/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FractionalPeierls
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Local stochastic laws of random sets

A random set `X` of locations on a finite probability space `(Ω, w)` has a local stochastic law
of rate `p` when every set `A` is contained in `X` with probability at most `p ^ |A|`. This is
the form in which the decoder analysis of Fawzi, Grospellier and Leverrier carries faults and
residuals from round to round (FGL, arXiv:1808.03821, §4), with no independence between the
random sets that are combined.

## Main definitions

* `SmallSetFlip.IsLocalStochasticSet`: a local stochastic law for a random set.

## Main statements

* `SmallSetFlip.IsLocalStochasticSet.isLocalStochastic`: the law of such a random set is a
  local stochastic weight on fault sets, and conversely
  (`SmallSetFlip.IsLocalStochastic.isLocalStochasticSet`).
* `SmallSetFlip.IsLocalStochasticSet.union`: the union of two random sets of rates `a` and `b`
  has rate `√a + √b`.
* `SmallSetFlip.sum_subset_nbhd_le`, `SmallSetFlip.IsLocalStochasticSet.nbhd`: the locations
  whose neighbourhood meets the fault set have rate `2 ^ V s` when the faults have rate
  `p ≤ s ^ V`.
* `SmallSetFlip.IsLocalStochasticSet.sum_not_sparse_le`: the fractional Peierls bound for a
  random set.
* `SmallSetFlip.IsLocalStochasticSet.comap`, `SmallSetFlip.isLocalStochasticSet_of_embedding`,
  `SmallSetFlip.IsLocalStochasticSet.kernel`: the part of a random set in a block, a random set
  carried injectively into the fault set, and a random set under a law followed by a conditional
  law.
-/

open Finset Matrix

namespace SmallSetFlip

section Pushforward

variable {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]

/-- A random set `X` of locations, on a finite probability space `(Ω, w)`, has a **local
stochastic law** with rate `p` when every set `A` is contained in `X` with probability at most
`p ^ |A|`. -/
def IsLocalStochasticSet (w : Ω → ℝ) (X : Ω → Finset β) (p : ℝ) : Prop :=
  ∀ A : Finset β, ∑ ω with A ⊆ X ω, w ω ≤ p ^ #A

/-- Summing over the values of a random set. -/
theorem sum_filter_eq_sum_fiber (w : Ω → ℝ) (X : Ω → Finset β) (P : Finset β → Prop)
    [DecidablePred P] :
    ∑ ω with P (X ω), w ω = ∑ T with P T, ∑ ω with X ω = T, w ω := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun ω ↦ P (X ω))
    (t := univ.filter P) (g := X) (fun ω hω ↦ by simpa using hω)]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [Finset.filter_filter]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · rintro rfl; exact ⟨(mem_filter.1 hT).2, rfl⟩

/-- **The law of a random set with a local stochastic law is local stochastic**: the pushforward
`T ↦ P(X = T)` of a probability weight along `X` is local stochastic with the same rate. -/
theorem IsLocalStochasticSet.isLocalStochastic {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) {X : Ω → Finset β} {p : ℝ} (hX : IsLocalStochasticSet w X p) :
    IsLocalStochastic (fun T ↦ ∑ ω with X ω = T, w ω) (fun _ ↦ p) where
  nonneg T := sum_nonneg fun ω _ ↦ hw0 ω
  sum_eq_one := (Finset.sum_fiberwise univ X w).trans hw1
  sum_superset_le A := by
    classical
    rw [prod_const, ← sum_filter_eq_sum_fiber w X (A ⊆ ·)]
    exact hX A

/-- A local stochastic weight on fault sets gives the identity random set a local stochastic
law. -/
theorem IsLocalStochastic.isLocalStochasticSet {α : Type*} [Fintype α] [DecidableEq α]
    {w : Finset α → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ ↦ p) :
    IsLocalStochasticSet w id p := fun A ↦ by
  simpa [prod_const] using hw.sum_superset_le A

end Pushforward

section RandomSets

variable {Ω β : Type*} [Fintype Ω] [Fintype β] [DecidableEq β]

omit [Fintype β] in
/-- **Union of random sets.** If `X` and `Y` have local stochastic laws with rates `a` and `b`
(on the same probability space, with no independence assumed), then `X ∪ Y` has a local
stochastic law with rate `√a + √b`: a set `A ⊆ X ∪ Y` splits as `B ∪ (A \ B)` with `B ⊆ X` and
`A \ B ⊆ Y`, and `P(B ⊆ X ∧ A \ B ⊆ Y) ≤ min (a^|B|) (b^|A \ B|) ≤ √a^|B| √b^|A \ B|`
(FGL, arXiv:1808.03821, §4, the combination of data and syndrome faults). -/
theorem IsLocalStochasticSet.union {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) {X Y : Ω → Finset β}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : IsLocalStochasticSet w X a)
    (hY : IsLocalStochasticSet w Y b) :
    IsLocalStochasticSet w (fun ω ↦ X ω ∪ Y ω) (Real.sqrt a + Real.sqrt b) := by
  classical
  intro A
  have hsub : (univ.filter fun ω ↦ A ⊆ X ω ∪ Y ω) ⊆ A.powerset.biUnion fun B ↦
      univ.filter fun ω ↦ B ⊆ X ω ∧ A \ B ⊆ Y ω := by
    intro ω hω
    have hA := (mem_filter.1 hω).2
    refine mem_biUnion.2 ⟨A ∩ X ω, mem_powerset.2 inter_subset_left, mem_filter.2 ⟨mem_univ _,
      inter_subset_right, fun q hq ↦ ?_⟩⟩
    obtain ⟨hqA, hqn⟩ := mem_sdiff.1 hq
    rcases mem_union.1 (hA hqA) with h | h
    · exact absurd (mem_inter.2 ⟨hqA, h⟩) hqn
    · exact h
  have hB : ∀ B ∈ A.powerset, ∑ ω with B ⊆ X ω ∧ A \ B ⊆ Y ω, w ω ≤
      Real.sqrt a ^ #B * Real.sqrt b ^ (#A - #B) := by
    intro B hB
    have hBA := mem_powerset.1 hB
    set m := ∑ ω with B ⊆ X ω ∧ A \ B ⊆ Y ω, w ω
    have hm0 : 0 ≤ m := sum_nonneg fun ω _ ↦ hw0 ω
    have h1 : m ≤ a ^ #B := le_trans (sum_le_sum_of_subset_of_nonneg
      (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2.1⟩) fun ω _ _ ↦ hw0 ω) (hX B)
    have h2 : m ≤ b ^ (#A - #B) := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2.2⟩) fun ω _ _ ↦ hw0 ω) ?_
      rw [← card_sdiff_of_subset hBA]
      exact hY _
    have hsq : m ^ 2 ≤ (Real.sqrt a ^ #B * Real.sqrt b ^ (#A - #B)) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (#B) 2, mul_comm (#A - #B) 2, pow_mul,
        pow_mul, Real.sq_sqrt ha, Real.sq_sqrt hb, sq]
      exact mul_le_mul h1 h2 hm0 (by positivity)
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) (by norm_num)).1 hsq
  calc ∑ ω with A ⊆ X ω ∪ Y ω, w ω
      ≤ ∑ ω ∈ A.powerset.biUnion (fun B ↦ univ.filter fun ω ↦ B ⊆ X ω ∧ A \ B ⊆ Y ω), w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ B ∈ A.powerset, ∑ ω with B ⊆ X ω ∧ A \ B ⊆ Y ω, w ω :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ B ∈ A.powerset, Real.sqrt a ^ #B * Real.sqrt b ^ (#A - #B) := sum_le_sum hB
    _ = (Real.sqrt a + Real.sqrt b) ^ #A := Finset.sum_pow_mul_eq_add_pow _ _ _

end RandomSets


section Neighbourhood

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- **Neighbourhoods of local stochastic faults.** Let every location `q` have a neighbourhood
`near q` of at most `V` faulty sites, and let every site lie in at most `V` neighbourhoods. If
the fault set has a local stochastic law with rate `p ≤ s ^ V`, then the set of locations whose
neighbourhood meets the fault set has a local stochastic law with rate `2 ^ V s`: a set `A` of
such locations is covered by at least `⌈|A| / V⌉` faulty sites, chosen among the at most
`2 ^ (V |A|)` subsets of the union of the neighbourhoods. -/
theorem sum_subset_nbhd_le {w : Finset κ → ℝ} {p s : ℝ} (hw : IsLocalStochastic w fun _ ↦ p)
    (near : ι → Finset κ) {V : ℕ} (hV1 : 1 ≤ V) (hnear : ∀ q, #(near q) ≤ V)
    (hback : ∀ q', #{q | q' ∈ near q} ≤ V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ V)
    (A : Finset ι) :
    ∑ Φ with A ⊆ (univ.filter fun q ↦ ∃ q' ∈ Φ, q' ∈ near q), w Φ ≤ (2 ^ V * s) ^ #A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [card_empty, pow_zero]
    refine le_trans ?_ (hw.sum_superset_le_one ∅)
    exact sum_le_sum_of_subset_of_nonneg (fun Φ _ ↦ by simp) fun Φ _ _ ↦ hw.nonneg Φ
  set N := A.biUnion near with hN
  have hNc : #N ≤ V * #A := by
    refine card_biUnion_le.trans ?_
    calc ∑ q ∈ A, #(near q) ≤ ∑ _q ∈ A, V := sum_le_sum fun q _ ↦ hnear q
      _ = V * #A := by rw [sum_const, smul_eq_mul, mul_comm]
  set u := (#A + V - 1) / V with hu
  have hdm : V * u + (#A + V - 1) % V = #A + V - 1 := Nat.div_add_mod _ _
  have hml : (#A + V - 1) % V < V := Nat.mod_lt _ (by omega)
  have hApos : 0 < #A := hA.card_pos
  have hAu : #A ≤ V * u := by omega
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, mul_zero] at hAu
      omega
    · exact h0
  have hev : ∀ Φ, A ⊆ (univ.filter fun q ↦ ∃ q' ∈ Φ, q' ∈ near q) → u - 1 < #(Φ ∩ N) := by
    intro Φ hΦ
    have hsub : A ⊆ (Φ ∩ N).biUnion fun q' ↦ {q | q' ∈ near q} := by
      intro q hq
      obtain ⟨q', hq'Φ, hq'⟩ := (mem_filter.1 (hΦ hq)).2
      exact mem_biUnion.2 ⟨q', mem_inter.2 ⟨hq'Φ, mem_biUnion.2 ⟨q, hq, hq'⟩⟩,
        mem_filter.2 ⟨mem_univ _, hq'⟩⟩
    have hcard : #A ≤ V * #(Φ ∩ N) := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ q' ∈ Φ ∩ N, #{q | q' ∈ near q} ≤ ∑ _q' ∈ Φ ∩ N, V := sum_le_sum fun q' _ ↦ hback q'
        _ = V * #(Φ ∩ N) := by rw [sum_const, smul_eq_mul, mul_comm]
    have hlt : (#A + V - 1) / V < #(Φ ∩ N) + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : (#(Φ ∩ N) + 1) * V = V * #(Φ ∩ N) + V := by ring
      omega
    omega
  have hstep : ∑ Φ with A ⊆ (univ.filter fun q ↦ ∃ q' ∈ Φ, q' ∈ near q), w Φ ≤
      ∑ Φ with u - 1 < #(Φ ∩ N), w Φ :=
    sum_le_sum_of_subset_of_nonneg (fun Φ hΦ ↦ mem_filter.2 ⟨mem_univ _, hev Φ (mem_filter.1 hΦ).2⟩)
      fun Φ _ _ ↦ hw.nonneg Φ
  refine hstep.trans ((hw.sum_card_inter_le N (u - 1) (q := p) fun _ _ ↦ le_rfl).trans ?_)
  rw [Nat.sub_add_cancel hu1]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have : N = ∅ := Finset.eq_empty_of_isEmpty N
    rw [this, card_empty, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    positivity
  have hp0 : 0 ≤ p := hw.rate_nonneg (Classical.arbitrary κ)
  have h1 : ((#N).choose u : ℝ) ≤ (2 ^ V) ^ #A := by
    rw [← pow_mul]
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hNc)
  have h2 : p ^ u ≤ s ^ #A := by
    calc p ^ u ≤ (s ^ V) ^ u := pow_le_pow_left₀ hp0 hps u
      _ = s ^ (V * u) := by rw [pow_mul]
      _ ≤ s ^ #A := pow_le_pow_of_le_one hs0 hs1 hAu
  rw [mul_pow]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

omit [Fintype κ] in
/-- The neighbourhood bound `sum_subset_nbhd_le` for a random set on a finite probability
space. -/
theorem IsLocalStochasticSet.nbhd [Finite κ] {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) {Q : Ω → Finset κ} {p s : ℝ} (hQ : IsLocalStochasticSet w Q p)
    (near : ι → Finset κ) {V : ℕ} (hV1 : 1 ≤ V) (hnear : ∀ q, #(near q) ≤ V)
    (hback : ∀ q', #{q | q' ∈ near q} ≤ V) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ V) :
    IsLocalStochasticSet w (fun ω ↦ univ.filter fun q ↦ ∃ q' ∈ Q ω, q' ∈ near q) (2 ^ V * s) := by
  intro A
  have := Fintype.ofFinite κ
  rw [sum_filter_eq_sum_fiber w Q (fun T ↦ A ⊆ univ.filter fun q ↦ ∃ q' ∈ T, q' ∈ near q)]
  exact sum_subset_nbhd_le (hQ.isLocalStochastic hw0 hw1) near hV1 hnear hback hs0 hs1 hps A

end Neighbourhood

section Peierls

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The fractional Peierls bound `SimpleGraph.prob_exists_kFracFaulty_connected_le` for a random
set with a local stochastic law. -/
theorem IsLocalStochasticSet.sum_not_sparse_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {k D d : ℕ} (hk : 1 ≤ k) (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    (hd1 : 1 ≤ d) {Φ : Ω → Finset ι} {p q : ℝ} (hΦ : IsLocalStochasticSet w Φ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ k) (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1) :
    ∑ ω with ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ k * (C ∩ Φ ω).card,
        w ω ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q) := by
  rw [sum_filter_eq_sum_fiber w Φ
    (fun T ↦ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ k * (C ∩ T).card)]
  exact G.prob_exists_kFracFaulty_connected_le hk hD hD1 hd1 (hΦ.isLocalStochastic hw0 hw1) hq0
    hpq hr

end Peierls

/-- The probability of `A ∪ B` is at most the sum of the probabilities. -/
theorem sum_union_le_of_nonneg {Ω : Type*} [DecidableEq Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω)
    (A B : Finset Ω) : ∑ ω ∈ A ∪ B, w ω ≤ ∑ ω ∈ A, w ω + ∑ ω ∈ B, w ω := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun ω _ ↦ hw0 ω)

/-- A random set whose members are carried injectively into a random set with a local stochastic
law has a local stochastic law with the same rate. -/
theorem isLocalStochasticSet_of_embedding {β β' : Type*} [Fintype β] [DecidableEq β]
    [DecidableEq β'] {W : Finset β → ℝ} {p : ℝ} (hW : IsLocalStochastic W fun _ => p)
    (X : Finset β → Finset β') (e : β' ↪ β) (hX : ∀ Φ, ∀ b ∈ X Φ, e b ∈ Φ) :
    IsLocalStochasticSet W X p := by
  intro A
  calc ∑ Φ with A ⊆ X Φ, W Φ ≤ ∑ Φ with A.map e ⊆ Φ, W Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, ?_⟩)
          fun Φ _ _ => hW.nonneg Φ
        intro b hb
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
        exact hX Φ a ((mem_filter.1 hΦ).2 ha)
    _ ≤ ∏ _b ∈ A.map e, p := hW.sum_superset_le _
    _ = p ^ #A := by rw [prod_const, card_map]

section Probability

variable {Ω β : Type*} [Fintype Ω]

/-- An event that never happens has probability zero. -/
theorem sum_filter_eq_zero_of_forall {w : Ω → ℝ} {A : Ω → Prop} [DecidablePred A]
    (h : ∀ ω, ¬ A ω) :
    ∑ ω with A ω, w ω = 0 :=
  sum_eq_zero fun ω hω ↦ absurd (mem_filter.1 hω).2 (h ω)

variable [DecidableEq β]

/-- A local stochastic law of rate `p ≥ 0` is local stochastic of every larger rate. -/
theorem IsLocalStochasticSet.mono_rate {w : Ω → ℝ} {X : Ω → Finset β} {p p' : ℝ}
    (hX : IsLocalStochasticSet w X p) (hp : 0 ≤ p) (hpp : p ≤ p') :
    IsLocalStochasticSet w X p' :=
  fun A ↦ (hX A).trans (pow_le_pow_left₀ hp hpp _)

/-- **The part of a random set lying in a block.** If a random set `Y` of `γ` has a local
stochastic law of rate `p`, so does the set of `b : β` with `e b ∈ Y`, for an embedding
`e : β ↪ γ` (for instance one of the two blocks of a disjoint union). -/
theorem IsLocalStochasticSet.comap [Fintype β] {γ : Type*} [DecidableEq γ] {w : Ω → ℝ}
    (hw0 : ∀ ω, 0 ≤ w ω) {Y : Ω → Finset γ} {p : ℝ} (hY : IsLocalStochasticSet w Y p)
    (e : β ↪ γ) : IsLocalStochasticSet w (fun ω ↦ univ.filter fun b ↦ e b ∈ Y ω) p := by
  intro A
  calc ∑ ω with A ⊆ univ.filter (fun b ↦ e b ∈ Y ω), w ω ≤ ∑ ω with A.map e ⊆ Y ω, w ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω ↦ mem_filter.2 ⟨mem_univ _, ?_⟩)
          fun ω _ _ ↦ hw0 ω
        intro c hc
        obtain ⟨b, hb, rfl⟩ := mem_map.1 hc
        exact (mem_filter.1 ((mem_filter.1 hω).2 hb)).2
    _ ≤ p ^ #(A.map e) := hY _
    _ = p ^ #A := by rw [card_map]

end Probability

section Kernel

variable {Ξ : Type*} [Fintype Ξ]

/-- A random set read off the first coordinate of `α × Ξ`, under a law `Wm a · ν a ξ` (a law of
`a` followed by a conditional law of `ξ`), has the local stochastic law of the random set under
`Wm`. -/
theorem IsLocalStochasticSet.kernel {α β : Type*} [Fintype α]
    [DecidableEq β] {Wm : α → ℝ} {ν : α → Ξ → ℝ} (hν1 : ∀ a, ∑ ξ, ν a ξ = 1)
    {X : α → Finset β} {p : ℝ} (hX : IsLocalStochasticSet Wm X p) :
    IsLocalStochasticSet (fun ω : α × Ξ ↦ Wm ω.1 * ν ω.1 ω.2) (fun ω ↦ X ω.1) p := by
  intro A
  have h : ∑ ω : α × Ξ with A ⊆ X ω.1, Wm ω.1 * ν ω.1 ω.2 = ∑ a with A ⊆ X a, Wm a := by
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · dsimp only
      rw [← mul_sum, hν1, mul_one]
    · simp
  rw [h]
  exact hX A

end Kernel

end SmallSetFlip
