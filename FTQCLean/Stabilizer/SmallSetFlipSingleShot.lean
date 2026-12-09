/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SmallSetFlipNoisyClusters
import FTQCLean.FT.Decoding.MultiRound

/-!
# Single-shot decoding with the small-set-flip decoder

Fawzi, Grospellier and Leverrier show that the small-set-flip decoder of a quantum expander code
is single-shot: under local stochastic data and syndrome noise, the residual error after one
noisy round again has a local stochastic law, confined near the syndrome errors, so the rounds
can be iterated without the rate growing (FGL, arXiv:1808.03821, §4, Theorem 2;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §5, L724). This file proves that statement for the
generic decoder of `FTQCLean.Stabilizer.SmallSetFlip`, from the deterministic noisy-round result
`SmallSetFlip.exists_add_decoder_noisy_of_sparse`.

* `SmallSetFlip.IsLocalStochasticSet`: a local stochastic law for a random set, with the union
  bound `IsLocalStochasticSet.union` (rate `√a + √b`) and the neighbourhood bound
  `sum_subset_nbhd_le` (rate `2 ^ V s` when `p ≤ s ^ V`).
* `SmallSetFlip.residual_isLocalStochastic`: one noisy round. Except with the Peierls failure
  probability, the residual lies (modulo stabilizers) in the clusters touching checks with a
  syndrome error, and that region has a local stochastic law.
* `SmallSetFlip.residual_rounds_isLocalStochastic`: `T` rounds of
  `FTQC.MultiRound.residual`. The failure probability is at most `T` times the one-round bound,
  and the region left by the last round has a local stochastic law whose rate does not depend
  on `T`, because each round's residual lies near that round's syndrome errors only.

**Scope restriction (FGL single-shot, constants):** the rates are crude: the residual rate is
`2 ^ V s` with `V = ⌈d² (e D)^d⌉` and the syndrome-error rate at most `s ^ V`, far from FGL's
constants, and the decoder is the generic one of `SmallSetFlip`. Documented in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-17.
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

omit [Fintype β] in
/-- The empty random set has a local stochastic law with every nonnegative rate. -/
theorem isLocalStochasticSet_empty {w : Ω → ℝ} (hw1 : ∑ ω, w ω = 1)
    {p : ℝ} (hp : 0 ≤ p) : IsLocalStochasticSet w (fun _ ↦ (∅ : Finset β)) p := by
  classical
  intro A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [hw1]
  · have : (univ.filter fun _ : Ω ↦ A ⊆ ∅) = ∅ := by
      ext ω; simp [hA.ne_empty]
    rw [this, sum_empty]
    positivity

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

section ClusterNbhd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **cluster neighbourhood** of a qubit `q`: the qubits `q'` lying together with `q` in a
connected set of fewer than `d` qubits. -/
noncomputable def clusterNbhd (G : SimpleGraph ι) (d : ℕ) (q : ι) : Finset ι := by
  classical
  exact univ.filter fun q' ↦ ∃ C : Finset ι, q ∈ C ∧ q' ∈ C ∧ G.IsConnectedFinset C ∧ C.card < d

theorem mem_clusterNbhd {G : SimpleGraph ι} {d : ℕ} {q q' : ι} :
    q' ∈ clusterNbhd G d q ↔
      ∃ C : Finset ι, q ∈ C ∧ q' ∈ C ∧ G.IsConnectedFinset C ∧ C.card < d := by
  classical
  simp only [clusterNbhd, mem_filter, mem_univ, true_and]

theorem mem_clusterNbhd_comm {G : SimpleGraph ι} {d : ℕ} {q q' : ι} :
    q' ∈ clusterNbhd G d q ↔ q ∈ clusterNbhd G d q' := by
  simp only [mem_clusterNbhd]
  exact ⟨fun ⟨C, h1, h2, h3, h4⟩ ↦ ⟨C, h2, h1, h3, h4⟩,
    fun ⟨C, h1, h2, h3, h4⟩ ↦ ⟨C, h2, h1, h3, h4⟩⟩

theorem card_clusterNbhd_le (G : SimpleGraph ι) [DecidableRel G.Adj] {D d : ℕ}
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D) (q : ι) :
    (#(clusterNbhd G d q) : ℝ) ≤ d * d * (Real.exp 1 * D) ^ d := by
  classical
  have he1 : (1 : ℝ) ≤ Real.exp 1 * D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    nlinarith [Real.one_le_exp (zero_le_one (α := ℝ))]
  set 𝒞 : Finset (Finset ι) := univ.filter fun C ↦ q ∈ C ∧ G.IsConnectedFinset C ∧ C.card < d
  have hsub : clusterNbhd G d q ⊆ 𝒞.biUnion id := by
    intro q' hq'
    obtain ⟨C, hqC, hq'C, hC, hCd⟩ := mem_clusterNbhd.1 hq'
    exact mem_biUnion.2 ⟨C, mem_filter.2 ⟨mem_univ _, hqC, hC, hCd⟩, hq'C⟩
  have h1 : #(clusterNbhd G d q) ≤ d * #𝒞 := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ C ∈ 𝒞, #(id C) ≤ ∑ _C ∈ 𝒞, d :=
          sum_le_sum fun C hC ↦ (mem_filter.1 hC).2.2.2.le
      _ = d * #𝒞 := by rw [sum_const, smul_eq_mul, mul_comm]
  have hsub2 : 𝒞 ⊆ (range d).biUnion fun m ↦
      univ.filter fun S : Finset ι ↦ S.card = m ∧ q ∈ S ∧ G.IsConnectedFinset S := by
    intro C hC
    obtain ⟨hqC, hC, hCd⟩ := (mem_filter.1 hC).2
    exact mem_biUnion.2 ⟨C.card, mem_range.2 hCd, mem_filter.2 ⟨mem_univ _, rfl, hqC, hC⟩⟩
  have h2 : (#𝒞 : ℝ) ≤ d * (Real.exp 1 * D) ^ d := by
    have := card_le_card hsub2
    refine (Nat.cast_le.2 (this.trans card_biUnion_le)).trans ?_
    push_cast
    calc ∑ m ∈ range d,
          (#(univ.filter fun S : Finset ι ↦ S.card = m ∧ q ∈ S ∧ G.IsConnectedFinset S) : ℝ)
        ≤ ∑ _m ∈ range d, (Real.exp 1 * D) ^ d := by
          refine sum_le_sum fun m hm ↦ (G.card_connectedFinset_mem_le hD q m).trans ?_
          exact pow_le_pow_right₀ he1 ((Nat.sub_le _ _).trans (mem_range.1 hm).le)
      _ = d * (Real.exp 1 * D) ^ d := by rw [sum_const, card_range, nsmul_eq_mul]
  calc (#(clusterNbhd G d q) : ℝ) ≤ d * #𝒞 := by exact_mod_cast h1
    _ ≤ d * (d * (Real.exp 1 * D) ^ d) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = d * d * (Real.exp 1 * D) ^ d := by ring

/-- The bound `V = ⌈d² (e D)^d⌉` on the size of cluster neighbourhoods is at least `1`. -/
theorem one_le_clusterBound {D d : ℕ} (hD1 : 1 ≤ D) (hd1 : 1 ≤ d) :
    1 ≤ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ := by
  have he1 : (1 : ℝ) ≤ Real.exp 1 * D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
    nlinarith [Real.one_le_exp (zero_le_one (α := ℝ))]
  rw [Nat.one_le_ceil_iff]
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have := one_le_pow₀ (n := d) he1
  positivity

/-- Cluster neighbourhoods have at most `⌈d² (e D)^d⌉` qubits. -/
theorem card_clusterNbhd_le_ceil (G : SimpleGraph ι) [DecidableRel G.Adj] {D d : ℕ}
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D) (q : ι) :
    #(clusterNbhd G d q) ≤ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ :=
  Nat.cast_le.1 ((card_clusterNbhd_le G hD hD1 q).trans (Nat.le_ceil _))

/-- A qubit lies in at most `⌈d² (e D)^d⌉` cluster neighbourhoods. -/
theorem card_filter_mem_clusterNbhd_le (G : SimpleGraph ι) [DecidableRel G.Adj] {D d : ℕ}
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D) (q' : ι) :
    #{q | q' ∈ clusterNbhd G d q} ≤ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ := by
  have : (univ.filter fun q ↦ q' ∈ clusterNbhd G d q) = clusterNbhd G d q' := by
    ext q
    simp only [mem_filter, mem_univ, true_and]
    exact mem_clusterNbhd_comm
  rw [this]
  exact card_clusterNbhd_le_ceil G hD hD1 q'

end ClusterNbhd

section Residual

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

/-- The **residual support** after one noisy round: the qubits of the connected sets `C` with
`|C| < d` and `|C| ≤ k |C ∩ Φ|` that are acted on by a check with a syndrome error `D`
(FGL, arXiv:1808.03821, §4, Theorem 2). -/
noncomputable def residualSupport (H : Matrix ρ ι F2) (G : SimpleGraph ι) (k d : ℕ)
    (Φ : Finset ι) (D : ρ → F2) : Finset ι := by
  classical
  exact univ.filter fun q ↦ ∃ C : Finset ι, q ∈ C ∧ G.IsConnectedFinset C ∧ C.card < d ∧
    C.card ≤ k * (C ∩ Φ).card ∧ ∃ i, D i ≠ 0 ∧ ∃ q' ∈ C, H i q' ≠ 0

theorem mem_residualSupport {H : Matrix ρ ι F2} {G : SimpleGraph ι} {k d : ℕ}
    {Φ : Finset ι} {D : ρ → F2} {q : ι} :
    q ∈ residualSupport H G k d Φ D ↔ ∃ C : Finset ι, q ∈ C ∧ G.IsConnectedFinset C ∧
      C.card < d ∧ C.card ≤ k * (C ∩ Φ).card ∧ ∃ i, D i ≠ 0 ∧ ∃ q' ∈ C, H i q' ≠ 0 := by
  classical
  simp only [residualSupport, mem_filter, mem_univ, true_and]

open Classical in
/-- **Single-shot small-set-flip: the residual after one noisy round** (FGL, arXiv:1808.03821,
§4, Theorem 2; Breuckmann–Eberhardt, arXiv:2103.06309v2, §5, L724). Let the faults `Φ` have a
local stochastic law with rate `p ≤ q ^ (1 + M Δ)`, the data error `err Φ` be supported in `Φ`,
and every qubit of a check with a syndrome error `synd Φ` lie in `Φ`. Then

* except with probability at most the Peierls bound `n / (e D) (2 e D q)^d / (1 - 2 e D q)`,
  the residual `err Φ + D(H err Φ + synd Φ)` is equivalent, modulo `S`, to a vector supported in
  the residual support; and
* the residual support has a local stochastic law with rate `2 ^ V s`, whenever every qubit
  lies in at most `V` sets `near q` that contain its cluster neighbourhood and `p ≤ s ^ V`.

**Scope restriction (FGL single-shot, constants):** the rate `2 ^ V s` with `p ≤ s ^ V` is far
from FGL's constants; documented in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-17. -/
theorem residual_isLocalStochastic (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {w : Finset ι → ℝ} {p q : ℝ} (hw : IsLocalStochastic w fun _ ↦ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ (1 + M * Δ)) (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (err : Finset ι → ι → F2) (herr : ∀ Φ q, err Φ q ≠ 0 → q ∈ Φ)
    (synd : Finset ι → ρ → F2) (hsynd : ∀ Φ i, synd Φ i ≠ 0 → ∀ q, H i q ≠ 0 → q ∈ Φ)
    (near : ι → Finset ι)
    (hnear : ∀ q q' C, q ∈ C → q' ∈ C → G.IsConnectedFinset C → C.card < d → q' ∈ near q)
    {V : ℕ} (hV1 : 1 ≤ V) (hVn : ∀ q, #(near q) ≤ V) (hVb : ∀ q', #{q | q' ∈ near q} ≤ V)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ V) :
    ∑ Φ with ¬ ∃ x ∈ S, ∀ q, (err Φ + decoder H 𝓕 (H *ᵥ err Φ + synd Φ) + x) q ≠ 0 →
        q ∈ residualSupport H G (1 + M * Δ) d Φ (synd Φ), w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q) ∧
    IsLocalStochastic (fun T ↦ ∑ Φ with residualSupport H G (1 + M * Δ) d Φ (synd Φ) = T, w Φ)
      (fun _ ↦ 2 ^ V * s) := by
  classical
  refine ⟨le_trans ?_ (sum_decoder_noisy_fail_le H 𝓕 S G hcheck hflip hM hcol hrob hdist hdW
    hd1 hD hD1 hw hq0 hpq hr err herr synd hsynd), ?_⟩
  · refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ ↦ ?_) fun Φ _ _ ↦ hw.nonneg Φ
    refine mem_filter.2 ⟨mem_univ _, fun ⟨x, hx, hres⟩ ↦ ?_⟩
    exact (mem_filter.1 hΦ).2 ⟨x, hx, fun q hq ↦ mem_residualSupport.2 (hres q hq)⟩
  · refine IsLocalStochasticSet.isLocalStochastic hw.nonneg hw.sum_eq_one fun A ↦ le_trans ?_
      (sum_subset_nbhd_le hw near hV1 hVn hVb hs0 hs1 hps A)
    refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ ↦ ?_) fun Φ _ _ ↦ hw.nonneg Φ
    refine mem_filter.2 ⟨mem_univ _, fun q hq ↦ ?_⟩
    obtain ⟨C, hqC, hC, hCd, -, i, hi, q', hq'C, hiq'⟩ :=
      mem_residualSupport.1 ((mem_filter.1 hΦ).2 hq)
    exact mem_filter.2 ⟨mem_univ _, q', hsynd Φ i hi q' hiq', hnear q q' C hqC hq'C hC hCd⟩

open Classical in
/-- `residual_isLocalStochastic` with the cluster neighbourhoods, which have at most
`V = ⌈d² (e D)^d⌉` qubits. -/
theorem residual_isLocalStochastic_clusterNbhd (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {w : Finset ι → ℝ} {p q : ℝ} (hw : IsLocalStochastic w fun _ ↦ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ (1 + M * Δ)) (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1)
    (err : Finset ι → ι → F2) (herr : ∀ Φ q, err Φ q ≠ 0 → q ∈ Φ)
    (synd : Finset ι → ρ → F2) (hsynd : ∀ Φ i, synd Φ i ≠ 0 → ∀ q, H i q ≠ 0 → q ∈ Φ)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hps : p ≤ s ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊) :
    ∑ Φ with ¬ ∃ x ∈ S, ∀ q, (err Φ + decoder H 𝓕 (H *ᵥ err Φ + synd Φ) + x) q ≠ 0 →
        q ∈ residualSupport H G (1 + M * Δ) d Φ (synd Φ), w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q) ∧
    IsLocalStochastic (fun T ↦ ∑ Φ with residualSupport H G (1 + M * Δ) d Φ (synd Φ) = T, w Φ)
      (fun _ ↦ 2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) := by
  exact residual_isLocalStochastic H 𝓕 S G hcheck hflip hM hcol hrob hdist hdW hd1 hD hD1 hw
    hq0 hpq hr err herr synd hsynd (clusterNbhd G d)
    (fun q q' C hq hq' hC hCd ↦ mem_clusterNbhd.2 ⟨C, hq, hq', hC, hCd⟩)
    (one_le_clusterBound hD1 hd1) (card_clusterNbhd_le_ceil G hD hD1)
    (card_filter_mem_clusterNbhd_le G hD hD1) hs0 hs1 hps

end Residual

section Rounds

variable {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]

open Classical in
/-- The fractional Peierls bound `SimpleGraph.prob_exists_fracFaulty_connected_le` for a random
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
  exact G.prob_exists_fracFaulty_connected_le hk hD hD1 hd1 (hΦ.isLocalStochastic hw0 hw1) hq0
    hpq hr

/-- The qubits acted on by a check whose syndrome bit is flipped by `u`. -/
noncomputable def syndQubits (H : Matrix ρ ι F2) (u : ρ → F2) : Finset ι := by
  classical
  exact univ.filter fun q ↦ ∃ i, u i ≠ 0 ∧ H i q ≠ 0

omit [DecidableEq ι] in
theorem mem_syndQubits {H : Matrix ρ ι F2} {u : ρ → F2} {q : ι} :
    q ∈ syndQubits H u ↔ ∃ i, u i ≠ 0 ∧ H i q ≠ 0 := by
  classical
  simp only [syndQubits, mem_filter, mem_univ, true_and]

/-- The qubits whose cluster neighbourhood meets `syndQubits H u`; by
`residualSupport_subset_syndNbhd` it contains the residual support of every round. -/
noncomputable def syndNbhd (H : Matrix ρ ι F2) (G : SimpleGraph ι) (d : ℕ) (u : ρ → F2) :
    Finset ι := by
  classical
  exact univ.filter fun q ↦ ∃ q' ∈ syndQubits H u, q' ∈ clusterNbhd G d q

theorem mem_syndNbhd {H : Matrix ρ ι F2} {G : SimpleGraph ι} {d : ℕ} {u : ρ → F2} {q : ι} :
    q ∈ syndNbhd H G d u ↔ ∃ q' ∈ syndQubits H u, q' ∈ clusterNbhd G d q := by
  classical
  simp only [syndNbhd, mem_filter, mem_univ, true_and]

theorem residualSupport_subset_syndNbhd {H : Matrix ρ ι F2} {G : SimpleGraph ι} {k d : ℕ}
    {Φ : Finset ι} {u : ρ → F2} : residualSupport H G k d Φ u ⊆ syndNbhd H G d u := by
  intro q hq
  obtain ⟨C, hqC, hC, hCd, -, i, hi, q', hq'C, hiq'⟩ := mem_residualSupport.1 hq
  exact mem_syndNbhd.2 ⟨q', mem_syndQubits.2 ⟨i, hi, hiq'⟩,
    mem_clusterNbhd.2 ⟨C, hqC, hq'C, hC, hCd⟩⟩

/-- The region left by the previous round: empty before the first round, and after round `r`
the neighbourhood of the qubits of the checks with a syndrome error in round `r`. -/
noncomputable def prevNbhd (H : Matrix ρ ι F2) (G : SimpleGraph ι) (d : ℕ) (u : ℕ → ρ → F2) :
    ℕ → Finset ι
  | 0 => ∅
  | r + 1 => syndNbhd H G d (u r)

/-- The faults that round `r` must handle: the region left by the previous round, the new data
faults `F r`, and the qubits of the checks with a syndrome error in round `r`. -/
noncomputable def roundFaults (H : Matrix ρ ι F2) (G : SimpleGraph ι) (d : ℕ)
    (F : ℕ → Finset ι) (u : ℕ → ρ → F2) (r : ℕ) : Finset ι :=
  prevNbhd H G d u r ∪ F r ∪ syndQubits H (u r)

/-- **One round, deterministically.** If the incoming error `X` is equivalent modulo `S` to a
vector supported in `P ⊆ Φ`, the new data error `E` is supported in `Φ`, the syndrome-error
qubits lie in `Φ`, and `Φ` is sparse, then after one decoding round with syndrome error `u` the
residual is equivalent modulo `S` to a vector supported in `syndNbhd H G d u`. -/
theorem exists_round_step (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) {c W M Δ d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1) (Φ : Finset ι)
    (hΦ : ¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ (1 + M * Δ) * (C ∩ Φ).card)
    {P : Finset ι} (hP : P ⊆ Φ) (X E : ι → F2) (u : ρ → F2)
    (hX : ∃ x ∈ S, ∀ q, (X + x) q ≠ 0 → q ∈ P) (hE : ∀ q, E q ≠ 0 → q ∈ Φ)
    (hu : syndQubits H u ⊆ Φ) :
    ∃ x ∈ S, ∀ q, (X + E + decoder H 𝓕 (H *ᵥ (X + E) + u) + x) q ≠ 0 →
      q ∈ syndNbhd H G d u := by
  classical
  obtain ⟨x, hx, hXP⟩ := hX
  set y := X + x with hy
  have hHy : H *ᵥ (X + E) = H *ᵥ (y + E) := by
    rw [hy, add_right_comm, mulVec_add H (X + E) x, hS x hx, add_zero]
  have he : ∀ q, (y + E) q ≠ 0 → q ∈ Φ := by
    intro q hq
    by_cases hyq : y q = 0
    · rw [Pi.add_apply, hyq, zero_add] at hq
      exact hE q hq
    · exact hP (hXP q hyq)
  obtain ⟨x'', hx'', hres⟩ := exists_add_decoder_noisy_of_sparse H 𝓕 S G hcheck hflip hM hcol
    hrob hdist hdW Φ (univ.filter fun i ↦ u i ≠ 0)
    (fun i hi q hiq ↦ hu (mem_syndQubits.2 ⟨i, (mem_filter.1 hi).2, hiq⟩)) hΦ (y + E) he u
    (fun i hi ↦ mem_filter.2 ⟨mem_univ _, hi⟩)
  refine ⟨x + x'', S.add_mem hx hx'', fun q hq ↦ ?_⟩
  have heq : X + E + decoder H 𝓕 (H *ᵥ (X + E) + u) + (x + x'') =
      y + E + decoder H 𝓕 (H *ᵥ (y + E) + u) + x'' := by
    rw [hHy, hy]; abel
  rw [heq] at hq
  obtain ⟨C, hqC, hC, hCd, -, i, hi, q', hq'C, hiq'⟩ := hres q hq
  exact mem_syndNbhd.2 ⟨q', mem_syndQubits.2 ⟨i, (mem_filter.1 hi).2, hiq'⟩,
    mem_clusterNbhd.2 ⟨C, hqC, hq'C, hC, hCd⟩⟩

/-- The syndrome map `x ↦ H x` as an additive map. -/
abbrev syndMap (H : Matrix ρ ι F2) : (ι → F2) →+ (ρ → F2) := H.mulVecLin.toAddMonoidHom

/-- **Many rounds, deterministically** (FGL, arXiv:1808.03821, §4, the iteration of
Theorem 2). If the fault set of every round before `T` is sparse, then the residual of
`FTQC.MultiRound.residual` after `T` rounds is equivalent modulo `S` to a vector supported in
the region left by round `T - 1`. -/
theorem exists_residual_mem_of_sparse (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) {c W M Δ d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1)
    (E : ℕ → ι → F2) (u : ℕ → ρ → F2) (F : ℕ → Finset ι) (hE : ∀ r q, E r q ≠ 0 → q ∈ F r)
    (T : ℕ) (hsp : ∀ r < T, ¬ ∃ C : Finset ι, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      C.card ≤ (1 + M * Δ) * (C ∩ roundFaults H G d F u r).card) :
    ∃ x ∈ S, ∀ q, (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u 0 T + x) q ≠ 0 →
      q ∈ prevNbhd H G d u T := by
  induction T with
  | zero => exact ⟨0, S.zero_mem, fun q hq ↦ absurd (by rfl) hq⟩
  | succ T ih =>
    have hX := ih fun r hr ↦ hsp r (by omega)
    have hstep := exists_round_step H 𝓕 S G hcheck hflip hM hcol hrob hdist hS hdW
      (roundFaults H G d F u T) (hsp T (by omega))
      (P := prevNbhd H G d u T) (fun q hq ↦ mem_union_left _ (mem_union_left _ hq))
      (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) E u 0 T) (E T) (u T) hX
      (fun q hq ↦ mem_union_left _ (mem_union_right _ (hE T q hq)))
      (fun q hq ↦ mem_union_right _ hq)
    exact hstep

open Classical in
/-- **Single-shot small-set-flip over many rounds** (FGL, arXiv:1808.03821, §4, Theorem 2 and
its iteration; Breuckmann–Eberhardt, arXiv:2103.06309v2, §5, L724). Let the data faults `F r`
and the syndrome-error qubits of every round have local stochastic laws with rates `pd` and
`ps ≤ s ^ V`, `V = ⌈d² (e D)^d⌉`, with no independence between rounds assumed, and let
`√(√(2^V s) + √pd) + √ps ≤ q ^ (1 + M Δ)`. Then after `T` rounds,

* except with probability at most `T` times the Peierls bound, the residual is equivalent modulo
  `S` to a vector supported in the region left by the last round; and
* that region has a local stochastic law with rate `2 ^ V s`, independent of `T`.

**Scope restriction (FGL single-shot, constants):** see `residual_isLocalStochastic`; documented
in `docs/paper-gaps/breuckmann_eberhardt_errata.tex`, BE-17. -/
theorem residual_rounds_isLocalStochastic (H : Matrix ρ ι F2)
    (𝓕 : Finset (ι → F2)) (S : Submodule F2 (ι → F2)) (G : SimpleGraph ι) [DecidableRel G.Adj]
    {c W M Δ D d : ℕ}
    (hcheck : ∀ i q q', q ≠ q' → H i q ≠ 0 → H i q' ≠ 0 → G.Adj q q')
    (hflip : ∀ F ∈ 𝓕, ∀ q q', q ≠ q' → F q ≠ 0 → F q' ≠ 0 → G.Adj q q')
    (hM : ∀ F ∈ 𝓕, hammingNorm F ≤ M)
    (hcol : ∀ q, hammingNorm (fun i ↦ H i q) ≤ Δ)
    (hrob : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε ≠ 0 →
      ∃ F ∈ 𝓕, F ≠ 0 ∧ hammingNorm F + c * hammingNorm (H *ᵥ (ε + F)) ≤
        c * hammingNorm (H *ᵥ ε))
    (hdist : ∀ ε : ι → F2, hammingNorm ε ≤ W → H *ᵥ ε = 0 → ε ∈ S)
    (hS : ∀ x ∈ S, H *ᵥ x = 0) (hdW : d ≤ W + 1) (hd1 : 1 ≤ d)
    (hD : ∀ v, (G.neighborFinset v).card ≤ D) (hD1 : 1 ≤ D)
    {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (E : Ω → ℕ → ι → F2) (u : Ω → ℕ → ρ → F2) (F : Ω → ℕ → Finset ι)
    (hE : ∀ ω r q, E ω r q ≠ 0 → q ∈ F ω r) {pd ps s q : ℝ} (hpd : 0 ≤ pd) (hps0 : 0 ≤ ps)
    (hF : ∀ r, IsLocalStochasticSet w (fun ω ↦ F ω r) pd)
    (hQ : ∀ r, IsLocalStochasticSet w (fun ω ↦ syndQubits H (u ω r)) ps)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : ps ≤ s ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊)
    (hq0 : 0 ≤ q)
    (hpq : Real.sqrt (Real.sqrt (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) +
      Real.sqrt pd) + Real.sqrt ps ≤ q ^ (1 + M * Δ))
    (hr : 2 * Real.exp 1 * (D : ℝ) * q < 1) (T : ℕ) :
    ∑ ω with ¬ ∃ x ∈ S, ∀ q,
        (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E ω) (u ω) 0 T + x) q ≠ 0 →
          q ∈ prevNbhd H G d (u ω) T, w ω ≤
      T * ((Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (D : ℝ) * q)) ∧
    IsLocalStochasticSet w (fun ω ↦ prevNbhd H G d (u ω) T)
      (2 ^ ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ * s) := by
  set V := ⌈(d : ℝ) * d * (Real.exp 1 * D) ^ d⌉₊ with hV
  have ha0 : 0 ≤ (2 : ℝ) ^ V * s := by positivity
  -- the law of the neighbourhood of the syndrome faults of every round
  have hN : ∀ r, IsLocalStochasticSet w (fun ω ↦ prevNbhd H G d (u ω) r) (2 ^ V * s) := by
    intro r
    cases r with
    | zero => exact isLocalStochasticSet_empty hw1 ha0
    | succ r =>
      have hfun : (fun ω ↦ prevNbhd H G d (u ω) (r + 1)) =
          fun ω ↦ univ.filter fun q ↦ ∃ q' ∈ syndQubits H (u ω r), q' ∈ clusterNbhd G d q :=
        funext fun ω ↦ Finset.ext fun q ↦ by
          simp only [prevNbhd, mem_syndNbhd, mem_filter, mem_univ, true_and]
      rw [hfun]
      exact (hQ r).nbhd hw0 hw1 (clusterNbhd G d) (one_le_clusterBound hD1 hd1)
        (card_clusterNbhd_le_ceil G hD hD1) (card_filter_mem_clusterNbhd_le G hD hD1) hs0 hs1 hps
  refine ⟨?_, hN T⟩
  set ε := (Fintype.card ι : ℝ) / (Real.exp 1 * (D : ℝ)) * (2 * Real.exp 1 * (D : ℝ) * q) ^ d /
    (1 - 2 * Real.exp 1 * (D : ℝ) * q) with hε
  set bad : ℕ → Finset Ω := fun r ↦ univ.filter fun ω ↦ ∃ C : Finset ι, d ≤ C.card ∧
    G.IsConnectedFinset C ∧ C.card ≤ (1 + M * Δ) * (C ∩ roundFaults H G d (F ω) (u ω) r).card
  have hbad : ∀ r, ∑ ω ∈ bad r, w ω ≤ ε := by
    intro r
    have hΦ : IsLocalStochasticSet w (fun ω ↦ roundFaults H G d (F ω) (u ω) r)
        (Real.sqrt (Real.sqrt (2 ^ V * s) + Real.sqrt pd) + Real.sqrt ps) :=
      ((hN r).union hw0 ha0 hpd (hF r)).union hw0 (by positivity) hps0 (hQ r)
    exact hΦ.sum_not_sparse_le hw0 hw1 G (by omega) hD hD1 hd1 hq0 hpq hr
  have hsub : (univ.filter fun ω ↦ ¬ ∃ x ∈ S, ∀ q,
      (FTQC.MultiRound.residual (syndMap H) (decoder H 𝓕) (E ω) (u ω) 0 T + x) q ≠ 0 →
        q ∈ prevNbhd H G d (u ω) T) ⊆ (range T).biUnion bad := by
    intro ω hω
    by_contra hn
    refine (mem_filter.1 hω).2 (exists_residual_mem_of_sparse H 𝓕 S G hcheck hflip hM hcol hrob
      hdist hS hdW (E ω) (u ω) (F ω) (hE ω) T fun r hr hC ↦ hn ?_)
    exact mem_biUnion.2 ⟨r, mem_range.2 hr, mem_filter.2 ⟨mem_univ _, hC⟩⟩
  calc _ ≤ ∑ ω ∈ (range T).biUnion bad, w ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦ hw0 ω
    _ ≤ ∑ r ∈ range T, ∑ ω ∈ bad r, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw0
    _ ≤ ∑ _r ∈ range T, ε := sum_le_sum fun r _ ↦ hbad r
    _ = T * ε := by rw [sum_const, card_range, nsmul_eq_mul]

end Rounds

end SmallSetFlip
