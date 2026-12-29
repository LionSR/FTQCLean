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
* `SmallSetFlip.sum_cover_le` and `SmallSetFlip.IsLocalStochasticSet.spread`: a weighted
  incidence bound. With `D` possible faults per output and `r` outputs per fault, an output
  rate `s` follows from `D p ≤ s ^ r`. For symmetric degree `V`, `nbhd_two` gives rate `2 s`
  when `p ≤ s ^ V`. The earlier `nbhd` bound follows as a corollary.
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

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {X : Ω → Finset κ} {T : κ → Finset ι}
  {p a : κ → ℝ} {q : ι → ℝ}

omit [Fintype ι] in
/-- **Covering bound with heterogeneous rates.** Each input location `l` has
a share `a l` of every output site in its footprint `T l`. Shares at a site
sum to at most one. A fault at `l` costs at most its share times the desired
product bound on all its outputs. Previously exposed locations `L` are
charged separately from the sites `R` they have not covered. -/
theorem sum_cover_le (hw : ∀ ω, 0 ≤ w ω)
    (hX : ∀ L : Finset κ, ∑ ω with L ⊆ X ω, w ω ≤ ∏ l ∈ L, p l)
    (hp : ∀ l, 0 ≤ p l) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (ha : ∀ l, 0 ≤ a l) (hshare : ∀ v, ∑ l with v ∈ T l, a l ≤ 1)
    (hb : ∀ l, p l ≤ a l * ∏ i ∈ T l, q i)
    (R : Finset ι) (L : Finset κ) (hd : Disjoint R (L.biUnion T)) :
    ∑ ω with L ⊆ X ω ∧ R ⊆ (X ω).biUnion T, w ω ≤
      (∏ l ∈ L, p l) * ∏ i ∈ R, q i := by
  classical
  induction R using Finset.strongInductionOn generalizing L with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simpa using hX L
    let B := univ.filter (fun l => v ∈ T l)
    let E := fun l => univ.filter (fun ω => insert l L ⊆ X ω ∧ R \ T l ⊆ (X ω).biUnion T)
    have hs : (univ.filter fun ω => L ⊆ X ω ∧ R ⊆ (X ω).biUnion T) ⊆ B.biUnion E := by
      intro ω hω
      obtain ⟨hL, hR⟩ := (mem_filter.mp hω).2
      obtain ⟨l, hl, hvl⟩ := mem_biUnion.mp (hR hv)
      exact mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hvl⟩,
        mem_filter.mpr ⟨mem_univ _, insert_subset hl hL, sdiff_subset.trans hR⟩⟩
    let c := (∏ l ∈ L, p l) * ∏ i ∈ R, q i
    have hc : 0 ≤ c := mul_nonneg (prod_nonneg fun l _ => hp l) (prod_nonneg fun i _ => hq i)
    calc
      _ ≤ ∑ ω ∈ B.biUnion E, w ω :=
        sum_le_sum_of_subset_of_nonneg hs fun ω _ _ => hw ω
      _ ≤ ∑ l ∈ B, ∑ ω ∈ E l, w ω := sum_biUnion_le_sum_of_nonneg _ _ _ hw
      _ ≤ ∑ l ∈ B, a l * c := by
        refine sum_le_sum fun l hl => ?_
        have hvl := (mem_filter.mp hl).2
        have hn : l ∉ L := fun h => disjoint_left.mp hd hv (mem_biUnion.mpr ⟨l, h, hvl⟩)
        have hlR : R \ T l ⊂ R :=
          ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hv)).2 hvl⟩
        have hh : Disjoint (R \ T l) ((insert l L).biUnion T) := by
          rw [biUnion_insert, disjoint_union_right]
          exact ⟨disjoint_sdiff.symm, hd.mono_left sdiff_subset⟩
        refine (ih _ hlR _ hh).trans ?_
        have hp' : p l ≤ a l * ∏ i ∈ R ∩ T l, q i :=
          (hb l).trans (mul_le_mul_of_nonneg_left
            (prod_le_prod_of_subset_of_le_one₀ inter_subset_right
              (fun i _ => hq i) fun i _ _ => hq' i) (ha l))
        rw [prod_insert hn]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp' (prod_nonneg fun u _ => hp u))
          (prod_nonneg fun i _ => hq i)).trans_eq ?_
        have he : (∏ i ∈ R \ T l, q i) * ∏ i ∈ R ∩ T l, q i = ∏ i ∈ R, q i := by
          rw [← prod_union (disjoint_sdiff_inter R (T l)), sdiff_union_inter]
        unfold c
        rw [← he]
        ring
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hc (hshare v)

omit [Fintype ι] in
/-- **Sharp uniform incidence bound.** With at most `D` channels per site and
at most `r` sites per channel, a target site rate `s` only needs `D p ≤ s^r`.
For `D` identical footprints of size `r`, disjoint single-fault events of
probability `p` each attain this bound when `D p ≤ 1`. -/
theorem IsLocalStochasticSet.spread {p s : ℝ} {D r : ℕ}
    (hX : IsLocalStochasticSet w X p) (hw : ∀ ω, 0 ≤ w ω)
    (hD : 0 < D) (hT : ∀ l, #(T l) ≤ r)
    (hd : ∀ v, #{l | v ∈ T l} ≤ D) (hs : 0 ≤ s) (hs' : s ≤ 1) (h : D * p ≤ s ^ r) :
    IsLocalStochasticSet w (fun ω => (X ω).biUnion T) s := by
  intro R
  have hp (l : κ) : 0 ≤ p := by
    have h₀ := (sum_nonneg (fun ω _ => hw ω)).trans (hX {l})
    simpa using h₀
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hshare (v) : ∑ _l : κ with v ∈ T _l, (D : ℝ)⁻¹ ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hd']
    exact_mod_cast hd v
  have hb (l) : p ≤ (D : ℝ)⁻¹ * ∏ _i ∈ T l, s := by
    rw [prod_const, le_inv_mul_iff₀ hd']
    exact h.trans (pow_le_pow_of_le_one hs hs' (hT l))
  have hu := sum_cover_le hw (fun L => by rw [prod_const]; exact hX L) hp
    (fun _ => hs) (fun _ => hs') (fun _ => inv_nonneg.mpr hd'.le) hshare hb R ∅ (by simp)
  simpa using hu

omit [Fintype κ] in
/-- Under the symmetric degree bound `V` the factor `2` is sufficient,
independently of `V`. Use `IsLocalStochasticSet.spread` for the exact
asymmetric criterion and potentially smaller factors. -/
theorem IsLocalStochasticSet.nbhd_two [Finite κ] {p s : ℝ} (hX : IsLocalStochasticSet w X p)
    (hw : ∀ ω, 0 ≤ w ω) (near : ι → Finset κ) {V : ℕ}
    (hV1 : 1 ≤ V) (hnear : ∀ i, #(near i) ≤ V) (hback : ∀ l, #{i | l ∈ near i} ≤ V)
    (hs : 0 ≤ s) (hps : p ≤ s ^ V) :
    IsLocalStochasticSet w (fun ω => univ.filter fun i => ∃ l ∈ X ω, l ∈ near i) (2 * s) := by
  have := Fintype.ofFinite κ
  let N := fun l => univ.filter fun i => l ∈ near i
  by_cases hs' : 2 * s ≤ 1
  · have h : (V : ℝ) * p ≤ (2 * s) ^ V := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg V)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self (n := V)).le)
          (pow_nonneg hs _))
    have he : (fun ω => univ.filter fun i => ∃ l ∈ X ω, l ∈ near i) =
        (fun ω => (X ω).biUnion N) := by
      funext ω
      ext i
      simp [N]
    rw [he]
    exact hX.spread hw hV1 hback (fun i => by simpa [N] using hnear i) (by positivity) hs' h
  · intro R
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ω _ _ => hw ω).trans ?_
    have ht : ∑ ω, w ω ≤ 1 := by simpa using hX ∅
    exact ht.trans (one_le_pow₀ (le_of_not_ge hs'))

/-- The earlier `2^V` neighborhood bound as a consequence of the uniform
factor in `IsLocalStochasticSet.nbhd_two`. -/
theorem sum_subset_nbhd_le {w : Finset κ → ℝ} {p s : ℝ} (hw : IsLocalStochastic w fun _ ↦ p)
    (near : ι → Finset κ) {V : ℕ} (hV1 : 1 ≤ V) (hnear : ∀ q, #(near q) ≤ V)
    (hback : ∀ q', #{q | q' ∈ near q} ≤ V) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) (hps : p ≤ s ^ V)
    (A : Finset ι) :
    ∑ Φ with A ⊆ (univ.filter fun q ↦ ∃ q' ∈ Φ, q' ∈ near q), w Φ ≤ (2 ^ V * s) ^ #A := by
  have hw' : IsLocalStochasticSet w id p := IsLocalStochastic.isLocalStochasticSet hw
  refine (hw'.nbhd_two hw.nonneg near hV1 hnear hback hs0 hps A).trans ?_
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ hs0) _
  simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hV1)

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
