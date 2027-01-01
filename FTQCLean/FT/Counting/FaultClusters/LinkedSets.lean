/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterGrowth

/-!
# From stochastic noise to general channels for hierarchical proofs of thresholds

Many proofs of thresholds for local or hierarchical decoders show that a failure needs a *linked*
set of many faults: a point, or a disjoint union of two linked sets with points at distance at most
`g m`, where `m` is the size of the smaller one and `g` grows like a polynomial. For stochastic
noise one adds the probabilities of all linked sets. For coherent noise the contributions of the
fault paths have signs, and this is not possible.

* `linked_iff_irred`: **the linked sets are exactly the clusters** of `ClusterCount.lean`.
* `exists_linked_iff`: so a set contains a linked set with `n` points if and only if one of its
  clusters has `n` points. Clusters are disjoint and unique, linked sets are not.
* `expands_linked`: **the transfer.** The event that there is a linked set with `n₀` points has an
  expansion of weight `exp (N (p / p₀) ^ n₀) - 1`, with the exponent `n₀` of the stochastic bound.
* `traceDistance_corrected_le_of_linked`: so every decoder of a stabilizer code whose failures need
  a linked set of `n₀` errors corrects independent general channels, with this exponent.

The method is related to the resummation of clusters by Z. Han et al., arXiv:2609.20537, for
minimum-weight decoding. Here the clusters depend only on the faults, not on the decoder.
-/

open Finset Matrix SignedNoise ClusterBound ClusterCount ClusterChannels

namespace LinkedSets

variable {V : Type} [DecidableEq V]

/-- **Linked sets**: points, and disjoint unions of two linked sets with points at distance at most
`g m`, where `m` is the size of the smaller one. -/
inductive Linked (δ : V → V → ℕ) (g : ℕ → ℕ) : Finset V → Prop
  | single (x : V) : Linked δ g {x}
  | join {A B : Finset V} {x y : V} : Linked δ g A → Linked δ g B → Disjoint A B → x ∈ A → y ∈ B →
      δ x y ≤ g (min #A #B) → Linked δ g (A ∪ B)

variable {δ : V → V → ℕ} {g : ℕ → ℕ}

omit [DecidableEq V] in
theorem not_farRel_iff {A B : Finset V} :
    ¬ farRel δ g A B ↔ ∃ x ∈ A, ∃ y ∈ B, δ x y ≤ g (min #A #B) := by
  unfold farRel
  push Not
  rfl

/-- **The linked sets are the clusters.** -/
theorem linked_iff_irred (hδ : ∀ x y, δ x y = δ y x) (hg : Monotone g) {T : Finset V} :
    Linked δ g T ↔ Irred (farRel δ g) T := by
  have hfar := isFar_farRel hδ hg
  constructor
  · intro h
    induction h with
    | single x => exact irred_singleton x
    | join _ _ _ hx hy h ihA ihB =>
      exact irred_union hfar ihA ihB (not_farRel_iff.2 ⟨_, hx, _, hy, h⟩)
  · induction hn : #T using Nat.strong_induction_on generalizing T with
    | _ n ih =>
      intro hT
      by_cases h2 : 2 ≤ #T
      · obtain ⟨A, B, hA, hB, hd, rfl, h⟩ := exists_split hfar hT h2
        rw [card_union_of_disjoint hd] at hn
        have hA1 := card_pos.2 hA.1
        have hB1 := card_pos.2 hB.1
        obtain ⟨x, hx, y, hy, hxy⟩ := not_farRel_iff.1 h
        exact .join (ih #A (by omega) rfl hA) (ih #B (by omega) rfl hB) hd hx hy hxy
      · have h1 := card_pos.2 hT.1
        obtain ⟨x, rfl⟩ := card_eq_one.1 (by omega : #T = 1)
        exact .single x

/-- A linked set lies in a single cluster. -/
theorem Linked.subset_cluster (hg : Monotone g) {T Φ : Finset V} (h : Linked δ g T) (hT : T ⊆ Φ)
    {D : Finset (Finset V)} (hD : IsDecomp (farRel δ g) Φ D) : ∃ S ∈ D, T ⊆ S := by
  induction h with
  | single x =>
    obtain ⟨S, hS, hx⟩ := (hD.mem_iff x).1 (singleton_subset_iff.1 hT)
    exact ⟨S, hS, singleton_subset_iff.2 hx⟩
  | @join A B x y _ _ _ hx hy hxy ihA ihB =>
    obtain ⟨S, hS, hAS⟩ := ihA (subset_union_left.trans hT)
    obtain ⟨S', hS', hBS⟩ := ihB (subset_union_right.trans hT)
    refine ⟨S, hS, union_subset hAS ?_⟩
    obtain rfl | hne := eq_or_ne S S'
    · exact hBS
    · exact absurd (hD.far S hS S' hS' hne) (not_farRel_iff.2 ⟨x, hAS hx, y, hBS hy,
        hxy.trans (hg (min_le_min (card_le_card hAS) (card_le_card hBS)))⟩)

/-- **Large linked sets are large clusters.** -/
theorem exists_linked_iff (hδ : ∀ x y, δ x y = δ y x) (hg : Monotone g) {Φ : Finset V} {n : ℕ} :
    (∃ T ⊆ Φ, Linked δ g T ∧ n ≤ #T) ↔ ∃ S, n ≤ #S ∧ IsCluster (farRel δ g) Φ S := by
  constructor
  · rintro ⟨T, hT, h, hn⟩
    obtain ⟨D, hD, hi⟩ := exists_decomp (isFar_farRel hδ hg) Φ
    obtain ⟨S, hS, hTS⟩ := h.subset_cluster hg hT hD
    exact ⟨S, hn.trans (card_le_card hTS), D, hD, hi, hS⟩
  · rintro ⟨S, hn, D, hD, hi, hS⟩
    exact ⟨S, hD.subset hS, (linked_iff_irred hδ hg).2 (hi S hS), hn⟩

/-- Linked sets for a smaller distance. -/
theorem Linked.mono {δ' : V → V → ℕ} (h' : ∀ x y, δ' x y ≤ δ x y) {T : Finset V}
    (h : Linked δ g T) : Linked δ' g T := by
  induction h with
  | single x => exact .single x
  | join _ _ hd hx hy hxy ihA ihB => exact .join ihA ihB hd hx hy ((h' _ _).trans hxy)

/-- Linked sets of images come from linked sets. -/
theorem Linked.lift {X : Type} [DecidableEq X] {δ : X → X → ℕ} (loc : V → X) {T : Finset X}
    (h : Linked δ g T) {Φ : Finset V} (hT : T ⊆ Φ.image loc) :
    ∃ T' ⊆ Φ, T'.image loc = T ∧ #T' = #T ∧ Linked (fun v v' => δ (loc v) (loc v')) g T' := by
  induction h with
  | single x =>
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (singleton_subset_iff.1 hT)
    exact ⟨{v}, singleton_subset_iff.2 hv, image_singleton _ _, rfl, .single v⟩
  | @join A B x y _ _ hd hx hy hxy ihA ihB =>
    obtain ⟨A', hA', eA, cA, lA⟩ := ihA (subset_union_left.trans hT)
    obtain ⟨B', hB', eB, cB, lB⟩ := ihB (subset_union_right.trans hT)
    have hd' : Disjoint A' B' := Finset.disjoint_left.2 fun v h1 h2 =>
      Finset.disjoint_left.1 hd (eA ▸ mem_image_of_mem loc h1) (eB ▸ mem_image_of_mem loc h2)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 (eA ▸ hx)
    obtain ⟨v', hv', rfl⟩ := mem_image.1 (eB ▸ hy)
    refine ⟨A' ∪ B', union_subset hA' hB', by rw [image_union, eA, eB], ?_,
      .join lA lB hd' hv hv' (by rw [cA, cB]; exact hxy)⟩
    rw [card_union_of_disjoint hd', card_union_of_disjoint hd, cA, cB]

/-! ### The transfer -/

/-- The threshold if balls of radius `r` have at most `c (r + 1) ^ D` points and
`g s + 1 ≤ exp (a √s)`. -/
noncomputable def linkThreshold (c D a : ℕ) : ℝ := Real.exp (-(1 + 4 * a * (D + 2))) / (8 * c)

theorem linkThreshold_pos {c D a : ℕ} (hc : 0 < c) : 0 < linkThreshold c D a := by
  unfold linkThreshold; positivity

variable [Fintype V]

/-- **Large linked sets with signed weights.** The event that `Φ` contains a linked set with at
least `n₀` points has an expansion of weight `exp (N (p / p₀) ^ n₀) - 1`, where `N` is the number of
points. For local stochastic noise this is a bound for the probability, up to constants the same as
that from the sum over all linked sets. -/
theorem expands_linked (hδ : ∀ x y, δ x y = δ y x) (hg : Monotone g) {c D a : ℕ} (hc : 0 < c)
    (hball : ∀ x r, #{y | δ x y ≤ r} ≤ c * (r + 1) ^ D)
    (hga : ∀ s, (g s : ℝ) + 1 ≤ Real.exp (a * √s)) {p : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ linkThreshold c D a) (n₀ : ℕ) :
    ∃ ε ≤ Real.exp (Fintype.card V * (p / linkThreshold c D a) ^ n₀) - 1,
      Expands p Set.univ (fun Φ => ind (∃ T ⊆ Φ, Linked δ g T ∧ n₀ ≤ #T)) ε := by
  classical
  have ht := linkThreshold_pos (D := D) (a := a) hc
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hG := ClusterGrowth.growth_of_ball_of_le hδ hball hg hga
  have key : ∀ e : ℝ, e ≤ 1 + 4 * a * (D + 2) →
      4 * (2 * c) * (linkThreshold c D a * Real.exp e) ≤ 1 := by
    intro e he
    have h2 : (8 * c : ℝ) ≠ 0 := by positivity
    have h1 : Real.exp (-(1 + 4 * a * (D + 2))) * Real.exp (1 + 4 * a * (D + 2)) = 1 := by
      rw [← Real.exp_add, Real.exp_eq_one_iff]; ring
    calc _ ≤ 4 * (2 * c) * (linkThreshold c D a * Real.exp (1 + 4 * a * (D + 2))) := by gcongr
      _ = Real.exp (-(1 + 4 * a * (D + 2))) * Real.exp (1 + 4 * a * (D + 2)) *
          (8 * c / (8 * c)) := by unfold linkThreshold; ring
      _ = 1 := by rw [h1, div_self h2, mul_one]
  have hM : (0 : ℝ) ≤ a * (D + 2) := by positivity
  have hsm : SmallNear (farRel δ g) p 1 := by
    refine smallNear hG hp (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpp
      (Real.exp_nonneg _)) (by positivity)) (key _ (le_of_eq (by ring))))
  have hsum := sum_large_le hG (by linarith) hp ht hpp (key _ (by nlinarith)) n₀
  have hexp := expands_cluster (isFar_farRel hδ hg) hp hsm univ
    (univ.filter fun S : Finset V => n₀ ≤ #S)
  simp only [coe_univ, inter_univ, mem_filter, mem_univ, true_and] at hexp
  exact ⟨_, sub_le_sub_right (Real.exp_le_exp.2 hsum) 1, hexp.congr fun Φ =>
    ind_congr (exists_linked_iff hδ hg)⟩

/-- **Transfer to general channels.** Let `C` be any decoder of a stabilizer code, such that every
Pauli error that it does not correct contains a linked set with `n₀` errors. If every qubit has an
arbitrary channel at distance at most `p` from the identity, which may be coherent, the corrected
state has trace distance at most `2 (exp (n (p / p₀) ^ n₀) - 1)` to the encoded state, which may be
entangled with a reference system. The exponent `n₀` is that for stochastic noise. -/
theorem traceDistance_corrected_le_of_linked {κ J A : Type} [Fintype κ] [DecidableEq κ] [Fintype J]
    [Nonempty J] [Fintype A] [DecidableEq A] {S : StabCode V} {M : κ → Pauli V}
    (hM : S.IsGeneratedBy M) {C : (κ → F2) → Symp V F2} (hδ : ∀ x y, δ x y = δ y x)
    (hg : Monotone g) {c D a : ℕ} (hc : 0 < c) (hball : ∀ x r, #{y | δ x y ≤ r} ≤ c * (r + 1) ^ D)
    (hga : ∀ s, (g s : ℝ) + 1 ≤ Real.exp (a * √s)) {n₀ : ℕ}
    (hC : ∀ e : Symp V F2, e + C (syn M e) ∉ S.hat →
      ∃ T ⊆ Symp.support e, Linked δ g T ∧ n₀ ≤ #T) {p : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ linkThreshold c D a) {K : V → J → Matrix F2 F2 ℂ} (hK : ∀ i, IsKrausFamily (K i))
    (hKp : ∀ i, distToId (K i) ≤ p) {ψ : (V → F2) × A → ℂ} (hψ1 : star ψ ⬝ᵥ ψ = 1)
    (hψ : ∀ a, (fun x => ψ (x, a)) ∈ S.codeSpace) :
    traceDistance (vecMulVec ψ (star ψ)) (corrected M C K ψ) ≤
      2 * (Real.exp (Fintype.card V * (p / linkThreshold c D a) ^ n₀) - 1) := by
  obtain ⟨ε, hε, hexp⟩ := expands_linked hδ hg hc hball hga hp hpp n₀
  refine (traceDistance_corrected_le_of_expands hM hexp (fun Φ hΦ e he => ?_) hK hKp hψ1 hψ).trans
    (by gcongr)
  by_contra hno
  obtain ⟨T, hT, h⟩ := hC e hno
  exact hΦ ⟨T, hT.trans he, h⟩

end LinkedSets
