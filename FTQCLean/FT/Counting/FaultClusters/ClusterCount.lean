/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.FaultClusters.ClusterBound

/-!
# The number of clusters on graphs of polynomial growth

Two sets of points are far from each other if their distance is larger than `g s`, where `s` is the
size of the smaller one (`farRel`). Clusters are defined in `ClusterBound.lean`.

* `Tree x S w`: the set `S` is the vertex set of a tree with root `x`, and `w` is the product of the
  weights `ω u v` of its edges. `Tree.reroot`: every vertex may be the root.
* `exists_tree`: a cluster is the vertex set of a tree with weight at least `exp (-M #S)`, if
  `ω u v ≥ exp (-M √s / 2)` for points of distance at most `g s`. The tree follows the merging of
  smaller clusters into larger ones.
* `sum_treeSum_le`: if `∑ v, ω u v ≤ B`, the trees with root `x` have total weight at most `2 z`,
  where every vertex counts `z`, `4 B z ≤ 1`.
* `smallNear`, `sum_large_le`: **for small `p` the condition of the union bound holds, and the large
  clusters have small weight.**
-/

open Finset ClusterBound

namespace ClusterCount

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sets are farther apart than `g s`, `s` the size of the smaller one. -/
def farRel (δ : V → V → ℕ) (g : ℕ → ℕ) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, g (min #S #T) < δ x y

omit [Fintype V] [DecidableEq V] in
theorem isFar_farRel {δ : V → V → ℕ} {g : ℕ → ℕ} (hδ : ∀ x y, δ x y = δ y x) (hg : Monotone g) :
    IsFar (farRel δ g) where
  symm h x hx y hy := by rw [min_comm, hδ]; exact h y hy x hx
  mono hS h x hx y hy :=
    lt_of_le_of_lt (hg (min_le_min_right _ (card_le_card hS))) (h x (hS hx) y hy)

/-! ### Trees -/

variable {ω : V → V → ℝ}

/-- Trees with a root and a weight. -/
inductive Tree (ω : V → V → ℝ) : V → Finset V → ℝ → Prop
  | single (x : V) : Tree ω x {x} 1
  | join {x y : V} {A B : Finset V} {u v : ℝ} : Tree ω x A u → Tree ω y B v → Disjoint A B →
      Tree ω x (A ∪ B) (u * v * ω x y)

omit [Fintype V] in
theorem Tree.root_mem {x : V} {S : Finset V} {w : ℝ} (h : Tree ω x S w) : x ∈ S := by
  induction h with
  | single x => exact mem_singleton_self x
  | join _ _ _ ih _ => exact mem_union_left _ ih

omit [Fintype V] in
/-- A tree may be attached at every vertex. -/
theorem Tree.attach {y : V} {B : Finset V} {v : ℝ} (h : Tree ω y B v) :
    ∀ {z x : V} {A : Finset V} {u : ℝ}, z ∈ B → Tree ω x A u → Disjoint B A →
      Tree ω y (B ∪ A) (v * u * ω z x) := by
  induction h with
  | single y =>
    intro z x A u hz hA hd
    rw [mem_singleton.1 hz]
    exact .join (.single y) hA hd
  | @join y y₂ B₁ B₂ v₁ v₂ h1 h2 hB ih1 ih2 =>
    intro z x A u hz hA hd
    obtain ⟨hd1, hd2⟩ := Finset.disjoint_union_left.1 hd
    rcases mem_union.1 hz with hz | hz
    · have h3 := (ih1 hz hA hd1).join h2 (Finset.disjoint_union_left.2 ⟨hB, hd2.symm⟩)
      rw [union_right_comm] at h3
      convert h3 using 1; ring
    · have h3 := h1.join (ih2 hz hA hd2) (Finset.disjoint_union_right.2 ⟨hB, hd1⟩)
      rw [← union_assoc] at h3
      convert h3 using 1; ring

omit [Fintype V] in
/-- **Every vertex may be the root.** -/
theorem Tree.reroot (hω : ∀ x y, ω x y = ω y x) {x : V} {S : Finset V} {w : ℝ}
    (h : Tree ω x S w) : ∀ y ∈ S, Tree ω y S w := by
  induction h with
  | single x => intro y hy; rw [mem_singleton.1 hy]; exact .single x
  | @join x y A B u v h1 h2 hd ih1 ih2 =>
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · exact (ih1 z hz).attach h1.root_mem h2 hd
    · have h3 := (ih2 z hz).attach h2.root_mem h1 hd.symm
      rw [union_comm, hω y x] at h3
      convert h3 using 1; ring

/-! ### Clusters have trees -/

omit [Fintype V] in
/-- The union of two sets that cannot be decomposed and are not far from each other. -/
theorem irred_union {c : Finset V → Finset V → Prop} (hc : IsFar c) {A B : Finset V}
    (hA : Irred c A) (hB : Irred c B) (h : ¬ c A B) : Irred c (A ∪ B) := by
  refine ⟨hA.1.mono subset_union_left, fun D hD => ?_⟩
  have key : ∀ {A : Finset V}, Irred c A → ∀ {Φ : Finset V}, IsDecomp c Φ D → A ⊆ Φ →
      ∃ P ∈ D, A ⊆ P := by
    intro A hA Φ hD hAΦ
    have h1 : IsDecomp c A ((D.image fun T => A ∩ T).filter Finset.Nonempty) := by
      refine ⟨fun E hE => (mem_filter.1 hE).2, fun l => ?_, fun E hE F hF hne => ?_,
        fun E hE F hF hne => ?_⟩
      · constructor
        · intro hl
          obtain ⟨T, hT, hl'⟩ := (hD.mem_iff l).1 (hAΦ hl)
          have hl2 := mem_inter.2 ⟨hl, hl'⟩
          exact ⟨A ∩ T, mem_filter.2 ⟨mem_image_of_mem _ hT, l, hl2⟩, hl2⟩
        · rintro ⟨E, hE, hl⟩
          obtain ⟨T, -, rfl⟩ := mem_image.1 (mem_filter.1 hE).1
          exact (mem_inter.1 hl).1
      all_goals
        obtain ⟨T, hT, rfl⟩ := mem_image.1 (mem_filter.1 hE).1
        obtain ⟨T', hT', rfl⟩ := mem_image.1 (mem_filter.1 hF).1
        have hTT : T ≠ T' := fun h => hne (by rw [h])
      · exact (hD.disj T hT T' hT' hTT).mono inter_subset_right inter_subset_right
      · exact hc.symm (hc.mono inter_subset_right (hc.symm (hc.mono inter_subset_right
          (hD.far T hT T' hT' hTT))))
    have h3 : A ∈ (D.image fun T => A ∩ T).filter Finset.Nonempty := by
      rw [hA.2 _ h1]; exact mem_singleton_self A
    obtain ⟨T, hT, h4⟩ := mem_image.1 (mem_filter.1 h3).1
    exact ⟨T, hT, inter_eq_left.1 h4⟩
  obtain ⟨P, hP, hAP⟩ := key hA hD subset_union_left
  obtain ⟨Q, hQ, hBQ⟩ := key hB hD subset_union_right
  have hPQ : P = Q := by
    by_contra hne
    exact h (hc.mono hAP (hc.symm (hc.mono hBQ (hc.symm (hD.far P hP Q hQ hne)))))
  subst hPQ
  have hPe : P = A ∪ B := Subset.antisymm (hD.subset hP) (union_subset hAP hBQ)
  refine eq_singleton_iff_unique_mem.2 ⟨hPe ▸ hP, fun T hT => ?_⟩
  by_contra hne
  obtain ⟨l, hl⟩ := hD.nonempty T hT
  exact Finset.disjoint_left.1 (hD.disj T hT P hP (hPe ▸ hne)) hl (hPe ▸ hD.subset hT hl)

omit [Fintype V] [DecidableEq V] in
theorem irred_singleton {c : Finset V → Finset V → Prop} (x : V) : Irred c {x} := by
  classical
  refine ⟨singleton_nonempty x, fun D hD => ?_⟩
  have h : ∀ T ∈ D, T = {x} := fun T hT =>
    ((hD.nonempty T hT).subset_singleton_iff).1 (hD.subset hT)
  obtain ⟨T, hT, -⟩ := (hD.mem_iff x).1 (mem_singleton_self x)
  exact eq_singleton_iff_unique_mem.2 ⟨h T hT ▸ hT, h⟩

omit [Fintype V] in
/-- **A cluster with at least two points comes from two smaller ones that are not far from each
other.** -/
theorem exists_split {c : Finset V → Finset V → Prop} (hc : IsFar c) {S : Finset V}
    (hS : Irred c S) (h2 : 2 ≤ #S) : ∃ A B, Irred c A ∧ Irred c B ∧ Disjoint A B ∧ A ∪ B = S ∧
      ¬ c A B := by
  classical
  obtain ⟨x, hx⟩ := hS.1
  -- the largest smaller cluster
  obtain ⟨A, hA, hmax⟩ := exists_max_image (S.ssubsets.filter fun A => Irred c A) card
    ⟨{x}, mem_filter.2 ⟨mem_ssubsets.2 ⟨singleton_subset_iff.2 hx, fun h => by
      have := card_le_card h; rw [card_singleton] at this; omega⟩, irred_singleton x⟩⟩
  obtain ⟨hAS, hAi⟩ := mem_filter.1 hA
  have hAS := mem_ssubsets.1 hAS
  have hno : ¬ IsCluster c S A := by
    rintro ⟨D, hD, -, hAD⟩
    rw [hS.2 D hD] at hAD
    exact hAS.ne (mem_singleton.1 hAD)
  rw [isCluster_iff hc] at hno
  push Not at hno
  obtain ⟨B, ⟨D, hD, hi, hBD⟩, hAB⟩ := hno hAS.subset hAi
  have hBS : B ⊆ S \ A := hD.subset hBD
  have hdis : Disjoint A B := Finset.disjoint_left.2 fun l hl hl' => (mem_sdiff.1 (hBS hl')).2 hl
  refine ⟨A, B, hAi, hi B hBD, hdis, ?_, hAB⟩
  have hsub : A ∪ B ⊆ S := union_subset hAS.subset (hBS.trans sdiff_subset)
  by_contra hne
  have h3 := hmax (A ∪ B) (mem_filter.2 ⟨mem_ssubsets.2 (hsub.ssubset_of_ne hne),
    irred_union hc hAi (hi B hBD) hAB⟩)
  rw [card_union_of_disjoint hdis] at h3
  have := card_pos.2 (hi B hBD).1
  omega

theorem sqrt_add_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : √(a + b) + √b / 2 ≤ √a + √b := by
  have ha : 0 ≤ a := hb.trans hab
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 := Real.sqrt_le_sqrt hab
  have h4 := Real.sqrt_nonneg b
  have h5 : √(a + b) ≤ √a + √b / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

omit [Fintype V] in
/-- **Every cluster has a tree of large weight.** -/
theorem exists_tree {δ : V → V → ℕ} {g : ℕ → ℕ} (hδ : ∀ x y, δ x y = δ y x) (hg : Monotone g)
    (hω : ∀ x y, ω x y = ω y x) {M : ℝ} (hM : 0 ≤ M)
    (hω1 : ∀ s x y, δ x y ≤ g s → Real.exp (-(M * √s / 2)) ≤ ω x y) (n : ℕ) :
    ∀ S : Finset V, #S = n → Irred (farRel δ g) S → ∀ x ∈ S,
      ∃ w, Tree ω x S w ∧ Real.exp (-(M * (n - √n))) ≤ w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hS x hx
    rcases Nat.lt_or_ge (#S) 2 with h2 | h2
    · have h1 : #S = 1 := by have := card_pos.2 ⟨x, hx⟩; omega
      obtain ⟨y, rfl⟩ := card_eq_one.1 h1
      rw [mem_singleton.1 hx]
      refine ⟨1, .single y, ?_⟩
      rw [← hn, card_singleton]
      simp
    · obtain ⟨A, B, hA, hB, hd, rfl, hAB⟩ := exists_split (isFar_farRel hδ hg) hS h2
      unfold farRel at hAB
      push Not at hAB
      obtain ⟨a, ha, b, hb, hab⟩ := hAB
      rw [card_union_of_disjoint hd] at hn
      have hA0 := card_pos.2 hA.1
      have hB0 := card_pos.2 hB.1
      obtain ⟨u, hu, hu1⟩ := ih _ (by omega) A rfl hA a ha
      obtain ⟨v, hv, hv1⟩ := ih _ (by omega) B rfl hB b hb
      refine ⟨_, (hu.join hv hd).reroot hω x hx, ?_⟩
      have h3 := hω1 _ a b hab
      have h4 : √((n : ℕ) : ℝ) + √((min #A #B : ℕ) : ℝ) / 2 ≤ √(#A : ℝ) + √(#B : ℝ) := by
        rw [← hn, Nat.cast_add]
        rcases le_total (#B) (#A) with h | h
        · rw [min_eq_right h]
          exact sqrt_add_le (Nat.cast_nonneg _) (by exact_mod_cast h)
        · rw [min_eq_left h, add_comm (#A : ℝ), add_comm √(#A : ℝ)]
          exact sqrt_add_le (Nat.cast_nonneg _) (by exact_mod_cast h)
      calc Real.exp (-(M * (n - √n)))
          ≤ Real.exp (-(M * (#A - √(#A : ℝ))) + -(M * (#B - √(#B : ℝ))) +
              -(M * √((min #A #B : ℕ) : ℝ) / 2)) := by
            refine Real.exp_le_exp.2 ?_
            have h5 : (n : ℝ) = #A + #B := by rw [← hn, Nat.cast_add]
            have h6 := mul_le_mul_of_nonneg_left h4 hM
            rw [h5] at h6 ⊢
            linarith
        _ = Real.exp (-(M * (#A - √(#A : ℝ)))) * Real.exp (-(M * (#B - √(#B : ℝ)))) *
              Real.exp (-(M * √((min #A #B : ℕ) : ℝ) / 2)) := by
            rw [Real.exp_add, Real.exp_add]
        _ ≤ u * v * ω a b := by
            have hu0 : 0 ≤ u := (Real.exp_nonneg _).trans hu1
            have hv0 : 0 ≤ v := (Real.exp_nonneg _).trans hv1
            exact mul_le_mul (mul_le_mul hu1 hv1 (Real.exp_nonneg _) hu0) h3 (Real.exp_nonneg _)
              (mul_nonneg hu0 hv0)

/-! ### The sum over all trees -/

/-- The total weight of the trees with root `x` and vertex set `S`, up to `n` vertices. Trees are
counted with the order in which they are joined. -/
noncomputable def treeSum (ω : V → V → ℝ) : ℕ → V → Finset V → ℝ
  | 0, _, _ => 0
  | n + 1, x, S => (if S = {x} then 1 else 0) +
      ∑ A ∈ S.powerset, ∑ y, treeSum ω n x A * treeSum ω n y (S \ A) * ω x y

theorem treeSum_nonneg (hω0 : ∀ x y, 0 ≤ ω x y) (n : ℕ) : ∀ x S, 0 ≤ treeSum ω n x S := by
  induction n with
  | zero => exact fun _ _ => le_rfl
  | succ n ih =>
    intro x S
    unfold treeSum
    refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun A _ => sum_nonneg fun y _ => ?_)
    exact mul_nonneg (mul_nonneg (ih _ _) (ih _ _)) (hω0 _ _)

/-- Every tree with at most `n` vertices is counted. -/
theorem Tree.le_treeSum (hω0 : ∀ x y, 0 ≤ ω x y) {x : V} {S : Finset V} {w : ℝ}
    (h : Tree ω x S w) : ∀ n, #S ≤ n → 0 ≤ w ∧ w ≤ treeSum ω n x S := by
  induction h with
  | single x =>
    intro n hn
    rw [card_singleton] at hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨zero_le_one, ?_⟩
    unfold treeSum
    rw [ite_eq_left rfl]
    refine le_add_of_nonneg_right (sum_nonneg fun A _ => sum_nonneg fun y _ => ?_)
    exact mul_nonneg (mul_nonneg (treeSum_nonneg hω0 _ _ _) (treeSum_nonneg hω0 _ _ _)) (hω0 _ _)
  | @join x y A B u v h1 h2 hd ih1 ih2 =>
    intro n hn
    rw [card_union_of_disjoint hd] at hn
    have hA := card_pos.2 ⟨x, h1.root_mem⟩
    have hB := card_pos.2 ⟨y, h2.root_mem⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨hu0, hu⟩ := ih1 n (by omega)
    obtain ⟨hv0, hv⟩ := ih2 n (by omega)
    refine ⟨mul_nonneg (mul_nonneg hu0 hv0) (hω0 _ _), ?_⟩
    have hpos : ∀ A' ∈ (A ∪ B).powerset, ∀ y' ∈ (univ : Finset V),
        0 ≤ treeSum ω n x A' * treeSum ω n y' ((A ∪ B) \ A') * ω x y' := fun A' _ y' _ =>
      mul_nonneg (mul_nonneg (treeSum_nonneg hω0 _ _ _) (treeSum_nonneg hω0 _ _ _)) (hω0 _ _)
    have h3 : (A ∪ B) \ A = B := by
      rw [union_sdiff_left]; exact sdiff_eq_self_of_disjoint hd.symm
    calc u * v * ω x y ≤ treeSum ω n x A * treeSum ω n y B * ω x y := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul hu hv hv0 (hu0.trans hu)) (hω0 x y)
      _ ≤ ∑ y', treeSum ω n x A * treeSum ω n y' ((A ∪ B) \ A) * ω x y' := by
          rw [h3]
          refine single_le_sum (f := fun y' => treeSum ω n x A * treeSum ω n y' B * ω x y')
            (fun y' _ => ?_) (mem_univ y)
          exact mul_nonneg (mul_nonneg (treeSum_nonneg hω0 _ _ _) (treeSum_nonneg hω0 _ _ _))
            (hω0 _ _)
      _ ≤ ∑ A' ∈ (A ∪ B).powerset, ∑ y', treeSum ω n x A' * treeSum ω n y' ((A ∪ B) \ A') *
            ω x y' := single_le_sum (f := fun A' => ∑ y', treeSum ω n x A' *
              treeSum ω n y' ((A ∪ B) \ A') * ω x y') (fun A' hA' => sum_nonneg (hpos A' hA'))
            (mem_powerset.2 subset_union_left)
      _ ≤ _ := by
          rw [show treeSum ω (n + 1) x (A ∪ B) = _ from rfl]
          exact le_add_of_nonneg_left (by split_ifs <;> norm_num)

/-- **The trees with a given root** have total weight at most `2 z`. -/
theorem sum_treeSum_le (hω0 : ∀ x y, 0 ≤ ω x y) {B z : ℝ} (hB : ∀ x, ∑ y, ω x y ≤ B)
    (hz : 0 ≤ z) (hBz : 4 * B * z ≤ 1) (n : ℕ) :
    ∀ x, ∑ S : Finset V, z ^ #S * treeSum ω n x S ≤ 2 * z := by
  induction n with
  | zero =>
    intro x
    simp only [treeSum, mul_zero, sum_const_zero]
    positivity
  | succ n ih =>
    intro x
    have hF0 : ∀ y, 0 ≤ ∑ S : Finset V, z ^ #S * treeSum ω n y S := fun y =>
      sum_nonneg fun S _ => mul_nonneg (by positivity) (treeSum_nonneg hω0 _ _ _)
    have h1 : ∑ S : Finset V, z ^ #S * (if S = {x} then (1 : ℝ) else 0) = z := by
      rw [sum_eq_single_of_mem {x} (mem_univ _) fun S _ hS => by simp [hS]]
      simp
    have h2 : ∑ S : Finset V, z ^ #S * ∑ A ∈ S.powerset, ∑ y,
        treeSum ω n x A * treeSum ω n y (S \ A) * ω x y ≤
        ∑ y, ω x y * ((∑ S : Finset V, z ^ #S * treeSum ω n x S) *
          ∑ S : Finset V, z ^ #S * treeSum ω n y S) := by
      calc _ = ∑ q ∈ (univ : Finset (Finset V)).sigma fun S => S.powerset, ∑ y,
            ω x y * ((z ^ #q.2 * treeSum ω n x q.2) *
              (z ^ #(q.1 \ q.2) * treeSum ω n y (q.1 \ q.2))) := by
            rw [sum_sigma]
            refine sum_congr rfl fun S _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun A hA => ?_
            rw [mul_sum]
            refine sum_congr rfl fun y _ => ?_
            rw [← card_sdiff_add_card_eq_card (mem_powerset.1 hA), pow_add]
            ring
        _ = ∑ q ∈ ((univ : Finset (Finset V)).sigma fun S => S.powerset).image
              fun q => (q.2, q.1 \ q.2), ∑ y, ω x y * ((z ^ #q.1 * treeSum ω n x q.1) *
                (z ^ #q.2 * treeSum ω n y q.2)) := by
            rw [sum_image]
            rintro ⟨S, A⟩ h ⟨S', A'⟩ h' heq
            obtain ⟨-, hA⟩ := mem_sigma.1 h
            obtain ⟨-, hA'⟩ := mem_sigma.1 h'
            obtain ⟨e1, e2⟩ := Prod.mk.inj heq
            dsimp only at e1 e2 hA hA'
            subst e1
            have : S = S' := by
              rw [← sdiff_union_of_subset (mem_powerset.1 hA), e2,
                sdiff_union_of_subset (mem_powerset.1 hA')]
            subst this; rfl
        _ ≤ ∑ q : Finset V × Finset V, ∑ y, ω x y * ((z ^ #q.1 * treeSum ω n x q.1) *
                (z ^ #q.2 * treeSum ω n y q.2)) := by
            refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ =>
              sum_nonneg fun y _ => mul_nonneg (hω0 _ _) (mul_nonneg ?_ ?_) <;>
            exact mul_nonneg (by positivity) (treeSum_nonneg hω0 _ _ _)
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun y _ => ?_
            rw [← mul_sum, sum_mul_sum, Fintype.sum_prod_type]
    calc _ = ∑ S : Finset V, z ^ #S * (if S = {x} then (1 : ℝ) else 0) +
          ∑ S : Finset V, z ^ #S * ∑ A ∈ S.powerset, ∑ y,
            treeSum ω n x A * treeSum ω n y (S \ A) * ω x y := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun S _ => by rw [treeSum, mul_add]
      _ ≤ z + ∑ y, ω x y * ((2 * z) * (2 * z)) := by
          rw [h1]
          gcongr
          refine h2.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hω0 _ _))
          exact mul_le_mul (ih x) (ih y) (hF0 y) (by positivity)
      _ ≤ z + B * ((2 * z) * (2 * z)) := by rw [← sum_mul]; gcongr; exact hB x
      _ ≤ 2 * z := by nlinarith

/-! ### The weight of clusters -/

/-- The data of the count: a symmetric distance `δ`, a monotone `g`, and symmetric weights `ω` with
bounded sum that are not too small for points at distance at most `g s`. -/
structure Growth (δ : V → V → ℕ) (g : ℕ → ℕ) (ω : V → V → ℝ) (B M : ℝ) : Prop where
  symm : ∀ x y, δ x y = δ y x
  mono : Monotone g
  weight_symm : ∀ x y, ω x y = ω y x
  nonneg : ∀ x y, 0 ≤ ω x y
  sum_le : ∀ x, ∑ y, ω x y ≤ B
  M_nonneg : 0 ≤ M
  le_weight : ∀ s x y, δ x y ≤ g s → Real.exp (-(M * √s / 2)) ≤ ω x y

variable {δ : V → V → ℕ} {g : ℕ → ℕ} {B M : ℝ}

open Classical in
/-- **The clusters that contain `x`** have total weight at most `2 z`, if a point counts
`z exp (-M)`. -/
theorem sum_irred_le (h : Growth δ g ω B M) {z : ℝ} (hz : 0 ≤ z) (hBz : 4 * B * z ≤ 1) (x : V) :
    ∑ S : Finset V with Irred (farRel δ g) S ∧ x ∈ S, (z * Real.exp (-M)) ^ #S ≤ 2 * z := by
  refine le_trans ?_ (sum_treeSum_le h.nonneg h.sum_le hz hBz (Fintype.card V) x)
  refine le_trans (sum_le_sum fun S hS => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun S _ _ => mul_nonneg (by positivity) (treeSum_nonneg h.nonneg _ _ _))
  obtain ⟨hS1, hS2⟩ := (mem_filter.1 hS).2
  obtain ⟨w, hw, hw1⟩ := exists_tree h.symm h.mono h.weight_symm h.M_nonneg h.le_weight _
    S rfl hS1 x hS2
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hw.le_treeSum h.nonneg _ (card_le_univ S)).2)
    (by positivity)
  refine le_trans ?_ hw1
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have h1 := h.M_nonneg
  have h2 := mul_nonneg h1 (Real.sqrt_nonneg (#S : ℝ))
  linarith

omit [DecidableEq V] in
/-- **The condition of the union bound** holds for small `p`, with `a = 1`. -/
theorem smallNear (h : Growth δ g ω B M) {p : ℝ} (hp : 0 ≤ p)
    (hpB : 4 * B * (p * Real.exp (1 + 2 * M)) ≤ 1) : SmallNear (farRel δ g) p 1 := by
  classical
  intro L S _
  set z := p * Real.exp (1 + 2 * M) with hz
  have hz0 : 0 ≤ z := by positivity
  have hzM : ∀ T : Finset V, cw p 1 T * Real.exp (M * #T) = (z * Real.exp (-M)) ^ #T := by
    intro T
    rw [cw, hz, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, mul_pow,
      ← Real.exp_natCast_mul]
    congr 2; ring
  have hM := h.M_nonneg
  -- a cluster that is not far from `S` has a point near a point of `S`
  have h1 : ∀ T ∈ near (farRel δ g) L S, cw p 1 T ≤
      ∑ x ∈ S, ∑ y ∈ T, ω x y * (z * Real.exp (-M)) ^ #T := by
    intro T hT
    obtain ⟨-, hTi, hST⟩ := mem_near.1 hT
    unfold farRel at hST
    push Not at hST
    obtain ⟨x, hx, y, hy, hxy⟩ := hST
    have h2 := h.le_weight #T x y (hxy.trans (h.mono (min_le_right _ _)))
    have h3 : 1 ≤ ω x y * Real.exp (M * #T) := by
      have h4 : 1 ≤ (#T : ℝ) := by exact_mod_cast card_pos.2 hTi.1
      have h5 : √(#T : ℝ) ≤ #T :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp (-(M * √(#T : ℝ) / 2) + M * #T) := Real.exp_le_exp.2 (by nlinarith)
        _ = Real.exp (-(M * √(#T : ℝ) / 2)) * Real.exp (M * #T) := Real.exp_add _ _
        _ ≤ _ := by gcongr
    calc cw p 1 T ≤ cw p 1 T * (ω x y * Real.exp (M * #T)) :=
          le_mul_of_one_le_right (cw_nonneg hp T) h3
      _ = ω x y * (z * Real.exp (-M)) ^ #T := by rw [← hzM]; ring
      _ ≤ ∑ y ∈ T, ω x y * (z * Real.exp (-M)) ^ #T :=
          single_le_sum (f := fun y => ω x y * (z * Real.exp (-M)) ^ #T)
            (fun y _ => mul_nonneg (h.nonneg _ _) (by positivity)) hy
      _ ≤ _ := single_le_sum (f := fun x => ∑ y ∈ T, ω x y * (z * Real.exp (-M)) ^ #T)
          (fun x _ => sum_nonneg fun y _ => mul_nonneg (h.nonneg _ _) (by positivity)) hx
  calc _ ≤ ∑ T ∈ near (farRel δ g) L S, ∑ x ∈ S, ∑ y ∈ T, ω x y * (z * Real.exp (-M)) ^ #T :=
        sum_le_sum h1
    _ ≤ ∑ T : Finset V with Irred (farRel δ g) T, ∑ x ∈ S, ∑ y ∈ T,
          ω x y * (z * Real.exp (-M)) ^ #T :=
        sum_le_sum_of_subset_of_nonneg
          (fun T hT => mem_filter.2 ⟨mem_univ _, (mem_near.1 hT).2.1⟩) fun T _ _ =>
            sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (h.nonneg _ _) (by positivity)
    _ = ∑ x ∈ S, ∑ y, ω x y * ∑ T : Finset V with Irred (farRel δ g) T ∧ y ∈ T,
          (z * Real.exp (-M)) ^ #T := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        simp only [mul_sum]
        exact sum_comm' (t' := univ) (s' := fun y =>
          univ.filter fun T : Finset V => Irred (farRel δ g) T ∧ y ∈ T) fun T y => by simp
    _ ≤ ∑ x ∈ S, ∑ y, ω x y * (2 * z) := by
        gcongr with x _ y _
        · exact h.nonneg _ _
        · exact sum_irred_le h hz0 hpB y
    _ ≤ ∑ x ∈ S, B * (2 * z) := by
        refine sum_le_sum fun x _ => ?_
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h.sum_le x) (by positivity)
    _ ≤ 1 * #S := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
        gcongr
        linarith

omit [DecidableEq V] in
open Classical in
/-- **The large clusters have small weight**: at most `n (p / p₀)^m`, where `n` is the number of
points and `p₀` a constant with `4 B p₀ e^(1+M) ≤ 1`. -/
theorem sum_large_le (h : Growth δ g ω B M) (hB : 1 ≤ B) {p p₀ : ℝ} (hp : 0 ≤ p) (hp0 : 0 < p₀)
    (hpp : p ≤ p₀) (hpB : 4 * B * (p₀ * Real.exp (1 + M)) ≤ 1) (m : ℕ) :
    ∑ S ∈ inside (farRel δ g) univ (univ.filter fun S : Finset V => m ≤ #S), cw p 1 S ≤
      Fintype.card V * (p / p₀) ^ m := by
  set z := p₀ * Real.exp (1 + M) with hz
  have hz0 : 0 ≤ z := by positivity
  have hq : 0 ≤ p / p₀ := by positivity
  have hq1 : p / p₀ ≤ 1 := (div_le_one hp0).2 hpp
  have h1 : ∀ S ∈ inside (farRel δ g) univ (univ.filter fun S : Finset V => m ≤ #S),
      cw p 1 S ≤ (p / p₀) ^ m * ∑ x ∈ S, (z * Real.exp (-M)) ^ #S := by
    intro S hS
    obtain ⟨h2, -, h3⟩ := mem_inside.1 hS
    have h4 : (1 : ℝ) ≤ #S := by exact_mod_cast card_pos.2 h3.1
    have h5 : cw p 1 S = (p / p₀) ^ #S * (z * Real.exp (-M)) ^ #S := by
      rw [cw, hz, mul_assoc p₀, ← Real.exp_add, ← mul_pow, ← mul_assoc, div_mul_cancel₀ _ hp0.ne',
        mul_pow, ← Real.exp_natCast_mul]
      congr 2; ring
    rw [h5, sum_const, nsmul_eq_mul]
    have h6 : 0 ≤ (z * Real.exp (-M)) ^ #S := by positivity
    have h7 : (p / p₀) ^ #S ≤ (p / p₀) ^ m :=
      pow_le_pow_of_le_one hq hq1 (mem_filter.1 h2).2
    exact mul_le_mul h7 (le_mul_of_one_le_left h6 h4) h6 (by positivity)
  calc _ ≤ _ := sum_le_sum h1
    _ ≤ (p / p₀) ^ m * ∑ S : Finset V with Irred (farRel δ g) S, ∑ x ∈ S,
          (z * Real.exp (-M)) ^ #S := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine sum_le_sum_of_subset_of_nonneg
          (fun S hS => mem_filter.2 ⟨mem_univ _, (mem_inside.1 hS).2.2⟩) fun S _ _ =>
            sum_nonneg fun x _ => by positivity
    _ = (p / p₀) ^ m * ∑ x, ∑ S : Finset V with Irred (farRel δ g) S ∧ x ∈ S,
          (z * Real.exp (-M)) ^ #S := by
        congr 1
        refine sum_comm' fun S x => ?_
        simp
    _ ≤ (p / p₀) ^ m * ∑ _x : V, 1 := by
        gcongr with x
        refine (sum_irred_le h hz0 hpB x).trans ?_
        nlinarith
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one, mul_comm]

end ClusterCount
