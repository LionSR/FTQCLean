/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.ClusterExpansion
import FTQCLean.ForMathlib.Combinatorics.Walks.ConnectedSetCount
import FTQCLean.ForMathlib.Probability.UnionBound
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Witness trees of the bad locations of a concatenated code

In a concatenated code, a bad location of the level one up holds faults of its own in its
extended rectangle, a malignant pair or any three of them, each of which is a bad location of the
level below, and so on down to the faults of the circuit. Here the locations of all levels form
one finite type `X` with a level function `lev`, and `par x a` says that `a` lies one level below
`x`, in the extended rectangle of `x`. The admissible sets of faults of `x` form a family
`fam x` of sets of at least two children of `x` (`WitnessTrees.IsFamily`). A *witness tree* of
depth `i` at `x` is `x` with disjoint witness trees of depth `i - 1` at the members of a set of
`fam x` (`WitnessTrees.trees`).

A tree `T` weighs `ρ ^ n t ^ |T|`, with `n` the number of its locations of the level zero. If
`∑_{P ∈ fam x} (ρ t) ^ |P| ≤ ρ Q` for every `x`, the witness trees of depth `i` at a location
weigh at most `ρ t Q ^ (2 ^ i - 1)` (`WitnessTrees.sum_trees_le`): a bad exRec of the level `i`
costs the sum over the admissible sets of its faults of the product of the costs of their members.
A set `U` of locations in which every location above the level zero has a set of `fam` of its own
(`WitnessTrees.IsWitnessed`) is the disjoint union of the witness trees of its maximal locations
(`WitnessTrees.exists_isTop`, `WitnessTrees.eq_of_mem_tree`).

The witness trees at the locations of a connected set `U` are polymers, joined when two of their
locations are neighbours in a graph `G` on `X`, and the polymers of `U` form a connected set of
polymers. A location `u` lies in the trees of at most `2 ^ m` locations `m` levels above it, so
the polymers through `u` weigh at most `ρ t Q ^ (2 ^ lev u - 1)` times a bounded sum over `m`, and
the cluster expansion (`SimpleGraph.sum_connected_weight_le`) bounds the connected sets of
polymers meeting the level `K` by the polymers of that level alone
(`WitnessTrees.sum_pow_card_filter_le`).

This is the count of the bad exRecs of a concatenated code level by level, as in the proof of the
threshold theorem of P. Aliferis, D. Gottesman and J. Preskill (arXiv:quant-ph/0504218, §5, and
arXiv:quant-ph/0703264, §§7–8): with `A` malignant pairs and `B` triples in an extended rectangle,
`Q = A ρ t ^ 2 + B ρ ^ 2 t ^ 3`.

## Main definitions

* `WitnessTrees.IsFamily`: every admissible set of `x` has at least two children of `x`.
* `WitnessTrees.trees`: the witness trees of depth `i` at a location.
* `WitnessTrees.desc`: the locations `m` levels below a location.
* `WitnessTrees.IsWitnessed`: every location of `U` above the level zero has an admissible set of
  its own in `U`.
* `WitnessTrees.treeOf`, `WitnessTrees.up`, `WitnessTrees.IsTop`: the witness tree of a location
  of `U`, the location one up, and the maximal locations of `U`.
* `WitnessTrees.weight`, `WitnessTrees.polys`: the weight of a polymer, and the polymers of `U`.

## Main statements

* `WitnessTrees.sum_trees_le`: the witness trees of depth `i` weigh at most `ρ t Q ^ (2 ^ i - 1)`.
* `WitnessTrees.card_filter_mem_desc_le`: at most `2 ^ m` locations have a given location `m`
  levels below them, when every location has at most two parents.
* `WitnessTrees.treeOf_mem_trees`: the tree of a location of `U` is a witness tree, in `U`.
* `WitnessTrees.exists_isTop`, `WitnessTrees.eq_of_mem_tree`: every location of `U` lies in the
  tree of exactly one maximal location.
* `WitnessTrees.sum_weight_le`: the polymers through a location `u` weigh at most
  `ρ t Q ^ (2 ^ lev u - 1) (1 + 2 Q + 4 Q ^ 3 / (1 - 2 Q ^ 4))`.
* `WitnessTrees.prod_le_prod_weight_mul_prod`: a family of polymers costs its weights and the
  chances that the polymers touching it are closed.
* `WitnessTrees.sum_pow_card_filter_le`: the connected witnessed sets reaching the level `K` weigh
  at most the number of locations of the level `K` times `ρ t Q ^ (2 ^ K - 1)`.

Sources: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §5; *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§7–8; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Procedure 14.1.
-/

open Finset

namespace WitnessTrees

variable {X : Type*} [Fintype X] [DecidableEq X] (par : X → X → Prop) [DecidableRel par]

/-! ### Witness trees and their weight -/

/-- The children of `x`: the locations one level below `x`, in the extended rectangle of `x`. -/
def children (x : X) : Finset X :=
  univ.filter (par x)

omit [DecidableEq X] in
theorem mem_children {x a : X} : a ∈ children par x ↔ par x a := by
  simp [children]

omit [DecidableEq X] in
/-- **A family of admissible sets**: every admissible set of `x` consists of at least two children
of `x`. -/
def IsFamily (fam : X → Finset (Finset X)) : Prop :=
  ∀ x, ∀ P ∈ fam x, P ⊆ children par x ∧ 2 ≤ P.card

variable (fam : X → Finset (Finset X))

omit [Fintype X] in
/-- **The witness trees of depth `i` at `x`**: `{x}` for `i = 0`, and `x` with disjoint witness
trees of depth `i - 1` at the members of an admissible set `P ∈ fam x` otherwise. -/
def trees : ℕ → X → Finset (Finset X)
  | 0, x => {{x}}
  | i + 1, x => (fam x).biUnion fun P =>
      ((P.pi fun a => trees i a).filter fun f => ∀ a ∈ P.attach, ∀ b ∈ P.attach, a ≠ b →
        Disjoint (f a.val a.property) (f b.val b.property)).image fun f =>
        insert x (P.attach.biUnion fun a => f a.val a.property)

omit [Fintype X] in
theorem trees_zero (x : X) : trees fam 0 x = {{x}} := rfl

omit [Fintype X] in
theorem mem_trees_succ {i : ℕ} {x : X} {T : Finset X} :
    T ∈ trees fam (i + 1) x ↔ ∃ P ∈ fam x, ∃ t : X → Finset X, (∀ a ∈ P, t a ∈ trees fam i a) ∧
      (∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (t a) (t b)) ∧ T = insert x (P.biUnion t) := by
  simp only [trees, mem_biUnion, mem_image, mem_filter, mem_pi]
  constructor
  · rintro ⟨P, hP, f, ⟨hf, hd⟩, rfl⟩
    refine ⟨P, hP, fun a => if h : a ∈ P then f a h else ∅, fun a ha => by
      simpa only [ha, ↓reduceDIte] using hf a ha, fun a ha b hb hab => ?_, ?_⟩
    · simpa only [ha, hb, ↓reduceDIte] using hd ⟨a, ha⟩ (mem_attach _ _) ⟨b, hb⟩ (mem_attach _ _)
        fun h => hab (congrArg Subtype.val h)
    congr 1
    ext u
    simp only [mem_biUnion, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hu⟩
      exact ⟨a, ha, by simpa only [ha, ↓reduceDIte] using hu⟩
    · rintro ⟨a, ha, hu⟩
      exact ⟨a, ha, by simpa only [ha, ↓reduceDIte] using hu⟩
  · rintro ⟨P, hP, t, ht, hd, rfl⟩
    refine ⟨P, hP, fun a _ => t a, ⟨ht, fun a _ b _ hab =>
      hd a.val a.property b.val b.property fun h => hab (Subtype.ext h)⟩, ?_⟩
    congr 1
    ext u
    simp

omit [Fintype X] in
theorem self_mem_of_mem_trees {i : ℕ} {x : X} {T : Finset X} (hT : T ∈ trees fam i x) :
    x ∈ T := by
  cases i with
  | zero => simp_all [trees_zero]
  | succ i =>
    obtain ⟨P, -, t, -, -, rfl⟩ := (mem_trees_succ fam).mp hT
    exact mem_insert_self _ _

variable {par fam} {lev : X → ℕ}

omit [Fintype X] in
/-- The locations of the level zero of a union of disjoint sets. -/
theorem card_filter_biUnion {ι : Type*} {P : Finset ι} {t : ι → Finset X}
    (hd : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (t a) (t b)) :
    ((P.biUnion t).filter fun u => lev u = 0).card =
      ∑ a ∈ P, ((t a).filter fun u => lev u = 0).card := by
  rw [filter_biUnion, card_biUnion]
  exact fun a ha b hb hab => disjoint_filter_filter (hd a ha b hb hab)

/-- **A witness tree has more locations of the level zero than other locations**:
`|T| + 1 ≤ 2 n` for `n` the number of its locations of the level zero. -/
theorem card_add_one_le_of_mem_trees (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) (i : ℕ) :
    ∀ x, lev x = i → ∀ T ∈ trees fam i x, T.card + 1 ≤ 2 * (T.filter fun u => lev u = 0).card := by
  induction i with
  | zero =>
    intro x hx T hT
    rw [trees_zero, mem_singleton] at hT
    subst hT
    simp [filter_singleton, hx]
  | succ i ih =>
    intro x hx T hT
    obtain ⟨P, hP, t, ht, hd, rfl⟩ := (mem_trees_succ fam).mp hT
    have hPl : ∀ a ∈ P, lev a = i := fun a ha => by
      have := hlev x a ((mem_children par).mp ((hfam x P hP).1 ha))
      omega
    have h1 : ∑ a ∈ P, ((t a).card + 1) ≤ ∑ a ∈ P, 2 * ((t a).filter fun u => lev u = 0).card :=
      sum_le_sum fun a ha => ih a (hPl a ha) (t a) (ht a ha)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum,
      ← card_filter_biUnion hd] at h1
    have h2 := (hfam x P hP).2
    have h3 : (insert x (P.biUnion t)).card ≤ ∑ a ∈ P, (t a).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1)
    have h4 : ((P.biUnion t).filter fun u => lev u = 0).card ≤
        ((insert x (P.biUnion t)).filter fun u => lev u = 0).card :=
      card_le_card (filter_subset_filter _ (subset_insert _ _))
    omega

omit [Fintype X] in
/-- The weight of a tree built on disjoint trees is at most `t` times the product of their
weights. -/
theorem weight_insert_le {ι : Type*} {ρ t : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht : 1 ≤ t) (x : X)
    {P : Finset ι} {T : ι → Finset X} (hd : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → Disjoint (T a) (T b)) :
    ρ ^ ((insert x (P.biUnion T)).filter fun u => lev u = 0).card *
        t ^ (insert x (P.biUnion T)).card ≤
      t * ∏ a ∈ P, ρ ^ ((T a).filter fun u => lev u = 0).card * t ^ (T a).card := by
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, ← card_filter_biUnion hd]
  have h1 : ρ ^ ((insert x (P.biUnion T)).filter fun u => lev u = 0).card ≤
      ρ ^ ((P.biUnion T).filter fun u => lev u = 0).card :=
    pow_le_pow_of_le_one hρ0 hρ1 (card_le_card (filter_subset_filter _ (subset_insert _ _)))
  have h2 : t ^ (insert x (P.biUnion T)).card ≤ t * t ^ ∑ a ∈ P, (T a).card := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ ht ((card_insert_le _ _).trans
      (Nat.add_le_add_right card_biUnion_le 1))
  calc _ ≤ ρ ^ ((P.biUnion T).filter fun u => lev u = 0).card * (t * t ^ ∑ a ∈ P, (T a).card) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- **The weight of the witness trees.** If every admissible set of `x` has at least two children,
and `∑_{P ∈ fam x} (ρ t) ^ |P| ≤ ρ Q` for every `x`, the witness trees of depth `i` at a location
of the level `i` weigh at most `ρ t Q ^ (2 ^ i - 1)`, a tree `T` weighing `ρ ^ n t ^ |T|` with
`n` the number of its locations of the level zero. -/
theorem sum_trees_le (hfam : IsFamily par fam) (hlev : ∀ x a, par x a → lev x = lev a + 1)
    {ρ t Q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht : 1 ≤ t) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hQ : ∀ x, ∑ P ∈ fam x, (ρ * t) ^ P.card ≤ ρ * Q) (i : ℕ) :
    ∀ x, lev x = i → ∑ T ∈ trees fam i x,
      ρ ^ (T.filter fun u => lev u = 0).card * t ^ T.card ≤ ρ * t * Q ^ (2 ^ i - 1) := by
  have ht0 : 0 ≤ t := by linarith
  induction i with
  | zero =>
    intro x hx
    simp [trees_zero, filter_singleton, hx]
  | succ i ih =>
    intro x hx
    set n := 2 ^ i - 1 with hn
    have hn2 : 2 ^ (i + 1) - 1 = 2 * n + 1 := by
      have := Nat.one_le_two_pow (n := i)
      rw [pow_succ]
      omega
    let w : Finset X → ℝ := fun T => ρ ^ (T.filter fun u => lev u = 0).card * t ^ T.card
    have hw0 : ∀ T, 0 ≤ w T := fun T => by positivity
    have hP : ∀ P ∈ fam x, ∑ T ∈ ((P.pi fun a => trees fam i a).filter fun f =>
        ∀ a ∈ P.attach, ∀ b ∈ P.attach, a ≠ b →
          Disjoint (f a.val a.property) (f b.val b.property)).image (fun f =>
          insert x (P.attach.biUnion fun a => f a.val a.property)), w T ≤
        t * Q ^ (2 * n) * (ρ * t) ^ P.card := fun P hPf => by
      have hPl : ∀ a ∈ P, lev a = i := fun a ha => by
        have := hlev x a ((mem_children par).mp ((hfam x P hPf).1 ha))
        omega
      calc _ ≤ ∑ f ∈ (P.pi fun a => trees fam i a).filter (fun f =>
              ∀ a ∈ P.attach, ∀ b ∈ P.attach, a ≠ b →
                Disjoint (f a.val a.property) (f b.val b.property)),
              w (insert x (P.attach.biUnion fun a => f a.val a.property)) :=
            sum_image_le_sum_of_nonneg _ _ _ hw0
        _ ≤ ∑ f ∈ (P.pi fun a => trees fam i a).filter (fun f =>
              ∀ a ∈ P.attach, ∀ b ∈ P.attach, a ≠ b →
                Disjoint (f a.val a.property) (f b.val b.property)),
              t * ∏ a ∈ P.attach, w (f a.val a.property) :=
            sum_le_sum fun f hf => weight_insert_le hρ0 hρ1 ht x
              fun a ha b hb hab => (mem_filter.mp hf).2 a ha b hb hab
        _ ≤ ∑ f ∈ P.pi fun a => trees fam i a, t * ∏ a ∈ P.attach, w (f a.val a.property) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun f _ _ =>
              mul_nonneg ht0 (prod_nonneg fun a _ => hw0 _)
        _ = t * ∏ a ∈ P, ∑ T ∈ trees fam i a, w T := by rw [← mul_sum, prod_sum]
        _ ≤ t * ∏ _a ∈ P, ρ * t * Q ^ n :=
            mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun a _ => sum_nonneg fun T _ => hw0 T)
              fun a ha => ih a (hPl a ha)) ht0
        _ = t * ((ρ * t) ^ P.card * Q ^ (n * P.card)) := by rw [prod_const, mul_pow, ← pow_mul]
        _ ≤ t * ((ρ * t) ^ P.card * Q ^ (2 * n)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hQ0 hQ1 ?_) (by positivity)) ht0
            have := (hfam x P hPf).2
            nlinarith
        _ = t * Q ^ (2 * n) * (ρ * t) ^ P.card := by ring
    calc ∑ T ∈ trees fam (i + 1) x, w T
        ≤ ∑ P ∈ fam x, ∑ T ∈ ((P.pi fun a => trees fam i a).filter fun f =>
            ∀ a ∈ P.attach, ∀ b ∈ P.attach, a ≠ b →
              Disjoint (f a.val a.property) (f b.val b.property)).image (fun f =>
              insert x (P.attach.biUnion fun a => f a.val a.property)), w T :=
          sum_biUnion_le_sum_of_nonneg _ _ _ hw0
      _ ≤ ∑ P ∈ fam x, t * Q ^ (2 * n) * (ρ * t) ^ P.card := sum_le_sum hP
      _ = t * Q ^ (2 * n) * ∑ P ∈ fam x, (ρ * t) ^ P.card := by rw [mul_sum]
      _ ≤ t * Q ^ (2 * n) * (ρ * Q) := mul_le_mul_of_nonneg_left (hQ x) (by positivity)
      _ = ρ * t * Q ^ (2 ^ (i + 1) - 1) := by rw [hn2, pow_succ]; ring

/-! ### Descendants and ancestors -/

variable (par) in
/-- The locations `m` levels below `x`, along children. -/
def desc : ℕ → X → Finset X
  | 0, x => {x}
  | m + 1, x => (children par x).biUnion (desc m)

/-- Every location of a witness tree of depth `i` at `x` lies at most `i` levels below `x`. -/
theorem exists_mem_desc_of_mem_trees (hfam : IsFamily par fam) {i : ℕ} {x : X} {T : Finset X}
    (hT : T ∈ trees fam i x) {u : X} (hu : u ∈ T) : ∃ m ≤ i, u ∈ desc par m x := by
  induction i generalizing x T with
  | zero =>
    rw [trees_zero, mem_singleton] at hT
    subst hT
    exact ⟨0, le_rfl, by simpa [desc] using hu⟩
  | succ i ih =>
    obtain ⟨P, hP, t, ht, -, rfl⟩ := (mem_trees_succ fam).mp hT
    rcases mem_insert.mp hu with rfl | hu
    · exact ⟨0, Nat.zero_le _, mem_singleton_self _⟩
    · obtain ⟨a, ha, hua⟩ := mem_biUnion.mp hu
      obtain ⟨m, hm, hum⟩ := ih (ht a ha) hua
      exact ⟨m + 1, by omega, mem_biUnion.mpr ⟨a, (hfam x P hP).1 ha, hum⟩⟩

variable (par) in
/-- **The number of ancestors**: if every location has at most two parents, at most `2 ^ m`
locations have `u` exactly `m` levels below them. -/
theorem card_filter_mem_desc_le (hp2 : ∀ a : X, (univ.filter fun x => par x a).card ≤ 2)
    (m : ℕ) (u : X) :
    (univ.filter fun x => u ∈ desc par m x).card ≤ 2 ^ m := by
  induction m with
  | zero => exact card_le_one.mpr fun a ha b hb => by simp_all [desc]
  | succ m ih =>
    have hsub : (univ.filter fun x => u ∈ desc par (m + 1) x) ⊆
        (univ.filter fun a => u ∈ desc par m a).biUnion fun a => univ.filter fun x => par x a := by
      intro x hx
      obtain ⟨a, ha, hua⟩ := mem_biUnion.mp (mem_filter.mp hx).2
      exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hua⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_children par).mp ha⟩⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ ∑ a ∈ univ.filter fun a => u ∈ desc par m a, (univ.filter fun x => par x a).card :=
          card_biUnion_le
      _ ≤ ∑ _a ∈ univ.filter fun a => u ∈ desc par m a, 2 := sum_le_sum fun a _ => hp2 a
      _ ≤ 2 ^ (m + 1) := by
          rw [sum_const, smul_eq_mul, pow_succ]
          exact Nat.mul_le_mul_right _ ih

theorem lev_eq_of_mem_desc (hlev : ∀ x a, par x a → lev x = lev a + 1) {m : ℕ} {x u : X}
    (hu : u ∈ desc par m x) : lev x = lev u + m := by
  induction m generalizing x with
  | zero => simp_all [desc]
  | succ m ih =>
    obtain ⟨a, ha, hua⟩ := mem_biUnion.mp hu
    rw [hlev x a ((mem_children par).mp ha), ih hua]
    ring

/-! ### The witness trees of a set of locations -/

omit [Fintype X] in
variable (lev fam) in
/-- **A witnessed set**: every location `v` of `U` above the level zero has an admissible set
`ω v ∈ fam v` of its own in `U`, no location of the level zero has any, and the witness sets of
distinct locations of `U` are disjoint. -/
def IsWitnessed (U : Finset X) (ω : X → Finset X) : Prop :=
  (∀ v ∈ U, 0 < lev v → ω v ∈ fam v ∧ ω v ⊆ U) ∧
    (∀ v ∈ U, lev v = 0 → ω v = ∅) ∧ ∀ v ∈ U, ∀ v' ∈ U, v ≠ v' → Disjoint (ω v) (ω v')

omit [Fintype X] in
/-- The witness tree of depth `i` at `v` along the witness sets `ω`. -/
def treeOf (ω : X → Finset X) : ℕ → X → Finset X
  | 0, v => {v}
  | i + 1, v => insert v ((ω v).biUnion (treeOf ω i))

omit [Fintype X] in
theorem self_mem_treeOf (ω : X → Finset X) (i : ℕ) (v : X) : v ∈ treeOf ω i v := by
  cases i <;> simp [treeOf]

omit [Fintype X] in
/-- The location whose witness set holds `u`, if there is one in `U`, and `u` otherwise. -/
noncomputable def up (U : Finset X) (ω : X → Finset X) (u : X) : X :=
  if h : ∃ y ∈ U, u ∈ ω y then h.choose else u

omit [Fintype X] in
/-- A maximal location of `U`: in the witness set of no location of `U`. -/
def IsTop (U : Finset X) (ω : X → Finset X) (v : X) : Prop :=
  v ∈ U ∧ ∀ y ∈ U, v ∉ ω y

instance (U : Finset X) (ω : X → Finset X) : DecidablePred (IsTop U ω) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

omit [Fintype X] in
theorem up_eq_self {U : Finset X} {ω : X → Finset X} {v : X} (hv : IsTop U ω v) : up U ω v = v := by
  have h : ¬∃ y ∈ U, v ∈ ω y := fun ⟨y, hy, hvy⟩ => hv.2 y hy hvy
  simp only [up, h, ↓reduceDIte]

variable {U : Finset X} {ω : X → Finset X}

omit [Fintype X] in
theorem up_eq (h : IsWitnessed fam lev U ω) {y u : X} (hy : y ∈ U) (hu : u ∈ ω y) :
    up U ω u = y := by
  have hex : ∃ y ∈ U, u ∈ ω y := ⟨y, hy, hu⟩
  simp only [up, hex, ↓reduceDIte]
  by_contra hne
  exact disjoint_left.mp (h.2.2 _ hex.choose_spec.1 _ hy hne) hex.choose_spec.2 hu

omit [DecidableEq X] in
theorem lev_eq_of_mem (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {y u : X} (hy : y ∈ U) (hu : u ∈ ω y) :
    lev y = lev u + 1 := by
  rcases Nat.eq_zero_or_pos (lev y) with h0 | h0
  · simp [h.2.1 y hy h0] at hu
  · exact hlev y u ((mem_children par).mp ((hfam y _ (h.1 y hy h0).1).1 hu))

/-- Going up from a location of the tree of `v` reaches `v`. -/
theorem iterate_up_eq (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) (i : ℕ) : ∀ v ∈ U, lev v = i →
      ∀ u ∈ treeOf ω i v, lev u ≤ lev v ∧ (up U ω)^[lev v - lev u] u = v := by
  induction i with
  | zero =>
    intro v _ _ u hu
    rw [treeOf, mem_singleton] at hu
    subst hu
    simp
  | succ i ih =>
    intro v hv hi u hu
    rcases mem_insert.mp hu with rfl | hu
    · simp
    obtain ⟨a, ha, hua⟩ := mem_biUnion.mp hu
    have hav := lev_eq_of_mem h hfam hlev hv ha
    have haU := (h.1 v hv (by omega)).2 ha
    obtain ⟨h1, h2⟩ := ih a haU (by omega) u hua
    refine ⟨by omega, ?_⟩
    rw [show lev v - lev u = (lev a - lev u) + 1 by omega, Function.iterate_succ_apply', h2,
      up_eq h hv ha]

/-- The trees of two locations of the same level of `U` are disjoint. -/
theorem disjoint_treeOf (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {i : ℕ} {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    (hai : lev a = i) (hbi : lev b = i) (hab : a ≠ b) :
    Disjoint (treeOf ω i a) (treeOf ω i b) := by
  refine disjoint_left.mpr fun u hu hu' => hab ?_
  have e1 := (iterate_up_eq h hfam hlev i a ha hai u hu).2
  have e2 := (iterate_up_eq h hfam hlev i b hb hbi u hu').2
  rw [hai] at e1
  rw [hbi] at e2
  exact e1.symm.trans e2

/-- The witness tree of a location of `U` is a witness tree, in `U`. -/
theorem treeOf_mem_trees (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) (i : ℕ) :
    ∀ v ∈ U, lev v = i → treeOf ω i v ∈ trees fam i v ∧ treeOf ω i v ⊆ U := by
  induction i with
  | zero => exact fun v hv _ => ⟨by simp [treeOf, trees_zero], by simpa [treeOf] using hv⟩
  | succ i ih =>
    intro v hv hi
    obtain ⟨hP, hPU⟩ := h.1 v hv (by omega)
    have hch : ∀ a ∈ ω v, a ∈ U ∧ lev a = i := fun a ha =>
      ⟨hPU ha, by have := lev_eq_of_mem h hfam hlev hv ha; omega⟩
    refine ⟨(mem_trees_succ fam).mpr ⟨ω v, hP, treeOf ω i, fun a ha =>
      (ih a (hch a ha).1 (hch a ha).2).1, fun a ha b hb hab =>
        disjoint_treeOf h hfam hlev (hch a ha).1 (hch b hb).1 (hch a ha).2 (hch b hb).2 hab,
      rfl⟩, ?_⟩
    exact insert_subset hv (biUnion_subset.mpr fun a ha => (ih a (hch a ha).1 (hch a ha).2).2)

theorem mem_treeOf_of_mem (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) (i : ℕ) :
    ∀ v ∈ U, lev v = i → ∀ y ∈ treeOf ω i v, y ∈ U → ∀ u ∈ ω y, u ∈ treeOf ω i v := by
  induction i with
  | zero =>
    intro v hv hi y hy _ u hu
    rw [treeOf, mem_singleton] at hy
    subst hy
    simp [h.2.1 y hv hi] at hu
  | succ i ih =>
    intro v hv hi y hy hyU u hu
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨u, hu, self_mem_treeOf ω i u⟩)
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp hy
    have hav := lev_eq_of_mem h hfam hlev hv ha
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨a, ha, ih a ((h.1 v hv (by omega)).2 ha)
      (by omega) y hya hyU u hu⟩)

/-- **Every location of `U` lies in the tree of a maximal location.** -/
theorem exists_isTop (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {u : X} (hu : u ∈ U) :
    ∃ v, IsTop U ω v ∧ u ∈ treeOf ω (lev v) v := by
  suffices H : ∀ n, ∀ u ∈ U, univ.sup lev - lev u ≤ n →
      ∃ v, IsTop U ω v ∧ u ∈ treeOf ω (lev v) v from H _ u hu le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu hn
    refine ⟨u, ⟨hu, fun y hy huy => ?_⟩, self_mem_treeOf ω _ u⟩
    have := lev_eq_of_mem h hfam hlev hy huy
    have : lev y ≤ univ.sup lev := le_sup (mem_univ y)
    omega
  | succ n ih =>
    intro u hu hn
    by_cases htop : ∀ y ∈ U, u ∉ ω y
    · exact ⟨u, ⟨hu, htop⟩, self_mem_treeOf ω _ u⟩
    push Not at htop
    obtain ⟨y, hy, huy⟩ := htop
    have := lev_eq_of_mem h hfam hlev hy huy
    obtain ⟨v, hv, hyv⟩ := ih y hy (by omega)
    exact ⟨v, hv, mem_treeOf_of_mem h hfam hlev _ v hv.1 rfl y hyv hy u huy⟩

/-- **The trees of distinct maximal locations are disjoint.** -/
theorem eq_of_mem_tree (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {v v' u : X} (hv : IsTop U ω v)
    (hv' : IsTop U ω v') (hu : u ∈ treeOf ω (lev v) v) (hu' : u ∈ treeOf ω (lev v') v') :
    v = v' := by
  obtain ⟨h1, h2⟩ := iterate_up_eq h hfam hlev _ v hv.1 rfl u hu
  obtain ⟨h1', h2'⟩ := iterate_up_eq h hfam hlev _ v' hv'.1 rfl u hu'
  rcases le_total (lev v) (lev v') with hle | hle
  · rw [show lev v' - lev u = (lev v' - lev v) + (lev v - lev u) by omega,
      Function.iterate_add_apply, h2, Function.iterate_fixed (up_eq_self hv)] at h2'
    exact h2'
  · rw [show lev v - lev u = (lev v - lev v') + (lev v' - lev u) by omega,
      Function.iterate_add_apply, h2', Function.iterate_fixed (up_eq_self hv')] at h2
    exact h2.symm

/-! ### Products of numbers between zero and one -/

omit [Fintype X] [DecidableEq X] in
theorem prod_le_prod_of_subset_of_le_one {f : X → ℝ} {s t : Finset X} (hst : s ⊆ t)
    (h0 : ∀ x ∈ t, 0 ≤ f x) (h1 : ∀ x ∈ t, f x ≤ 1) : ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  classical
  rw [← prod_sdiff hst]
  refine mul_le_of_le_one_left (prod_nonneg fun x hx => h0 x (hst hx)) ?_
  exact prod_le_one₀ (fun x hx => h0 x (mem_sdiff.mp hx).1) fun x hx => h1 x (mem_sdiff.mp hx).1

omit [Fintype X] in
theorem prod_prod_le_prod_biUnion {ι : Type*} {f : X → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (I : Finset ι) (T : ι → Finset X) :
    ∏ i ∈ I, ∏ x ∈ T i, f x ≤ ∏ x ∈ I.biUnion T, f x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [prod_insert hi, biUnion_insert]
    have hu := prod_union_inter (s₁ := T i) (s₂ := I.biUnion T) (f := f)
    have hle : ∏ x ∈ T i ∩ I.biUnion T, f x ≤ 1 := prod_le_one₀ (fun x _ => h0 x) fun x _ => h1 x
    calc (∏ x ∈ T i, f x) * ∏ j ∈ I, ∏ x ∈ T j, f x
        ≤ (∏ x ∈ T i, f x) * ∏ x ∈ I.biUnion T, f x :=
          mul_le_mul_of_nonneg_left ih (prod_nonneg fun x _ => h0 x)
      _ = (∏ x ∈ T i ∪ I.biUnion T, f x) * ∏ x ∈ T i ∩ I.biUnion T, f x := hu.symm
      _ ≤ ∏ x ∈ T i ∪ I.biUnion T, f x :=
          mul_le_of_le_one_right (prod_nonneg fun x _ => h0 x) hle

omit [Fintype X] [DecidableEq X] in
/-- The product inequality of Weierstrass: `1 - ∑ p ≤ ∏ (1 - p)` for `0 ≤ p ≤ 1`. -/
theorem one_sub_sum_le_prod {p : X → ℝ} (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) (s : Finset X) :
    1 - ∑ x ∈ s, p x ≤ ∏ x ∈ s, (1 - p x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hs : 0 ≤ ∑ x ∈ s, p x := sum_nonneg fun x _ => h0 x
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (h1 a)), h0 a]

/-! ### Polymers -/

variable (lev fam) in
/-- **The weight of a polymer** `(x, T)`: `ρ ^ n t ^ |T|`, with `n` the number of locations of the
level zero of `T`, if `T` is a witness tree at `x` reaching the level zero, and zero otherwise. -/
noncomputable def weight (ρ t : ℝ) (γ : X × Finset X) : ℝ :=
  if γ.2 ∈ trees fam (lev γ.1) γ.1 then
    ρ ^ (γ.2.filter fun u => lev u = 0).card * t ^ γ.2.card else 0

omit [Fintype X] in
theorem weight_nonneg {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (γ : X × Finset X) :
    0 ≤ weight fam lev ρ t γ := by
  unfold weight
  split_ifs <;> positivity

theorem weight_le_one (hfam : IsFamily par fam) (hlev : ∀ x a, par x a → lev x = lev a + 1)
    {ρ t : ℝ} (hρ : 0 ≤ ρ) (ht : 1 ≤ t) (hρt : ρ * t ^ 2 ≤ 1) (γ : X × Finset X) :
    weight fam lev ρ t γ ≤ 1 := by
  unfold weight
  split_ifs with hγ
  · have h2 := card_add_one_le_of_mem_trees hfam hlev _ γ.1 rfl γ.2 hγ
    calc ρ ^ (γ.2.filter fun u => lev u = 0).card * t ^ γ.2.card
        ≤ ρ ^ (γ.2.filter fun u => lev u = 0).card *
            t ^ (2 * (γ.2.filter fun u => lev u = 0).card) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (by positivity)
      _ = (ρ * t ^ 2) ^ (γ.2.filter fun u => lev u = 0).card := by rw [mul_pow, ← pow_mul]
      _ ≤ 1 := pow_le_one₀ (by positivity) hρt
  · exact zero_le_one

/-- `∑_{m < N} 2 ^ m Q ^ (2 ^ m - 1) ≤ 1 + 2 Q + 4 Q ^ 3 / (1 - 2 Q ^ 4)` for `0 ≤ Q ≤ 1` and
`2 Q ^ 4 < 1`. -/
theorem sum_two_pow_mul_pow_le {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hQ4 : 2 * Q ^ 4 < 1)
    (N : ℕ) :
    ∑ m ∈ range N, (2 : ℝ) ^ m * Q ^ (2 ^ m - 1) ≤ 1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4) := by
  have hterm : ∀ m, (2 : ℝ) ^ (m + 2) * Q ^ (2 ^ (m + 2) - 1) ≤ 4 * Q ^ 3 * (2 * Q ^ 4) ^ m :=
    fun m => by
      have h1 : 4 * m + 3 ≤ 2 ^ (m + 2) - 1 := by
        have := Nat.lt_two_pow_self (n := m)
        rw [pow_add]
        omega
      calc (2 : ℝ) ^ (m + 2) * Q ^ (2 ^ (m + 2) - 1) ≤ 2 ^ (m + 2) * Q ^ (4 * m + 3) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hQ0 hQ1 h1) (by positivity)
        _ = 4 * Q ^ 3 * (2 * Q ^ 4) ^ m := by ring
  calc ∑ m ∈ range N, (2 : ℝ) ^ m * Q ^ (2 ^ m - 1)
      ≤ ∑ m ∈ range (N + 2), (2 : ℝ) ^ m * Q ^ (2 ^ m - 1) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun m _ _ => by
          positivity
    _ = ∑ m ∈ range N, (2 : ℝ) ^ (m + 2) * Q ^ (2 ^ (m + 2) - 1) + 2 * Q + 1 := by
        rw [sum_range_succ', sum_range_succ']
        norm_num
    _ ≤ ∑ m ∈ range N, 4 * Q ^ 3 * (2 * Q ^ 4) ^ m + 2 * Q + 1 :=
        by linarith [sum_le_sum fun m (_ : m ∈ range N) => hterm m]
    _ = 4 * Q ^ 3 * ∑ m ∈ Ico 0 N, (2 * Q ^ 4) ^ m + 2 * Q + 1 := by
        rw [← mul_sum, range_eq_Ico]
    _ ≤ 4 * Q ^ 3 * ((2 * Q ^ 4) ^ 0 / (1 - 2 * Q ^ 4)) + 2 * Q + 1 := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by positivity) hQ4
    _ = 1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4) := by ring

/-- **The weight of the polymers through a location**: if every location has at most two parents,
every admissible set at least two children, `∑_{P ∈ fam x} (ρ t) ^ |P| ≤ ρ Q` for every `x`,
`Q ≤ 1` and `2 Q ^ 4 < 1`, the polymers holding a given location `u` weigh at most
`ρ t Q ^ (2 ^ lev u - 1) (1 + 2 Q + 4 Q ^ 3 / (1 - 2 Q ^ 4))` in all. -/
theorem sum_weight_le (hfam : IsFamily par fam) (hlev : ∀ x a, par x a → lev x = lev a + 1)
    (hp2 : ∀ a : X, (univ.filter fun x => par x a).card ≤ 2) {ρ t Q : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (ht : 1 ≤ t) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hQ : ∀ x, ∑ P ∈ fam x, (ρ * t) ^ P.card ≤ ρ * Q) (hQ4 : 2 * Q ^ 4 < 1) (u : X) :
    ∑ γ : X × Finset X with u ∈ γ.2, weight fam lev ρ t γ ≤
      ρ * t * Q ^ (2 ^ lev u - 1) * (1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4)) := by
  have ht0 : 0 ≤ t := by linarith
  let d : ℕ → ℝ := fun i => ρ * t * Q ^ (2 ^ i - 1)
  have hd0 : ∀ i, 0 ≤ d i := fun i => by simp only [d]; positivity
  have hdm : ∀ m, d (lev u + m) ≤ ρ * t * Q ^ (2 ^ lev u - 1) * Q ^ (2 ^ m - 1) := fun m => by
    have key : (2 ^ lev u - 1) + (2 ^ m - 1) ≤ 2 ^ (lev u + m) - 1 := by
      obtain ⟨a, ha⟩ : ∃ a, 2 ^ lev u = a + 1 :=
        ⟨2 ^ lev u - 1, by have := Nat.one_le_two_pow (n := lev u); omega⟩
      obtain ⟨b, hb⟩ : ∃ b, 2 ^ m = b + 1 :=
        ⟨2 ^ m - 1, by have := Nat.one_le_two_pow (n := m); omega⟩
      rw [pow_add, ha, hb, show (a + 1) * (b + 1) = a * b + a + b + 1 by ring]
      generalize a * b = c
      omega
    calc d (lev u + m) ≤ ρ * t * Q ^ ((2 ^ lev u - 1) + (2 ^ m - 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hQ0 hQ1 key) (by positivity)
      _ = _ := by rw [pow_add]; ring
  -- the polymers through `u` at a location `x`
  have hx : ∀ x : X, ∑ T : Finset X with u ∈ (x, T).2, weight fam lev ρ t (x, T) ≤
      if u ∈ desc par (lev x - lev u) x then d (lev x) else 0 := fun x => by
    have hsum : ∑ T : Finset X with u ∈ (x, T).2, weight fam lev ρ t (x, T) =
        ∑ T ∈ (trees fam (lev x) x).filter (u ∈ ·),
          ρ ^ (T.filter fun u => lev u = 0).card * t ^ T.card := by
      rw [sum_filter, sum_filter, ← sum_filter_add_sum_filter_not univ (· ∈ trees fam (lev x) x)]
      rw [filter_mem_eq_inter, univ_inter, sum_eq_zero (s := univ.filter _) fun T hT => by
        simp [weight, (mem_filter.mp hT).2], add_zero]
      exact sum_congr rfl fun T hT => by simp [weight, hT]
    rw [hsum]
    split_ifs with hu
    · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => by positivity).trans
        (sum_trees_le hfam hlev hρ0 hρ1 ht hQ0 hQ1 hQ _ x rfl)
    · have : (trees fam (lev x) x).filter (u ∈ ·) = ∅ := filter_eq_empty_iff.mpr fun T hT huT => by
        obtain ⟨m, -, hm⟩ := exists_mem_desc_of_mem_trees hfam hT huT
        have := lev_eq_of_mem_desc hlev hm
        exact hu (by rwa [show lev x - lev u = m by omega])
      simp [this]
  have hsub : (univ.filter fun x => u ∈ desc par (lev x - lev u) x) ⊆
      (range (univ.sup lev + 1)).biUnion fun m => univ.filter fun x => u ∈ desc par m x := by
    intro x hx
    have hxs : lev x ≤ univ.sup lev := le_sup (mem_univ x)
    exact mem_biUnion.mpr ⟨lev x - lev u, mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩⟩
  calc ∑ γ : X × Finset X with u ∈ γ.2, weight fam lev ρ t γ
      = ∑ x : X, ∑ T : Finset X with u ∈ (x, T).2, weight fam lev ρ t (x, T) := by
        rw [sum_filter, Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ => (sum_filter _ _).symm
    _ ≤ ∑ x : X, if u ∈ desc par (lev x - lev u) x then d (lev x) else 0 :=
        sum_le_sum fun x _ => hx x
    _ = ∑ x ∈ univ.filter fun x => u ∈ desc par (lev x - lev u) x, d (lev x) :=
        (sum_filter _ _).symm
    _ ≤ ∑ x ∈ (range (univ.sup lev + 1)).biUnion fun m => univ.filter fun x => u ∈ desc par m x,
          d (lev x) := sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hd0 _
    _ ≤ ∑ m ∈ range (univ.sup lev + 1),
          ∑ x ∈ univ.filter fun x => u ∈ desc par m x, d (lev x) :=
          sum_biUnion_le_sum_of_nonneg _ _ _ fun x => hd0 _
    _ ≤ ∑ m ∈ range (univ.sup lev + 1),
          (2 : ℝ) ^ m * (ρ * t * Q ^ (2 ^ lev u - 1) * Q ^ (2 ^ m - 1)) :=
        sum_le_sum fun m _ => by
          calc ∑ x ∈ univ.filter fun x => u ∈ desc par m x, d (lev x)
              ≤ ∑ _x ∈ univ.filter fun x => u ∈ desc par m x,
                  ρ * t * Q ^ (2 ^ lev u - 1) * Q ^ (2 ^ m - 1) :=
                sum_le_sum fun x hx => by
                  rw [lev_eq_of_mem_desc hlev (mem_filter.mp hx).2]
                  exact hdm m
            _ = ((univ.filter fun x => u ∈ desc par m x).card : ℝ) *
                  (ρ * t * Q ^ (2 ^ lev u - 1) * Q ^ (2 ^ m - 1)) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (by exact_mod_cast card_filter_mem_desc_le par hp2 m u) (by positivity)
    _ = ρ * t * Q ^ (2 ^ lev u - 1) *
          ∑ m ∈ range (univ.sup lev + 1), (2 : ℝ) ^ m * Q ^ (2 ^ m - 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_two_pow_mul_pow_le hQ0 hQ1 hQ4 _) (by positivity)

/-! ### The polymers of a witnessed set -/

omit [Fintype X] in
variable (lev) in
/-- **The polymers of `U`**: its maximal locations with their witness trees. -/
def polys (U : Finset X) (ω : X → Finset X) : Finset (X × Finset X) :=
  (U.filter (IsTop U ω)).image fun v => (v, treeOf ω (lev v) v)

omit [Fintype X] [DecidableEq X] in
/-- **Two polymers touch** when a location of one is a location of the other or next to one
in `G`. -/
def polyGraph (G : SimpleGraph X) : SimpleGraph (X × Finset X) :=
  SimpleGraph.fromRel fun γ γ' => ∃ u ∈ γ.2, ∃ u' ∈ γ'.2, u = u' ∨ G.Adj u u'


theorem mem_trees_of_mem_polys (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {γ : X × Finset X} (hγ : γ ∈ polys lev U ω) :
    γ.2 ∈ trees fam (lev γ.1) γ.1 := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hγ
  exact (treeOf_mem_trees h hfam hlev _ v (mem_filter.mp hv).1 rfl).1

/-- **The polymers of `U` cover `U`**, so that `U` is determined by them. -/
theorem biUnion_polys (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) : (polys lev U ω).biUnion Prod.snd = U := by
  refine Subset.antisymm (biUnion_subset.mpr fun γ hγ => ?_) fun u hu => ?_
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hγ
    exact (treeOf_mem_trees h hfam hlev _ v (mem_filter.mp hv).1 rfl).2
  · obtain ⟨v, hv, huv⟩ := exists_isTop h hfam hlev hu
    exact mem_biUnion.mpr ⟨_, mem_image.mpr ⟨v, mem_filter.mpr ⟨hv.1, hv⟩, rfl⟩, huv⟩

/-- **The weight of the locations of the level zero** is at most the product over the polymers of
`ρ ^ n`, with `n` the number of locations of the level zero of a polymer. -/
theorem pow_card_le_prod_polys (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ ^ (U.filter fun u => lev u = 0).card ≤
      ∏ γ ∈ polys lev U ω, ρ ^ (γ.2.filter fun u => lev u = 0).card := by
  rw [polys, prod_image fun v _ w _ hvw => (Prod.ext_iff.mp hvw).1, prod_pow_eq_pow_sum]
  refine pow_le_pow_of_le_one hρ0 hρ1 ?_
  rw [← card_filter_biUnion fun v hv v' hv' hne => disjoint_left.mpr fun u hu hu' =>
    hne (eq_of_mem_tree h hfam hlev (mem_filter.mp hv).2 (mem_filter.mp hv').2 hu hu')]
  exact card_le_card (filter_subset_filter _ (biUnion_subset.mpr fun v hv =>
    (treeOf_mem_trees h hfam hlev _ v (mem_filter.mp hv).1 rfl).2))

/-- **The polymers of a connected witnessed set are connected.** -/
theorem isConnectedFinset_polys (h : IsWitnessed fam lev U ω) (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {G : SimpleGraph X}
    (hU : G.IsConnectedFinset U) : (polyGraph G).IsConnectedFinset (polys lev U ω) := by
  classical
  have hex := fun u (hu : u ∈ U) => exists_isTop h hfam hlev hu
  let r : X → X := fun u => if hu : u ∈ U then (hex u hu).choose else u
  have hr : ∀ u ∈ U, IsTop U ω (r u) ∧ u ∈ treeOf ω (lev (r u)) (r u) := fun u hu => by
    simp only [r, hu, ↓reduceDIte]
    exact (hex u hu).choose_spec
  let f : X → X × Finset X := fun u => (r u, treeOf ω (lev (r u)) (r u))
  have hfK : ∀ u ∈ U, f u ∈ polys lev U ω := fun u hu =>
    mem_image.mpr ⟨r u, mem_filter.mpr ⟨(hr u hu).1.1, (hr u hu).1⟩, rfl⟩
  have hfv : ∀ v, IsTop U ω v → f v = (v, treeOf ω (lev v) v) := fun v hv => by
    have := eq_of_mem_tree h hfam hlev (hr v hv.1).1 hv (hr v hv.1).2 (self_mem_treeOf ω _ v)
    simp only [f, this]
  have hreach : ∀ a b : (U : Set X), (G.induce (U : Set X)).Reachable a b →
      ((polyGraph G).induce (polys lev U ω : Set (X × Finset X))).Reachable
        ⟨f a, hfK a a.property⟩ ⟨f b, hfK b b.property⟩ := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a c b hadj _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases he : f a = f c
      · have : (⟨f a, hfK a a.property⟩ : (polys lev U ω : Set (X × Finset X))) =
            ⟨f c, hfK c c.property⟩ := Subtype.ext he
        rw [this]
      · refine SimpleGraph.Adj.reachable ?_
        change (polyGraph G).Adj (f a) (f c)
        rw [polyGraph, SimpleGraph.fromRel_adj]
        exact ⟨he, Or.inl ⟨a, (hr a a.property).2, c, (hr c c.property).2, Or.inr hadj⟩⟩
  have hK : ∀ γ : (polys lev U ω : Set (X × Finset X)), ∃ v : (U : Set X),
      γ = ⟨f v, hfK v v.property⟩ := by
    rintro ⟨γ, hγ⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hγ
    exact ⟨⟨v, (mem_filter.mp hv).1⟩, Subtype.ext (hfv v (mem_filter.mp hv).2).symm⟩
  rw [SimpleGraph.IsConnectedFinset, SimpleGraph.connected_iff]
  obtain ⟨u, hu⟩ := hU.nonempty
  refine ⟨fun γ γ' => ?_, ⟨⟨f u, hfK u hu⟩⟩⟩
  obtain ⟨v, rfl⟩ := hK γ
  obtain ⟨v', rfl⟩ := hK γ'
  exact hreach v v' (hU.preconnected v v')

/-- **The boundary of a family of polymers.** Let the polymers through each location `u` weigh at
most `s u`, and `t (1 - ∑ s) ≥ 1` for the sum of `s` over `u` and its neighbours in `G`. Then a
family `K` of witness trees costs its weights and the chances that the polymers touching it, but
not in it, are closed: `∏ ρ ^ n ≤ ∏_K p ∏_∂K (1 - p)`, with `n` the number of locations of the
level zero of a tree. -/
theorem prod_le_prod_weight_mul_prod (hfam : IsFamily par fam)
    (hlev : ∀ x a, par x a → lev x = lev a + 1) {G : SimpleGraph X} [DecidableRel G.Adj]
    [DecidableRel (polyGraph G).Adj] {ρ t : ℝ} {s : X → ℝ} (hρ : 0 ≤ ρ) (ht : 1 ≤ t)
    (hρt : ρ * t ^ 2 ≤ 1) (hs : ∀ u, ∑ γ : X × Finset X with u ∈ γ.2, weight fam lev ρ t γ ≤ s u)
    (hts : ∀ u, 1 ≤ t * (1 - ∑ u' ∈ insert u (G.neighborFinset u), s u'))
    (K : Finset (X × Finset X)) (hK : ∀ γ ∈ K, γ.2 ∈ trees fam (lev γ.1) γ.1) :
    ∏ γ ∈ K, ρ ^ (γ.2.filter fun u => lev u = 0).card ≤ (∏ γ ∈ K, weight fam lev ρ t γ) *
      ∏ γ ∈ (K.biUnion fun γ => (polyGraph G).neighborFinset γ) \ K,
        (1 - weight fam lev ρ t γ) := by
  set p := weight fam lev ρ t with hpdef
  have hp0 : ∀ γ, 0 ≤ p γ := weight_nonneg (by positivity) (by positivity)
  have hp1 : ∀ γ, p γ ≤ 1 := weight_le_one hfam hlev hρ ht hρt
  have hq0 : ∀ γ, 0 ≤ 1 - p γ := fun γ => sub_nonneg.mpr (hp1 γ)
  have hq1 : ∀ γ, 1 - p γ ≤ 1 := fun γ => sub_le_self _ (hp0 γ)
  let β : X → ℝ := fun u => 1 - ∑ u' ∈ insert u (G.neighborFinset u), s u'
  have hβ0 : ∀ u, 0 ≤ β u := fun u => by
    by_contra hneg
    push Not at hneg
    have := hts u
    nlinarith
  let Nb : X → Finset (X × Finset X) := fun u =>
    univ.filter fun γ' => ∃ u' ∈ insert u (G.neighborFinset u), u' ∈ γ'.2
  -- each location `u` costs at least `β u`
  have hNb : ∀ u, β u ≤ ∏ γ' ∈ Nb u, (1 - p γ') := fun u => by
    refine le_trans ?_ (one_sub_sum_le_prod hp0 hp1 (Nb u))
    have hsub : Nb u ⊆ (insert u (G.neighborFinset u)).biUnion fun u' =>
        univ.filter fun γ' : X × Finset X => u' ∈ γ'.2 := fun γ' hγ' => by
      obtain ⟨u', hu', hγu'⟩ := (mem_filter.mp hγ').2
      exact mem_biUnion.mpr ⟨u', hu', mem_filter.mpr ⟨mem_univ _, hγu'⟩⟩
    have hsum : ∑ γ' ∈ Nb u, p γ' ≤ ∑ u' ∈ insert u (G.neighborFinset u), s u' := by
      calc ∑ γ' ∈ Nb u, p γ'
          ≤ ∑ γ' ∈ (insert u (G.neighborFinset u)).biUnion fun u' =>
              univ.filter fun γ' : X × Finset X => u' ∈ γ'.2, p γ' :=
            sum_le_sum_of_subset_of_nonneg hsub fun γ' _ _ => hp0 γ'
        _ ≤ ∑ u' ∈ insert u (G.neighborFinset u),
              ∑ γ' ∈ univ.filter fun γ' : X × Finset X => u' ∈ γ'.2, p γ' :=
            sum_biUnion_le_sum_of_nonneg _ _ _ fun γ' => hp0 γ'
        _ ≤ _ := sum_le_sum fun u' _ => hs u'
    simp only [β]
    linarith
  -- the boundary lies in the polymers touching a location of `K`
  have hbd : (K.biUnion fun γ => (polyGraph G).neighborFinset γ) \ K ⊆
      K.biUnion fun γ => γ.2.biUnion Nb := by
    intro γ' hγ'
    obtain ⟨γ, hγ, hadj⟩ := mem_biUnion.mp (mem_sdiff.mp hγ').1
    rw [SimpleGraph.mem_neighborFinset, polyGraph, SimpleGraph.fromRel_adj] at hadj
    refine mem_biUnion.mpr ⟨γ, hγ, mem_biUnion.mpr ?_⟩
    rcases hadj.2 with ⟨u, hu, u', hu', he⟩ | ⟨u', hu', u, hu, he⟩
    · refine ⟨u, hu, mem_filter.mpr ⟨mem_univ _, u', ?_, hu'⟩⟩
      rcases he with rfl | he
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr he)
    · refine ⟨u, hu, mem_filter.mpr ⟨mem_univ _, u', ?_, hu'⟩⟩
      rcases he with rfl | he
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr he.symm)
  have hbound : ∏ γ ∈ K, ∏ u ∈ γ.2, β u ≤
      ∏ γ ∈ (K.biUnion fun γ => (polyGraph G).neighborFinset γ) \ K, (1 - p γ) := by
    calc ∏ γ ∈ K, ∏ u ∈ γ.2, β u
        ≤ ∏ γ ∈ K, ∏ u ∈ γ.2, ∏ γ' ∈ Nb u, (1 - p γ') :=
          prod_le_prod₀ (fun γ _ => prod_nonneg fun u _ => hβ0 u) fun γ _ =>
            prod_le_prod₀ (fun u _ => hβ0 u) fun u _ => hNb u
      _ ≤ ∏ γ ∈ K, ∏ γ' ∈ γ.2.biUnion Nb, (1 - p γ') :=
          prod_le_prod₀ (fun γ _ => prod_nonneg fun u _ => prod_nonneg fun γ' _ => hq0 γ')
            fun γ _ => prod_prod_le_prod_biUnion hq0 hq1 _ _
      _ ≤ ∏ γ' ∈ K.biUnion fun γ => γ.2.biUnion Nb, (1 - p γ') :=
          prod_prod_le_prod_biUnion hq0 hq1 _ _
      _ ≤ _ := prod_le_prod_of_subset_of_le_one hbd (fun γ _ => hq0 γ) fun γ _ => hq1 γ
  have hweight : ∏ γ ∈ K, ρ ^ (γ.2.filter fun u => lev u = 0).card * t ^ γ.2.card =
      ∏ γ ∈ K, p γ :=
    prod_congr rfl fun γ hγ => by simp only [hpdef, weight, hK γ hγ, ↓reduceIte]
  calc ∏ γ ∈ K, ρ ^ (γ.2.filter fun u => lev u = 0).card
      ≤ ∏ γ ∈ K, ρ ^ (γ.2.filter fun u => lev u = 0).card * ∏ u ∈ γ.2, (t * β u) :=
        prod_le_prod₀ (fun γ _ => by positivity) fun γ _ =>
          le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun u _ => hts u)
    _ = (∏ γ ∈ K, ρ ^ (γ.2.filter fun u => lev u = 0).card * t ^ γ.2.card) *
          ∏ γ ∈ K, ∏ u ∈ γ.2, β u := by
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun γ _ => by rw [prod_mul_distrib, prod_const]; ring
    _ ≤ _ := mul_le_mul hweight.le hbound (prod_nonneg fun γ _ => prod_nonneg fun u _ => hβ0 u)
        (prod_nonneg fun γ _ => hp0 γ)

/-- The polymers at the locations of one level `K` weigh at most the number of these locations
times `ρ t Q ^ (2 ^ K - 1)`. -/
theorem sum_weight_filter_le (hfam : IsFamily par fam) (hlev : ∀ x a, par x a → lev x = lev a + 1)
    {ρ t Q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht : 1 ≤ t) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (hQ : ∀ x, ∑ P ∈ fam x, (ρ * t) ^ P.card ≤ ρ * Q) (K : ℕ) :
    ∑ γ ∈ univ.filter (fun γ : X × Finset X => lev γ.1 = K), weight fam lev ρ t γ ≤
      (univ.filter fun r => lev r = K).card * (ρ * t * Q ^ (2 ^ K - 1)) := by
  have he : univ.filter (fun γ : X × Finset X => lev γ.1 = K) =
      (univ.filter fun r => lev r = K) ×ˢ univ := by
    ext γ
    simp
  rw [he, sum_product]
  refine (sum_le_card_nsmul _ _ _ fun r hr => ?_).trans_eq (nsmul_eq_mul _ _)
  have hr := (mem_filter.mp hr).2
  have hsum : ∑ T, weight fam lev ρ t (r, T) =
      ∑ T ∈ trees fam K r, ρ ^ (T.filter fun u => lev u = 0).card * t ^ T.card := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ trees fam K r), filter_mem_eq_inter, univ_inter,
      sum_eq_zero (s := univ.filter _) fun T hT => by
        simp [weight, hr, (mem_filter.mp hT).2], add_zero]
    exact sum_congr rfl fun T hT => by simp [weight, hr, hT]
  rw [hsum]
  exact sum_trees_le hfam hlev hρ0 hρ1 ht hQ0 hQ1 hQ K r hr

/-- **The witnessed clusters reaching the top level** (the count of P. Aliferis, D. Gottesman
and J. Preskill, arXiv:quant-ph/0703264, §§7–8, level by level). Let every location have at most
two parents, every admissible set at least two children, and all levels be at most `K`. Let
`∑_{P ∈ fam x} (ρ t) ^ |P| ≤ ρ Q` for every `x`, with `ρ ≤ 1`, `ρ t ^ 2 ≤ 1`, `Q ≤ 1` and
`2 Q ^ 4 < 1`, and let `t (1 - ∑ s) ≥ 1` at every location `u`, the sum running over `u` and its
neighbours in `G` with `s u' = ρ t Q ^ (2 ^ lev u' - 1) (1 + 2 Q + 4 Q ^ 3 / (1 - 2 Q ^ 4))`.
Then the connected witnessed sets reaching the level `K` weigh, with `ρ` for each of their
locations of the level zero, at most the number of locations of the level `K` times
`ρ t Q ^ (2 ^ K - 1)`. -/
theorem sum_pow_card_filter_le {G : SimpleGraph X} [DecidableRel G.Adj]
    (hfam : IsFamily par fam) (hlev : ∀ x a, par x a → lev x = lev a + 1)
    (hp2 : ∀ a : X, (univ.filter fun x => par x a).card ≤ 2) {K : ℕ} (hK : ∀ x, lev x ≤ K)
    {ρ t Q : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (ht : 1 ≤ t) (hρt : ρ * t ^ 2 ≤ 1) (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) (hQ : ∀ x, ∑ P ∈ fam x, (ρ * t) ^ P.card ≤ ρ * Q) (hQ4 : 2 * Q ^ 4 < 1)
    (hts : ∀ u, 1 ≤ t * (1 - ∑ u' ∈ insert u (G.neighborFinset u),
      ρ * t * Q ^ (2 ^ lev u' - 1) * (1 + 2 * Q + 4 * Q ^ 3 / (1 - 2 * Q ^ 4))))
    (𝒰 : Finset (Finset X)) (h𝒰 : ∀ U ∈ 𝒰, G.IsConnectedFinset U ∧
      (∃ ω, IsWitnessed fam lev U ω) ∧ ∃ r ∈ U, lev r = K) :
    ∑ U ∈ 𝒰, ρ ^ (U.filter fun u => lev u = 0).card ≤
      (univ.filter fun r => lev r = K).card * (ρ * t * Q ^ (2 ^ K - 1)) := by
  classical
  have hp0 := weight_nonneg (fam := fam) (lev := lev) hρ0 (by linarith : (0 : ℝ) ≤ t)
  have hp1 := weight_le_one hfam hlev hρ0 ht hρt
  let ωU : Finset X → X → Finset X := fun U =>
    if h : ∃ ω, IsWitnessed fam lev U ω then h.choose else fun _ => ∅
  have hωU : ∀ U ∈ 𝒰, IsWitnessed fam lev U (ωU U) := fun U hU => by
    have h := (h𝒰 U hU).2.1
    simp only [ωU, h, ↓reduceDIte]
    exact h.choose_spec
  let P : Finset X → Finset (X × Finset X) := fun U => polys lev U (ωU U)
  have hinj : Set.InjOn P 𝒰 := fun U hU U' hU' he => by
    rw [← biUnion_polys (hωU U hU) hfam hlev, ← biUnion_polys (hωU U' hU') hfam hlev]
    exact congrArg (fun K' => K'.biUnion Prod.snd) he
  let y : Finset (X × Finset X) → ℝ := fun K' =>
    if K' ∈ 𝒰.image P then ∏ γ ∈ K', ρ ^ (γ.2.filter fun u => lev u = 0).card else 0
  have hy0 : ∀ K', 0 ≤ y K' := fun K' => by
    simp only [y]
    split_ifs <;> positivity
  have hb : ∀ K', y K' ≤ (∏ γ ∈ K', weight fam lev ρ t γ) *
      ∏ γ ∈ (K'.biUnion fun γ => (polyGraph G).neighborFinset γ) \ K',
        (1 - weight fam lev ρ t γ) := fun K' => by
    simp only [y]
    split_ifs with hK'
    · obtain ⟨U, hU, rfl⟩ := mem_image.mp hK'
      exact prod_le_prod_weight_mul_prod hfam hlev hρ0 ht hρt
        (sum_weight_le hfam hlev hp2 hρ0 hρ1 ht hQ0 hQ1 hQ hQ4) hts _
        fun γ hγ => mem_trees_of_mem_polys (hωU U hU) hfam hlev hγ
    · exact mul_nonneg (prod_nonneg fun γ _ => hp0 γ)
        (prod_nonneg fun γ _ => sub_nonneg.mpr (hp1 γ))
  let S := univ.filter fun γ : X × Finset X => lev γ.1 = K
  have hA : ∀ K' ∈ 𝒰.image P, (polyGraph G).IsConnectedFinset K' ∧ ∃ γ ∈ S, γ ∈ K' := by
    intro K' hK'
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hK'
    obtain ⟨hc, -, r, hrU, hr⟩ := h𝒰 U hU
    refine ⟨isConnectedFinset_polys (hωU U hU) hfam hlev hc, (r, treeOf (ωU U) (lev r) r),
      mem_filter.mpr ⟨mem_univ _, hr⟩, mem_image.mpr ⟨r, mem_filter.mpr ⟨hrU, hrU,
        fun y hy hry => ?_⟩, rfl⟩⟩
    have := lev_eq_of_mem (hωU U hU) hfam hlev hy hry
    have := hK y
    omega
  calc ∑ U ∈ 𝒰, ρ ^ (U.filter fun u => lev u = 0).card
      ≤ ∑ U ∈ 𝒰, y (P U) := sum_le_sum fun U hU => by
        simp only [y, mem_image_of_mem P hU, ↓reduceIte]
        exact pow_card_le_prod_polys (hωU U hU) hfam hlev hρ0 hρ1
    _ = ∑ K' ∈ 𝒰.image P, y K' := (sum_image hinj).symm
    _ ≤ ∑ γ ∈ S, weight fam lev ρ t γ :=
        SimpleGraph.sum_connected_weight_le (G := polyGraph G) hp0 hp1 hy0 hb hA
    _ ≤ _ := sum_weight_filter_le hfam hlev hρ0 hρ1 ht hQ0 hQ1 hQ K

end WitnessTrees
