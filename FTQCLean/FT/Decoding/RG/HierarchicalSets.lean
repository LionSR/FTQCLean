/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counting hierarchically linked sets

`near r x y` is a symmetric relation, thought of as "`x` and `y` are within distance about `r`",
with at most `Λ r ^ D` points near a given one. A set is *hierarchically linked* (`Hier`) if it is a
point, or the disjoint union of two such sets of sizes `m` and `k` with points `x`, `y` that are
near at a scale `r ≤ 4 min(m, k) ^ 2`.

* `Hier.exists_wTree`: such a set with `n` points has a spanning tree of weight at least
  `(2 ^ (4 D + 5) Λ) ^ (-n)`, although a small set may be linked to any point of a large one.
* `prob_exists_hier_le`: for local stochastic noise of rate `p`, the faults contain a hierarchically
  linked set of at least `n₀` points with probability at most `|X| (2 ^ (4 D + 5) Λ p) ^ n₀`.

The proof bounds the sum over all spanning trees with weights `ψ x y` on their edges, where
`∑ y, ψ x y ≤ 1` (`sum_treeWeight_le`), and bounds from below the weight of a hierarchical tree.
-/

open Finset

namespace RGDecoder

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Weighted trees -/

section Trees

variable (ψ : X → X → ℝ)

/-- A tree with root `u`, vertices `T` and weight `w`: every vertex has weight `1/4` and an edge
`x y` weight `ψ x y`. -/
inductive WTree : X → Finset X → ℝ → Prop
  | leaf (u : X) : WTree u {u} (1 / 4)
  | node {u y : X} {T₁ T₂ : Finset X} {w₁ w₂ : ℝ} : WTree u T₁ w₁ → WTree y T₂ w₂ →
      Disjoint T₁ T₂ → WTree u (T₁ ∪ T₂) (ψ u y * w₁ * w₂)

/-- The total weight of the trees of depth less than `h` with root `u` and vertices `T`. -/
noncomputable def treeWeight : ℕ → X → Finset X → ℝ
  | 0, _, _ => 0
  | h + 1, u, T => (if T = {u} then 1 / 4 else 0) + ∑ y, ∑ q : Finset X × Finset X,
      if T = q.1 ∪ q.2 ∧ Disjoint q.1 q.2 then ψ u y * treeWeight h u q.1 * treeWeight h y q.2
      else 0

variable {ψ}

theorem treeWeight_nonneg (hψ : ∀ x y, 0 ≤ ψ x y) (h : ℕ) (u : X) (T : Finset X) :
    0 ≤ treeWeight ψ h u T := by
  induction h generalizing u T with
  | zero => exact le_rfl
  | succ h ih =>
    refine add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun y _ => sum_nonneg fun q _ => ?_)
    split_ifs
    · exact mul_nonneg (mul_nonneg (hψ _ _) (ih _ _)) (ih _ _)
    · exact le_rfl

theorem treeWeight_mono (hψ : ∀ x y, 0 ≤ ψ x y) (h : ℕ) (u : X) (T : Finset X) :
    treeWeight ψ h u T ≤ treeWeight ψ (h + 1) u T := by
  induction h generalizing u T with
  | zero => exact treeWeight_nonneg hψ 1 u T
  | succ h ih =>
    rw [treeWeight, treeWeight]
    refine add_le_add_right (sum_le_sum fun y _ => sum_le_sum fun q _ => ?_) _
    split_ifs
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (ih _ _) (hψ _ _)) (ih _ _)
        (treeWeight_nonneg hψ _ _ _) (mul_nonneg (hψ _ _) (treeWeight_nonneg hψ _ _ _))
    · exact le_rfl

/-- **The sum over all trees with a given root** is at most `1/2`. -/
theorem sum_treeWeight_le (hψ : ∀ x y, 0 ≤ ψ x y) (hsum : ∀ x, ∑ y, ψ x y ≤ 1) (h : ℕ) (u : X) :
    ∑ T, treeWeight ψ h u T ≤ 1 / 2 := by
  induction h generalizing u with
  | zero => simp [treeWeight]
  | succ h ih =>
    simp only [treeWeight]
    rw [sum_add_distrib, Fintype.sum_ite_eq', sum_comm]
    have h1 : ∀ y, ∑ T : Finset X, ∑ q : Finset X × Finset X,
        (if T = q.1 ∪ q.2 ∧ Disjoint q.1 q.2 then ψ u y * treeWeight ψ h u q.1 *
          treeWeight ψ h y q.2 else 0) ≤ ψ u y * (1 / 4) := by
      intro y
      rw [sum_comm]
      calc _ ≤ ∑ q : Finset X × Finset X, ψ u y * treeWeight ψ h u q.1 * treeWeight ψ h y q.2 := by
            refine sum_le_sum fun q _ => ?_
            have h0 : 0 ≤ ψ u y * treeWeight ψ h u q.1 * treeWeight ψ h y q.2 :=
              mul_nonneg (mul_nonneg (hψ _ _) (treeWeight_nonneg hψ _ _ _))
                (treeWeight_nonneg hψ _ _ _)
            by_cases hq : Disjoint q.1 q.2
            · simp [hq]
            · simpa [hq] using h0
        _ = ψ u y * ((∑ T, treeWeight ψ h u T) * ∑ T, treeWeight ψ h y T) := by
            rw [Fintype.sum_prod_type, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun T _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun T' _ => by ring
        _ ≤ ψ u y * (1 / 2 * (1 / 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hψ _ _)
            exact mul_le_mul (ih u) (ih y) (sum_nonneg fun _ _ => treeWeight_nonneg hψ _ _ _)
              (by norm_num)
        _ = _ := by ring
    have h2 := sum_le_sum fun y (_ : y ∈ univ) => h1 y
    rw [← sum_mul] at h2
    linarith [hsum u]

omit [Fintype X] in
theorem WTree.nonneg (hψ : ∀ x y, 0 ≤ ψ x y) {u : X} {T : Finset X} {w : ℝ}
    (h : WTree ψ u T w) : 0 ≤ w := by
  induction h with
  | leaf => norm_num
  | node _ _ _ ih1 ih2 => exact mul_nonneg (mul_nonneg (hψ _ _) ih1) ih2

omit [Fintype X] in
theorem WTree.root_mem {u : X} {T : Finset X} {w : ℝ} (h : WTree ψ u T w) : u ∈ T := by
  induction h with
  | leaf => simp
  | node _ _ _ ih1 _ => exact mem_union_left _ ih1

theorem WTree.exists_le_treeWeight (hψ : ∀ x y, 0 ≤ ψ x y) {u : X} {T : Finset X} {w : ℝ}
    (h : WTree ψ u T w) : ∃ n, w ≤ treeWeight ψ n u T := by
  induction h with
  | leaf u =>
    refine ⟨1, ?_⟩
    simp only [treeWeight, ite_true]
    refine le_add_of_nonneg_right (sum_nonneg fun y _ => sum_nonneg fun q _ => ?_)
    split_ifs <;> simp
  | @node u y T₁ T₂ w₁ w₂ h1 h2 hd ih1 ih2 =>
    obtain ⟨n₁, hn₁⟩ := ih1
    obtain ⟨n₂, hn₂⟩ := ih2
    have hm : ∀ u T, Monotone fun n => treeWeight ψ n u T := fun u T =>
      monotone_nat_of_le_succ fun n => treeWeight_mono hψ n u T
    refine ⟨max n₁ n₂ + 1, ?_⟩
    have hterm : ∀ (y : X) (q : Finset X × Finset X), 0 ≤
        if T₁ ∪ T₂ = q.1 ∪ q.2 ∧ Disjoint q.1 q.2 then ψ u y * treeWeight ψ (max n₁ n₂) u q.1 *
          treeWeight ψ (max n₁ n₂) y q.2 else 0 := by
      intro y q
      split_ifs
      · exact mul_nonneg (mul_nonneg (hψ _ _) (treeWeight_nonneg hψ _ _ _))
          (treeWeight_nonneg hψ _ _ _)
      · exact le_rfl
    calc ψ u y * w₁ * w₂ ≤
          ψ u y * treeWeight ψ (max n₁ n₂) u T₁ * treeWeight ψ (max n₁ n₂) y T₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hn₁.trans (hm _ _ (le_max_left _ _))) (hψ _ _))
            (hn₂.trans (hm _ _ (le_max_right _ _))) (h2.nonneg hψ)
            (mul_nonneg (hψ _ _) (treeWeight_nonneg hψ _ _ _))
      _ = if T₁ ∪ T₂ = (T₁, T₂).1 ∪ (T₁, T₂).2 ∧ Disjoint (T₁, T₂).1 (T₁, T₂).2 then
            ψ u y * treeWeight ψ (max n₁ n₂) u (T₁, T₂).1 *
              treeWeight ψ (max n₁ n₂) y (T₁, T₂).2 else 0 := by simp [hd]
      _ ≤ ∑ q : Finset X × Finset X, _ :=
          single_le_sum (fun q _ => hterm y q) (mem_univ (T₁, T₂))
      _ ≤ ∑ y, ∑ q : Finset X × Finset X, _ :=
          single_le_sum (f := fun y => ∑ q : Finset X × Finset X, _)
            (fun y _ => sum_nonneg fun q _ => hterm y q) (mem_univ y)
      _ ≤ _ := by
          rw [treeWeight]
          exact le_add_of_nonneg_left (by split_ifs <;> norm_num)

omit [Fintype X] in
/-- A tree can be attached at any vertex. -/
theorem WTree.attach {x u y : X} {T₁ T₂ : Finset X} {w₁ w₂ : ℝ} (h1 : WTree ψ x T₁ w₁)
    (hu : u ∈ T₁) (h2 : WTree ψ y T₂ w₂) (hd : Disjoint T₁ T₂) :
    WTree ψ x (T₁ ∪ T₂) (ψ u y * w₁ * w₂) := by
  induction h1 with
  | leaf x =>
    obtain rfl := mem_singleton.1 hu
    exact .node (.leaf u) h2 hd
  | @node x z A B a b ha hb hAB iha ihb =>
    rw [disjoint_union_left] at hd
    rcases mem_union.1 hu with hu | hu
    · have := WTree.node (iha hu hd.1) hb (disjoint_union_left.2 ⟨hAB, hd.2.symm⟩)
      rw [union_right_comm] at this
      convert this using 1
      ring
    · have := WTree.node ha (ihb hu hd.2) (disjoint_union_right.2 ⟨hAB, hd.1⟩)
      rw [← union_assoc] at this
      convert this using 1
      ring

omit [Fintype X] in
/-- A tree can be rooted at any vertex. -/
theorem WTree.reroot (hsymm : ∀ x y, ψ x y = ψ y x) {u x : X} {T : Finset X} {w : ℝ}
    (h : WTree ψ u T w) (hx : x ∈ T) : WTree ψ x T w := by
  induction h generalizing x with
  | leaf u =>
    obtain rfl := mem_singleton.1 hx
    exact .leaf x
  | @node u y A B a b ha hb hAB iha ihb =>
    rcases mem_union.1 hx with hx | hx
    · exact (iha hx).attach ha.root_mem hb hAB
    · have := (ihb hx).attach hb.root_mem ha hAB.symm
      rw [union_comm, hsymm y u] at this
      convert this using 1
      ring

end Trees

/-! ### Hierarchically linked sets -/

section Hier

/-- **Hierarchically linked sets**: points, and disjoint unions of two hierarchically linked sets
with points that are near at a scale at most `4 m ^ 2`, where `m` is the size of the smaller one. -/
inductive Hier (near : ℕ → X → X → Prop) : Finset X → Prop
  | single (x : X) : Hier near {x}
  | join {T₁ T₂ : Finset X} {x y : X} {r : ℕ} : Hier near T₁ → Hier near T₂ → Disjoint T₁ T₂ →
      x ∈ T₁ → y ∈ T₂ → near r x y → r ≤ 4 * (min #T₁ #T₂) ^ 2 → Hier near (T₁ ∪ T₂)

variable {near : ℕ → X → X → Prop}

omit [Fintype X] in
theorem Hier.nonempty {T : Finset X} (h : Hier near T) : T.Nonempty := by
  induction h with
  | single => simp
  | join _ _ _ _ _ _ _ ih1 _ => exact ih1.mono subset_union_left

open Classical in
/-- The weight of an edge. -/
noncomputable def edgeWeight (near : ℕ → X → X → Prop) (Λ : ℝ) (D : ℕ) (x y : X) : ℝ :=
  1 / (2 * Λ * 4 ^ D) * ∑ m ∈ Ioo 0 (Fintype.card X + 1),
    if near (4 * m ^ 2) x y then ((m : ℝ) ^ (2 * D + 2))⁻¹ else 0

variable {Λ : ℝ} {D : ℕ}

omit [DecidableEq X] in
theorem edgeWeight_nonneg (hΛ : 1 ≤ Λ) (x y : X) : 0 ≤ edgeWeight near Λ D x y := by
  refine mul_nonneg (by positivity) (sum_nonneg fun m _ => ?_)
  split_ifs <;> positivity

omit [DecidableEq X] in
theorem edgeWeight_symm (hsymm : ∀ r x y, near r x y → near r y x) (x y : X) :
    edgeWeight near Λ D x y = edgeWeight near Λ D y x := by
  unfold edgeWeight
  refine congrArg _ (sum_congr rfl fun m _ => ?_)
  by_cases h : near (4 * m ^ 2) x y
  · simp [h, hsymm _ _ _ h]
  · have h' : ¬ near (4 * m ^ 2) y x := fun h' => h (hsymm _ _ _ h')
    simp [h, h']

omit [DecidableEq X] in
open Classical in
theorem sum_edgeWeight_le (hΛ : 1 ≤ Λ)
    (hgrowth : ∀ x r, 1 ≤ r → (#(univ.filter (near r x)) : ℝ) ≤ Λ * (r : ℝ) ^ D) (x : X) :
    ∑ y, edgeWeight near Λ D x y ≤ 1 := by
  unfold edgeWeight
  rw [← mul_sum, sum_comm]
  have h1 : ∀ m ∈ Ioo 0 (Fintype.card X + 1),
      ∑ y, (if near (4 * m ^ 2) x y then ((m : ℝ) ^ (2 * D + 2))⁻¹ else 0) ≤
        Λ * 4 ^ D * ((m : ℝ) ^ 2)⁻¹ := by
    intro m hm
    have hm0 : 0 < m := (mem_Ioo.1 hm).1
    have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h2 := hgrowth x (4 * m ^ 2) (by nlinarith)
    push_cast at h2
    calc _ ≤ Λ * (4 * (m : ℝ) ^ 2) ^ D * ((m : ℝ) ^ (2 * D + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by
          rw [mul_pow, ← pow_mul, pow_add]
          field_simp
  have h2 : ∑ m ∈ Ioo 0 (Fintype.card X + 1), ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
    simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (Fintype.card X + 1)
  calc _ ≤ 1 / (2 * Λ * 4 ^ D) * (Λ * 4 ^ D * 2) := by
        refine mul_le_mul_of_nonneg_left ((sum_le_sum h1).trans ?_) (by positivity)
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 := by field_simp

omit [DecidableEq X] in
theorem le_edgeWeight (hΛ : 1 ≤ Λ) {x y : X} {m : ℕ} (hm : 1 ≤ m) (hmX : m ≤ Fintype.card X)
    (h : near (4 * m ^ 2) x y) :
    1 / (2 * Λ * 4 ^ D) * ((m : ℝ) ^ (2 * D + 2))⁻¹ ≤ edgeWeight near Λ D x y := by
  classical
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := single_le_sum (s := Ioo 0 (Fintype.card X + 1))
    (f := fun m : ℕ => if near (4 * m ^ 2) x y then ((m : ℝ) ^ (2 * D + 2))⁻¹ else 0)
    (fun m _ => by split_ifs <;> positivity) (mem_Ioo.2 ⟨hm, by omega⟩ : m ∈ _)
  simpa [h] using this

/-- **A hierarchically linked set has a spanning tree of large weight.** -/
theorem Hier.exists_wTree (hΛ : 1 ≤ Λ) (hsymm : ∀ r x y, near r x y → near r y x)
    (hmono : ∀ r r' x y, r ≤ r' → near r x y → near r' x y) {T : Finset X} (h : Hier near T) :
    ∃ u w, WTree (edgeWeight near Λ D) u T w ∧
      2 ^ (2 * D + 2) * (2 * Λ * 4 ^ D) * (1 / (2 ^ (4 * D + 5) * Λ)) ^ #T *
        (#T : ℝ) ^ (2 * D + 2) ≤ w := by
  set δ : ℝ := 1 / (2 ^ (4 * D + 5) * Λ) with hδ
  have hδ0 : 0 < δ := by positivity
  set c : ℝ := 2 * Λ * 4 ^ D with hc
  have hc0 : 0 < c := by positivity
  induction h with
  | single x =>
    refine ⟨x, _, .leaf x, le_of_eq ?_⟩
    rw [card_singleton, hδ, hc, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    simp only [pow_one, Nat.cast_one, one_pow, mul_one]
    field_simp
    ring
  | @join T₁ T₂ x y r h₁ h₂ hd hx hy hr hrm ih1 ih2 =>
    obtain ⟨u₁, w₁, ht₁, hw₁⟩ := ih1
    obtain ⟨u₂, w₂, ht₂, hw₂⟩ := ih2
    have hψ := edgeWeight_symm (Λ := Λ) (D := D) hsymm
    refine ⟨x, _, .node (ht₁.reroot hψ hx) (ht₂.reroot hψ hy) hd, ?_⟩
    have n₁ := h₁.nonempty.card_pos
    have n₂ := h₂.nonempty.card_pos
    set m := min #T₁ #T₂ with hm
    have hm1 : 1 ≤ m := by omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have he := le_edgeWeight (D := D) hΛ hm1
      ((min_le_left _ _).trans (card_le_univ T₁)) (hmono _ _ _ _ hrm hr)
    have hcard : ((#(T₁ ∪ T₂) : ℕ) : ℝ) * m ≤ 2 * (#T₁ * #T₂) := by
      rw [card_union_of_disjoint hd]
      have : (#T₁ + #T₂) * m ≤ 2 * (#T₁ * #T₂) := by
        rcases le_total #T₁ #T₂ with h | h
        · rw [hm, min_eq_left h]; nlinarith
        · rw [hm, min_eq_right h]; nlinarith
      exact_mod_cast this
    have hpow := pow_le_pow_left₀ (by positivity) hcard (2 * D + 2)
    rw [mul_pow, mul_pow, mul_pow] at hpow
    have hW : 0 ≤ edgeWeight near Λ D x y := edgeWeight_nonneg hΛ x y
    have hB₁ : 0 ≤ 2 ^ (2 * D + 2) * c * δ ^ #T₁ * (#T₁ : ℝ) ^ (2 * D + 2) := by positivity
    have hB₂ : 0 ≤ 2 ^ (2 * D + 2) * c * δ ^ #T₂ * (#T₂ : ℝ) ^ (2 * D + 2) := by positivity
    refine le_trans ?_ (mul_le_mul (mul_le_mul he hw₁ hB₁ hW) hw₂ hB₂
      (mul_nonneg hW (hB₁.trans hw₁)))
    have e : 1 / c * ((m : ℝ) ^ (2 * D + 2))⁻¹ *
        (2 ^ (2 * D + 2) * c * δ ^ #T₁ * (#T₁ : ℝ) ^ (2 * D + 2)) *
        (2 ^ (2 * D + 2) * c * δ ^ #T₂ * (#T₂ : ℝ) ^ (2 * D + 2)) =
        2 ^ (2 * D + 2) * c * δ ^ #(T₁ ∪ T₂) *
          (2 ^ (2 * D + 2) * ((#T₁ : ℝ) ^ (2 * D + 2) * (#T₂ : ℝ) ^ (2 * D + 2)) /
            (m : ℝ) ^ (2 * D + 2)) := by
      rw [card_union_of_disjoint hd, pow_add δ]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rwa [le_div_iff₀ (by positivity)]

open Classical in
/-- **Large hierarchically linked sets are unlikely.** Under local stochastic noise of rate `p` with
`K p ≤ 1`, where `K = 2 ^ (4 D + 5) Λ`, the faults contain a hierarchically linked set with at least
`n₀` points with probability at most `|X| (K p) ^ n₀`. -/
theorem prob_exists_hier_le (hΛ : 1 ≤ Λ) (hsymm : ∀ r x y, near r x y → near r y x)
    (hmono : ∀ r r' x y, r ≤ r' → near r x y → near r' x y)
    (hgrowth : ∀ x r, 1 ≤ r → (#(univ.filter (near r x)) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    {w : Finset X → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : 2 ^ (4 * D + 5) * Λ * p ≤ 1) (n₀ : ℕ) :
    ∑ Φ with ∃ T, Hier near T ∧ T ⊆ Φ ∧ n₀ ≤ #T, w Φ ≤
      Fintype.card X * (2 ^ (4 * D + 5) * Λ * p) ^ n₀ := by
  set K : ℝ := 2 ^ (4 * D + 5) * Λ with hK
  have hK0 : 0 < K := by positivity
  set ψ := edgeWeight near Λ D
  have hψ0 : ∀ x y, 0 ≤ ψ x y := edgeWeight_nonneg hΛ
  let 𝒮 : Finset (Finset X) := univ.filter fun T => Hier near T ∧ n₀ ≤ #T
  refine (h.sum_le_sum_of_exists_subset _ 𝒮 fun Φ ⟨T, hT, hTΦ, hn⟩ =>
    ⟨T, mem_filter.2 ⟨mem_univ _, hT, hn⟩, hTΦ⟩).trans ?_
  -- a common depth for all sets
  have hex : ∀ T : Finset X, ∃ N, T ∈ 𝒮 → ∃ u, (1 / K) ^ #T ≤ treeWeight ψ N u T := by
    intro T
    by_cases hT : T ∈ 𝒮
    · obtain ⟨u, wt, ht, hwt⟩ := (mem_filter.1 hT).2.1.exists_wTree (D := D) hΛ hsymm hmono
      obtain ⟨N, hN⟩ := ht.exists_le_treeWeight hψ0
      refine ⟨N, fun _ => ⟨u, le_trans (le_trans ?_ hwt) hN⟩⟩
      have h1 : (1 : ℝ) ≤ 2 ^ (2 * D + 2) * (2 * Λ * 4 ^ D) := by
        have a1 : (1 : ℝ) ≤ 2 ^ (2 * D + 2) := one_le_pow₀ (by norm_num)
        have a2 : (1 : ℝ) ≤ 4 ^ D := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le a1 (one_le_mul_of_one_le_of_one_le (by linarith) a2)
      have h2 : (1 : ℝ) ≤ (#T : ℝ) ^ (2 * D + 2) :=
        one_le_pow₀ (by exact_mod_cast (mem_filter.1 hT).2.1.nonempty.card_pos)
      calc (1 / K) ^ #T = 1 * (1 / K) ^ #T * 1 := by ring
        _ ≤ _ := by gcongr
    · exact ⟨0, fun h => absurd h hT⟩
  choose N hN using hex
  set M := univ.sup N
  have hM : ∀ T ∈ 𝒮, ∏ _x ∈ T, p ≤ (K * p) ^ n₀ * ∑ u, treeWeight ψ M u T := by
    intro T hT
    obtain ⟨u, hu⟩ := hN T hT
    have h1 : (1 / K) ^ #T ≤ ∑ u, treeWeight ψ M u T :=
      (hu.trans (monotone_nat_of_le_succ (fun n => treeWeight_mono hψ0 n u T)
        (le_sup (mem_univ T)))).trans
        (single_le_sum (fun v _ => treeWeight_nonneg hψ0 M v T) (mem_univ u))
    rw [prod_const]
    calc p ^ #T = (K * p) ^ #T * (1 / K) ^ #T := by
          rw [← mul_pow]
          congr 1
          field_simp
      _ ≤ (K * p) ^ n₀ * ∑ u, treeWeight ψ M u T :=
          mul_le_mul (pow_le_pow_of_le_one (by positivity) hp (mem_filter.1 hT).2.2) h1
            (by positivity) (by positivity)
  calc ∑ T ∈ 𝒮, ∏ _x ∈ T, p ≤ ∑ T ∈ 𝒮, (K * p) ^ n₀ * ∑ u, treeWeight ψ M u T := sum_le_sum hM
    _ ≤ ∑ T, (K * p) ^ n₀ * ∑ u, treeWeight ψ M u T :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun T _ _ =>
          mul_nonneg (by positivity) (sum_nonneg fun u _ => treeWeight_nonneg hψ0 M u T)
    _ = (K * p) ^ n₀ * ∑ u, ∑ T, treeWeight ψ M u T := by rw [← mul_sum, sum_comm]
    _ ≤ (K * p) ^ n₀ * ∑ _u : X, 1 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => ?_) (by positivity)
        exact (sum_treeWeight_le hψ0 (sum_edgeWeight_le hΛ hgrowth) M u).trans (by norm_num)
    _ = _ := by simp [mul_comm]

end Hier

end RGDecoder
