/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ClusterDecoder.Limit
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Quantum LDPC codes on which cluster decoders fail for logarithmically many errors

We give CSS codes with checks of weight at most `5`, qubits in at most `3` checks of each type, one
logical qubit and both distances equal to `d = 2 (2 ^ (j + 1) + j)`, and an error of weight
`2 (j + 1) = O(log d)` for which every output of a cluster decoder is a logical error. So bounded
weights and a large distance do not suffice for union-find decoding to correct a number of errors
linear in the distance, or any power of it.

The code is the hypergraph product of the tree code of
`FTQCLean/FT/Decoding/ClusterDecoder/Limit.lean` with itself, where the tree code has the redundant
check removed, so that its checks are independent. The error is the line of the tree code in one
slice `· × {v}`. The violated checks are the two root edges in this slice.

*Why every output fails.* Summing a vector over the second factor of the product maps the kernel of
the `X`-checks to the kernel of the tree code and the `Z`-stabilizers to `0`. The line maps to
itself. A correction whose checks avoid the middle edge of the line does not contain a qubit over
the end of the line, so the sum of the residual error is not zero at this node; hence the residual
error is not a stabilizer. The regions of the decoder avoid the middle edge, because after `j`
rounds each of the two clusters contains the tree in the slice `v` and is solvable.

## Main results

* `not_mem_of_avoids`: any correction inside a region that avoids the middle edge is a logical
  error. This does not refer to a rule of growth.
* `limit`: the code, its weights and distances, and the failure of every output `IsOutput` of the
  decoder in which only unsolvable clusters grow.
* `limit_ball`: the same for every region that reaches a distance `r + 1` from the violated checks
  only if some cluster of the ball of radius `r` is unsolvable. This covers Algorithm 1 of
  Delfosse–Londe–Beverland, arXiv:2103.08049, in which all clusters grow until all are valid
  (`limit_growAll`), and growth fault by fault in the order of the distance, with any rule for ties.

## What is not covered

A growth in the order of soft information may follow the line before it fills the trees; then it can
decode this error correctly. The statement does not contradict arXiv:2103.08049, which proves that
union-find corrects errors of weight up to `A n ^ α` for specific families of codes.
-/

open Finset Matrix UnionFind

namespace ClusterGrowth

namespace QuantumLimit

open Limit

/-! ### General facts -/

section General

variable {C F : Type*} [Fintype C] [DecidableEq C] [Fintype F]

theorem mem_pairs {H : Matrix C F F2} {U : Finset C} {e : F × C × C} : e ∈ pairs H U ↔
    e.2.1 ∈ FlipDecoder.nbr H e.1 ∧ e.2.2 ∈ FlipDecoder.nbr H e.1 ∧ e.2.1 ∈ U ∧ e.2.2 ∈ U := by
  simp [pairs]

theorem mem_grow {H : Matrix C F F2} {σ : C → F2} {U : Finset C} {c : C} : c ∈ grow H σ U ↔
    c ∈ U ∨ ∃ f, c ∈ FlipDecoder.nbr H f ∧ ∃ d ∈ FlipDecoder.nbr H f,
        d ∈ U ∧ ¬ Solvable H σ (cl H U d) := by
  classical
  unfold grow
  rw [mem_union, mem_filter]
  simp only [mem_univ, true_and]

open Classical in
/-- All clusters absorb the checks that share a fault with them. -/
noncomputable def growAll (H : Matrix C F F2) (U : Finset C) : Finset C :=
  U ∪ univ.filter fun c => ∃ f, c ∈ FlipDecoder.nbr H f ∧ ∃ d ∈ FlipDecoder.nbr H f, d ∈ U

/-- The checks at distance at most `r` from the violated checks. -/
noncomputable def ball (H : Matrix C F F2) (σ : C → F2) (r : ℕ) : Finset C :=
  (growAll H)^[r] (univ.filter fun c => σ c ≠ 0)

theorem mem_ball_succ {H : Matrix C F F2} {σ : C → F2} {r : ℕ} {c : C} :
    c ∈ ball H σ (r + 1) ↔ c ∈ ball H σ r ∨ ∃ f, c ∈ FlipDecoder.nbr H f ∧ ∃ d ∈ FlipDecoder.nbr H
        f,
      d ∈ ball H σ r := by
  classical
  unfold ball
  rw [Function.iterate_succ_apply', growAll, mem_union, mem_filter]
  simp only [mem_univ, true_and]

theorem mem_ball_zero {H : Matrix C F F2} {σ : C → F2} {c : C} : c ∈ ball H σ 0 ↔ σ c ≠ 0 := by
  simp [ball]

theorem ball_mono {H : Matrix C F F2} {σ : C → F2} : Monotone (ball H σ) :=
  monotone_nat_of_le_succ fun _ _ hc => mem_ball_succ.2 (Or.inl hc)

variable {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₂] {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}

theorem hgpHX_mulVec (y : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (c : r₁) (g : n₂) :
    (hgpHX H₁ H₂ *ᵥ y) (c, g) = ∑ f, H₁ c f * y (.inl (f, g)) +
      ∑ c₂, H₂ c₂ g * y (.inr (c, c₂)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHX_apply_inl,
    hgpHX_apply_inr, ite_mul, zero_mul]
  congr 1
  · exact sum_congr rfl fun f _ => by simp
  · rw [sum_comm]
    exact sum_congr rfl fun c₂ _ => by simp

omit [Fintype n₁] [Fintype r₂] in
theorem mem_checks_hgp_inl {c : r₁ × n₂} {f : n₁} {g : n₂} :
    c ∈ FlipDecoder.nbr (hgpHX H₁ H₂) (.inl (f, g)) ↔ H₁ c.1 f ≠ 0 ∧ c.2 = g := by
  obtain ⟨c, g'⟩ := c
  rw [mem_checks, hgpHX_apply_inl]
  by_cases h : g' = g <;> simp [h]

omit [Fintype n₁] [Fintype r₂] in
theorem mem_checks_hgp_inr {c : r₁ × n₂} {c₁ : r₁} {c₂ : r₂}
    (h : c ∈ FlipDecoder.nbr (hgpHX H₁ H₂) (.inr (c₁, c₂))) : c.1 = c₁ := by
  obtain ⟨c, g'⟩ := c
  rw [mem_checks, hgpHX_apply_inr] at h
  by_contra hne
  exact h (ite_eq_right hne)

end General


variable {j : ℕ}

/-! ### The tree code with independent checks -/

/-- The checks: all edges, the middle edge once. -/
abbrev Chk (j : ℕ) : Type := {c : Node j // c ≠ (true, .inr (Fin.last j))}

/-- The parity-check matrix of the tree code. -/
def tree (j : ℕ) : Matrix (Chk j) (Node j) F2 := fun c f => mat j c.val f

/-- The middle edge. -/
def mid (j : ℕ) : Chk j := ⟨(false, .inr (Fin.last j)), by simp⟩

theorem tree_mulVec (y : Node j → F2) (c : Chk j) : (tree j *ᵥ y) c = y c.val + y (up c.val) :=
  mulVec_eq y c.val

theorem tree_kernel {y : Node j → F2} (hy : tree j *ᵥ y = 0) (c d : Node j) : y c = y d := by
  refine kernel (funext fun e => ?_) c d
  rw [mulVec_eq, Pi.zero_apply]
  by_cases he : e = (true, .inr (Fin.last j))
  · have h := congrFun hy (mid j)
    rw [tree_mulVec, Pi.zero_apply] at h
    simp only [mid, up_inr, Fin.val_last, lt_irrefl, dite_false, Bool.not_false] at h
    rw [he]
    simp only [up_inr, Fin.val_last, lt_irrefl, dite_false, Bool.not_true]
    rwa [add_comm]
  · have h := congrFun hy ⟨e, he⟩
    rwa [tree_mulVec, Pi.zero_apply] at h

/-- The height of a node over the leaves; parents are higher. -/
def height : Node j → ℕ
  | (_, .inl n) => 2 ^ (j + 1) - n.val
  | (b, .inr i) => 2 ^ (j + 1) + 1 + i.val + if b then 1 else 0

theorem height_lt (c : Chk j) : height c.val < height (up c.val) := by
  obtain ⟨⟨b, n | i⟩, hc⟩ := c
  · have := n.isLt
    simp only [up_inl]
    split_ifs with h
    · simp only [height]; omega
    · simp only [height]; omega
  · simp only [up_inr]
    split_ifs with h
    · simp only [height]; omega
    · cases b
      · simp [height]
      · have : i = Fin.last j := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        exact absurd (by rw [this]) hc

/-- The checks are independent. -/
theorem transpose_kernel {b : Chk j → F2} (hb : (tree j)ᵀ *ᵥ b = 0) : b = 0 := by
  classical
  by_contra hne
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hne
  obtain ⟨c, hc, hmin⟩ := exists_min_image (univ.filter fun c => b c ≠ 0)
    (fun c => height c.val) ⟨c₀, mem_filter.2 ⟨mem_univ _, hc₀⟩⟩
  have h := congrFun hb c.val
  simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply] at h
  rw [sum_eq_single_of_mem c (mem_univ _) fun d _ hdc => ?_] at h
  · have h1 : tree j c c.val = 1 := by simp [tree, mat]
    rw [h1, one_mul] at h
    exact (mem_filter.1 hc).2 h
  · by_contra hd
    have h2 : tree j d c.val ≠ 0 := left_ne_zero_of_mul hd
    have h3 : b d ≠ 0 := right_ne_zero_of_mul hd
    have h4 : c.val = d.val ∨ c.val = up d.val := mem_checks_iff.1 (mem_checks.2 h2)
    rcases h4 with h4 | h4
    · exact hdc (Subtype.ext h4.symm)
    · have h5 := hmin d (mem_filter.2 ⟨mem_univ _, h3⟩)
      have h6 := height_lt d
      rw [← h4] at h6
      omega

theorem ofCheck_transpose : LinearCode.ofCheck (tree j)ᵀ = ⊥ := by
  ext y
  rw [LinearCode.mem_ofCheck, Submodule.mem_bot]
  exact ⟨transpose_kernel, fun h => h ▸ mulVec_zero _⟩

theorem one_mem : (1 : Node j → F2) ∈ LinearCode.ofCheck (tree j) := by
  rw [LinearCode.mem_ofCheck]
  funext c
  rw [tree_mulVec]
  exact F2.add_self 1

theorem one_ne : (1 : Node j → F2) ≠ 0 :=
  fun h => one_ne_zero (congrFun h (true, .inr 0))

theorem eq_one_of_mem {y : Node j → F2} (hy : y ∈ LinearCode.ofCheck (tree j)) (hne : y ≠ 0) :
    y = 1 := by
  rw [LinearCode.mem_ofCheck] at hy
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
  funext d
  rw [tree_kernel hy d c]
  exact F2.eq_one_of_ne_zero hc

theorem ofCheck_eq_span : LinearCode.ofCheck (tree j) = Submodule.span F2 {1} := by
  ext y
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hy
    by_cases h : y = 0
    · exact ⟨0, by rw [zero_smul, h]⟩
    · exact ⟨1, by rw [one_smul, eq_one_of_mem hy h]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.smul_mem _ _ one_mem

/-- The number of nodes, which is the distance. -/
abbrev dist (j : ℕ) : ℕ := 2 * (2 ^ (j + 1) + j)

theorem hammingNorm_one : hammingNorm (1 : Node j → F2) = dist j := by
  have h1 := Nat.one_le_two_pow (n := j + 1)
  have : hammingNorm (1 : Node j → F2) = Fintype.card (Node j) := by
    simp [hammingNorm]
  rw [this, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  simp only [dist]
  omega

theorem minDist_tree :
    ClassicalCode.minDist (LinearCode.ofCheck (tree j) : Set (Node j → F2)) = (dist j : ℕ) := by
  refine le_antisymm ?_ ?_
  · rw [← hammingNorm_one]
    exact LinearCode.minDist_le_hammingNorm _ one_mem one_ne
  · rw [LinearCode.natCast_le_minDist_iff]
    intro y hy hne
    rw [eq_one_of_mem hy hne, hammingNorm_one]

theorem finrank_tree : Module.finrank F2 (LinearCode.ofCheck (tree j)) = 1 := by
  rw [ofCheck_eq_span]
  exact finrank_span_singleton one_ne

theorem colWeightLe_tree : (tree j).ColWeightLe 3 := by
  intro f
  refine le_trans ?_ (card_checks_le f)
  refine card_le_card_of_injOn Subtype.val (fun c hc => ?_) Subtype.val_injective.injOn
  exact mem_checks.2 (mem_filter.1 hc).2

theorem rowWeightLe_tree : (tree j).RowWeightLe 2 := by
  classical
  intro c
  refine (card_le_card (t := {c.val, up c.val}) fun f hf => ?_).trans card_le_two
  have := mem_checks_iff.1 (mem_checks.2 (mem_filter.1 hf).2)
  simpa using this

/-! ### The product code -/

/-- The qubits. -/
abbrev Qubit (j : ℕ) : Type := (Node j × Node j) ⊕ (Chk j × Chk j)

/-- The code: the hypergraph product of the tree code with itself. -/
def code (j : ℕ) : CSSCode (Qubit j) := CSSCode.hgp (tree j) (tree j)

/-- The `X`-checks, which detect `Z`-errors. -/
abbrev HX (j : ℕ) : Matrix (Chk j × Node j) (Qubit j) F2 := hgpHX (tree j) (tree j)

theorem numLogical_code : (code j).toStabCode.numLogical = 1 := by
  rw [code, CSSCode.numLogical_hgp, finrank_tree, ofCheck_transpose, finrank_bot]

theorem xDistance_code : (code j).xDistance = (dist j : ℕ) := by
  refine le_antisymm ?_ ?_
  · refine (CSSCode.xDistance_hgp_le_right _ _ fun h => ?_).trans minDist_tree.le
    have hf := finrank_tree (j := j)
    rw [h, finrank_bot] at hf
    omega
  · have hlb := CSSCode.min_minDist_le_xDistance_hgp (tree j) (tree j)
    rwa [minDist_tree, ofCheck_transpose, LinearCode.minDist_bot, min_top_right] at hlb

theorem zDistance_code : (code j).zDistance = (dist j : ℕ) := by
  rw [code, CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact xDistance_code

/-- The sum over the second factor. -/
def proj (y : Qubit j → F2) (f : Node j) : F2 := ∑ g, y (.inl (f, g))

theorem proj_add (x y : Qubit j → F2) : proj (x + y) = proj x + proj y :=
  funext fun _ => sum_add_distrib

/-- The sum of a vector of the kernel is constant. -/
theorem proj_kernel {y : Qubit j → F2} (hy : HX j *ᵥ y = 0) (c d : Node j) :
    proj y c = proj y d := by
  refine tree_kernel (funext fun c => ?_) c d
  have h := fun g => hgpHX_mulVec (H₁ := tree j) (H₂ := tree j) y c g
  have h2 : ∀ c₂ : Chk j, ∑ g, tree j c₂ g = 0 := by
    intro c₂
    have h3 := tree_mulVec (1 : Node j → F2) c₂
    simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at h3
    exact h3.trans (F2.add_self 1)
  have h4 : ∑ g, (HX j *ᵥ y) (c, g) = 0 := by simp [hy]
  simp_rw [h, sum_add_distrib] at h4
  have h5 : ∑ g, ∑ c₂, tree j c₂ g * y (.inr (c, c₂)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun c₂ _ => by rw [← sum_mul, h2, zero_mul]
  rw [h5, add_zero, sum_comm] at h4
  simp only [mulVec, dotProduct, proj, mul_sum, Pi.zero_apply]
  exact h4

/-- The sum of a stabilizer is zero. -/
theorem proj_stabilizer {y : Qubit j → F2} (hy : y ∈ (code j).C_Z) : proj y = 0 := by
  change y ∈ Submodule.span F2 (Set.range (hgpHZ (tree j) (tree j)).row) at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨f₀, c₂⟩, rfl⟩ := hy
    funext f
    simp only [proj, Matrix.row, hgpHZ_apply_inl, Pi.zero_apply]
    by_cases h : f₀ = f
    · simp only [h, ite_true]
      have h3 := tree_mulVec (1 : Node j → F2) c₂
      simp only [mulVec, dotProduct, Pi.one_apply, mul_one] at h3
      exact h3.trans (F2.add_self 1)
    · simp [h]
  | zero => funext f; simp [proj]
  | add x y _ _ hx hy => rw [proj_add, hx, hy, add_zero]
  | smul a y _ hy =>
    funext f
    have := congrFun hy f
    simp only [proj, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [← mul_sum, this, mul_zero]

/-- The error: the line in the slice `v`. -/
def err (v : Node j) : Qubit j → F2
  | .inl (f, g) => if g = v then line j f else 0
  | .inr _ => 0

theorem proj_err (v : Node j) : proj (err v) = line j := by
  funext f
  simp [proj, err]

theorem hammingNorm_err (v : Node j) : hammingNorm (err v) = 2 * (j + 1) := by
  classical
  have h : (univ.filter fun q => err v q ≠ 0) = (univ : Finset (Bool × Fin (j + 1))).image
      fun a => (.inl (((a.1, .inr a.2) : Node j), v) : Qubit j) := by
    ext q
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨-, hq⟩
      obtain ⟨⟨b, n | i⟩, g⟩ | q := q
      · exact absurd (by simp [err, line]) hq
      · by_cases hg : g = v
        · exact ⟨(b, i), mem_univ _, by rw [hg]⟩
        · exact absurd (by simp [err, hg]) hq
      · exact absurd rfl hq
    · rintro ⟨a, -, rfl⟩
      exact ⟨mem_univ _, by simp [err, line]⟩
  rw [hammingNorm, h, card_image_of_injective _ fun a b h => by
    simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, and_true] at h
    exact Prod.ext h.1 h.2]
  simp

/-! ### Corrections that avoid the middle edge -/

/-- The region contains no check over the middle edge. -/
def Avoids (U : Finset (Chk j × Node j)) : Prop := ∀ c ∈ U, c.1 ≠ mid j

theorem mem_checks_inl {c : Chk j × Node j} {f g : Node j} :
    c ∈ FlipDecoder.nbr (HX j) (.inl (f, g)) ↔ (f = c.1.val ∨ f = up c.1.val) ∧ c.2 = g := by
  rw [mem_checks_hgp_inl, ← mem_checks_iff, mem_checks]
  rfl

theorem mem_checks_inr {c : Chk j × Node j} {c₁ c₂ : Chk j}
    (h : c ∈ FlipDecoder.nbr (HX j) (.inr (c₁, c₂))) : c.1 = c₁ := mem_checks_hgp_inr h

/-- **A correction without a qubit over the end of the line is a logical error.** Let `x` have the
syndrome of the line in a slice and not contain a qubit over the middle edge's node. Then the
residual error commutes with all checks and is not a stabilizer. -/
theorem not_mem_of_end {v : Node j} {x : Qubit j → F2} (hx : ∀ g, x (.inl ((mid j).val, g)) = 0)
    (hsyn : HX j *ᵥ x = HX j *ᵥ err v) :
    HX j *ᵥ (err v + x) = 0 ∧ err v + x ∉ (code j).C_Z := by
  have hker : HX j *ᵥ (err v + x) = 0 := by rw [mulVec_add, hsyn, F2.vec_add_self]
  refine ⟨hker, fun hmem => ?_⟩
  have h0 := congrFun (proj_stabilizer hmem) (mid j).val
  have hend : proj x (mid j).val = 0 := sum_eq_zero fun g _ => hx g
  rw [proj_add, Pi.add_apply, hend, add_zero, proj_err] at h0
  exact one_ne_zero h0

/-- **A correction that avoids the middle edge is a logical error.** Let `x` have the syndrome of
the line in a slice, and let the checks of every qubit of `x` lie in a region that avoids the middle
edge. Then the residual error commutes with all checks and is not a stabilizer. -/
theorem not_mem_of_avoids {v : Node j} {U : Finset (Chk j × Node j)} (hU : Avoids U)
    {x : Qubit j → F2} (hx : ∀ q, x q ≠ 0 → FlipDecoder.nbr (HX j) q ⊆ U)
    (hsyn : HX j *ᵥ x = HX j *ᵥ err v) :
    HX j *ᵥ (err v + x) = 0 ∧ err v + x ∉ (code j).C_Z := by
  refine not_mem_of_end (fun g => ?_) hsyn
  by_contra hne
  exact hU _ (hx _ hne ((mem_checks_inl (c := (mid j, g))).2 ⟨Or.inl rfl, rfl⟩)) rfl

/-! ### Growth -/

/-- The root edge on one side. -/
def root (b : Bool) : Chk j :=
  ⟨(b, .inl ⟨0, by have := Nat.one_lt_two_pow (n := j + 1) (by omega); omega⟩), by simp⟩

/-- An edge of a tree. -/
def leaf (b : Bool) (n : Fin (2 ^ (j + 1) - 1)) : Chk j := ⟨(b, .inl n), by simp⟩

/-- The violated checks are the root edges in the slice `v`. -/
theorem syndrome_err (v : Node j) (c : Chk j × Node j) :
    (HX j *ᵥ err v) c = if c.2 = v ∧ ∃ b, c.1 = root b then 1 else 0 := by
  obtain ⟨c, g⟩ := c
  have h : (HX j *ᵥ err v) (c, g) = if g = v then (tree j *ᵥ line j) c else 0 := by
    rw [hgpHX_mulVec]
    simp only [err, mul_zero, sum_const_zero, add_zero]
    split_ifs
    · rfl
    · simp only [mul_zero, sum_const_zero]
  rw [h]
  by_cases hg : g = v
  · simp only [hg, ite_true, true_and]
    refine (syndrome_line c.val).trans (if_congr ?_ rfl rfl)
    obtain ⟨⟨b, u⟩, hc⟩ := c
    constructor
    · rintro ⟨n, hn, h0⟩
      simp only at hn
      subst hn
      exact ⟨b, Subtype.ext (by simp [root, Fin.ext_iff, h0])⟩
    · rintro ⟨b', h'⟩
      have h1 := congrArg Subtype.val h'
      simp only [root, Prod.mk.injEq] at h1
      exact ⟨_, h1.2, rfl⟩
  · simp [hg]

/-- One step along the line between checks of one qubit. -/
theorem le_of_checks {q : Qubit j} {c d : Chk j × Node j} (hc : c ∈ FlipDecoder.nbr (HX j) q)
    (hd : d ∈ FlipDecoder.nbr (HX j) q) {s : ℕ} (hds : ∀ b i, d.1.val = (b, .inr i) → i.val < s)
    {b : Bool} {i : Fin (j + 1)} (hci : c.1.val = (b, .inr i)) : i.val < s + 1 := by
  obtain ⟨f, g⟩ | ⟨c₁, c₂⟩ := q
  · have hc := (mem_checks_inl.1 hc).1
    have hd := (mem_checks_inl.1 hd).1
    rw [hci] at hc
    generalize d.1.val = e at hd hds
    -- a node of the line that is the edge `e` or its parent
    have key : ∀ (b : Bool) (i : Fin (j + 1)), ((b, .inr i) : Node j) = e ∨
        ((b, .inr i) : Node j) = up e → i.val ≤ s := by
      rintro b i (rfl | h)
      · exact (hds b i rfl).le
      · obtain ⟨b', n | i'⟩ := e
        · simp only [up_inl] at h
          split_ifs at h
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.2]; simp
          · simp at h
        · have h1 := hds b' i' rfl
          simp only [up_inr] at h
          split_ifs at h
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.2]; simp only; omega
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.2]; omega
    rcases hc with rfl | rfl
    · exact Nat.lt_succ_of_le (key b i hd)
    · by_cases hi : i.val + 1 < j + 1
      · rw [up_inr, dite_eq_left hi] at hd
        have h1 := key b ⟨i.val + 1, hi⟩ hd
        simp only at h1
        omega
      · rw [up_inr, dite_eq_right hi] at hd
        exact Nat.lt_succ_of_le (key (!b) i hd)
  · rw [mem_checks_inr hc, ← mem_checks_inr hd] at hci
    exact (hds b i hci).trans (Nat.lt_succ_self s)

/-- While the middle edge is avoided, every cluster stays on one side. -/
theorem side_eq {U : Finset (Chk j × Node j)} (hU : Avoids U) {c d : Chk j × Node j}
    (hd : d ∈ cl (HX j) U c) : d.1.val.1 = c.1.val.1 := by
  have hside : ∀ {a : Chk j × Node j} {f g : Node j}, a ∈ U →
      a ∈ FlipDecoder.nbr (HX j) (.inl (f, g)) → a.1.val.1 = f.1 := by
    rintro ⟨⟨⟨b, u⟩, ha'⟩, g'⟩ f g ha haf
    have hne := hU _ ha
    rcases (mem_checks_inl.1 haf).1 with rfl | rfl
    · rfl
    · obtain n | i := u
      · simp only [up_inl]
        split_ifs <;> rfl
      · simp only [up_inr]
        split_ifs with h
        · rfl
        · have hi : i = Fin.last j := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst hi
          cases b
          · exact absurd rfl hne
          · exact absurd rfl ha'
  obtain ⟨p⟩ := mem_cluster.1 hd
  induction p with
  | nil => rfl
  | @cons u v w hadj p ih =>
    obtain ⟨-, e, he, hfoot⟩ := hadj
    obtain ⟨h1, h2, h3, h4⟩ := mem_pairs.1 he
    have h5 : e.2.1.1.val.1 = e.2.2.1.val.1 := by
      obtain ⟨q, a, a'⟩ := e
      simp only at h1 h2 h3 h4 ⊢
      obtain ⟨f, g⟩ | ⟨c₁, c₂⟩ := q
      · exact (hside h3 h1).trans (hside h4 h2).symm
      · rw [mem_checks_inr h1, mem_checks_inr h2]
    rw [ih (mem_cluster.2 ⟨p⟩)]
    rcases Sym2.eq_iff.1 hfoot with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [← h', ← h]; exact h5.symm
    · rw [← h', ← h]; exact h5

/-- A cluster is solvable if it avoids the middle edge and contains the whole tree in the slice `v`
whenever it contains the root edge. -/
theorem solvable_of_tree {U : Finset (Chk j × Node j)} (hU : Avoids U) {v : Node j}
    {c : Chk j × Node j} (h : ∀ b, (root b, v) ∈ cl (HX j) U c →
      ∀ n, (leaf b n, v) ∈ cl (HX j) U c) :
    Solvable (HX j) (HX j *ᵥ err v) (cl (HX j) U c) := by
  classical
  by_cases hb : ∃ b, (root b, v) ∈ cl (HX j) U c
  swap
  · push Not at hb
    refine ⟨0, fun f hf => absurd rfl hf, fun d hd => ?_⟩
    rw [mulVec_zero, Pi.zero_apply, syndrome_err, ite_eq_right]
    rintro ⟨h1, b, h2⟩
    exact hb b (by rw [← h2, ← h1]; exact hd)
  obtain ⟨b, hb⟩ := hb
  have htree := h b hb
  have hbc : b = c.1.val.1 := side_eq hU hb
  -- flip the tree in the slice `v`
  let a : Node j → F2 := fun f => if f.1 = b ∧ ∃ n, f.2 = .inl n then 1 else 0
  let x : Qubit j → F2 := fun q => q.elim (fun p => if p.2 = v then a p.1 else 0) fun _ => 0
  refine ⟨x, fun q hq d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨⟨b', u⟩, g⟩ | q := q
    swap
    · exact absurd rfl hq
    have hg : g = v := by
      by_contra hg
      exact hq (by simp [x, hg])
    obtain ⟨rfl, n, rfl⟩ : b' = b ∧ ∃ n, u = .inl n := by
      by_contra h'
      exact hq (by simp only [x, Sum.elim_inl, hg, ite_true, a]; exact ite_eq_right h')
    obtain ⟨⟨⟨b₁, u₁⟩, hd₁⟩, g₁⟩ := d
    obtain ⟨h1, h2⟩ := mem_checks_inl.1 hd
    simp only at h1 h2
    have : ∃ m, (b₁, u₁) = ((b', .inl m) : Node j) := by
      rcases h1 with h1 | h1
      · exact ⟨n, h1.symm⟩
      · obtain m | i := u₁
        · refine ⟨m, ?_⟩
          simp only [up_inl] at h1
          split_ifs at h1 <;> exact Prod.ext (congrArg Prod.fst h1).symm rfl
        · simp only [up_inr] at h1
          split_ifs at h1 <;> simp at h1
    obtain ⟨m, hm⟩ := this
    have h3 := htree m
    rw [h2, hg]
    convert h3 using 2
    exact Subtype.ext hm
  · have hdb : d.1.val.1 = b := (side_eq hU hd).trans hbc.symm
    obtain ⟨d, g⟩ := d
    have hval : (HX j *ᵥ x) (d, g) = if g = v then a d.val + a (up d.val) else 0 := by
      rw [hgpHX_mulVec]
      simp only [x, Sum.elim_inl, Sum.elim_inr, mul_zero, sum_const_zero, add_zero]
      split_ifs
      · exact tree_mulVec a d
      · simp only [mul_zero, sum_const_zero]
    rw [hval, syndrome_err]
    by_cases hg : g = v
    swap
    · simp [hg]
    simp only [hg, ite_true, true_and]
    obtain ⟨⟨b', n | i⟩, hd'⟩ := d
    · simp only at hdb
      subst hdb
      by_cases h0 : n.val = 0
      · have h1 : ∃ b₁, (⟨(b', .inl n), hd'⟩ : Chk j) = root b₁ :=
          ⟨b', Subtype.ext (by simp [root, Fin.ext_iff, h0])⟩
        rw [ite_eq_left h1]
        simp [a, up_inl, h0]
      · have h1 : ¬ ∃ b₁, (⟨(b', .inl n), hd'⟩ : Chk j) = root b₁ := by
          rintro ⟨b₁, h2⟩
          have h3 := congrArg Subtype.val h2
          simp [root, Fin.ext_iff, h0] at h3
        rw [ite_eq_right h1]
        simp [a, up_inl, h0, F2.add_self]
    · have h1 : ¬ ∃ b₁, (⟨(b', .inr i), hd'⟩ : Chk j) = root b₁ := by
        rintro ⟨b₁, h2⟩
        have h3 := congrArg Subtype.val h2
        simp [root] at h3
      have h2 : ∀ m, (up ((b', .inr i) : Node j)).2 ≠ .inl m := by
        intro m
        simp only [up_inr]
        split_ifs <;> simp
      rw [ite_eq_right h1]
      simp [a, h2]

/-- An edge of the tree shares a qubit of the slice with its parent edge. -/
theorem exists_parent {b : Bool} {n : Fin (2 ^ (j + 1) - 1)} (h0 : n.val ≠ 0) (v : Node j) :
    ∃ (m : Fin (2 ^ (j + 1) - 1)) (q : Qubit j), m.val = (n.val - 1) / 2 ∧
      (leaf b m, v) ∈ FlipDecoder.nbr (HX j) q ∧ (leaf b n, v) ∈ FlipDecoder.nbr (HX j) q := by
  have hlt : (n.val - 1) / 2 < 2 ^ (j + 1) - 1 := by have := n.isLt; omega
  refine ⟨⟨(n.val - 1) / 2, hlt⟩, .inl ((b, .inl ⟨(n.val - 1) / 2, hlt⟩), v), rfl, ?_, ?_⟩
  · exact mem_checks_inl.2 ⟨Or.inl rfl, rfl⟩
  · refine mem_checks_inl.2 ⟨Or.inr ?_, rfl⟩
    simp only [leaf, up_inl, h0, ite_false]

theorem leaf_eq_root {b : Bool} {n : Fin (2 ^ (j + 1) - 1)} (h0 : n.val = 0) :
    leaf b n = root b := Subtype.ext (by simp [leaf, root, Fin.ext_iff, h0])

/-! ### Only unsolvable clusters grow -/

section Decoder

variable (v : Node j)

theorem ne_line_of_syndrome {c : Chk j × Node j} (hc : (HX j *ᵥ err v) c ≠ 0) {b : Bool}
    {i : Fin (j + 1)} : c.1.val ≠ (b, .inr i) := by
  intro hi
  rw [syndrome_err] at hc
  refine hc (ite_eq_right ?_)
  rintro ⟨-, b', h2⟩
  rw [h2] at hi
  simp [root] at hi

theorem lt_of_mem_region (s : ℕ) : ∀ c ∈ region (HX j) (HX j *ᵥ err v) s, ∀ b i,
    c.1.val = (b, .inr i) → i.val < s := by
  classical
  induction s with
  | zero =>
    intro c hc b i hi
    exact absurd hi (ne_line_of_syndrome v (mem_filter.1 hc).2)
  | succ s ih =>
    intro c hc b i hi
    rw [region_succ] at hc
    rcases mem_grow.1 hc with hc | ⟨q, hcq, d, hdq, hd, -⟩
    · exact (ih c hc b i hi).trans (Nat.lt_succ_self s)
    · exact le_of_checks hcq hdq (ih d hd) hi

theorem avoids_of_lt {U : Finset (Chk j × Node j)}
    (h : ∀ c ∈ U, ∀ b i, c.1.val = (b, .inr i) → i.val < j) : Avoids U := by
  intro c hc hm
  have := h c hc false (Fin.last j) (by rw [hm]; rfl)
  simp at this

theorem tree_mem (b : Bool) (s : ℕ) (hact : ∀ s' < s, ¬ Solvable (HX j) (HX j *ᵥ err v)
      (clAt (HX j) (HX j *ᵥ err v) s' (root b, v))) :
    ∀ n : Fin (2 ^ (j + 1) - 1), n.val + 1 < 2 ^ (s + 1) →
      (leaf b n, v) ∈ clAt (HX j) (HX j *ᵥ err v) s (root b, v) := by
  induction s with
  | zero =>
    intro n hn
    rw [leaf_eq_root (by simp at hn; omega)]
    exact self_mem_cluster _ _
  | succ s ih =>
    intro n hn
    by_cases h0 : n.val = 0
    · rw [leaf_eq_root h0]
      exact self_mem_cluster _ _
    · obtain ⟨m, q, hm, hmq, hnq⟩ := exists_parent (b := b) h0 v
      have hn' := hn.trans_eq (pow_succ 2 (s + 1))
      have hmem := ih (fun s' hs' => hact s' (hs'.trans (Nat.lt_succ_self s))) m (by
        rw [hm]; omega)
      have hact' : ¬ Solvable (HX j) (HX j *ᵥ err v)
          (clAt (HX j) (HX j *ᵥ err v) s (leaf b m, v)) := by
        rw [clAt_eq hmem]; exact hact s (Nat.lt_succ_self s)
      have hreg : (leaf b m, v) ∈ region (HX j) (HX j *ᵥ err v) s := by
        by_contra h
        exact hact' (solvable_of_notMem h)
      rw [← clAt_eq (clAt_mono (Nat.le_succ s) _ hmem)]
      exact checks_subset_of_not_solvable hmq hreg hact' hnq

theorem solvable_at (c : Chk j × Node j) :
    Solvable (HX j) (HX j *ᵥ err v) (clAt (HX j) (HX j *ᵥ err v) j c) := by
  by_contra hact
  obtain ⟨u, hu, hcore⟩ := exists_core hact
  have h1 := hcore.1
  rw [syndrome_err] at h1
  obtain ⟨h2, b, h3⟩ : u.2 = v ∧ ∃ b, u.1 = root b := by
    by_contra h
    exact h1 (ite_eq_right h)
  obtain rfl : u = (root b, v) := Prod.ext h3 h2
  have hU := avoids_of_lt (lt_of_mem_region v j)
  rw [← clAt_eq hu] at hact
  refine hact (solvable_of_tree hU fun b' hb' n => ?_)
  have hbb : b' = b := side_eq hU hb'
  subst hbb
  exact tree_mem v b' j (fun s hs => hcore.2 s (hs.trans (Nat.lt_succ_self j))) n
    (by have := n.isLt; omega)

theorem region_eq {s : ℕ} (hs : j ≤ s) :
    region (HX j) (HX j *ᵥ err v) s = region (HX j) (HX j *ᵥ err v) j := by
  classical
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    rw [region_succ, ih]
    refine Subset.antisymm (fun c hc => ?_) fun c hc => mem_grow.2 (Or.inl hc)
    rcases mem_grow.1 hc with hc | ⟨q, -, d, -, -, hact⟩
    · exact hc
    · exact absurd (solvable_at v d) hact

theorem le_lastRound : j ≤ lastRound (Chk j × Node j) := by
  have h : Fintype.card (Fin (j + 1)) ≤ Fintype.card (Chk j × Node j) :=
    Fintype.card_le_of_injective (fun i => (mid j, (true, .inr i))) fun a b h => by
      simpa using h
  rw [Fintype.card_fin] at h
  exact (Nat.le_succ j).trans h

/-- The node at the end of the line has another check. -/
theorem exists_child (g : Node j) : ∃ c : Chk j × Node j, c.1 ≠ mid j ∧
    c ∈ FlipDecoder.nbr (HX j) (.inl ((mid j).val, g)) := by
  by_cases h0 : j = 0
  · subst h0
    refine ⟨(root false, g), fun h => ?_, mem_checks_inl.2 ⟨Or.inr ?_, rfl⟩⟩
    · have := congrArg Subtype.val h
      simp [root, mid] at this
    · exact (ite_eq_left rfl).symm
  · have hlt : j - 1 < j + 1 := by omega
    refine ⟨(⟨(false, .inr ⟨j - 1, hlt⟩), by simp⟩, g), fun h => ?_,
      mem_checks_inl.2 ⟨Or.inr ?_, rfl⟩⟩
    · have := congrArg Subtype.val h
      simp only [mid, Prod.mk.injEq, Sum.inr.injEq, Fin.ext_iff, Fin.val_last, true_and] at this
      omega
    · have h1 : j - 1 + 1 < j + 1 := by omega
      simp only [mid, up_inr, h1, dite_true, Prod.mk.injEq, Sum.inr.injEq, Fin.ext_iff,
        Fin.val_last, true_and]
      omega

/-- **Every output is a logical error**, if only unsolvable clusters grow. -/
theorem not_mem_of_isOutput {x : Qubit j → F2} (hx : IsOutput (HX j) (HX j *ᵥ err v) x) :
    HX j *ᵥ (err v + x) = 0 ∧ err v + x ∉ (code j).C_Z := by
  refine not_mem_of_end (fun g => ?_) hx.2
  by_contra hne
  obtain ⟨c, hc⟩ := hx.1 _ hne
  obtain ⟨d, hd, hdq⟩ := exists_child g
  have h1 := hc ((mem_checks_inl (c := (mid j, g))).2 ⟨Or.inl rfl, rfl⟩)
  have h2 := hc hdq
  rw [clAt, region_eq v le_lastRound] at h1 h2
  have hU : (mid j, g) ∉ region (HX j) (HX j *ᵥ err v) j := fun h =>
    avoids_of_lt (lt_of_mem_region v j) _ h rfl
  rw [cl, ← cluster_eq_of_mem h1] at h2
  exact hd (congrArg Prod.fst (eq_of_mem_cl hU h2))

/-! ### Growth in the order of the distance -/

theorem lt_of_mem_ball (s : ℕ) : ∀ c ∈ ball (HX j) (HX j *ᵥ err v) s, ∀ b i,
    c.1.val = (b, .inr i) → i.val < s := by
  induction s with
  | zero =>
    intro c hc b i hi
    exact absurd hi (ne_line_of_syndrome v (mem_ball_zero.1 hc))
  | succ s ih =>
    intro c hc b i hi
    rcases mem_ball_succ.1 hc with hc | ⟨q, hcq, d, hdq, hd⟩
    · exact (ih c hc b i hi).trans (Nat.lt_succ_self s)
    · exact le_of_checks hcq hdq (ih d hd) hi

theorem root_mem_ball (b : Bool) (s : ℕ) : (root b, v) ∈ ball (HX j) (HX j *ᵥ err v) s := by
  refine ball_mono (Nat.zero_le s) (mem_ball_zero.2 ?_)
  rw [syndrome_err, ite_eq_left ⟨rfl, b, rfl⟩]
  exact one_ne_zero

theorem tree_mem_ball (b : Bool) (s : ℕ) : ∀ n : Fin (2 ^ (j + 1) - 1), n.val + 1 < 2 ^ (s + 1) →
    (leaf b n, v) ∈ ball (HX j) (HX j *ᵥ err v) s ∧
      (leaf b n, v) ∈ cl (HX j) (ball (HX j) (HX j *ᵥ err v) s) (root b, v) := by
  induction s with
  | zero =>
    intro n hn
    rw [leaf_eq_root (by simp at hn; omega)]
    exact ⟨root_mem_ball v b 0, self_mem_cluster _ _⟩
  | succ s ih =>
    intro n hn
    by_cases h0 : n.val = 0
    · rw [leaf_eq_root h0]
      exact ⟨root_mem_ball v b _, self_mem_cluster _ _⟩
    · obtain ⟨m, q, hm, hmq, hnq⟩ := exists_parent (b := b) h0 v
      have hn' := hn.trans_eq (pow_succ 2 (s + 1))
      obtain ⟨h1, h2⟩ := ih m (by rw [hm]; omega)
      have h3 := mem_ball_succ.2 (Or.inr ⟨q, hnq, _, hmq, h1⟩)
      refine ⟨h3, ?_⟩
      have h4 := cluster_mono (pairs_mono (H := HX j)
        (ball_mono (H := HX j) (σ := HX j *ᵥ err v) (Nat.le_succ s))) _ h2
      rw [cl, ← cluster_eq_of_mem h4]
      exact mem_cl_of_checks hmq hnq (ball_mono (Nat.le_succ s) h1) h3

/-- All clusters of the ball of radius `j` are solvable. -/
theorem solvable_ball (c : Chk j × Node j) : Solvable (HX j) (HX j *ᵥ err v)
    (cl (HX j) (ball (HX j) (HX j *ᵥ err v) j) c) := by
  refine solvable_of_tree (avoids_of_lt (lt_of_mem_ball v j)) fun b hb n => ?_
  rw [cl, ← cluster_eq_of_mem hb]
  exact (tree_mem_ball v b j n (by have := n.isLt; omega)).2

end Decoder

/-! ### The theorems -/

/-- **Bounded weights and a large distance do not suffice for cluster decoding.** The code `code j`
has one logical qubit, checks of weight at most `5`, qubits in at most `3` checks of each type, and
both distances equal to `d = 2 (2 ^ (j + 1) + j)`. There is a `Z`-error of weight `2 (j + 1)` for
which the decoder has an output, and every output `x`, whatever solutions are chosen in the
clusters, leaves a residual error that commutes with the checks and is not a stabilizer. -/
theorem limit (j : ℕ) :
    ((HX j).RowWeightLe 5 ∧ (HX j).ColWeightLe 3 ∧
      (hgpHZ (tree j) (tree j)).RowWeightLe 5 ∧ (hgpHZ (tree j) (tree j)).ColWeightLe 3) ∧
    (code j).toStabCode.numLogical = 1 ∧
    (code j).xDistance = (dist j : ℕ) ∧ (code j).zDistance = (dist j : ℕ) ∧
    ∃ z : Qubit j → F2, hammingNorm z = 2 * (j + 1) ∧
      (∃ x, IsOutput (HX j) (HX j *ᵥ z) x) ∧
      ∀ x, IsOutput (HX j) (HX j *ᵥ z) x → HX j *ᵥ (z + x) = 0 ∧ z + x ∉ (code j).C_Z :=
  ⟨⟨rowWeightLe_hgpHX rowWeightLe_tree colWeightLe_tree,
    colWeightLe_hgpHX colWeightLe_tree rowWeightLe_tree,
    rowWeightLe_hgpHZ colWeightLe_tree rowWeightLe_tree,
    colWeightLe_hgpHZ rowWeightLe_tree colWeightLe_tree⟩,
    numLogical_code, xDistance_code, zDistance_code, err (true, .inr 0), hammingNorm_err _,
    exists_isOutput rfl, fun _ hx => not_mem_of_isOutput _ hx⟩

/-- **Growth in the order of the distance.** Let the region `U` contain a check outside the ball of
radius `r` around the violated checks only if some cluster of this ball is unsolvable. Then every
correction whose qubits have all their checks in `U` is a logical error. -/
theorem limit_ball (v : Node j) {U : Finset (Chk j × Node j)}
    (hU : ∀ c ∈ U, ∀ r, c ∉ ball (HX j) (HX j *ᵥ err v) r → ∃ d, ¬ Solvable (HX j) (HX j *ᵥ err v)
      (cl (HX j) (ball (HX j) (HX j *ᵥ err v) r) d))
    {x : Qubit j → F2} (hx : ∀ q, x q ≠ 0 → FlipDecoder.nbr (HX j) q ⊆ U)
    (hsyn : HX j *ᵥ x = HX j *ᵥ err v) :
    HX j *ᵥ (err v + x) = 0 ∧ err v + x ∉ (code j).C_Z := by
  refine not_mem_of_avoids (U := U) (fun c hc => ?_) hx hsyn
  refine avoids_of_lt (lt_of_mem_ball v j) c ?_
  by_contra h
  obtain ⟨d, hd⟩ := hU c hc j h
  exact hd (solvable_ball v d)

/-- **All clusters grow until all are solvable** (Algorithm 1 of Delfosse–Londe–Beverland,
arXiv:2103.08049). Let `r` be the first radius at which all clusters are solvable. Then every
correction inside the ball of radius `r` is a logical error. -/
theorem limit_growAll (v : Node j) {r : ℕ}
    (hr : ∀ s < r, ∃ d, ¬ Solvable (HX j) (HX j *ᵥ err v)
      (cl (HX j) (ball (HX j) (HX j *ᵥ err v) s) d))
    {x : Qubit j → F2}
    (hx : ∀ q, x q ≠ 0 → FlipDecoder.nbr (HX j) q ⊆ ball (HX j) (HX j *ᵥ err v) r)
    (hsyn : HX j *ᵥ x = HX j *ᵥ err v) :
    HX j *ᵥ (err v + x) = 0 ∧ err v + x ∉ (code j).C_Z :=
  limit_ball v (fun _ hc s hs => hr s (by
    by_contra h
    exact hs (ball_mono (not_lt.1 h) hc))) hx hsyn

end QuantumLimit

end ClusterGrowth
