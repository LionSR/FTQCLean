/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Graphs.ExpanderFirstMoment
import FTQCLean.ForMathlib.Combinatorics.PermCount
import FTQCLean.Stabilizer.Expander.SmallSetFlip.Local
import Mathlib.Analysis.MeanInequalities

/-!
# Two-sided lossless expansion of random lifts of a complete bipartite graph

For finite sets `P, Q, B` with `|P| = p`, `|Q| = q`, `|B| = b`, a family
`π : P × Q → Perm B` of permutations defines the `b`-lift of the complete bipartite graph
`K_{P,Q}`: the left vertex `(a, x) ∈ P × B` is joined to the right vertices `(c, π(a, c) x)`,
`c ∈ Q`. Its biadjacency matrix `RandomLift.liftMatrix π` (rows `Q × B`, columns `P × B`) has
every column of weight exactly `q` and every row of weight exactly `p`, with no multiple edges,
for every `π`. Its transpose is the lift of `K_{Q,P}` along `(c, a) ↦ π(a, c)⁻¹`
(`RandomLift.transpose_liftMatrix`), so right expansion is left expansion of another lift.

**Existence** (`RandomLift.exists_two_sided`). For `2 ≤ d_L < q`, `2 ≤ d_R < p` and
`8 p 3^q m ≤ b`, `8 q 3^p m ≤ b`, some `π` has both:

* every set `S` of at most `m` left vertices has at least `(q - d_L) |S|` neighbours;
* every set `S` of at most `m` right vertices has at least `(p - d_R) |S|` neighbours.

**Proof: a counting (first-moment) argument.** There are `(b!)^{p q}` families `π`. A set `S`
of `s` left vertices with fewer than `(q - d) s` neighbours has its neighbourhood inside a set `T`
of exactly `k = (q - d) s` right vertices. For fixed `S` and `T`, the condition is a product of
conditions on the `π(a, c)` (each must map the fibre `S_a` into the fibre `T_c`), and
`FTQCLean/ForMathlib/Combinatorics/PermCount.lean` bounds each factor, so that, with the
arithmetic-geometric mean inequality over the fibres of `T`, at most
`(b!)^{p q} (k / (q b))^{q s}` families qualify (`RandomLift.card_nbhd_subset_le`). Summing over
`s`, `S` and `T` (`RandomLift.card_not_leftExpands_le`) bounds the number of families failing
left expansion by `(b!)^{p q}` times the sum of
`FTQCLean/ForMathlib/Combinatorics/Graphs/ExpanderFirstMoment.lean`, at most `(b!)^{p q} / 8`; the
same holds on the right by transposition. Since `1/8 + 1/8 < 1`, some `π` is good on both sides.
This is the standard counting argument for lossless expansion of random sparse bipartite graphs
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821v1, §2, Theorem `thm:exist`, `main.tex`
lines 242–247, citing Richardson–Urbanke, *Modern Coding Theory*, Theorem 8.7; the hypothesis of
Leverrier–Tillich–Zémor, arXiv:1504.00822, §2). It is an existence proof: no explicit `π` is
given.

## Main statements

* `RandomLift.hammingNorm_col_liftMatrix`, `RandomLift.hammingNorm_row_liftMatrix`: exact
  biregularity.
* `RandomLift.transpose_liftMatrix`: the transpose is a lift of `K_{Q,P}`.
* `RandomLift.card_nbhd_subset_le`: the count of families with `N(S) ⊆ T`.
* `RandomLift.card_not_leftExpands_le`: the first-moment bound.
* `RandomLift.exists_two_sided`: existence of a two-sided expanding lift.
-/

open Finset Matrix

namespace RandomLift

/-- **Arithmetic-geometric mean inequality, power form**: for nonnegative `z`,
`∏_{i ∈ s} z_i ≤ ((Σ_{i ∈ s} z_i) / |s|)^{|s|}`. -/
theorem prod_le_pow_sum_div_card {ι : Type*} (s : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / #s) ^ #s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  have hn : (0 : ℝ) < #s := by exact_mod_cast hne.card_pos
  have hw : ∑ _i ∈ s, (1 / (#s : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ 1 / (#s : ℝ)) z
    (fun _ _ ↦ by positivity) hw hz
  rw [Real.finsetProd_rpow s z hz, ← Finset.mul_sum, one_div_mul_eq_div] at hgm
  have hP : 0 ≤ ∏ i ∈ s, z i := Finset.prod_nonneg hz
  calc ∏ i ∈ s, z i = ((∏ i ∈ s, z i) ^ (1 / (#s : ℝ))) ^ #s := by
        rw [one_div, Real.rpow_inv_natCast_pow hP hne.card_pos.ne']
    _ ≤ ((∑ i ∈ s, z i) / #s) ^ #s :=
        pow_le_pow_left₀ (Real.rpow_nonneg hP _) hgm _

variable {P Q B : Type*} [Fintype P] [Fintype Q] [Fintype B] [DecidableEq P] [DecidableEq Q]
  [DecidableEq B]

/-- The biadjacency matrix of the `b`-lift of `K_{P,Q}` along `π`: the column `(a, x)` (a left
vertex) and the row `(c, y)` (a right vertex) are adjacent when `π(a, c) x = y`. -/
def liftMatrix (π : P × Q → Equiv.Perm B) : Matrix (Q × B) (P × B) F2 :=
  fun cy ax ↦ if π (ax.1, cy.1) ax.2 = cy.2 then 1 else 0

omit [Fintype P] [Fintype Q] [Fintype B] [DecidableEq P] [DecidableEq Q] in
/-- The entries of the lift matrix are nonzero exactly at the edges of the lift. -/
theorem liftMatrix_ne_zero_iff (π : P × Q → Equiv.Perm B) (cy : Q × B) (ax : P × B) :
    liftMatrix π cy ax ≠ 0 ↔ π (ax.1, cy.1) ax.2 = cy.2 := by
  unfold liftMatrix
  split_ifs with h <;> simp [h]

/-- The family of the transposed lift: `(c, a) ↦ π(a, c)⁻¹`. -/
def swapInv (π : P × Q → Equiv.Perm B) : Q × P → Equiv.Perm B :=
  fun ca ↦ (π (ca.2, ca.1))⁻¹

/-- Transposing the lift is a bijection between the families for `K_{P,Q}` and `K_{Q,P}`. -/
def swapInvEquiv : (P × Q → Equiv.Perm B) ≃ (Q × P → Equiv.Perm B) where
  toFun := swapInv
  invFun := swapInv
  left_inv π := by
    funext ac
    simp [swapInv]
  right_inv ρ := by
    funext ca
    simp [swapInv]

omit [Fintype P] [Fintype Q] [Fintype B] [DecidableEq P] [DecidableEq Q] in
/-- **The transpose of a lift of `K_{P,Q}` is a lift of `K_{Q,P}`.** -/
theorem transpose_liftMatrix (π : P × Q → Equiv.Perm B) :
    (liftMatrix π)ᵀ = liftMatrix (swapInv π) := by
  ext ax cy
  simp only [transpose_apply, liftMatrix, swapInv, Equiv.Perm.inv_eq_iff_eq]
  congr 1
  exact propext eq_comm

omit [Fintype P] [DecidableEq P] in
/-- The neighbourhood of the left vertex `(a, x)`: the right vertices `(c, π(a, c) x)`. -/
theorem nbhd_liftMatrix (π : P × Q → Equiv.Perm B) (ax : P × B) :
    (univ.filter fun i ↦ liftMatrix π i ax ≠ 0) =
      univ.image fun c : Q ↦ (c, π (ax.1, c) ax.2) := by
  ext ⟨c, y⟩
  simp [liftMatrix_ne_zero_iff]

omit [Fintype P] [DecidableEq P] [DecidableEq Q] in
/-- **Every column of the lift has weight `|Q|`.** -/
theorem hammingNorm_col_liftMatrix (π : P × Q → Equiv.Perm B) (j : P × B) :
    hammingNorm ((liftMatrix π).col j) = Fintype.card Q := by
  classical
  have h : hammingNorm ((liftMatrix π).col j) =
      #(univ.filter fun i ↦ liftMatrix π i j ≠ 0) := rfl
  rw [h, nbhd_liftMatrix, card_image_of_injective _ fun c c' h ↦ (Prod.mk.inj h).1,
    card_univ]

omit [Fintype Q] [DecidableEq Q] [DecidableEq P] in
/-- **Every row of the lift has weight `|P|`.** -/
theorem hammingNorm_row_liftMatrix (π : P × Q → Equiv.Perm B) (i : Q × B) :
    hammingNorm ((liftMatrix π).row i) = Fintype.card P := by
  classical
  have h : (liftMatrix π).row i = ((liftMatrix π)ᵀ).col i := rfl
  rw [h, transpose_liftMatrix, hammingNorm_col_liftMatrix]

/-- **Lossless left expansion with defect `d` up to size `m`**: every set `S` of at most `m`
left vertices has at least `(|Q| - d) |S|` neighbours. -/
def LeftExpands (π : P × Q → Equiv.Perm B) (d m : ℕ) : Prop :=
  ∀ S : Finset (P × B), #S ≤ m →
    (Fintype.card Q - d) * #S ≤ #(S.biUnion fun j ↦ univ.filter fun i ↦ liftMatrix π i j ≠ 0)

/-- The fibre of a set `S ⊆ α × B` over `a`: the `x` with `(a, x) ∈ S`. -/
def fib {α : Type*} [DecidableEq α] (S : Finset (α × B)) (a : α) : Finset B :=
  univ.filter fun x ↦ (a, x) ∈ S

/-- The fibres of `S` partition it: `Σ_a |S_a| = |S|`. -/
theorem sum_card_fib {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset (α × B)) : ∑ a, #(fib S a) = #S := by
  simp only [fib, Finset.card_filter]
  rw [← Fintype.sum_prod_type (f := fun p : α × B ↦ if p ∈ S then 1 else 0), ← Finset.card_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **The families whose neighbourhood of `S` lies in `T`**: at most
`(b!)^{p q} (|T| / (q b))^{q |S|}` of the `(b!)^{p q}` families `π` have `N(S) ⊆ T`. The
condition asks each `π(a, c)` to map the fibre `S_a` into `T_c`; by
`Equiv.Perm.card_mapsTo_le` this has at most `b! (|T_c| / b)^{|S_a|}` solutions, the product over
`(a, c)` is `(b!)^{p q} ∏_c (|T_c| / b)^{|S|}`, and the arithmetic-geometric mean inequality
gives `∏_c |T_c| ≤ (|T| / q)^q`. -/
theorem card_nbhd_subset_le (S : Finset (P × B)) (T : Finset (Q × B)) :
    (#{π : P × Q → Equiv.Perm B | ∀ j ∈ S, ∀ c, (c, π (j.1, c) j.2) ∈ T} : ℝ) ≤
      ((Fintype.card B).factorial : ℝ) ^ (Fintype.card P * Fintype.card Q) *
        ((#T : ℝ) / (Fintype.card Q * Fintype.card B)) ^ (Fintype.card Q * #S) := by
  set b := Fintype.card B
  have hset : ({π : P × Q → Equiv.Perm B | ∀ j ∈ S, ∀ c, (c, π (j.1, c) j.2) ∈ T} :
      Finset (P × Q → Equiv.Perm B)) = Fintype.piFinset fun ac : P × Q ↦
        ({σ : Equiv.Perm B | ∀ x ∈ fib S ac.1, σ x ∈ fib T ac.2} : Finset (Equiv.Perm B)) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fib]
    constructor
    · rintro h ⟨a, c⟩ x hx
      exact h (a, x) hx c
    · rintro h ⟨a, x⟩ hx c
      exact h (a, c) x hx
  rw [hset, Fintype.card_piFinset]
  push_cast
  set g : Q → ℝ := fun c ↦ (#(fib T c) : ℝ) / b
  have hg0 : ∀ c, 0 ≤ g c := fun c ↦ by positivity
  calc ∏ ac : P × Q, (#{σ : Equiv.Perm B | ∀ x ∈ fib S ac.1, σ x ∈ fib T ac.2} : ℝ)
      ≤ ∏ ac : P × Q, ((b.factorial : ℝ) * g ac.2 ^ #(fib S ac.1)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
          fun ac _ ↦ Equiv.Perm.card_mapsTo_le _ _
    _ = (b.factorial : ℝ) ^ (Fintype.card P * Fintype.card Q) * ∏ c, g c ^ #S := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
          Fintype.prod_prod_type, Finset.prod_comm]
        congr 1
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        dsimp only
        rw [Finset.prod_pow_eq_pow_sum, sum_card_fib]
    _ ≤ (b.factorial : ℝ) ^ (Fintype.card P * Fintype.card Q) *
        ((#T : ℝ) / (Fintype.card Q * b)) ^ (Fintype.card Q * #S) := by
        gcongr
        rw [Finset.prod_pow, pow_mul]
        gcongr
        have hsum : ∑ c, g c = (#T : ℝ) / b := by
          simp only [g, ← Finset.sum_div]
          exact_mod_cast congrArg (fun n : ℕ ↦ (n : ℝ) / b) (sum_card_fib T)
        calc ∏ c, g c ≤ ((∑ c, g c) / #(univ : Finset Q)) ^ #(univ : Finset Q) :=
              prod_le_pow_sum_div_card _ g fun c _ ↦ hg0 c
          _ = ((#T : ℝ) / (Fintype.card Q * b)) ^ Fintype.card Q := by
              rw [hsum, Finset.card_univ, div_div, mul_comm (b : ℝ)]

open Classical in
/-- **First-moment bound for lossless left expansion.** If `m ≤ b`, the number of families `π`
for which some set of at most `m` left vertices has fewer than `(q - d) |S|` neighbours is at
most `(b!)^{p q} Σ_{s=1}^m C(p b, s) C(q b, (q - d) s) ((q - d) s / (q b))^{q s}`: each such `π`
has `N(S) ⊆ T` for some `|S| = s ≥ 1` and some `|T| = (q - d) s`. -/
theorem card_not_leftExpands_le {d m : ℕ} (hmb : m ≤ Fintype.card B) :
    (#{π : P × Q → Equiv.Perm B | ¬ LeftExpands π d m} : ℝ) ≤
      ((Fintype.card B).factorial : ℝ) ^ (Fintype.card P * Fintype.card Q) *
      ∑ s ∈ Icc 1 m,
        firstMomentTerm (Fintype.card P) (Fintype.card Q) d (Fintype.card B) s := by
  set p := Fintype.card P
  set q := Fintype.card Q
  set b := Fintype.card B
  let F : Finset (P × B) → Finset (Q × B) → Finset (P × Q → Equiv.Perm B) := fun S T ↦
    {π : P × Q → Equiv.Perm B | ∀ j ∈ S, ∀ c, (c, π (j.1, c) j.2) ∈ T}
  let U := (Icc 1 m).biUnion fun s ↦ ((univ : Finset (P × B)).powersetCard s).biUnion
    fun S ↦ ((univ : Finset (Q × B)).powersetCard ((q - d) * s)).biUnion fun T ↦ F S T
  have hsub : ({π : P × Q → Equiv.Perm B | ¬ LeftExpands π d m} :
      Finset (P × Q → Equiv.Perm B)) ⊆ U := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LeftExpands, not_forall,
      not_le] at hπ
    obtain ⟨S, hSm, hlt⟩ := hπ
    set N := S.biUnion fun j ↦ univ.filter fun i ↦ liftMatrix π i j ≠ 0
    have hs1 : 1 ≤ #S := by
      rcases Nat.eq_zero_or_pos #S with h0 | h0
      · rw [h0, mul_zero] at hlt
        omega
      · exact h0
    have hk : (q - d) * #S ≤ #(univ : Finset (Q × B)) := by
      rw [Finset.card_univ, Fintype.card_prod]
      calc (q - d) * #S ≤ q * #S := Nat.mul_le_mul_right _ (Nat.sub_le q d)
        _ ≤ q * b := Nat.mul_le_mul_left _ (hSm.trans hmb)
    obtain ⟨T, hNT, -, hT⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ N)
      hlt.le hk
    refine Finset.mem_biUnion.2 ⟨#S, Finset.mem_Icc.2 ⟨hs1, hSm⟩, Finset.mem_biUnion.2
      ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, Finset.mem_biUnion.2
        ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hT⟩, ?_⟩⟩⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj c
    refine hNT (Finset.mem_biUnion.2 ⟨j, hj, ?_⟩)
    simp [liftMatrix_ne_zero_iff]
  have hU : #U ≤ ∑ s ∈ Icc 1 m, ∑ S ∈ (univ : Finset (P × B)).powersetCard s,
      ∑ T ∈ (univ : Finset (Q × B)).powersetCard ((q - d) * s), #(F S T) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun S _ ↦ Finset.card_biUnion_le))
  have hUR : (#U : ℝ) ≤ ∑ s ∈ Icc 1 m, ∑ S ∈ (univ : Finset (P × B)).powersetCard s,
      ∑ T ∈ (univ : Finset (Q × B)).powersetCard ((q - d) * s), (#(F S T) : ℝ) := by
    exact_mod_cast hU
  refine (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (hUR.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc ∑ S ∈ (univ : Finset (P × B)).powersetCard s,
        ∑ T ∈ (univ : Finset (Q × B)).powersetCard ((q - d) * s), (#(F S T) : ℝ)
      ≤ ∑ _S ∈ (univ : Finset (P × B)).powersetCard s,
        ∑ _T ∈ (univ : Finset (Q × B)).powersetCard ((q - d) * s),
          (b.factorial : ℝ) ^ (p * q) * ((((q - d) * s : ℕ) : ℝ) / (q * b)) ^ (q * s) := by
        refine Finset.sum_le_sum fun S hS ↦ Finset.sum_le_sum fun T hT ↦ ?_
        have h := card_nbhd_subset_le S T
        rw [(Finset.mem_powersetCard.1 hS).2, (Finset.mem_powersetCard.1 hT).2] at h
        exact h
    _ = (b.factorial : ℝ) ^ (p * q) * firstMomentTerm p q d b s := by
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_prod, nsmul_eq_mul, firstMomentTerm]
        push_cast
        ring

open Classical in
/-- **Existence of a two-sided lossless expanding lift** (a counting, first-moment existence
proof; see the module docstring). For `2 ≤ d_L < q`, `2 ≤ d_R < p`, `8 p 3^q m ≤ b` and
`8 q 3^p m ≤ b`, some `b`-lift of `K_{P,Q}` has every set `S` of at most `m` left vertices with
at least `(q - d_L) |S|` neighbours and every set of at most `m` right vertices with at least
`(p - d_R) |S|` neighbours. -/
theorem exists_two_sided {dL dR m : ℕ} (hL : 2 ≤ dL) (hLq : dL < Fintype.card Q)
    (hR : 2 ≤ dR) (hRp : dR < Fintype.card P)
    (hb₁ : 8 * (Fintype.card P * 3 ^ Fintype.card Q) * m ≤ Fintype.card B)
    (hb₂ : 8 * (Fintype.card Q * 3 ^ Fintype.card P) * m ≤ Fintype.card B) :
    ∃ π : P × Q → Equiv.Perm B, LeftExpands π dL m ∧ LeftExpands (swapInv π) dR m := by
  by_contra hne
  push Not at hne
  set p := Fintype.card P
  set q := Fintype.card Q
  set b := Fintype.card B
  have hp : 0 < p := by omega
  have hmb : m ≤ b :=
    le_trans (Nat.le_mul_of_pos_left m (Nat.mul_pos (by norm_num) (by positivity))) hb₁
  set N : ℝ := (b.factorial : ℝ) ^ (p * q)
  have hN : 0 < N := by positivity
  have hcov : (univ : Finset (P × Q → Equiv.Perm B)) ⊆
      ({π | ¬ LeftExpands π dL m} : Finset (P × Q → Equiv.Perm B)) ∪
        ({π | ¬ LeftExpands (swapInv π) dR m} : Finset (P × Q → Equiv.Perm B)) := by
    intro π _
    by_cases h : LeftExpands π dL m
    · exact Finset.mem_union_right _ (by simpa using hne π h)
    · exact Finset.mem_union_left _ (by simpa using h)
  have hL' := (card_not_leftExpands_le (P := P) (Q := Q) (B := B) (d := dL) hmb).trans
    (mul_le_mul_of_nonneg_left (sum_firstMomentTerm_le hL hLq hb₁) hN.le)
  have hReq : #({π | ¬ LeftExpands (swapInv π) dR m} : Finset (P × Q → Equiv.Perm B)) =
      #({ρ | ¬ LeftExpands ρ dR m} : Finset (Q × P → Equiv.Perm B)) :=
    Finset.card_equiv swapInvEquiv fun π ↦ by simp [swapInvEquiv]
  have hR' := (card_not_leftExpands_le (P := Q) (Q := P) (B := B) (d := dR) hmb).trans
    (mul_le_mul_of_nonneg_left (sum_firstMomentTerm_le hR hRp hb₂)
      (by positivity : (0 : ℝ) ≤ (b.factorial : ℝ) ^ (q * p)))
  rw [mul_comm q p] at hR'
  have hcard : (#(univ : Finset (P × Q → Equiv.Perm B)) : ℝ) = N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_prod]
    push_cast
    rfl
  have h1 := Nat.cast_le (α := ℝ) |>.2 ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _))
  rw [hcard, Nat.cast_add, hReq] at h1
  linarith

end RandomLift
