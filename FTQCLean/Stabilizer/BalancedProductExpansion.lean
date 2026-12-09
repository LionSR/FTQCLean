/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BalancedProductDistance
import FTQCLean.ForMathlib.Combinatorics.ExpanderMixingMatrix

/-!
# Expansion of the Cayley Tanner matrix from a spectral bound

Header placeholder.
-/

open Finset Matrix LiftedExpander LiftedExpanderBound

namespace BalancedProductCodes

/-! ### Half-edges of the Cayley multigraph -/

section HalfEdges

variable {G : Type} [Group G] {J : Type}

/-- The other endpoint of a half-edge of the Cayley multigraph (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.4, L584–585, App. A.6, L1085): the half-edge `inl j` at `x` lies on the
edge `(x, j)`, whose other end is `t j * x`; the half-edge `inr j` at `x` lies on the edge
`(t j⁻¹ * x, j)`, whose other end is `t j⁻¹ * x`. -/
def cayleyOther (t : J → G) (x : G) : J ⊕ J → G
  | .inl j => t j * x
  | .inr j => (t j)⁻¹ * x

/-- The half-edge `(cayleyOther t x k, k.swap)` lies on the same edge as `(x, k)`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1085). -/
theorem cayleyEdge_cayleyOther (t : J → G) (x : G) (k : J ⊕ J) :
    cayleyEdge t (cayleyOther t x k) k.swap = cayleyEdge t x k := by
  cases k <;> simp [cayleyEdge, cayleyOther]

/-- Passing to the other end twice returns to the start (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1085). -/
theorem cayleyOther_cayleyOther (t : J → G) (x : G) (k : J ⊕ J) :
    cayleyOther t (cayleyOther t x k) k.swap = x := by
  cases k <;> simp [cayleyOther]

/-- The involution of the half-edges of the Cayley multigraph exchanging the two ends of every
edge (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1085). -/
def halfEdgeSwap (t : J → G) : G × (J ⊕ J) ≃ G × (J ⊕ J) where
  toFun p := (cayleyOther t p.1 p.2, p.2.swap)
  invFun p := (cayleyOther t p.1 p.2, p.2.swap)
  left_inv p := by
    obtain ⟨x, k⟩ := p
    simp [cayleyOther_cayleyOther]
  right_inv p := by
    obtain ⟨x, k⟩ := p
    simp [cayleyOther_cayleyOther]

@[simp] theorem halfEdgeSwap_apply (t : J → G) (p : G × (J ⊕ J)) :
    halfEdgeSwap t p = (cayleyOther t p.1 p.2, p.2.swap) :=
  rfl

/-- The half-edge involution has no fixed point (Breuckmann–Eberhardt, arXiv:2103.06309v2,
App. A.6, L1085). -/
theorem halfEdgeSwap_ne (t : J → G) (p : G × (J ⊕ J)) : halfEdgeSwap t p ≠ p := by
  obtain ⟨x, k⟩ := p
  cases k <;> simp

/-- **Every edge of the Cayley multigraph has exactly two half-edges** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1085): `(y, k')` lies on the edge of `(x, k)` if and only if it is
`(x, k)` or its partner. -/
theorem cayleyEdge_eq_iff (t : J → G) {x y : G} {k k' : J ⊕ J} :
    cayleyEdge t y k' = cayleyEdge t x k ↔ (y, k') = (x, k) ∨ (y, k') = halfEdgeSwap t (x, k) := by
  cases k <;> cases k' <;>
    simp only [cayleyEdge, cayleyOther, halfEdgeSwap_apply, Sum.swap_inl, Sum.swap_inr,
      Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false,
      false_or]
  · rename_i j j'
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨by rw [← h1]; group, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by group, rfl⟩
  · rename_i j j'
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨mul_left_cancel h1, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

end HalfEdges

/-! ### Counting half-edges -/

section Counting

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J]

omit [Group G] in
/-- A sum over vertices of counts of half-edges is a count over all half-edges (used for the
Sipser–Spielman count, Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585). -/
theorem sum_card_filter_eq (S : Finset G) (P : G → J ⊕ J → Prop) [∀ v k, Decidable (P v k)] :
    ∑ v ∈ S, #{k | P v k} = #{p : G × (J ⊕ J) | p.1 ∈ S ∧ P p.1 p.2} := by
  rw [card_filter, Fintype.sum_prod_type]
  have : ∀ v, (∑ k, if v ∈ S ∧ P v k then 1 else 0) = if v ∈ S then #{k | P v k} else 0 := by
    intro v
    by_cases hv : v ∈ S <;> simp only [hv, true_and, false_and, ite_true, ite_false, card_filter,
      Finset.sum_const_zero]
  simp only [this]
  rw [Finset.sum_ite_mem, univ_inter]

omit [Fintype G] in
/-- **The adjacency matrix of the Cayley multigraph counts half-edges** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, App. A.6, L1085): `A x y` is the number of half-edges at `x` whose other end
is `y`. -/
theorem cayleyAdj_apply_eq_card (t : J → G) (x y : G) :
    cayleyAdj t x y = (#{k | cayleyOther t x k = y} : ℝ) := by
  have : #{k | cayleyOther t x k = y} =
      #{j | t j * x = y} + #{j | (t j)⁻¹ * x = y} := by
    rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
    rfl
  rw [this, cayleyAdj, of_apply]
  push_cast
  rfl

omit [Fintype G] in
/-- The weight of the Cayley adjacency matrix inside a set `X` counts the half-edges at `X`
whose other end lies in `X` (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1085). -/
theorem sum_cayleyAdj_within (t : J → G) (X : Finset G) :
    ∑ u ∈ X, ∑ v ∈ X, cayleyAdj t u v = ((∑ u ∈ X, #{k | cayleyOther t u k ∈ X} : ℕ) : ℝ) := by
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [cayleyAdj_apply_eq_card, card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_ite_eq]

/-- **Expander mixing for the Cayley multigraph, in half-edges** (Alon–Chung 1988; Trivedi,
NAT7038 Recap, Lemma 2.2; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): if the
Cayley adjacency matrix has spectral bound `lam ≥ 0`, the half-edges at `X` with other end in `X`
number at most `2 |J| |X|² / |G| + lam |X|`. -/
theorem sum_card_within_le (t : J → G) {lam : ℝ} (hlam : 0 ≤ lam)
    (hspec : (cayleyAdj t).IsSpectralBound lam) (X : Finset G) :
    ((∑ u ∈ X, #{k | cayleyOther t u k ∈ X} : ℕ) : ℝ) ≤
      2 * Fintype.card J * (#X : ℝ) ^ 2 / Fintype.card G + lam * #X := by
  rw [← sum_cayleyAdj_within]
  have h := hspec.sum_within_le_sharp (cayleyAdj_transpose t) (cayleyAdj_mulVec_one t) X
  have hpos : 0 ≤ (#X : ℝ) ^ 2 / Fintype.card G := by positivity
  nlinarith

omit [DecidableEq G] in
/-- **Handshake count** (Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1085): every edge
of the Cayley multigraph has two half-edges, so the local weights of a vector on the edges sum
to twice its weight. -/
theorem sum_localWeight (t : J → G) (f : G × J → F2) :
    ∑ v, hammingNorm (fun k ↦ f (cayleyEdge t v k)) = 2 * hammingNorm f := by
  have h1 : ∀ v, hammingNorm (fun k ↦ f (cayleyEdge t v k)) =
      (∑ j, if f (v, j) ≠ 0 then 1 else 0) + ∑ j, if f ((t j)⁻¹ * v, j) ≠ 0 then 1 else 0 := by
    intro v
    rw [hammingNorm, card_filter, Fintype.sum_sum_type]
    rfl
  have h2 : ∀ j : J, (∑ v, if f ((t j)⁻¹ * v, j) ≠ 0 then 1 else 0) =
      ∑ v, if f (v, j) ≠ 0 then 1 else 0 := fun j ↦
    Equiv.sum_comp (Equiv.mulLeft (t j)⁻¹) (fun v ↦ if f (v, j) ≠ 0 then 1 else 0)
  have h3 : hammingNorm f = ∑ v, ∑ j, if f (v, j) ≠ 0 then 1 else 0 := by
    rw [hammingNorm, card_filter, Fintype.sum_prod_type]
  simp only [h1, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun v j ↦ if f ((t j)⁻¹ * v, j) ≠ 0 then 1 else 0)]
  simp only [h2]
  rw [Finset.sum_comm (f := fun j v ↦ if f (v, j) ≠ 0 then 1 else 0), h3]
  ring

/-- **Boundary count** (Sipser–Spielman; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4,
L584–585): the half-edges at a set `S` of vertices carrying a nonzero value of `f` number at most
the half-edges at `S` with other end in `S`, plus the nonzero half-edges outside `S` (each
nonzero half-edge at `S` leaving `S` is paired with a nonzero half-edge outside `S`). -/
theorem sum_localWeight_le (t : J → G) (f : G × J → F2) (S : Finset G) :
    ∑ v ∈ S, hammingNorm (fun k ↦ f (cayleyEdge t v k)) ≤
      ∑ v ∈ S, #{k | cayleyOther t v k ∈ S} +
        ∑ v ∈ Sᶜ, hammingNorm (fun k ↦ f (cayleyEdge t v k)) := by
  have h1 : ∀ v, hammingNorm (fun k ↦ f (cayleyEdge t v k)) ≤
      #{k | cayleyOther t v k ∈ S} + #{k | cayleyOther t v k ∉ S ∧ f (cayleyEdge t v k) ≠ 0} := by
    intro v
    classical
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro k hk
    simp only [mem_filter, mem_univ, true_and, mem_union] at hk ⊢
    by_cases hS : cayleyOther t v k ∈ S
    · exact Or.inl hS
    · exact Or.inr ⟨hS, hk⟩
  have h2 : ∑ v ∈ S, #{k | cayleyOther t v k ∉ S ∧ f (cayleyEdge t v k) ≠ 0} ≤
      ∑ v ∈ Sᶜ, hammingNorm (fun k ↦ f (cayleyEdge t v k)) := by
    simp only [hammingNorm]
    rw [sum_card_filter_eq S (fun v k ↦ cayleyOther t v k ∉ S ∧ f (cayleyEdge t v k) ≠ 0),
      sum_card_filter_eq Sᶜ (fun v k ↦ f (cayleyEdge t v k) ≠ 0)]
    refine card_le_card_of_injOn (halfEdgeSwap t) ?_ (halfEdgeSwap t).injective.injOn
    intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    simp only [halfEdgeSwap_apply, cayleyEdge_cayleyOther, mem_compl]
    exact ⟨hp.2.1, hp.2.2⟩
  calc ∑ v ∈ S, hammingNorm (fun k ↦ f (cayleyEdge t v k))
      ≤ ∑ v ∈ S, (#{k | cayleyOther t v k ∈ S} +
          #{k | cayleyOther t v k ∉ S ∧ f (cayleyEdge t v k) ≠ 0}) := sum_le_sum fun v _ ↦ h1 v
    _ ≤ _ := by rw [sum_add_distrib]; exact Nat.add_le_add_left h2 _

end Counting

/-! ### Tanner matrices -/

section Tanner

variable {V E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq E] {r : ℕ}

/-- The syndrome of the Tanner matrix at the check `(v, i)` is the `i`-th syndrome of the local
view at `v` (Sipser–Spielman; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.3, L557). -/
theorem tannerMatrix_mulVec_apply (inc : V → ι → E) (h : Matrix (Fin r) ι F2) (x : E → F2)
    (v : V) (i : Fin r) :
    (tannerMatrix inc h *ᵥ x) (v, i) = (h *ᵥ fun j ↦ x (inc v j)) i := by
  simp only [Matrix.mulVec, dotProduct, tannerMatrix, Matrix.of_apply, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

omit [Fintype E] in
/-- The transpose of the Tanner matrix collects, at an edge, the values of the local dual
codewords `hᵀ y_v` on the half-edges of that edge (Sipser–Spielman; Breuckmann–Eberhardt,
arXiv:2103.06309v2, §4.3, L557). -/
theorem tannerMatrix_transpose_mulVec_apply [Fintype V] (inc : V → ι → E)
    (h : Matrix (Fin r) ι F2) (y : V × Fin r → F2) (e : E) :
    ((tannerMatrix inc h)ᵀ *ᵥ y) e =
      ∑ v, ∑ j, if inc v j = e then (hᵀ *ᵥ fun i ↦ y (v, i)) j else 0 := by
  simp only [Matrix.mulVec, dotProduct, transpose_apply, tannerMatrix, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul, ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Every row of a Tanner matrix has weight at most the number of half-edges at a vertex
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.3, L557). -/
theorem rowWeightLe_tannerMatrix [DecidableEq ι] (inc : V → ι → E) (h : Matrix (Fin r) ι F2) :
    (tannerMatrix inc h).RowWeightLe (Fintype.card ι) := by
  intro p
  refine (card_le_card (t := univ.image (inc p.1)) ?_).trans card_image_le
  intro e he
  have he' := (mem_filter.1 he).2
  simp only [row, tannerMatrix, Matrix.of_apply] at he'
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero he'
  simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hj
  exact mem_image.2 ⟨j, mem_univ _, hj.1⟩

end Tanner

/-! ### Sipser–Spielman expansion of the Cayley Tanner matrix -/

section TannerExpansion

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {J : Type} [Fintype J] [DecidableEq J]
  {r : ℕ}

/-- Every column of the Cayley Tanner matrix has weight at most `2r`: an edge has two ends
(Breuckmann–Eberhardt, arXiv:2103.06309v2, App. A.6, L1085). -/
theorem colWeightLe_tannerMatrix_cayley (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) :
    (tannerMatrix (cayleyEdge t) h).ColWeightLe (2 * r) := by
  intro e
  refine (card_le_card (t := ({e.1, t e.2 * e.1} : Finset G) ×ˢ univ) ?_).trans ?_
  · intro p hp
    have hp' := (mem_filter.1 hp).2
    simp only [col, transpose_apply, tannerMatrix, Matrix.of_apply] at hp'
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
    refine mem_product.2 ⟨?_, mem_univ _⟩
    obtain ⟨x, j⟩ := e
    cases k with
    | inl k =>
      simp only [cayleyEdge, Prod.mk.injEq] at hk
      simp [hk.1.1]
    | inr k =>
      simp only [cayleyEdge, Prod.mk.injEq] at hk
      obtain ⟨⟨h1, rfl⟩, -⟩ := hk
      simp [← h1]
  · rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    have h2 : #({e.1, t e.2 * e.1} : Finset G) ≤ 2 := card_le_two
    rw [mul_comm 2 r]
    exact Nat.mul_le_mul_left _ h2

/-- **Vertices of small nonzero local weight carry a violated check** (Sipser–Spielman;
Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): if every nonzero codeword of the local
code `ker h` has weight at least `d`, the vertices whose local view has weight in `(0, d)` number
at most the weight of the syndrome. -/
theorem card_light_le_hammingNorm (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2) {d : ℕ}
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y) (f : G × J → F2) :
    #{v | 0 < hammingNorm (fun k ↦ f (cayleyEdge t v k)) ∧
        hammingNorm (fun k ↦ f (cayleyEdge t v k)) < d} ≤
      hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := by
  have hex : ∀ v ∈ (univ.filter fun v ↦ 0 < hammingNorm (fun k ↦ f (cayleyEdge t v k)) ∧
        hammingNorm (fun k ↦ f (cayleyEdge t v k)) < d),
      ∃ i, (tannerMatrix (cayleyEdge t) h *ᵥ f) (v, i) ≠ 0 := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    by_contra hne
    push Not at hne
    have h0 : h *ᵥ (fun k ↦ f (cayleyEdge t v k)) = 0 := by
      funext i
      rw [← tannerMatrix_mulVec_apply]
      exact hne i
    have := hloc _ h0 (hammingNorm_pos_iff.1 hv.1)
    omega
  rw [hammingNorm]
  refine (card_le_card ?_).trans (card_image_le (f := Prod.fst))
  intro v hv
  obtain ⟨i, hi⟩ := hex v hv
  exact mem_image.2 ⟨(v, i), by simpa using hi, rfl⟩

/-- **Sipser–Spielman count for the Cayley Tanner matrix** (Sipser–Spielman 1996; Panteleev–
Kalachev, arXiv:2012.04068v2, §IV.B; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585).
Let the Cayley adjacency matrix have spectral bound `lam ≥ 0`, let every nonzero codeword of the
local code `ker h` have weight at least `d ≥ 1`, and let `|f| ≤ α |G| |J|`. With `Δ = 2 |J|`,
`(d - lam - α Δ² / d) |f| ≤ d (d - 1) |T f|`. -/
theorem mul_hammingNorm_le_tannerMatrix_cayley (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d : ℕ} (hd : 0 < d)
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y) {α : ℝ} (hα : 0 ≤ α)
    (f : G × J → F2) (hf : (hammingNorm f : ℝ) ≤ α * Fintype.card (G × J)) :
    (d - lam - α * (2 * Fintype.card J) ^ 2 / d) * hammingNorm f ≤
      d * (d - 1) * hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := by
  set deg : G → ℕ := fun v ↦ hammingNorm (fun k ↦ f (cayleyEdge t v k)) with hdeg
  set S : Finset G := univ.filter fun v ↦ d ≤ deg v with hSdef
  set L : Finset G := univ.filter fun v ↦ 0 < deg v ∧ deg v < d with hLdef
  have hsum : ∑ v, deg v = 2 * hammingNorm f := sum_localWeight t f
  have hsplit : ∑ v ∈ S, deg v + ∑ v ∈ Sᶜ, deg v = ∑ v, deg v := sum_add_sum_compl S deg
  have hS : #S * d ≤ ∑ v ∈ S, deg v := by
    have := Finset.card_nsmul_le_sum S deg d fun v hv ↦ (mem_filter.1 hv).2
    simpa using this
  have hbd : ∑ v ∈ S, deg v ≤ ∑ v ∈ S, #{k | cayleyOther t v k ∈ S} + ∑ v ∈ Sᶜ, deg v :=
    sum_localWeight_le t f S
  have hL : ∑ v ∈ Sᶜ, deg v + #L ≤ #L * d := by
    have hsub : L ⊆ Sᶜ := fun v hv ↦ by
      simp only [hLdef, hSdef, mem_filter, mem_univ, true_and, mem_compl] at hv ⊢
      omega
    rw [← Finset.sum_subset hsub fun v hv hvL ↦ by
      simp only [hLdef, hSdef, mem_filter, mem_univ, true_and, mem_compl, not_and,
        not_lt] at hv hvL
      omega]
    have := Finset.sum_le_card_nsmul L (fun v ↦ deg v + 1) d fun v hv ↦ by
      simp only [hLdef, mem_filter, mem_univ, true_and] at hv
      omega
    simpa [Finset.sum_add_distrib] using this
  have hLT : #L ≤ hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) :=
    card_light_le_hammingNorm t h hloc f
  have hmix := sum_card_within_le t hlam hspec S
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Fintype.card_prod, Nat.cast_mul] at hf
  set DS := ∑ v ∈ S, deg v
  set DC := ∑ v ∈ Sᶜ, deg v
  set W := ∑ u ∈ S, #{k | cayleyOther t u k ∈ S}
  have r1 : (DS : ℝ) + DC = 2 * (hammingNorm f : ℝ) := by exact_mod_cast hsplit.trans hsum
  have r2 : (#S : ℝ) * d ≤ DS := by exact_mod_cast hS
  have r3 : (DS : ℝ) ≤ W + DC := by exact_mod_cast hbd
  have r4 : (DC : ℝ) + #L ≤ #L * d := by exact_mod_cast hL
  have r5 : (#L : ℝ) ≤ hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := by exact_mod_cast hLT
  have hs0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hJ0 : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdc0 : (0 : ℝ) ≤ DC := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ #L := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  generalize (hammingNorm f : ℝ) = a at *
  generalize (hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) : ℝ) = m at *
  generalize (Fintype.card G : ℝ) = n at *
  generalize (Fintype.card J : ℝ) = Jc at *
  generalize (#S : ℝ) = s at *
  generalize (#L : ℝ) = l at *
  generalize (W : ℝ) = w at *
  generalize (DS : ℝ) = ds at *
  generalize (DC : ℝ) = dc at *
  generalize (d : ℝ) = dd at *
  set q : ℝ := α * (2 * Jc) ^ 2 / dd with hq
  -- `Δ |S| ≤ q n`
  have e1 : 2 * Jc * s ≤ q * n := by
    rw [hq, div_mul_eq_mul_div, le_div_iff₀ hdR]
    have : s * dd ≤ 2 * (α * (n * Jc)) := by linarith
    nlinarith
  have e2 : 2 * Jc * s ^ 2 / n ≤ q * s := by
    rw [div_le_iff₀ hn]
    nlinarith
  have hq0 : 0 ≤ q := by positivity
  have e3 : w ≤ (q + lam) * s := by nlinarith
  have e4 : dd * w ≤ (q + lam) * (2 * a) := by
    have : (q + lam) * (s * dd) ≤ (q + lam) * (2 * a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have e5 : dd * (dd - 1) * l ≤ dd * (dd - 1) * m :=
    mul_le_mul_of_nonneg_left r5 (by nlinarith)
  nlinarith

/-- **The Cayley Tanner matrix is small-set expanding** (Sipser–Spielman 1996; Panteleev–Kalachev,
arXiv:2012.04068v2, §IV.B; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.4, L584–585): under the
hypotheses of `mul_hammingNorm_le_tannerMatrix_cayley`, the Tanner matrix `T` of the Cayley
multigraph is `(α, β)`-expanding with `β = (d - lam - α Δ² / d) / d²`, `Δ = 2 |J|`. -/
theorem isExpanding_tannerMatrix_cayley (t : J → G) (h : Matrix (Fin r) (J ⊕ J) F2)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : (cayleyAdj t).IsSpectralBound lam) {d : ℕ} (hd : 0 < d)
    (hloc : ∀ y : J ⊕ J → F2, h *ᵥ y = 0 → y ≠ 0 → d ≤ hammingNorm y) {α : ℝ} (hα : 0 ≤ α) :
    IsExpanding (tannerMatrix (cayleyEdge t) h) α
      ((d - lam - α * (2 * Fintype.card J) ^ 2 / d) / d ^ 2) := by
  intro f hf
  have key := mul_hammingNorm_le_tannerMatrix_cayley t h hlam hspec hd hloc hα f hf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : (0 : ℝ) ≤ hammingNorm f := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ hammingNorm (tannerMatrix (cayleyEdge t) h *ᵥ f) := Nat.cast_nonneg _
  set c : ℝ := d - lam - α * (2 * Fintype.card J) ^ 2 / d
  rcases le_or_gt c 0 with hc | hc
  · have : c / d ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end TannerExpansion

end BalancedProductCodes
