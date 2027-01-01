/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.ProductExpansionSparse
import FTQCLean.Classical.TensorCodes.RandomRobust

/-!
# Random codes are sparse-generic

This file counts the matrices whose kernel or row space fails sparse genericity
(`LinearCode.IsSparseGeneric`, Kalachev–Panteleev property `(∗)`). It works in the matrix model
used throughout: `ofCheck H` and `ofGenerator G` with `H, G` uniform over all `κ × ι` matrices.
Kalachev–Panteleev use uniform subspaces instead.

The union bound runs over a basis `v₁, …, v_d` of weight-`a` words (`d ≤ t`), and over `j` words
of their span, given by coefficients `c ∈ K^{j × d}`, that are independent and lie in the code.
Here `2 j ≥ d`.

* Kernel model: `j` fixed independent words lie in `ker H` for a `q^{-j |κ|}` fraction of all `H`
  (`LinearCode.card_le_ofCheck`).
* Generator model: `j` fixed independent words `w` lie in the row space of `G` only if
  `C G = w` for some `C ∈ K^{j × κ}`. Each fiber of the surjective map `G ↦ C G` has
  `q^{|ι| (|κ| - j)}` elements (`LinearCode.card_vecMul_eq_le`).

## Main results

* `LinearCode.exists_fin_span_eq`: a basis of the span of a finite set, taken from the set.
* `LinearCode.card_vecMul_eq_le`, `LinearCode.card_forall_mem_ofGenerator_le`.
* `LinearCode.card_not_sparseGeneric_ofCheck_le`,
  `LinearCode.card_not_sparseGeneric_ofGenerator_le`.

## References

* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973, Lemma 5.
-/

open Finset Module
open scoped Matrix

namespace LinearCode

variable {K ι κ : Type*} [Field K]

/-! ### Linear algebra -/

section Algebra

/-- A subspace of dimension at least `j` contains `j` independent words. -/
theorem exists_linearIndependent_mem {U : Submodule K (ι → K)} {j : ℕ} (hj : j ≤ finrank K U) :
    ∃ w : Fin j → ι → K, LinearIndependent K w ∧ ∀ l, w l ∈ U := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hj
  exact ⟨U.subtype ∘ f, hf.map' U.subtype (Submodule.ker_subtype U), fun l => (f l).property⟩

/-- A basis of the span of a finite set of words can be taken from the set. -/
theorem exists_fin_span_eq (S : Finset (ι → K)) :
    ∃ v : Fin (finrank K (Submodule.span K (S : Set (ι → K)))) → ι → K, (∀ i, v i ∈ S) ∧
      Submodule.span K (Set.range v) = Submodule.span K (S : Set (ι → K)) := by
  classical
  obtain ⟨b, hbS, hspan, hli⟩ := exists_linearIndependent K (S : Set (ι → K))
  have : Fintype b := (S.finite_toSet.subset hbS).fintype
  have hcard : Fintype.card b = finrank K (Submodule.span K (S : Set (ι → K))) := by
    rw [← hspan, finrank_span_set_eq_card hli, Set.toFinset_card]
  set e := (Fintype.equivFin b).trans (finCongr hcard)
  refine ⟨fun i => (e.symm i : ι → K), fun i => hbS (e.symm i).property, ?_⟩
  have hr : Set.range (fun i => (e.symm i : ι → K)) = b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp⟩
  rw [hr, hspan]

end Algebra

/-! ### Fibers of `G ↦ C G` -/

section Fiber

variable [Fintype K] [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
/-- Rows that are linear combinations, through `C`, of independent words are independent. -/
theorem linearIndependent_of_vecMul {j : ℕ} {C : Fin j → κ → K} {G : Matrix κ ι K}
    {w : Fin j → ι → K} (hw : LinearIndependent K w) (hCG : ∀ l, C l ᵥ* G = w l) :
    LinearIndependent K C := by
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  refine hw g ?_
  have : ∑ l, g l • w l = (∑ l, g l • C l) ᵥ* G := by
    rw [Matrix.sum_vecMul]
    refine sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_vecMul, hCG]
  rw [this, hg, Matrix.zero_vecMul]

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
/-- Independent rows `C` make `G ↦ (C l ᵥ* G)_l` surjective. -/
theorem exists_vecMul_eq {j : ℕ} {C : Fin j → κ → K} (hC : LinearIndependent K C)
    (Y : Fin j → ι → K) : ∃ G : Matrix κ ι K, ∀ l, C l ᵥ* G = Y l := by
  set M : Matrix (Fin j) κ K := Matrix.of C
  have hrank : M.rank = j := by
    rw [← Matrix.finrank_span_range_row]
    exact (finrank_span_eq_card hC).trans (Fintype.card_fin j)
  have htop : LinearMap.range M.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Matrix.finrank_range_mulVecLin, hrank, finrank_fin_fun]
  have hsurj : ∀ l, ∃ u : κ → K, M *ᵥ u = Pi.single l 1 := by
    intro l
    have : Pi.single l 1 ∈ LinearMap.range M.mulVecLin := by rw [htop]; trivial
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu⟩
  choose u hu using hsurj
  refine ⟨Matrix.of fun k i => ∑ l, u l k * Y l i, fun l' => ?_⟩
  funext i
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_sum]
  rw [sum_comm]
  have h : ∀ l, ∑ k, C l' k * (u l k * Y l i) = (M *ᵥ u l) l' * Y l i := by
    intro l
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, sum_mul, mul_assoc]
  simp only [h, hu, Pi.single_apply]
  simp

/-- The linear map `G ↦ (C l ᵥ* G)_l`. -/
def vecMulRows {j : ℕ} (C : Fin j → κ → K) : Matrix κ ι K →ₗ[K] (Fin j → ι → K) where
  toFun G l := C l ᵥ* G
  map_add' G G' := by funext l; simp [Matrix.vecMul_add]
  map_smul' a G := by funext l; simp [Matrix.vecMul_smul]

open scoped Classical in
/-- **Fibers of `G ↦ C G`.** For independent words `w`, at most `q^{|ι| (|κ| - j)}` matrices
`G` satisfy `C l ᵥ* G = w l` for all `l`. -/
theorem card_vecMul_eq_le {j : ℕ} (C : Fin j → κ → K) {w : Fin j → ι → K}
    (hw : LinearIndependent K w) :
    #{G : Matrix κ ι K | ∀ l, C l ᵥ* G = w l} ≤
      Fintype.card K ^ (Fintype.card ι * (Fintype.card κ - j)) := by
  by_cases hne : ∃ G₀ : Matrix κ ι K, ∀ l, C l ᵥ* G₀ = w l
  swap
  · simp only [not_exists] at hne
    rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun G _ => hne G)]
    exact Nat.zero_le _
  obtain ⟨G₀, hG₀⟩ := hne
  have hC := linearIndependent_of_vecMul hw hG₀
  set φ : Matrix κ ι K →ₗ[K] (Fin j → ι → K) := vecMulRows C
  have hrange : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun Y => ?_
    obtain ⟨G, hG⟩ := exists_vecMul_eq hC Y
    exact ⟨G, funext hG⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, finrank_top, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, mul_one] at hrn
  simp only [Module.finrank_fintype_fun_eq_card, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hrn
  -- the fiber injects into the kernel
  have hle : #{G : Matrix κ ι K | ∀ l, C l ᵥ* G = w l} ≤ Fintype.card (LinearMap.ker φ) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_le_of_injective (fun G => ⟨G.val - G₀, ?_⟩) ?_
    · have hG := (mem_filter.1 G.property).2
      rw [LinearMap.mem_ker, map_sub]
      have h1 : φ G.val = w := funext hG
      have h2 : φ G₀ = w := funext hG₀
      rw [h1, h2, sub_self]
    · intro G G' h
      have := congrArg Subtype.val h
      simp only [sub_left_inj] at this
      exact Subtype.ext this
  refine hle.trans (le_of_eq ?_)
  rw [card_eq_pow_finrank (K := K) (V := LinearMap.ker φ)]
  congr 1
  have : Fintype.card ι * (Fintype.card κ - j) = Fintype.card κ * Fintype.card ι -
      j * Fintype.card ι := by
    rw [Nat.mul_sub, mul_comm (Fintype.card ι) (Fintype.card κ),
      mul_comm (Fintype.card ι) j]
  rw [this]
  omega

open scoped Classical in
/-- **Fixed words in a random row space.** Independent words `w₁, …, w_j` all lie in the row
space of at most `q^{j |κ|} q^{|ι| (|κ| - j)}` matrices `G`. -/
theorem card_forall_mem_ofGenerator_le {j : ℕ} {w : Fin j → ι → K}
    (hw : LinearIndependent K w) :
    #{G : Matrix κ ι K | ∀ l, w l ∈ ofGenerator G} ≤
      (Fintype.card K ^ Fintype.card κ) ^ j *
        Fintype.card K ^ (Fintype.card ι * (Fintype.card κ - j)) := by
  have hsub : ({G : Matrix κ ι K | ∀ l, w l ∈ ofGenerator G} : Finset _) ⊆
      (univ : Finset (Fin j → κ → K)).biUnion fun C =>
        {G : Matrix κ ι K | ∀ l, C l ᵥ* G = w l} := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    choose C hC using fun l => mem_ofGenerator.1 (hG l)
    exact mem_biUnion.2 ⟨C, mem_univ _, mem_filter.2 ⟨mem_univ _, hC⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun C _ => card_vecMul_eq_le C hw).trans ?_
  rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    ← pow_mul]

end Fiber

/-! ### The union bound -/

section Union

variable [Fintype K] [DecidableEq K] [Fintype ι]

/-- The number of words of weight at most `a`. -/
theorem card_hammingNorm_le [DecidableEq ι] (a : ℕ) :
    #{y : ι → K | hammingNorm y ≤ a} = hammingBallCard (Fintype.card K) (Fintype.card ι) a := by
  rw [← card_hammingDist_le (0 : ι → K) a]
  congr 1
  ext y
  simp [hammingDist_zero_left]

open scoped Classical in
/-- **Union bound for sparse genericity.** Let `P m` be a random code such that any `j`
independent words lie in `P m` for at most `β j` values of `m`. Then at most
`∑_{d=1}^{t} V^d q^{d j_d} β (j_d)` values fail `(a, t)`-sparse genericity, where
`j_d = ⌈d / 2⌉` and `V` is the number of words of weight at most `a`. -/
theorem card_not_sparseGeneric_le {M : Type*} [Fintype M] (P : M → LinearCode K ι)
    (β : ℕ → ℕ)
    (hβ : ∀ j (w : Fin j → ι → K), LinearIndependent K w → #{m | ∀ l, w l ∈ P m} ≤ β j)
    (a t : ℕ) :
    #{m | ¬ IsSparseGeneric (P m) a t} ≤
      ∑ d ∈ Icc 1 t, hammingBallCard (Fintype.card K) (Fintype.card ι) a ^ d *
        ((Fintype.card K ^ d) ^ ((d + 1) / 2) * β ((d + 1) / 2)) := by
  classical
  set sparse : Finset (ι → K) := {y | hammingNorm y ≤ a}
  have hsparse : sparse.card = hammingBallCard (Fintype.card K) (Fintype.card ι) a := by
    rw [← card_hammingNorm_le a]
  let word : (d : ℕ) → (Fin d → ι → K) → (Fin ((d + 1) / 2) → Fin d → K) →
      Fin ((d + 1) / 2) → ι → K := fun d v c l => ∑ i, c l i • v i
  have hsub : ({m | ¬ IsSparseGeneric (P m) a t} : Finset M) ⊆
      (Icc 1 t).biUnion fun d => (Fintype.piFinset fun _ : Fin d => sparse).biUnion fun v =>
        (univ : Finset (Fin ((d + 1) / 2) → Fin d → K)).biUnion fun c =>
          {m | LinearIndependent K (word d v c) ∧ ∀ l, word d v c l ∈ P m} := by
    intro m hm
    simp only [mem_filter, mem_univ, true_and, IsSparseGeneric, not_forall, not_lt] at hm
    obtain ⟨S, hS, hne, hdt, hhalf⟩ := hm
    set d := finrank K (Submodule.span K (S : Set (ι → K)))
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 fun h => hne (Submodule.finrank_eq_zero.1 h)
    obtain ⟨v, hvS, hvspan⟩ := exists_fin_span_eq S
    obtain ⟨u, hu, huU⟩ := exists_linearIndependent_mem
      (U := Submodule.span K (S : Set (ι → K)) ⊓ P m) (j := (d + 1) / 2) (by omega)
    have hc : ∀ l, ∃ c : Fin d → K, ∑ i, c i • v i = u l := by
      intro l
      have := (huU l).1
      rw [← hvspan] at this
      exact (Submodule.mem_span_range_iff_exists_fun K).1 this
    choose c hc using hc
    have hw : word d v c = u := funext hc
    refine mem_biUnion.2 ⟨d, mem_Icc.2 ⟨hd1, hdt⟩, mem_biUnion.2 ⟨v, ?_, mem_biUnion.2
      ⟨c, mem_univ _, ?_⟩⟩⟩
    · exact Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨mem_univ _, hS _ (hvS i)⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_, fun l => ?_⟩
      · rw [hw]; exact hu
      · rw [hw]; exact (huU l).2
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun d _ => ?_))
  refine card_biUnion_le.trans ?_
  have hinner : ∀ v : Fin d → ι → K, ∀ c : Fin ((d + 1) / 2) → Fin d → K,
      #{m | LinearIndependent K (word d v c) ∧ ∀ l, word d v c l ∈ P m} ≤ β ((d + 1) / 2) := by
    intro v c
    by_cases hli : LinearIndependent K (word d v c)
    · refine le_trans (card_le_card fun m hm => ?_) (hβ _ _ hli)
      simp only [mem_filter, mem_univ, true_and] at hm ⊢
      exact hm.2
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ h => hli h.1)]
      exact Nat.zero_le _
  calc ∑ v ∈ Fintype.piFinset (fun _ : Fin d => sparse),
        #((univ : Finset (Fin ((d + 1) / 2) → Fin d → K)).biUnion fun c =>
          {m | LinearIndependent K (word d v c) ∧ ∀ l, word d v c l ∈ P m})
      ≤ ∑ _v ∈ Fintype.piFinset (fun _ : Fin d => sparse),
          (Fintype.card K ^ d) ^ ((d + 1) / 2) * β ((d + 1) / 2) := by
        refine sum_le_sum fun v _ => card_biUnion_le.trans ?_
        refine (sum_le_sum fun c _ => hinner v c).trans (le_of_eq ?_)
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
    _ = _ := by
        rw [sum_const, smul_eq_mul, Fintype.card_piFinset, prod_const, card_univ,
          Fintype.card_fin, hsparse]

open scoped Classical in
/-- **Random kernels are sparse-generic** (Kalachev–Panteleev, Lemma 5, matrix model). -/
theorem card_not_sparseGeneric_ofCheck_le [Fintype κ] (a t : ℕ) :
    #{H : Matrix κ ι K | ¬ IsSparseGeneric (ofCheck H) a t} ≤
      ∑ d ∈ Icc 1 t, hammingBallCard (Fintype.card K) (Fintype.card ι) a ^ d *
        ((Fintype.card K ^ d) ^ ((d + 1) / 2) *
          (Fintype.card K ^ (Fintype.card ι - (d + 1) / 2)) ^ Fintype.card κ) := by
  classical
  refine card_not_sparseGeneric_le (fun H : Matrix κ ι K => ofCheck H)
    (fun j => (Fintype.card K ^ (Fintype.card ι - j)) ^ Fintype.card κ) ?_ a t
  intro j w hw
  have h := card_le_ofCheck (κ := κ) (Submodule.span K (Set.range w))
  rw [finrank_span_eq_card hw, Fintype.card_fin] at h
  rw [← h]
  refine le_of_eq (congrArg card (filter_congr fun H _ => ?_))
  rw [Submodule.span_le, Set.range_subset_iff]
  rfl

open scoped Classical in
/-- **Random row spaces are sparse-generic** (Kalachev–Panteleev, Lemma 5, matrix model). -/
theorem card_not_sparseGeneric_ofGenerator_le [Fintype κ] (a t : ℕ) :
    #{G : Matrix κ ι K | ¬ IsSparseGeneric (ofGenerator G) a t} ≤
      ∑ d ∈ Icc 1 t, hammingBallCard (Fintype.card K) (Fintype.card ι) a ^ d *
        ((Fintype.card K ^ d) ^ ((d + 1) / 2) *
          ((Fintype.card K ^ Fintype.card κ) ^ ((d + 1) / 2) *
            Fintype.card K ^ (Fintype.card ι * (Fintype.card κ - (d + 1) / 2)))) := by
  classical
  refine card_not_sparseGeneric_le (fun G : Matrix κ ι K => ofGenerator G)
    (fun j => (Fintype.card K ^ Fintype.card κ) ^ j *
      Fintype.card K ^ (Fintype.card ι * (Fintype.card κ - j))) ?_ a t
  intro j w hw
  refine le_trans (le_of_eq ?_) (card_forall_mem_ofGenerator_le hw)
  rfl

end Union

end LinearCode
