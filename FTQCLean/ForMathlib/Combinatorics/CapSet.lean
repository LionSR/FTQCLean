/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# The Ellenberg–Gijswijt bound for sets without three-term progressions

Let `𝔽` be a finite field with `q` elements, `2 ≠ 0`. A set `A ⊆ 𝔽ⁿ` is **free of three-term
progressions** if `a + b = 2c` with `a, b, c ∈ A` forces `a = b` (and then `a = c`). Over `𝔽₃`,
where `2 = -1`, these are exactly the **cap sets**: no three distinct points on a line.

**Theorem** (`CapSet.card_le`, Ellenberg–Gijswijt 2017). Such a set satisfies
`|A| ≤ 3 · #{α ∈ {0, …, q - 1}ⁿ : 3 ∑ αᵢ ≤ (q - 1) n}`. For `q = 3` the right side is
at most `2.7552ⁿ` (`CapSet.card_le_pow_zmod_three`), exponentially smaller than `3ⁿ`.

**Proof (polynomial method of Croot–Lev–Pach and Ellenberg–Gijswijt).**

* For a degree bound `d`, the reduced monomials `x^α` (all `αᵢ < q`) of degree `≤ d` are linearly
  independent functions on `𝔽ⁿ` (`CapSet.eq_zero_of_sum_mono`, via
  `MvPolynomial.eq_zero_of_eval_eq_zero`). The combinations vanishing outside `2A` form a space of
  dimension `≥ m_d - (qⁿ - |A|)`, and any space of functions of dimension `k` contains a function
  that is nonzero at `k` points (`CapSet.exists_interp`).
* For such `P`, the matrix `M_{a,b} = P(a + b)` on `A × A` is diagonal (if `a + b ∈ 2A` then
  `a = b`), so its rank is the number of `a` with `P(2a) ≠ 0`, at least the dimension above.
* **Croot–Lev–Pach** (`CapSet.rank_le`): expanding `(a + b)^α` binomially, each monomial
  `a^β b^{α - β}` has `|β| ≤ d/2` or `|α - β| ≤ d/2`, so `M` is a sum of a matrix whose columns lie
  in the span of `{a^β : |β| ≤ d/2}` and one whose rows lie in the span of `{b^γ : |γ| ≤ d/2}`;
  its rank is at most `2 m_{d/2}`.
* So `|A| + m_d ≤ qⁿ + 2 m_{d/2}` (`CapSet.card_add_le`), and taking `d = 2e + 1` with
  `e = ⌊(q - 1) n / 3⌋`, the monomials of degree `> d` correspond, via `α ↦ (q - 1) - α`, to those
  of degree `< (q - 1) n - d ≤ e + 1`.

## References

* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_qⁿ` with no three-term arithmetic
  progression*, Ann. of Math. 185 (2017).
* E. Croot, V. Lev and P. P. Pach, *Progression-free sets in `ℤ₄ⁿ` are exponentially small*,
  Ann. of Math. 185 (2017).
* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound* (2016).
-/

open Finset Module

namespace CapSet

universe u

section Interp

variable {F : Type*} [Field F]

/-- **Interpolation sets.** If `T : E → (X → F)` is injective, there are `dim E` points of `X` on
which `T` hits every prescribed vector of values. -/
theorem exists_interp {X : Type*} : ∀ (k : ℕ) {E : Type u} [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (T : E →ₗ[F] (X → F)), Function.Injective T →
    finrank F E = k → ∃ S : Finset X, #S = k ∧ ∀ u : X → F, ∃ e, ∀ s ∈ S, T e s = u s
  | 0, _, _, _, _, _, _, _ => ⟨∅, rfl, fun _ => ⟨0, by simp⟩⟩
  | k + 1, E, _, _, _, T, hT, hk => by
    classical
    have : Nontrivial E := (Module.finrank_pos_iff (R := F)).mp (by rw [hk]; omega)
    obtain ⟨e0, he0⟩ := exists_ne (0 : E)
    obtain ⟨x0, hx0⟩ : ∃ x0, T e0 x0 ≠ 0 := by
      by_contra! h
      exact he0 (hT (by rw [map_zero]; exact funext h))
    set φ : E →ₗ[F] F := LinearMap.proj x0 ∘ₗ T with hφ
    have hφe : ∀ e, φ e = T e x0 := fun _ => rfl
    have hsurj : Function.Surjective φ := fun t =>
      ⟨(t / T e0 x0) • e0, by rw [map_smul, hφe, smul_eq_mul, div_mul_cancel₀ _ hx0]⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hk] at hrank
    obtain ⟨S', hS', hint⟩ := exists_interp k (T ∘ₗ (LinearMap.ker φ).subtype)
      (hT.comp Subtype.val_injective) (by omega)
    have hx0S : x0 ∉ S' := by
      intro hx
      obtain ⟨e, he⟩ := hint fun x => if x = x0 then 1 else 0
      have h1 := he x0 hx
      have h2 : φ e.val = 0 := e.property
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        ↓reduceIte] at h1
      rw [hφe, h1] at h2
      exact one_ne_zero h2
    refine ⟨insert x0 S', by rw [card_insert_of_notMem hx0S, hS'], fun u => ?_⟩
    set f0 := (u x0 / T e0 x0) • e0 with hf0
    have hf0x : T f0 x0 = u x0 := by
      rw [hf0, map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hx0]
    obtain ⟨e', he'⟩ := hint fun x => u x - T f0 x
    have he'x : T e'.val x0 = 0 := e'.property
    refine ⟨e'.val + f0, fun s hs => ?_⟩
    rw [map_add, Pi.add_apply]
    rcases mem_insert.mp hs with rfl | hs
    · rw [he'x, hf0x, zero_add]
    · have := he' s hs
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
      rw [this, sub_add_cancel]

end Interp

variable {F : Type u} [Field F] [Fintype F] {ι : Type u} [Fintype ι]

/-- The monomial function `x ↦ ∏ xᵢ^{βᵢ}`. -/
def mono (β : ι → ℕ) (x : ι → F) : F := ∏ i, x i ^ β i

variable [DecidableEq ι]

/-- Reduced exponent vectors: all entries `< q`. -/
def red (q : ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun _ => range q

theorem mem_red {q : ℕ} {α : ι → ℕ} : α ∈ red q ↔ ∀ i, α i < q := by
  simp [red]

omit [DecidableEq ι] in
/-- Reduced monomials are linearly independent functions on `𝔽ⁿ`. -/
theorem eq_zero_of_sum_mono {D : Finset (ι → ℕ)}
    (hD : ∀ α ∈ D, ∀ i, α i < Fintype.card F) (c : D → F)
    (h : ∀ x : ι → F, ∑ α : D, c α * mono α.val x = 0) (α : D) : c α = 0 := by
  classical
  set e : (ι → ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  set p : MvPolynomial ι F := ∑ β : D, MvPolynomial.monomial (e β.val) (c β) with hp
  have hmem : p ∈ MvPolynomial.restrictDegree ι F (Fintype.card F - 1) := by
    refine Submodule.sum_mem _ fun β _ => ?_
    rw [MvPolynomial.mem_restrictDegree]
    intro s hs i
    rw [MvPolynomial.support_monomial] at hs
    split_ifs at hs
    · simp at hs
    · rw [mem_singleton] at hs
      subst hs
      have := hD β.val β.property i
      simp only [e, Finsupp.coe_equivFunOnFinite_symm]
      omega
  have heval : ∀ x, MvPolynomial.eval x p = 0 := by
    intro x
    rw [← h x, hp, map_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), mono]
    simp [e]
  have hp0 := MvPolynomial.eq_zero_of_eval_eq_zero ι F p heval hmem
  have hcoeff : p.coeff (e α.val) = c α := by
    rw [hp, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [sum_eq_single α]
    · simp
    · intro β _ hβ
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hβ (Subtype.ext (e.injective h)))
    · simp
  rw [← hcoeff, hp0]
  rfl

omit [Fintype F] in
/-- The binomial expansion of `(x + y)^α`. -/
theorem mono_add (α : ι → ℕ) (x y : ι → F) :
    mono α (x + y) = ∑ β ∈ Fintype.piFinset (fun i => range (α i + 1)),
      (∏ i, ((α i).choose (β i) : F)) * mono β x * mono (α - β) y := by
  rw [mono]
  simp_rw [Pi.add_apply, add_pow]
  rw [prod_univ_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [mono, mono, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- **Croot–Lev–Pach.** For a combination `P` of monomials `x^α`, `α ∈ D`, of degree `≤ d`, the
matrix `P(a + b)` on `A × A` has rank at most `2 m_{d/2}`. -/
theorem rank_le (A : Finset (ι → F)) {d : ℕ} {D : Finset (ι → ℕ)}
    (hD : ∀ α ∈ D, α ∈ red (Fintype.card F) ∧ ∑ i, α i ≤ d) (c : D → F) :
    (Matrix.of fun a b : A => ∑ α : D, c α * mono α.val (a.val + b.val)).rank ≤
      2 * #{β ∈ red (ι := ι) (Fintype.card F) | 2 * ∑ i, β i ≤ d} := by
  classical
  set q := Fintype.card F
  set J := {β ∈ red (ι := ι) q | 2 * ∑ i, β i ≤ d}
  set box : (ι → ℕ) → Finset (ι → ℕ) := fun α => Fintype.piFinset fun i => range (α i + 1)
  have hbox : ∀ α β, β ∈ box α → ∀ i, β i ≤ α i := fun α β hβ i => by
    have := Fintype.mem_piFinset.mp hβ i
    rw [mem_range] at this; omega
  set K : (ι → ℕ) → (ι → ℕ) → F := fun α β => ∏ i, ((α i).choose (β i) : F)
  set M1 : Matrix A A F := Matrix.of fun a b => ∑ α : D, ∑ β ∈ (box α.val).filter
    (fun β => 2 * ∑ i, β i ≤ d), c α * (K α.val β * mono β a.val * mono (α.val - β) b.val)
  set M2 : Matrix A A F := Matrix.of fun a b => ∑ α : D, ∑ β ∈ (box α.val).filter
    (fun β => ¬ 2 * ∑ i, β i ≤ d), c α * (K α.val β * mono β a.val * mono (α.val - β) b.val)
  have hM : (Matrix.of fun a b : A => ∑ α : D, c α * mono α.val (a.val + b.val)) = M1 + M2 := by
    ext a b
    simp only [M1, M2, Matrix.add_apply, Matrix.of_apply, ← sum_add_distrib]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_filter_add_sum_filter_not, mono_add, mul_sum]
  -- the columns of `M1` lie in the span of the small monomials
  set W1 : Submodule F (A → F) := Submodule.span F
    ((J.image fun β => fun a : A => mono β a.val : Finset (A → F)) : Set (A → F))
  set W2 : Submodule F (A → F) := Submodule.span F
    ((J.image fun γ => fun b : A => mono γ b.val : Finset (A → F)) : Set (A → F))
  have hW1 : finrank F W1 ≤ #J := (finrank_span_finset_le_card _).trans card_image_le
  have hW2 : finrank F W2 ≤ #J := (finrank_span_finset_le_card _).trans card_image_le
  have h1 : M1.rank ≤ #J := by
    rw [← Matrix.finrank_span_range_col M1]
    refine le_trans (Submodule.finrank_mono ?_) hW1
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have : M1.col b = ∑ α : D, ∑ β ∈ (box α.val).filter (fun β => 2 * ∑ i, β i ≤ d),
        (c α * K α.val β * mono (α.val - β) b.val) • (fun a : A => mono β a.val) := by
      ext a
      simp only [Matrix.col_apply, M1, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
    rw [SetLike.mem_coe, this]
    refine Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β hβ => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [coe_image]
    refine ⟨β, ?_, rfl⟩
    rw [mem_filter] at hβ
    rw [mem_coe, mem_filter]
    refine ⟨mem_red.mpr fun i => ?_, hβ.2⟩
    exact lt_of_le_of_lt (hbox _ _ hβ.1 i) (mem_red.mp (hD α.val α.property).1 i)
  have h2 : M2.rank ≤ #J := by
    rw [← Matrix.finrank_span_range_row M2]
    refine le_trans (Submodule.finrank_mono ?_) hW2
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have : M2.row a = ∑ α : D, ∑ β ∈ (box α.val).filter (fun β => ¬ 2 * ∑ i, β i ≤ d),
        (c α * K α.val β * mono β a.val) • (fun b : A => mono (α.val - β) b.val) := by
      ext b
      simp only [Matrix.row_apply, M2, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
    rw [SetLike.mem_coe, this]
    refine Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun β hβ => ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [coe_image]
    refine ⟨α.val - β, ?_, rfl⟩
    rw [mem_filter] at hβ
    rw [mem_coe, mem_filter]
    have hle := hbox _ _ hβ.1
    refine ⟨mem_red.mpr fun i => ?_, ?_⟩
    · have := mem_red.mp (hD α.val α.property).1 i
      simp only [Pi.sub_apply]; omega
    · have hs : ∑ i, (α.val - β) i = ∑ i, α.val i - ∑ i, β i := by
        simp only [Pi.sub_apply]
        exact sum_tsub_distrib _ fun i _ => hle i
      have := (hD α.val α.property).2
      have := hβ.2
      omega
  rw [hM]
  have hadd : (M1 + M2).mulVecLin = M1.mulVecLin + M2.mulVecLin := Matrix.mulVecLin_add _ _
  calc (M1 + M2).rank = finrank F (LinearMap.range (M1 + M2).mulVecLin) :=
        (Matrix.finrank_range_mulVecLin _).symm
    _ ≤ finrank F (LinearMap.range M1.mulVecLin) + finrank F (LinearMap.range M2.mulVecLin) := by
        rw [hadd]
        exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
    _ = M1.rank + M2.rank := by
        rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin]
    _ ≤ 2 * #J := by omega

/-- **Ellenberg–Gijswijt, general degree.** If `A ⊆ 𝔽ⁿ` has no three-term progressions then
`|A| + m_d ≤ qⁿ + 2 m_{d/2}`, where `m_d` counts the reduced monomials of degree `≤ d`. -/
theorem card_add_le (h2 : (2 : F) ≠ 0) (A : Finset (ι → F))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b = c + c → a = b) (d : ℕ) :
    #A + #{α ∈ red (ι := ι) (Fintype.card F) | ∑ i, α i ≤ d} ≤
      Fintype.card F ^ Fintype.card ι +
        2 * #{β ∈ red (ι := ι) (Fintype.card F) | 2 * ∑ i, β i ≤ d} := by
  classical
  set q := Fintype.card F with hq
  set D := {α ∈ red (ι := ι) q | ∑ i, α i ≤ d}
  set B := A.image fun a => a + a
  have hB : #B = #A := by
    refine card_image_of_injective _ fun a b hab => funext fun i => ?_
    have := congrFun hab i
    simp only [Pi.add_apply, ← two_mul] at this
    exact mul_left_cancel₀ h2 this
  -- the linear map `c ↦ ∑ c_α x^α`
  let Φ : (D → F) →ₗ[F] ((ι → F) → F) :=
    { toFun := fun c x => ∑ α : D, c α * mono α.val x
      map_add' := fun c c' => by
        funext x; simp [add_mul, sum_add_distrib]
      map_smul' := fun r c => by
        funext x; simp [mul_sum, mul_assoc] }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext α
    exact eq_zero_of_sum_mono (fun α hα => mem_red.mp (mem_filter.mp hα).1) c
      (fun x => congrFun hc x) α
  let ρ : ((ι → F) → F) →ₗ[F] ({x // x ∉ B} → F) := LinearMap.funLeft F F Subtype.val
  set E := LinearMap.ker (ρ ∘ₗ Φ)
  have hdim : #D ≤ finrank F E + (q ^ Fintype.card ι - #A) := by
    have h : finrank F (LinearMap.range (ρ ∘ₗ Φ)) + finrank F E = #D := by
      have := LinearMap.finrank_range_add_finrank_ker (ρ ∘ₗ Φ)
      rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    have hr : finrank F (LinearMap.range (ρ ∘ₗ Φ)) ≤ q ^ Fintype.card ι - #A := by
      refine (Submodule.finrank_le _).trans ?_
      rw [finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe, hB,
        Fintype.card_fun]
    omega
  obtain ⟨S, hS, hint⟩ := exists_interp (finrank F E) (Φ ∘ₗ E.subtype)
    (hΦ.comp Subtype.val_injective) rfl
  obtain ⟨e, he⟩ := hint fun _ => 1
  set c : D → F := e.val
  have hval : ∀ s ∈ S, Φ c s = 1 := he
  have hvan : ∀ x ∉ B, Φ c x = 0 := fun x hx => congrFun e.property ⟨x, hx⟩
  set M : Matrix A A F := Matrix.of fun a b : A => ∑ α : D, c α * mono α.val (a.val + b.val)
  have hMd : M = Matrix.diagonal fun a => M a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      refine hvan _ fun hm => hab ?_
      obtain ⟨z, hz, hz'⟩ := mem_image.mp hm
      exact Subtype.ext (hA a.val a.property b.val b.property z hz hz'.symm)
  have hlow : #S ≤ M.rank := by
    rw [hMd, Matrix.rank_diagonal, Fintype.card_subtype]
    refine card_le_card_of_surjOn (fun a : A => a.val + a.val) fun s hs => ?_
    have hsB : s ∈ B := by
      by_contra h
      have := hvan s h
      rw [hval s hs] at this
      exact one_ne_zero this
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hsB
    refine ⟨⟨a, ha⟩, ?_, rfl⟩
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have : M ⟨a, ha⟩ ⟨a, ha⟩ = Φ c (a + a) := rfl
    rw [this, hval _ hs]
    exact one_ne_zero
  have hup : M.rank ≤ 2 * #{β ∈ red (ι := ι) q | 2 * ∑ i, β i ≤ d} :=
    rank_le A (fun α hα => mem_filter.mp hα) c
  have hAq : #A ≤ q ^ Fintype.card ι := by
    rw [← Fintype.card_fun]; exact card_le_univ A
  omega

/-- Complementing exponents, `α ↦ (q - 1) - α`, the reduced monomials of degree `> d` are
equinumerous with those of degree `< (q - 1) n - d`. -/
theorem card_gt_eq (q d : ℕ) :
    #{α ∈ red (ι := ι) q | ¬ ∑ i, α i ≤ d} =
      #{α ∈ red (ι := ι) q | ∑ i, α i + d < (q - 1) * Fintype.card ι} := by
  refine card_nbij' (fun α i => q - 1 - α i) (fun α i => q - 1 - α i) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_coe, mem_filter, mem_red] at hα ⊢
    beta_reduce
    refine ⟨fun i => by have := hα.1 i; omega, ?_⟩
    have hs : ∑ i, (q - 1 - α i) = (q - 1) * Fintype.card ι - ∑ i, α i := by
      rw [sum_tsub_distrib _ fun i _ => by have := hα.1 i; omega, sum_const, card_univ,
        smul_eq_mul, mul_comm]
    have hle : ∑ i, α i ≤ (q - 1) * Fintype.card ι := by
      calc ∑ i, α i ≤ ∑ _i : ι, (q - 1) := sum_le_sum fun i _ => by have := hα.1 i; omega
        _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    omega
  · intro α hα
    rw [mem_coe, mem_filter, mem_red] at hα ⊢
    beta_reduce
    refine ⟨fun i => by have := hα.1 i; omega, ?_⟩
    have hs : ∑ i, (q - 1 - α i) = (q - 1) * Fintype.card ι - ∑ i, α i := by
      rw [sum_tsub_distrib _ fun i _ => by have := hα.1 i; omega, sum_const, card_univ,
        smul_eq_mul, mul_comm]
    omega
  · intro α hα
    rw [mem_coe, mem_filter, mem_red] at hα
    funext i; beta_reduce; have := hα.1 i; omega
  · intro α hα
    rw [mem_coe, mem_filter, mem_red] at hα
    funext i; beta_reduce; have := hα.1 i; omega

/-- **The Ellenberg–Gijswijt bound.** If `A ⊆ 𝔽_qⁿ` (with `2 ≠ 0` in `𝔽_q`) has no three-term
progressions, then `|A| ≤ 3 · #{α ∈ {0, …, q - 1}ⁿ : 3 ∑ αᵢ ≤ (q - 1) n}`. -/
theorem card_le (h2 : (2 : F) ≠ 0) (A : Finset (ι → F))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b = c + c → a = b) :
    #A ≤ 3 * #{α ∈ red (ι := ι) (Fintype.card F) | 3 * ∑ i, α i ≤ (Fintype.card F - 1) *
      Fintype.card ι} := by
  set q := Fintype.card F
  set N := (q - 1) * Fintype.card ι
  set e := N / 3
  have h : #A + #{α ∈ red (ι := ι) q | ∑ i, α i ≤ 2 * e + 1} ≤
      q ^ Fintype.card ι + 2 * #{β ∈ red (ι := ι) q | 2 * ∑ i, β i ≤ 2 * e + 1} :=
    card_add_le h2 A hA (2 * e + 1)
  set m := #{α ∈ red (ι := ι) q | 3 * ∑ i, α i ≤ N}
  have hJ : #{β ∈ red (ι := ι) q | 2 * ∑ i, β i ≤ 2 * e + 1} = m := by
    congr 1; refine filter_congr fun β _ => ?_; omega
  have htot : #{α ∈ red (ι := ι) q | ∑ i, α i ≤ 2 * e + 1} +
      #{α ∈ red (ι := ι) q | ¬ ∑ i, α i ≤ 2 * e + 1}
      = q ^ Fintype.card ι := by
    rw [card_filter_add_card_filter_not, red, Fintype.card_piFinset]
    simp
  have hgt : #{α ∈ red (ι := ι) q | ¬ ∑ i, α i ≤ 2 * e + 1} ≤ m := by
    rw [card_gt_eq]
    refine card_le_card fun α hα => ?_
    rw [mem_filter] at hα ⊢
    exact ⟨hα.1, by omega⟩
  omega

/-- **Cap sets in `𝔽₃ⁿ`.** If no three points of `A ⊆ 𝔽₃ⁿ` with `a + b + c = 0` are distinct (no
three collinear points), then `|A| ≤ 3 · #{α ∈ {0, 1, 2}ⁿ : 3 ∑ αᵢ ≤ 2n}`. -/
theorem card_le_zmod_three {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset (ι → ZMod 3))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b) :
    #A ≤ 3 * #{α ∈ red (ι := ι) 3 | 3 * ∑ i, α i ≤ 2 * Fintype.card ι} := by
  have h := card_le (F := ZMod 3) (by decide) A fun a ha b hb c hc h => hA a ha b hb c hc (by
    rw [h]; funext i; simp only [Pi.add_apply, Pi.zero_apply]
    generalize c i = t; revert t; decide)
  simpa using h

/-- The generating-function (Chernoff) bound on the number of monomials:
`m · y^{2n} ≤ (1 + y³ + y⁶)ⁿ` for `0 < y ≤ 1`. -/
theorem card_red_three_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] {y : ℝ} (hy0 : 0 < y)
    (hy1 : y ≤ 1) :
    (#{α ∈ red (ι := ι) 3 | 3 * ∑ i, α i ≤ 2 * Fintype.card ι} : ℝ) * y ^ (2 * Fintype.card ι)
      ≤ (1 + y ^ 3 + y ^ 6) ^ Fintype.card ι := by
  calc (#{α ∈ red (ι := ι) 3 | 3 * ∑ i, α i ≤ 2 * Fintype.card ι} : ℝ) *
        y ^ (2 * Fintype.card ι)
      = ∑ _α ∈ {α ∈ red (ι := ι) 3 | 3 * ∑ i, α i ≤ 2 * Fintype.card ι},
          y ^ (2 * Fintype.card ι) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ α ∈ {α ∈ red (ι := ι) 3 | 3 * ∑ i, α i ≤ 2 * Fintype.card ι}, y ^ (3 * ∑ i, α i) :=
        sum_le_sum fun α hα => pow_le_pow_of_le_one hy0.le hy1 (mem_filter.mp hα).2
    _ ≤ ∑ α ∈ red (ι := ι) 3, y ^ (3 * ∑ i, α i) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = ∏ _i : ι, ∑ j ∈ range 3, y ^ (3 * j) := by
        rw [red, prod_univ_sum]
        refine sum_congr rfl fun α _ => ?_
        rw [mul_sum, prod_pow_eq_pow_sum]
    _ = (1 + y ^ 3 + y ^ 6) ^ Fintype.card ι := by
        rw [prod_const, card_univ]
        simp [sum_range_succ]

/-- **Cap sets are exponentially small** (Ellenberg–Gijswijt): a cap set in `𝔽₃ⁿ` has at most
`3 · 2.7552ⁿ` points. -/
theorem card_le_pow_zmod_three {ι : Type} [Fintype ι] (A : Finset (ι → ZMod 3))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b) :
    (#A : ℝ) ≤ 3 * 2.7552 ^ Fintype.card ι := by
  classical
  set n := Fintype.card ι
  set m := #{α ∈ red (ι := ι) 3 | 3 * ∑ i, α i ≤ 2 * n}
  have h1 : (#A : ℝ) ≤ 3 * m := by exact_mod_cast card_le_zmod_three A hA
  have h2 := card_red_three_mul_le (ι := ι) (y := 21 / 25) (by norm_num) (by norm_num)
  have h3 : (1 + (21 / 25 : ℝ) ^ 3 + (21 / 25) ^ 6) ≤ 2.7552 * ((21 / 25) ^ 2) := by norm_num
  have h4 : (m : ℝ) * ((21 / 25 : ℝ) ^ 2) ^ n ≤ 2.7552 ^ n * ((21 / 25) ^ 2) ^ n := by
    rw [← pow_mul]
    refine h2.trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 n
  have h5 : (m : ℝ) ≤ 2.7552 ^ n := le_of_mul_le_mul_right h4 (by positivity)
  linarith

end CapSet
