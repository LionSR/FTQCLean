/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Homological
import FTQCLean.Stabilizer.HGPReindex
import FTQCLean.FT.Decoding.Greedy

/-!
# Soundness, metacheck exactness, and single-shot properties of homological products

We prove Campbell's soundness and metacheck-exactness theorems for homological tensor products of
finite based chain complexes over `F2`, together with the exact distance and unconditional
single-shot error-correction and state-preparation theorems for 3D and 4D homological product codes
and the 4D toric code `BasedComplex.toric4D`.

## Sources

* E. T. Campbell, *A theory of single-shot error correction for adversarial noise*,
  Quantum Sci. Technol. 4, 025006 (2019), arXiv:1805.09271, v6 (Definition 3, Lemma 2, Theorem 4);
* Q. Xu, H. Zhou, G. Zheng, D. Bluvstein, J. P. Bonilla Ataides, M. D. Lukin, L. Jiang,
  *Fast and parallelizable logical computation with homological product codes*,
  arXiv:2407.18490, v1 (Appendix D, Proposition on 4D homological product codes with
  `q = d₁ / 2` and `f(x) = x³ / 4`).

## Main statements

* `Matrix.exists_rankFactorization`: any binary matrix `M` factors as `M₁ * P * M₂` through an
  invertible submatrix indexed by nonzero rows `I₀` and nonzero columns `J₀`.
* `BasedComplex.isExactBelow_tensor`: if `A` and `B` have metachecks exact below `dA` and `dB`,
  then `A.tensor B` has metachecks exact below `min dA dB` (equivalently
  `((A.tensor B).css 0).ZDistGE (min dA dB)`).
* `BasedComplex.isSound_tensor_ofMatrix`: the two-term product `(ofMatrix H₁).tensor (ofMatrix H₂)`
  is `(min d₁ d₂, fun x => x ^ 2 / 4)`-sound at degree `1`.
* `BasedComplex.isSound_tensor_cubic`, `BasedComplex.isSingleShotPrep_tensor_cubic`:
  if `A` and `B` have metachecks exact below `dA, dB` and quadratic soundness (`4 * f x ≤ x ^ 2`)
  below `tA, tB`, then `(A.tensor B).d 1` is `(min (min dA dB) (min tA tB), fun x => x ^ 3 / 4)`-
  sound and yields a single-shot state-preparation protocol with the same threshold and cubic
  soundness function `x ^ 3 / 4`.
* `BasedComplex.homProd4`: four-factor 4D homological product
  `((ofMatrix H₁).tensor (ofMatrix H₂)).tensor ((ofMatrix H₃).tensor (ofMatrix H₄))`, proved
  `(min (min d₁ d₂) (min d₃ d₄), fun x => x ^ 3 / 4)`-sound with exact metachecks and single-shot
  preparation in both the `X` and `Z` sectors (`isSound_homProd4_X`, `isSound_homProd4_Z`,
  `isSingleShotPrep_homProd4_X`, `isSingleShotPrep_homProd4_Z`).
* `BasedComplex.isExactBelow_toric3D_Z`, `BasedComplex.isSound_toric3D_Z`,
  `BasedComplex.isSingleShotPrep_toric3D_Z`: `Z`-sector exactness, `(L, x³ / 4)`-soundness, and
  single-shot state preparation for the 3D toric code `toric3D L hL`.
* `BasedComplex.isExactBelow_toric4D_X`, `BasedComplex.isExactBelow_toric4D_Z`,
  `BasedComplex.isSound_toric4D_X`, `BasedComplex.isSound_toric4D_Z`,
  `BasedComplex.isSingleShotPrep_toric4D_X`, `BasedComplex.isSingleShotPrep_toric4D_Z`,
  `BasedComplex.xDistance_toric4D_css`, `BasedComplex.zDistance_toric4D_css`,
  `BasedComplex.distance_toric4D_css`, `BasedComplex.toric4D_singleShot_multiRound_bounded_X`,
  `BasedComplex.toric4D_singleShot_multiRound_bounded_Z`: complete single-shot theory and exact
  distance `L ^ 2` for the 4D toric code `(toric4D L hL).css 1`.
-/

open Finset Matrix Module

/-! ### Part 1: Rank factorization of binary matrices -/

section RankFactorization

variable {α β : Type*} [Finite α] [Finite β] [DecidableEq α] [DecidableEq β]

/-- Every finite family of vectors over `F2` contains a linearly independent subfamily whose span
contains every vector in the family. -/
private theorem exists_max_linIndep_finset {ι γ : Type*} [Finite ι]
    (v : ι → γ → F2) :
    ∃ S : Finset ι,
      LinearIndependent F2 (fun i : S => v i.val) ∧
      ∀ y : ι, v y ∈ Submodule.span F2 (Set.range fun i : S => v i.val) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let fam : Finset (Finset ι) :=
    Finset.univ.filter fun S => LinearIndependent F2 (fun i : S => v i.val)
  have hne : fam.Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  obtain ⟨S₀, hS₀_mem, hS₀_max⟩ := Finset.exists_max_image fam Finset.card hne
  have hS₀_li : LinearIndependent F2 (fun i : S₀ => v i.val) := (Finset.mem_filter.1 hS₀_mem).2
  refine ⟨S₀, hS₀_li, fun y => ?_⟩
  by_cases hy : y ∈ S₀
  · exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  · by_contra hmem
    have hli : LinearIndependent F2 (fun i : (insert y S₀ : Finset ι) => v i.val) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsplit : g ⟨y, mem_insert_self y S₀⟩ • v y +
          ∑ i : S₀, g ⟨i.val, mem_insert_of_mem i.property⟩ • v i.val = 0 := by
        have hsum := Finset.sum_insert (a := y) (s := S₀) (f := fun i =>
          if h : i ∈ insert y S₀ then g ⟨i, h⟩ • v i else 0) hy
        have h1 : ∑ i : (insert y S₀ : Finset ι), g i • v i.val =
            ∑ i ∈ insert y S₀, if h : i ∈ insert y S₀ then g ⟨i, h⟩ • v i else 0 := by
          rw [← Finset.sum_attach (insert y S₀)]
          exact Finset.sum_congr rfl fun i _ => by simp [i.property]
        have h2 : ∑ i ∈ S₀, (if h : i ∈ insert y S₀ then g ⟨i, h⟩ • v i else 0) =
            ∑ i : S₀, g ⟨i.val, mem_insert_of_mem i.property⟩ • v i.val := by
          rw [← Finset.sum_attach S₀]
          exact Finset.sum_congr rfl fun i _ => by simp [mem_insert_of_mem i.property]
        rw [h1, hsum, h2] at hg
        simpa only [mem_insert_self, ↓reduceDIte] using hg
      have hgy : g ⟨y, mem_insert_self y S₀⟩ = 0 := by
        by_contra hne'
        have h1 : g ⟨y, mem_insert_self y S₀⟩ = 1 := F2.eq_one_of_ne_zero hne'
        rw [h1, one_smul] at hsplit
        have hsplit' : v y =
            ∑ i : S₀, g ⟨i.val, mem_insert_of_mem i.property⟩ • v i.val :=
          funext fun a => CharTwo.add_eq_zero.1 (congrFun hsplit a)
        apply hmem
        rw [hsplit']
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [hgy, zero_smul, zero_add] at hsplit
      have hrest := Fintype.linearIndependent_iff.1 hS₀_li _ hsplit
      intro i
      rcases Finset.mem_insert.1 i.property with h | h
      · have : i = ⟨y, mem_insert_self y S₀⟩ := Subtype.ext h
        rw [this, hgy]
      · exact hrest ⟨i.val, h⟩
    have hcard_le := hS₀_max (insert y S₀) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hli⟩)
    rw [Finset.card_insert_of_notMem hy] at hcard_le
    omega

/-- Any matrix `M : Matrix α β F2` admits subsets `I₀ ⊆ α`, `J₀ ⊆ β` of nonzero rows and columns
and an inverse core matrix `P : Matrix J₀ I₀ F2` such that `M` factors through `I₀ × J₀` and
`P` is a two-sided inverse to the submatrix `M|_{I₀ × J₀}`. -/
theorem Matrix.exists_rankFactorization (M : Matrix α β F2) :
    ∃ (I₀ : Finset α) (J₀ : Finset β) (P : Matrix J₀ I₀ F2),
      (∀ i ∈ I₀, M.row i ≠ 0) ∧
      (∀ j ∈ J₀, M.col j ≠ 0) ∧
      (∀ x y, M x y = ∑ j : J₀, ∑ i : I₀, M x j * P j i * M i y) ∧
      (∀ j j' : J₀, ∑ i : I₀, P j i * M i j' = if j = j' then 1 else 0) ∧
      (∀ i i' : I₀, ∑ j : J₀, M i j * P j i' = if i = i' then 1 else 0) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  obtain ⟨J₀, hJ₀_li, hcol_span⟩ := exists_max_linIndep_finset (fun y => M.col y)
  let M₁ : Matrix α J₀ F2 := M.submatrix id Subtype.val
  obtain ⟨I₀, hI₀_li, hrow_span⟩ := exists_max_linIndep_finset (fun x => M₁.row x)
  let M₀ : Matrix I₀ J₀ F2 := M.submatrix Subtype.val Subtype.val
  have hM₀_inj : Function.Injective M₀.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hc_rows : ∀ i : I₀, M₁.row i.val ⬝ᵥ c = 0 := fun i => congrFun hc i
    have hall : ∀ x : α, M₁.row x ⬝ᵥ c = 0 := by
      intro x
      refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv => by
        rw [add_dotProduct, hu, hv, add_zero]) (fun r u _ hu => by
        rw [smul_dotProduct, hu, smul_zero]) (hrow_span x)
      rintro _ ⟨i, rfl⟩
      exact hc_rows i
    have hsum : ∑ j : J₀, c j • M.col j.val = 0 := by
      funext x
      have hx := hall x
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.col_apply]
      simpa [dotProduct, M₁, Matrix.row, mul_comm] using hx
    exact funext (Fintype.linearIndependent_iff.1 hJ₀_li c hsum)
  have hM₀T_inj : Function.Injective M₀ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have hsum : ∑ i : I₀, c i • M₁.row i.val = 0 := by
      funext j
      have hj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.row, M₁,
        Matrix.submatrix_apply, id_eq]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M₀, mul_comm] using hj
    exact funext (Fintype.linearIndependent_iff.1 hI₀_li c hsum)
  have hcard : Fintype.card J₀ = Fintype.card I₀ :=
    le_antisymm
      (by
        have h := Fintype.card_le_of_injective _ hM₀_inj
        simp only [Fintype.card_fun] at h
        have h2 : (1 : ℕ) < Fintype.card F2 := by decide
        exact (Nat.pow_le_pow_iff_right h2).1 h)
      (by
        have h := Fintype.card_le_of_injective _ hM₀T_inj
        simp only [Fintype.card_fun] at h
        have h2 : (1 : ℕ) < Fintype.card F2 := by decide
        exact (Nat.pow_le_pow_iff_right h2).1 h)
  have hbij : Function.Bijective M₀.mulVecLin :=
    (Fintype.bijective_iff_injective_and_card _).2
      ⟨hM₀_inj, by rw [Fintype.card_fun, Fintype.card_fun, hcard]⟩
  let e : (J₀ → F2) ≃ₗ[F2] (I₀ → F2) := LinearEquiv.ofBijective M₀.mulVecLin hbij
  let P : Matrix J₀ I₀ F2 := LinearMap.toMatrix' e.symm.toLinearMap
  have hPM₀ : P * M₀ = 1 := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro c
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one, LinearMap.id_apply,
      P, LinearMap.mulVecLin_toMatrix']
    exact e.symm_apply_apply c
  have hM₀P : M₀ * P = 1 := by
    apply Matrix.mulVecLin_injective
    apply LinearMap.ext
    intro c
    simp only [Matrix.mulVecLin_mul, LinearMap.comp_apply, Matrix.mulVecLin_one, LinearMap.id_apply,
      P, LinearMap.mulVecLin_toMatrix']
    exact e.apply_symm_apply c
  refine ⟨I₀, J₀, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hzero
    have hli0 := hI₀_li.ne_zero ⟨i, hi⟩
    apply hli0
    funext j
    simpa [M₁, Matrix.row] using congrFun hzero j.val
  · intro j hj
    exact hJ₀_li.ne_zero ⟨j, hj⟩
  · intro x y
    have hy : M.col y ∈ LinearMap.range M₁.mulVecLin := by
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ => Submodule.add_mem _) (fun r _ _ => Submodule.smul_mem _ r) (hcol_span y)
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      funext a
      simp [M₁, Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨c, hc⟩ := hy
    have hM₀c : M₀ *ᵥ c = fun i : I₀ => M i.val y := by
      funext i
      simpa [M₀, M₁, Matrix.mulVec, dotProduct] using congrFun hc i.val
    have hPc : P *ᵥ (fun i : I₀ => M i.val y) = c := by
      rw [← hM₀c, Matrix.mulVec_mulVec, hPM₀, Matrix.one_mulVec]
    have hM₁Pc : (M₁ *ᵥ (P *ᵥ fun i : I₀ => M i.val y)) x = M x y := by
      rw [hPc]
      exact congrFun hc x
    calc M x y = (M₁ *ᵥ (P *ᵥ fun i : I₀ => M i.val y)) x := hM₁Pc.symm
      _ = ∑ j : J₀, M x j.val * ∑ i : I₀, P j i * M i.val y := by
          simp [M₁, Matrix.mulVec, dotProduct]
      _ = ∑ j : J₀, ∑ i : I₀, M x j.val * P j i * M i.val y := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · intro j j'
    have h := congrFun (congrFun hPM₀ j) j'
    simpa [Matrix.mul_apply, Matrix.one_apply, M₀] using h
  · intro i i'
    have h := congrFun (congrFun hM₀P i) i'
    simpa [Matrix.mul_apply, Matrix.one_apply, M₀] using h

end RankFactorization

/-! ### Part 2: Matrix weights and elementary arithmetic bounds -/

section MatrixWeight

variable {α β : Type*} [Fintype α] [Fintype β]

private theorem hammingNorm_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → F2} :
    hammingNorm v = 0 ↔ v = 0 := by
  simp only [hammingNorm, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_not, funext_iff, Pi.zero_apply]

private theorem hammingNorm_sum_le {γ ι : Type*} [Fintype ι] (S : Finset γ) (f : γ → ι → F2) :
    hammingNorm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, hammingNorm (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hammingNorm_add_le (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

/-- Total Hamming weight of a binary matrix (number of nonzero entries). -/
def matrixWeight (A : Matrix α β F2) : ℕ :=
  hammingNorm (fun p : α × β => A p.1 p.2)

theorem matrixWeight_eq_sum_col_weights (A : Matrix α β F2) :
    matrixWeight A = ∑ j : β, hammingNorm (A.col j) := by
  simp only [matrixWeight, hammingNorm, Finset.card_filter, Fintype.sum_prod_type_right]
  rfl

theorem matrixWeight_eq_sum_row_weights (A : Matrix α β F2) :
    matrixWeight A = ∑ i : α, hammingNorm (A.row i) := by
  simp only [matrixWeight, hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  rfl

theorem matrixWeight_le_prod_card {S : Finset α} {T : Finset β} {A : Matrix α β F2}
    (h : ∀ i j, A i j ≠ 0 → i ∈ S ∧ j ∈ T) :
    matrixWeight A ≤ S.card * T.card := by
  have hsub : (Finset.univ.filter fun p : α × β => A p.1 p.2 ≠ 0) ⊆ S ×ˢ T := by
    intro ⟨i, j⟩ hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_product.2 (h i j hp.2)
  simpa [matrixWeight, hammingNorm, Finset.card_product] using Finset.card_le_card hsub

/-- Natural-number arithmetic inequality powering the cubic soundness bound `x³ / 4`:
if every element of `S` has positive weight `w i ≥ 1` with sum `a₁ = ∑ i ∈ S, w i`, then
`∑ i ∈ S, (w i + a₀)^2 ≤ a₁ * (a₀ + a₁)^2`. -/
theorem sum_add_sq_le_mul_sq {γ : Type*} (S : Finset γ) (w : γ → ℕ) (a₀ : ℕ)
    (hpos : ∀ i ∈ S, 1 ≤ w i) :
    ∑ i ∈ S, (w i + a₀) ^ 2 ≤ (∑ i ∈ S, w i) * (a₀ + ∑ i ∈ S, w i) ^ 2 := by
  set a₁ := ∑ i ∈ S, w i
  have hcard : S.card ≤ a₁ := by
    calc S.card = ∑ _i ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, w i := Finset.sum_le_sum hpos
  have hsq : ∑ i ∈ S, w i ^ 2 ≤ a₁ ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact Nat.mul_le_mul_left (w i) (Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) hi)
  have hexp : ∑ i ∈ S, (w i + a₀) ^ 2 =
      (∑ i ∈ S, w i ^ 2) + 2 * a₀ * a₁ + S.card * a₀ ^ 2 := by
    calc ∑ i ∈ S, (w i + a₀) ^ 2
        = ∑ i ∈ S, (w i ^ 2 + 2 * a₀ * w i + a₀ ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = (∑ i ∈ S, w i ^ 2) + ∑ i ∈ S, 2 * a₀ * w i + ∑ _i ∈ S, a₀ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (∑ i ∈ S, w i ^ 2) + 2 * a₀ * a₁ + S.card * a₀ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
  rw [hexp]
  by_cases ha₁ : a₁ = 0
  · have hS0 : S.card = 0 := by omega
    have hsq0 : ∑ i ∈ S, w i ^ 2 = 0 := Nat.eq_zero_of_le_zero (by simpa [ha₁] using hsq)
    simp [ha₁, hS0, hsq0]
  · have h1 : 1 ≤ a₁ := by omega
    have h2 : a₁ ^ 2 + 2 * a₀ * a₁ + a₁ * a₀ ^ 2 ≤ a₁ * (a₀ + a₁) ^ 2 := by
      have ha1_sq : a₁ ^ 2 ≤ a₁ ^ 3 := by
        calc a₁ ^ 2 = a₁ ^ 2 * 1 := (mul_one _).symm
          _ ≤ a₁ ^ 2 * a₁ := Nat.mul_le_mul_left (a₁ ^ 2) h1
          _ = a₁ ^ 3 := by ring
      have ha0_a1 : 2 * a₀ * a₁ ≤ 2 * a₀ * a₁ ^ 2 := by
        calc 2 * a₀ * a₁ = 2 * a₀ * a₁ * 1 := (mul_one _).symm
          _ ≤ 2 * a₀ * a₁ * a₁ := Nat.mul_le_mul_left (2 * a₀ * a₁) h1
          _ = 2 * a₀ * a₁ ^ 2 := by ring
      have hring : a₁ * (a₀ + a₁) ^ 2 = a₁ ^ 3 + 2 * a₀ * a₁ ^ 2 + a₁ * a₀ ^ 2 := by ring
      omega
    have h3 : S.card * a₀ ^ 2 ≤ a₁ * a₀ ^ 2 := Nat.mul_le_mul_right _ hcard
    omega

/-- Key cubic arithmetic inequality:
`a₁ * (a₀ + a₁)^2 + b₁ * (b₀ + b₁)^2 + 4 * a₀ * b₀ ≤ ((a₀ + a₁) + (b₀ + b₁))^3`. -/
theorem cubic_soundness_arith (a₀ a₁ b₀ b₁ : ℕ) :
    a₁ * (a₀ + a₁) ^ 2 + b₁ * (b₀ + b₁) ^ 2 + 4 * (a₀ * b₀) ≤
      ((a₀ + a₁) + (b₀ + b₁)) ^ 3 := by
  set a := a₀ + a₁
  set b := b₀ + b₁
  have h1 : a₁ * a ^ 2 ≤ a ^ 3 := by
    calc a₁ * a ^ 2 ≤ a * a ^ 2 := Nat.mul_le_mul_right (a ^ 2) (by omega)
      _ = a ^ 3 := by ring
  have h2 : b₁ * b ^ 2 ≤ b ^ 3 := by
    calc b₁ * b ^ 2 ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) (by omega)
      _ = b ^ 3 := by ring
  have hexp : (a + b) ^ 3 = a ^ 3 + 3 * (a ^ 2 * b) + 3 * (a * b ^ 2) + b ^ 3 := by ring
  rw [hexp]
  by_cases ha : a₀ = 0
  · subst ha; omega
  by_cases hb : b₀ = 0
  · subst hb; omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hab : a₀ * b₀ ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
  have hba : a * b ≤ a ^ 2 * b := by
    calc a * b = 1 * (a * b) := (one_mul _).symm
      _ ≤ a * (a * b) := Nat.mul_le_mul_right (a * b) ha1
      _ = a ^ 2 * b := by ring
  have hab2 : a * b ≤ a * b ^ 2 := by
    calc a * b = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * b := Nat.mul_le_mul_left (a * b) hb1
      _ = a * b ^ 2 := by ring
  omega

end MatrixWeight

/-! ### Part 3: Core tensor-product lifting, exactness, and soundness -/

namespace BasedComplex

/-- Extract the `(1, 0)` matrix block from a `1`-chain of `A.tensor B`. -/
def block10 (A B : BasedComplex) (s : (A.tensor B).Cell 1 → F2) :
    Matrix (A.Cell 1) (B.Cell 0) F2 :=
  Matrix.of fun u v => s ⟨Antidiag.mk 1 0 rfl, (u, v)⟩

/-- Extract the `(0, 1)` matrix block from a `1`-chain of `A.tensor B`. -/
def block01 (A B : BasedComplex) (s : (A.tensor B).Cell 1 → F2) :
    Matrix (A.Cell 0) (B.Cell 1) F2 :=
  Matrix.of fun u v => s ⟨Antidiag.mk 0 1 rfl, (u, v)⟩

/-- Assemble a `1`-chain of `A.tensor B` from its `(1, 0)` and `(0, 1)` matrix blocks. -/
def ofBlocks1 (A B : BasedComplex) (s₁₀ : Matrix (A.Cell 1) (B.Cell 0) F2)
    (s₀₁ : Matrix (A.Cell 0) (B.Cell 1) F2) : (A.tensor B).Cell 1 → F2 :=
  fun c =>
    match c with
    | ⟨⟨(1, 0), _⟩, (u, v)⟩ => s₁₀ u v
    | ⟨⟨(0, 1), _⟩, (u, v)⟩ => s₀₁ u v
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 2, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)

/-- Assemble a `2`-chain of `A.tensor B` from its `(2, 0)`, `(1, 1)`, and `(0, 2)` matrix blocks. -/
def ofBlocks2 (A B : BasedComplex)
    (e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2) : (A.tensor B).Cell 2 → F2 :=
  fun c =>
    match c with
    | ⟨⟨(2, 0), _⟩, (u, v)⟩ => e₂₀ u v
    | ⟨⟨(1, 1), _⟩, (u, v)⟩ => e₁₁ u v
    | ⟨⟨(0, 2), _⟩, (u, v)⟩ => e₀₂ u v
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 3), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(2, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 3, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)

/-- Equivalence splitting `(A.tensor B).Cell 1` into
`(A.Cell 1 × B.Cell 0) ⊕ (A.Cell 0 × B.Cell 1)`. -/
def cell1Equiv (A B : BasedComplex) :
    (A.tensor B).Cell 1 ≃ (A.Cell 1 × B.Cell 0) ⊕ (A.Cell 0 × B.Cell 1) where
  toFun c :=
    match c with
    | ⟨⟨(1, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(0, 1), _⟩, p⟩ => Sum.inr p
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 2, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 1 0 rfl, p⟩
    | Sum.inr p => ⟨Antidiag.mk 0 1 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 => rfl
    | 0, 1 => rfl
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega
  right_inv x := by cases x <;> rfl

/-- Equivalence splitting `((A.tensor B).Cell 2)` into
`(A.Cell 2 × B.Cell 0) ⊕ (A.Cell 1 × B.Cell 1) ⊕ (A.Cell 0 × B.Cell 2)`. -/
def cell2Equiv (A B : BasedComplex) :
    (A.tensor B).Cell 2 ≃
      (A.Cell 2 × B.Cell 0) ⊕ (A.Cell 1 × B.Cell 1) ⊕ (A.Cell 0 × B.Cell 2) where
  toFun c :=
    match c with
    | ⟨⟨(2, 0), _⟩, p⟩ => Sum.inl p
    | ⟨⟨(1, 1), _⟩, p⟩ => Sum.inr (Sum.inl p)
    | ⟨⟨(0, 2), _⟩, p⟩ => Sum.inr (Sum.inr p)
    | ⟨⟨(0, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(0, _ + 3), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, 0), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(1, _ + 2), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(2, _ + 1), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
    | ⟨⟨(_ + 3, _), h⟩, _⟩ => absurd (Finset.mem_antidiagonal.1 h) (by omega)
  invFun
    | Sum.inl p => ⟨Antidiag.mk 2 0 rfl, p⟩
    | Sum.inr (Sum.inl p) => ⟨Antidiag.mk 1 1 rfl, p⟩
    | Sum.inr (Sum.inr p) => ⟨Antidiag.mk 0 2 rfl, p⟩
  left_inv c := by
    rcases c with ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, 2 => rfl
    | 0, 0 => omega
    | 0, 1 => omega
    | 0, _ + 3 => omega
    | 1, 0 => omega
    | 1, _ + 2 => omega
    | 2, _ + 1 => omega
    | _ + 3, _ => omega
  right_inv x := by rcases x with _ | _ | _ <;> rfl

private theorem cell1Equiv_symm_inl (A B : BasedComplex) (p : A.Cell 1 × B.Cell 0) :
    (cell1Equiv A B).symm (Sum.inl p) = ⟨Antidiag.mk 1 0 rfl, p⟩ := rfl

private theorem cell1Equiv_symm_inr (A B : BasedComplex) (p : A.Cell 0 × B.Cell 1) :
    (cell1Equiv A B).symm (Sum.inr p) = ⟨Antidiag.mk 0 1 rfl, p⟩ := rfl

private theorem cell2Equiv_symm_inl (A B : BasedComplex) (p : A.Cell 2 × B.Cell 0) :
    (cell2Equiv A B).symm (Sum.inl p) = ⟨Antidiag.mk 2 0 rfl, p⟩ := rfl

private theorem cell2Equiv_symm_inr_inl (A B : BasedComplex) (p : A.Cell 1 × B.Cell 1) :
    (cell2Equiv A B).symm (Sum.inr (Sum.inl p)) = ⟨Antidiag.mk 1 1 rfl, p⟩ := rfl

private theorem cell2Equiv_symm_inr_inr (A B : BasedComplex) (p : A.Cell 0 × B.Cell 2) :
    (cell2Equiv A B).symm (Sum.inr (Sum.inr p)) = ⟨Antidiag.mk 0 2 rfl, p⟩ := rfl

private theorem ofBlocks1_10 (A B : BasedComplex)
    (s₁₀ : Matrix (A.Cell 1) (B.Cell 0) F2) (s₀₁ : Matrix (A.Cell 0) (B.Cell 1) F2)
    (p : A.Cell 1 × B.Cell 0) :
    ofBlocks1 A B s₁₀ s₀₁ ⟨Antidiag.mk 1 0 rfl, p⟩ = s₁₀ p.1 p.2 := rfl

private theorem ofBlocks1_01 (A B : BasedComplex)
    (s₁₀ : Matrix (A.Cell 1) (B.Cell 0) F2) (s₀₁ : Matrix (A.Cell 0) (B.Cell 1) F2)
    (p : A.Cell 0 × B.Cell 1) :
    ofBlocks1 A B s₁₀ s₀₁ ⟨Antidiag.mk 0 1 rfl, p⟩ = s₀₁ p.1 p.2 := rfl

private theorem ofBlocks2_20 (A B : BasedComplex)
    (e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2)
    (p : A.Cell 2 × B.Cell 0) :
    ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 2 0 rfl, p⟩ = e₂₀ p.1 p.2 := rfl

private theorem ofBlocks2_11 (A B : BasedComplex)
    (e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2)
    (p : A.Cell 1 × B.Cell 1) :
    ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 1 1 rfl, p⟩ = e₁₁ p.1 p.2 := rfl

private theorem ofBlocks2_02 (A B : BasedComplex)
    (e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2)
    (p : A.Cell 0 × B.Cell 2) :
    ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 0 2 rfl, p⟩ = e₀₂ p.1 p.2 := rfl

theorem hammingNorm_cell1_eq (A B : BasedComplex) (s : (A.tensor B).Cell 1 → F2) :
    hammingNorm s = matrixWeight (block10 A B s) + matrixWeight (block01 A B s) := by
  have h1 : hammingNorm s = hammingNorm (s ∘ (cell1Equiv A B).symm) := by
    simp only [hammingNorm]
    refine Finset.card_bij (fun c _ => cell1Equiv A B c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.symm_apply_apply] at hc ⊢
      exact hc
    · intro c₁ _ c₂ _ h
      exact (cell1Equiv A B).injective h
    · intro y hy
      refine ⟨(cell1Equiv A B).symm y, ?_, (cell1Equiv A B).apply_symm_apply y⟩
      simpa using hy
  rw [h1, matrixWeight, matrixWeight, hammingNorm, hammingNorm, hammingNorm,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  simp only [Function.comp_apply, cell1Equiv_symm_inl, cell1Equiv_symm_inr, block10, block01,
    Matrix.of_apply]
  rfl

theorem hammingNorm_ofBlocks2 (A B : BasedComplex)
    (e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2) :
    hammingNorm (ofBlocks2 A B e₂₀ e₁₁ e₀₂) =
      matrixWeight e₂₀ + matrixWeight e₁₁ + matrixWeight e₀₂ := by
  have h1 : hammingNorm (ofBlocks2 A B e₂₀ e₁₁ e₀₂) =
      hammingNorm (ofBlocks2 A B e₂₀ e₁₁ e₀₂ ∘ (cell2Equiv A B).symm) := by
    simp only [hammingNorm]
    refine Finset.card_bij (fun c _ => cell2Equiv A B c) ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.symm_apply_apply] at hc ⊢
      exact hc
    · intro c₁ _ c₂ _ h
      exact (cell2Equiv A B).injective h
    · intro y hy
      refine ⟨(cell2Equiv A B).symm y, ?_, (cell2Equiv A B).apply_symm_apply y⟩
      simpa using hy
  rw [h1, matrixWeight, matrixWeight, matrixWeight, hammingNorm, hammingNorm, hammingNorm,
    hammingNorm, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Function.comp_apply, cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl,
    cell2Equiv_symm_inr_inr, ofBlocks2_20, ofBlocks2_11, ofBlocks2_02]
  rw [← add_assoc]
  rfl

/-- The cycle equation `(A.tensor B).d 0 *ᵥ s = 0` in matrix-block form:
`A.d 0 * block10 A B s = block01 A B s * (B.d 0)ᵀ`. -/
theorem tensor_d0_mulVec_eq_zero_iff (A B : BasedComplex) (s : (A.tensor B).Cell 1 → F2) :
    (A.tensor B).d 0 *ᵥ s = 0 ↔ A.d 0 * block10 A B s = block01 A B s * (B.d 0)ᵀ := by
  have happly : ∀ (u : A.Cell 0) (v : B.Cell 0),
      ((A.tensor B).d 0 *ᵥ s) ⟨Antidiag.mk 0 0 rfl, (u, v)⟩ =
        (A.d 0 * block10 A B s) u v + (block01 A B s * (B.d 0)ᵀ) u v := by
    intro u v
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (cell1Equiv A B).symm, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr]
    congr 1
    · simp only [tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_left,
        Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, block10]
    · simp only [tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_right,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Matrix.mul_apply,
        block01, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  · intro h
    ext u v
    have huv := congrFun h ⟨Antidiag.mk 0 0 rfl, (u, v)⟩
    rw [happly] at huv
    exact CharTwo.add_eq_zero.1 huv
  · intro h
    funext ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩
    have h0 := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 0, 0 =>
      change ((A.tensor B).d 0 *ᵥ s) ⟨Antidiag.mk 0 0 rfl, (u, v)⟩ = 0
      rw [happly, congrFun (congrFun h u) v, F2.add_self]
    | 0, _ + 1 => omega
    | _ + 1, _ => omega

/-- The boundary equation `(A.tensor B).d 1 *ᵥ ofBlocks2 e₂₀ e₁₁ e₀₂ = s` in matrix-block form. -/
theorem tensor_d1_mulVec_ofBlocks2_eq_iff (A B : BasedComplex)
    (e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2)
    (s : (A.tensor B).Cell 1 → F2) :
    (A.tensor B).d 1 *ᵥ ofBlocks2 A B e₂₀ e₁₁ e₀₂ = s ↔
      A.d 1 * e₂₀ + e₁₁ * (B.d 0)ᵀ = block10 A B s ∧
      A.d 0 * e₁₁ + e₀₂ * (B.d 1)ᵀ = block01 A B s := by
  have h10 : ∀ (u : A.Cell 1) (v : B.Cell 0),
      ((A.tensor B).d 1 *ᵥ ofBlocks2 A B e₂₀ e₁₁ e₀₂) ⟨Antidiag.mk 1 0 rfl, (u, v)⟩ =
        (A.d 1 * e₂₀ + e₁₁ * (B.d 0)ᵀ) u v := by
    intro u v
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (cell2Equiv A B).symm,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr]
    have h20 : ∑ x : A.Cell 2, ∑ y : B.Cell 0,
        (A.tensor B).d 1 ⟨Antidiag.mk 1 0 rfl, (u, v)⟩ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ *
          ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ = (A.d 1 * e₂₀) u v := by
      simp only [tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_left,
        Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, ofBlocks2]
    have h11 : ∑ x : A.Cell 1, ∑ y : B.Cell 1,
        (A.tensor B).d 1 ⟨Antidiag.mk 1 0 rfl, (u, v)⟩ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
          ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ = (e₁₁ * (B.d 0)ᵀ) u v := by
      simp only [tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_right,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Matrix.mul_apply,
        Matrix.transpose_apply, ofBlocks2]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h02 : ∑ x : A.Cell 0, ∑ y : B.Cell 2,
        (A.tensor B).d 1 ⟨Antidiag.mk 1 0 rfl, (u, v)⟩ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ *
          ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      change tensorBlock A B 1 0 0 2 (u, v) (a, b) * _ = 0
      rw [tensorBlock_eq_zero A B (by omega) (by omega), Matrix.zero_apply, zero_mul]
    rw [Matrix.add_apply]
    exact (congrArg₂ (· + ·) h20 (congrArg₂ (· + ·) h11 h02)).trans (by rw [add_zero])
  have h01 : ∀ (u : A.Cell 0) (v : B.Cell 1),
      ((A.tensor B).d 1 *ᵥ ofBlocks2 A B e₂₀ e₁₁ e₀₂) ⟨Antidiag.mk 0 1 rfl, (u, v)⟩ =
        (A.d 0 * e₁₁ + e₀₂ * (B.d 1)ᵀ) u v := by
    intro u v
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (cell2Equiv A B).symm,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr]
    have h20 : ∑ x : A.Cell 2, ∑ y : B.Cell 0,
        (A.tensor B).d 1 ⟨Antidiag.mk 0 1 rfl, (u, v)⟩ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ *
          ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      change tensorBlock A B 0 1 2 0 (u, v) (a, b) * _ = 0
      rw [tensorBlock_eq_zero A B (by omega) (by omega), Matrix.zero_apply, zero_mul]
    have h11 : ∑ x : A.Cell 1, ∑ y : B.Cell 1,
        (A.tensor B).d 1 ⟨Antidiag.mk 0 1 rfl, (u, v)⟩ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
          ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ = (A.d 0 * e₁₁) u v := by
      simp only [tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_left,
        Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, ofBlocks2]
    have h02 : ∑ x : A.Cell 0, ∑ y : B.Cell 2,
        (A.tensor B).d 1 ⟨Antidiag.mk 0 1 rfl, (u, v)⟩ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ *
          ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ = (e₀₂ * (B.d 1)ᵀ) u v := by
      simp only [tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_right,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Matrix.mul_apply,
        Matrix.transpose_apply, ofBlocks2]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [Matrix.add_apply]
    exact (congrArg₂ (· + ·) h20 (congrArg₂ (· + ·) h11 h02)).trans (by rw [zero_add])
  constructor
  · intro h
    constructor
    · ext u v
      simpa [block10, h10] using congrFun h ⟨Antidiag.mk 1 0 rfl, (u, v)⟩
    · ext u v
      simpa [block01, h01] using congrFun h ⟨Antidiag.mk 0 1 rfl, (u, v)⟩
  · rintro ⟨he10, he01⟩
    funext ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩
    have h0 := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 =>
      change ((A.tensor B).d 1 *ᵥ ofBlocks2 A B e₂₀ e₁₁ e₀₂) ⟨Antidiag.mk 1 0 rfl, (u, v)⟩ = _
      rw [h10, he10]; rfl
    | 0, 1 =>
      change ((A.tensor B).d 1 *ᵥ ofBlocks2 A B e₂₀ e₁₁ e₀₂) ⟨Antidiag.mk 0 1 rfl, (u, v)⟩ = _
      rw [h01, he01]; rfl
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega

/-- **Core tensor-product lifting lemma**: given any `1`-cycle `s` of `A.tensor B`
(`(A.tensor B).d 0 *ᵥ s = 0`), there exist `e₁₁`, subsets `I₀ ⊆ X` and `J₀ ⊆ Y` of nonzero rows
and columns of `s₀₁` and `s₁₀`, and residuals `r₁₀ = s₁₀ + e₁₁ * (B.d 0)ᵀ` and
`r₀₁ = s₀₁ + A.d 0 * e₁₁` whose columns/rows are cycles in `A`/`B`, vanish on `J₀`/`I₀` and
outside `Y`/`X`, and obey exact column/row weight bounds. -/
theorem tensor_cycle_decomp (A B : BasedComplex) (s : (A.tensor B).Cell 1 → F2)
    (hs : (A.tensor B).d 0 *ᵥ s = 0) :
    let s₁₀ := block10 A B s
    let s₀₁ := block01 A B s
    ∃ (I₀ : Finset (A.Cell 0)) (J₀ : Finset (B.Cell 0))
      (e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2),
      let r₁₀ := s₁₀ + e₁₁ * (B.d 0)ᵀ
      let r₀₁ := s₀₁ + A.d 0 * e₁₁
      (∀ i ∈ I₀, s₀₁.row i ≠ 0) ∧
      (∀ j ∈ J₀, s₁₀.col j ≠ 0) ∧
      (∀ y, A.d 0 *ᵥ r₁₀.col y = 0) ∧
      (∀ x, B.d 0 *ᵥ r₀₁.row x = 0) ∧
      (∀ y, y ∈ J₀ ∨ s₁₀.col y = 0 → r₁₀.col y = 0) ∧
      (∀ x, x ∈ I₀ ∨ s₀₁.row x = 0 → r₀₁.row x = 0) ∧
      (∀ y, hammingNorm (r₁₀.col y) ≤
        hammingNorm (s₁₀.col y) + ∑ j ∈ J₀, hammingNorm (s₁₀.col j)) ∧
      (∀ x, hammingNorm (r₀₁.row x) ≤
        hammingNorm (s₀₁.row x) + ∑ i ∈ I₀, hammingNorm (s₀₁.row i)) ∧
      matrixWeight e₁₁ ≤
        (∑ j ∈ J₀, hammingNorm (s₁₀.col j)) * (∑ i ∈ I₀, hammingNorm (s₀₁.row i)) := by
  intro s₁₀ s₀₁
  have hM_eq : A.d 0 * s₁₀ = s₀₁ * (B.d 0)ᵀ := (tensor_d0_mulVec_eq_zero_iff A B s).1 hs
  set M := A.d 0 * s₁₀
  obtain ⟨I₀, J₀, P, hI₀, hJ₀, hfac, hPM, hMP⟩ := M.exists_rankFactorization
  let e₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2 :=
    Matrix.of fun u v => ∑ j : J₀, ∑ i : I₀, s₁₀ u j.val * P j i * s₀₁ i.val v
  have hAe₁₁ : ∀ x v, (A.d 0 * e₁₁) x v =
      ∑ j : J₀, ∑ i : I₀, M x j.val * P j i * s₀₁ i.val v := by
    intro x v
    simp only [Matrix.mul_apply, e₁₁, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hMxj : M x j.val = ∑ u : A.Cell 1, A.d 0 x u * s₁₀ u j.val := rfl
    rw [hMxj, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => by ring
  have he₁₁B : ∀ u y, (e₁₁ * (B.d 0)ᵀ) u y =
      ∑ j : J₀, ∑ i : I₀, s₁₀ u j.val * P j i * M i.val y := by
    intro u y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, e₁₁, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hMiy : M i.val y = ∑ v : B.Cell 1, s₀₁ i.val v * B.d 0 y v := by
      rw [hM_eq]
      simp [Matrix.mul_apply]
    rw [hMiy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hAe₁₁B : ∀ x y, ((A.d 0 * e₁₁) * (B.d 0)ᵀ) x y = M x y := by
    intro x y
    calc ((A.d 0 * e₁₁) * (B.d 0)ᵀ) x y
        = ∑ v, (∑ j : J₀, ∑ i : I₀, M x j.val * P j i * s₀₁ i.val v) * B.d 0 y v := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, hAe₁₁]
      _ = ∑ j : J₀, ∑ i : I₀, M x j.val * P j i * M i.val y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hMiy : M i.val y = ∑ v, s₀₁ i.val v * B.d 0 y v := by
            rw [hM_eq]; simp [Matrix.mul_apply]
          rw [hMiy, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _
      _ = M x y := (hfac x y).symm
  refine ⟨I₀, J₀, e₁₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi h0
    apply hI₀ i hi
    funext y
    have hMiy : M i y = (s₀₁ * (B.d 0)ᵀ) i y := congrFun (congrFun hM_eq i) y
    simp [Matrix.row, hMiy, Matrix.mul_apply, show ∀ v, s₀₁ i v = 0 from fun v => congrFun h0 v]
  · intro j hj h0
    apply hJ₀ j hj
    funext x
    simp [Matrix.col, M, Matrix.mul_apply, show ∀ u, s₁₀ u j = 0 from fun u => congrFun h0 u]
  · intro y
    funext x
    have h1 : (A.d 0 *ᵥ (s₁₀ + e₁₁ * (B.d 0)ᵀ).col y) x =
        M x y + ((A.d 0 * e₁₁) * (B.d 0)ᵀ) x y := by
      rw [Matrix.mul_assoc]
      simp [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col, mul_add,
        Finset.sum_add_distrib]
    rw [h1, hAe₁₁B x y]
    exact F2.add_self _
  · intro x
    funext y
    have h1 : (B.d 0 *ᵥ (s₀₁ + A.d 0 * e₁₁).row x) y =
        M x y + ((A.d 0 * e₁₁) * (B.d 0)ᵀ) x y := by
      rw [hM_eq]
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.row, mul_add,
        Finset.sum_add_distrib, mul_comm]
    rw [h1, hAe₁₁B x y]
    exact F2.add_self _
  · intro y hy
    funext u
    simp only [Matrix.col_apply, Matrix.add_apply, Pi.zero_apply, he₁₁B]
    rcases hy with hy | hy
    · have hsum : ∑ j : J₀, ∑ i : I₀, s₁₀ u j.val * P j i * M i.val y = s₁₀ u y := by
        calc ∑ j : J₀, ∑ i : I₀, s₁₀ u j.val * P j i * M i.val y
            = ∑ j : J₀, s₁₀ u j.val * (∑ i : I₀, P j i * M i.val y) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
          _ = ∑ j : J₀, s₁₀ u j.val * (if j = ⟨y, hy⟩ then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hPM j ⟨y, hy⟩]
          _ = s₁₀ u y := by simp
      rw [hsum, F2.add_self]
    · have hcol : ∀ a, s₁₀ a y = 0 := fun a => congrFun hy a
      have hMy : ∀ i : I₀, M i.val y = 0 := fun i => by
        simp [M, Matrix.mul_apply, hcol]
      simp [hcol, hMy]
  · intro x hx
    funext v
    simp only [Matrix.row_apply, Matrix.add_apply, Pi.zero_apply, hAe₁₁]
    rcases hx with hx | hx
    · have hsum : ∑ j : J₀, ∑ i : I₀, M x j.val * P j i * s₀₁ i.val v = s₀₁ x v := by
        rw [Finset.sum_comm]
        calc ∑ i : I₀, ∑ j : J₀, M x j.val * P j i * s₀₁ i.val v
            = ∑ i : I₀, (∑ j : J₀, M x j.val * P j i) * s₀₁ i.val v := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
          _ = ∑ i : I₀, (if (⟨x, hx⟩ : I₀) = i then 1 else 0) * s₀₁ i.val v := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hMP ⟨x, hx⟩ i]
          _ = s₀₁ x v := by simp
      rw [hsum, F2.add_self]
    · have hrow : ∀ b, s₀₁ x b = 0 := fun b => congrFun hx b
      have hMx : ∀ j : J₀, M x j.val = 0 := fun j => by
        have := congrFun (congrFun hM_eq x) j.val
        simp [M, this, Matrix.mul_apply, hrow]
      simp [hrow, hMx]
  · intro y
    have hcomb : (e₁₁ * (B.d 0)ᵀ).col y =
        ∑ j : J₀, (∑ i : I₀, P j i * M i.val y) • s₁₀.col j.val := by
      funext u
      simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he₁₁B]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hwt : hammingNorm ((e₁₁ * (B.d 0)ᵀ).col y) ≤ ∑ j ∈ J₀, hammingNorm (s₁₀.col j) := by
      rw [hcomb]
      refine (hammingNorm_sum_le Finset.univ _).trans ?_
      rw [← Finset.sum_attach J₀]
      refine Finset.sum_le_sum fun j _ => ?_
      rcases F2.eq_zero_or_eq_one (∑ i : I₀, P j i * M i.val y) with h0 | h1
      · rw [h0, zero_smul, hammingNorm_zero]; exact Nat.zero_le _
      · rw [h1, one_smul]
    exact (hammingNorm_add_le (s₁₀.col y) ((e₁₁ * (B.d 0)ᵀ).col y)).trans (by omega)
  · intro x
    have hcomb : (A.d 0 * e₁₁).row x =
        ∑ i : I₀, (∑ j : J₀, M x j.val * P j i) • s₀₁.row i.val := by
      funext v
      simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hAe₁₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
    have hwt : hammingNorm ((A.d 0 * e₁₁).row x) ≤ ∑ i ∈ I₀, hammingNorm (s₀₁.row i) := by
      rw [hcomb]
      refine (hammingNorm_sum_le Finset.univ _).trans ?_
      rw [← Finset.sum_attach I₀]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases F2.eq_zero_or_eq_one (∑ j : J₀, M x j.val * P j i) with h0 | h1
      · rw [h0, zero_smul, hammingNorm_zero]; exact Nat.zero_le _
      · rw [h1, one_smul]
    exact (hammingNorm_add_le (s₀₁.row x) ((A.d 0 * e₁₁).row x)).trans (by omega)
  · let S := J₀.biUnion fun j => Finset.univ.filter fun u => s₁₀ u j ≠ 0
    let T := I₀.biUnion fun i => Finset.univ.filter fun v => s₀₁ i v ≠ 0
    have hsupp : ∀ u v, e₁₁ u v ≠ 0 → u ∈ S ∧ v ∈ T := by
      intro u v huv
      have hne : ∃ j : J₀, ∃ i : I₀, s₁₀ u j.val * P j i * s₀₁ i.val v ≠ 0 := by
        by_contra hall
        push Not at hall
        apply huv
        simp only [e₁₁, Matrix.of_apply]
        exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => hall j i
      obtain ⟨j, i, hji⟩ := hne
      have hu : s₁₀ u j.val ≠ 0 := fun h0 => hji (by simp [h0])
      have hv : s₀₁ i.val v ≠ 0 := fun h0 => hji (by simp [h0])
      exact ⟨Finset.mem_biUnion.2 ⟨j.val, j.property, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩⟩,
        Finset.mem_biUnion.2 ⟨i.val, i.property, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩⟩
    have hS : S.card ≤ ∑ j ∈ J₀, hammingNorm (s₁₀.col j) :=
      Finset.card_biUnion_le.trans (by rfl)
    have hT : T.card ≤ ∑ i ∈ I₀, hammingNorm (s₀₁.row i) :=
      Finset.card_biUnion_le.trans (by rfl)
    exact (matrixWeight_le_prod_card hsupp).trans (Nat.mul_le_mul hS hT)

/-- **Metacheck exactness of homological tensor products**: if `A` and `B` have metachecks exact
below `dA` and `dB`, then `A.tensor B` has metachecks exact below `min dA dB`. -/
theorem isExactBelow_tensor {A B : BasedComplex} {dA dB : ℕ}
    (hA : IsExactBelow (A.d 0) (A.d 1) dA) (hB : IsExactBelow (B.d 0) (B.d 1) dB) :
    IsExactBelow ((A.tensor B).d 0) ((A.tensor B).d 1) (min dA dB) := by
  intro s hs hwt
  rw [hammingNorm_cell1_eq] at hwt
  obtain ⟨I₀, J₀, e₁₁, hI₀, hJ₀, hr10_ker, hr01_ker, hr10_zero, hr01_zero,
    hr10_wt, hr01_wt, _⟩ := tensor_cycle_decomp A B s hs
  set s₁₀ := block10 A B s
  set s₀₁ := block01 A B s
  set r₁₀ := s₁₀ + e₁₁ * (B.d 0)ᵀ
  set r₀₁ := s₀₁ + A.d 0 * e₁₁
  have ha_le : ∀ y, hammingNorm (r₁₀.col y) ≤ matrixWeight s₁₀ := by
    intro y
    by_cases hy : y ∈ J₀
    · simp [hr10_zero y (Or.inl hy)]
    · refine (hr10_wt y).trans ?_
      rw [matrixWeight_eq_sum_col_weights]
      have := Finset.sum_insert (f := fun j => hammingNorm (s₁₀.col j)) hy
      rw [← this]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hb_le : ∀ x, hammingNorm (r₀₁.row x) ≤ matrixWeight s₀₁ := by
    intro x
    by_cases hx : x ∈ I₀
    · simp [hr01_zero x (Or.inl hx)]
    · refine (hr01_wt x).trans ?_
      rw [matrixWeight_eq_sum_row_weights]
      have := Finset.sum_insert (f := fun i => hammingNorm (s₀₁.row i)) hx
      rw [← this]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcol_ex : ∀ y : B.Cell 0, ∃ c : A.Cell 2 → F2, A.d 1 *ᵥ c = r₁₀.col y :=
    fun y => hA (r₁₀.col y) (hr10_ker y) (lt_of_le_of_lt (ha_le y) (by omega))
  have hrow_ex : ∀ x : A.Cell 0, ∃ c : B.Cell 2 → F2, B.d 1 *ᵥ c = r₀₁.row x :=
    fun x => hB (r₀₁.row x) (hr01_ker x) (lt_of_le_of_lt (hb_le x) (by omega))
  choose c₁₀ hc₁₀ using hcol_ex
  choose c₀₁ hc₀₁ using hrow_ex
  let e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2 := Matrix.of fun u y => c₁₀ y u
  let e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2 := Matrix.of fun x v => c₀₁ x v
  refine ⟨ofBlocks2 A B e₂₀ e₁₁ e₀₂, (tensor_d1_mulVec_ofBlocks2_eq_iff A B e₂₀ e₁₁ e₀₂ s).2 ?_⟩
  constructor
  · ext u y
    have h1 : (A.d 1 * e₂₀) u y = r₁₀ u y := by
      simpa [e₂₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col] using
        congrFun (hc₁₀ y) u
    change (A.d 1 * e₂₀) u y + (e₁₁ * (B.d 0)ᵀ) u y = s₁₀ u y
    rw [h1]
    change s₁₀ u y + (e₁₁ * (B.d 0)ᵀ) u y + (e₁₁ * (B.d 0)ᵀ) u y = s₁₀ u y
    rw [add_assoc, F2.add_self, add_zero]
  · ext x v
    have h1 : (e₀₂ * (B.d 1)ᵀ) x v = r₀₁ x v := by
      simpa [e₀₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row, mul_comm] using
        congrFun (hc₀₁ x) v
    change (A.d 0 * e₁₁) x v + (e₀₂ * (B.d 1)ᵀ) x v = s₀₁ x v
    rw [h1]
    change (A.d 0 * e₁₁) x v + (s₀₁ x v + (A.d 0 * e₁₁) x v) = s₀₁ x v
    rw [add_left_comm, F2.add_self, add_zero]

/-- In a `BasedComplex`, `(C.css 0).ZDistGE d` is equivalent to `IsExactBelow (C.d 0) (C.d 1) d`. -/
theorem zDistGE_css_zero_iff_isExactBelow (C : BasedComplex) (d : ℕ) :
    (C.css 0).ZDistGE d ↔ IsExactBelow (C.d 0) (C.d 1) d := by
  rw [css, CSSCode.zDistGE_ofCheck_iff]
  constructor
  · intro h s hs hwt
    have hmem := h s hs hwt
    rw [LinearCode.mem_ofGenerator] at hmem
    obtain ⟨e, he⟩ := hmem
    refine ⟨e, ?_⟩
    funext i
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using congrFun he i
  · intro h s hs hwt
    obtain ⟨e, he⟩ := h s hs hwt
    rw [LinearCode.mem_ofGenerator]
    refine ⟨e, ?_⟩
    funext i
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using congrFun he i

/-- General weighted lifting on `A.tensor B` from soundness of `A.d 1` and `B.d 1`. -/
theorem tensor_sound_lift {A B : BasedComplex} {dA dB tA tB : ℕ} {fA fB : ℕ → ℕ}
    (hA : IsExactBelow (A.d 0) (A.d 1) dA) (hB : IsExactBelow (B.d 0) (B.d 1) dB)
    (hsA : IsSound (A.d 1) tA fA) (hsB : IsSound (B.d 1) tB fB)
    (hfA : Monotone fA) (hfB : Monotone fB)
    (s : (A.tensor B).Cell 1 → F2) (hs : (A.tensor B).d 0 *ᵥ s = 0)
    (hwt : hammingNorm s < min (min dA dB) (min tA tB)) :
    let s₁₀ := block10 A B s
    let s₀₁ := block01 A B s
    ∃ (I₀ : Finset (A.Cell 0)) (J₀ : Finset (B.Cell 0)) (e : (A.tensor B).Cell 2 → F2),
      let Y' := (Finset.univ.filter fun y => s₁₀.col y ≠ 0) \ J₀
      let X' := (Finset.univ.filter fun x => s₀₁.row x ≠ 0) \ I₀
      let a₀ := ∑ j ∈ J₀, hammingNorm (s₁₀.col j)
      let b₀ := ∑ i ∈ I₀, hammingNorm (s₀₁.row i)
      (∀ i ∈ I₀, s₀₁.row i ≠ 0) ∧
      (∀ j ∈ J₀, s₁₀.col j ≠ 0) ∧
      (A.tensor B).d 1 *ᵥ e = s ∧
      hammingNorm e ≤
        a₀ * b₀ +
          (∑ y ∈ Y', fA (hammingNorm (s₁₀.col y) + a₀)) +
          (∑ x ∈ X', fB (hammingNorm (s₀₁.row x) + b₀)) := by
  intro s₁₀ s₀₁
  have hwt' : matrixWeight s₁₀ + matrixWeight s₀₁ < min (min dA dB) (min tA tB) := by
    rwa [← hammingNorm_cell1_eq]
  obtain ⟨I₀, J₀, e₁₁, hI₀, hJ₀, hr10_ker, hr01_ker, hr10_zero, hr01_zero,
    hr10_wt, hr01_wt, he11_wt⟩ := tensor_cycle_decomp A B s hs
  set r₁₀ := s₁₀ + e₁₁ * (B.d 0)ᵀ
  set r₀₁ := s₀₁ + A.d 0 * e₁₁
  set a₀ := ∑ j ∈ J₀, hammingNorm (s₁₀.col j)
  set b₀ := ∑ i ∈ I₀, hammingNorm (s₀₁.row i)
  set Y' := (Finset.univ.filter fun y => s₁₀.col y ≠ 0) \ J₀
  set X' := (Finset.univ.filter fun x => s₀₁.row x ≠ 0) \ I₀
  have ha_le : ∀ y, y ∉ J₀ → hammingNorm (s₁₀.col y) + a₀ ≤ matrixWeight s₁₀ := by
    intro y hy
    rw [matrixWeight_eq_sum_col_weights]
    have := Finset.sum_insert (f := fun j => hammingNorm (s₁₀.col j)) hy
    rw [← this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hb_le : ∀ x, x ∉ I₀ → hammingNorm (s₀₁.row x) + b₀ ≤ matrixWeight s₀₁ := by
    intro x hx
    rw [matrixWeight_eq_sum_row_weights]
    have := Finset.sum_insert (f := fun i => hammingNorm (s₀₁.row i)) hx
    rw [← this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hcol_ex : ∀ y : B.Cell 0, ∃ c : A.Cell 2 → F2, A.d 1 *ᵥ c = r₁₀.col y ∧
      hammingNorm c ≤ if y ∈ Y' then fA (hammingNorm (s₁₀.col y) + a₀) else 0 := by
    intro y
    by_cases hy : y ∈ Y'
    · have hyJ : y ∉ J₀ := (Finset.mem_sdiff.1 hy).2
      have hbound : hammingNorm (r₁₀.col y) ≤ hammingNorm (s₁₀.col y) + a₀ := hr10_wt y
      have hlt_dA : hammingNorm (r₁₀.col y) < dA :=
        lt_of_le_of_lt (hbound.trans (ha_le y hyJ)) (by omega)
      have hlt_tA : hammingNorm (r₁₀.col y) < tA :=
        lt_of_le_of_lt (hbound.trans (ha_le y hyJ)) (by omega)
      obtain ⟨c₀, hc₀⟩ := hA (r₁₀.col y) (hr10_ker y) hlt_dA
      obtain ⟨c, hc, hcw⟩ := hsA c₀ (by rwa [hc₀])
      refine ⟨c, hc.trans hc₀, ?_⟩
      simp only [hy, ↓reduceIte]
      exact hcw.trans (by rw [hc₀]; exact hfA hbound)
    · have hzero : r₁₀.col y = 0 := by
        apply hr10_zero y
        by_contra hnot
        push Not at hnot
        exact hy (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot.2⟩, hnot.1⟩)
      refine ⟨0, by simp [hzero], ?_⟩
      simp [hy]
  have hrow_ex : ∀ x : A.Cell 0, ∃ c : B.Cell 2 → F2, B.d 1 *ᵥ c = r₀₁.row x ∧
      hammingNorm c ≤ if x ∈ X' then fB (hammingNorm (s₀₁.row x) + b₀) else 0 := by
    intro x
    by_cases hx : x ∈ X'
    · have hxI : x ∉ I₀ := (Finset.mem_sdiff.1 hx).2
      have hbound : hammingNorm (r₀₁.row x) ≤ hammingNorm (s₀₁.row x) + b₀ := hr01_wt x
      have hlt_dB : hammingNorm (r₀₁.row x) < dB :=
        lt_of_le_of_lt (hbound.trans (hb_le x hxI)) (by omega)
      have hlt_tB : hammingNorm (r₀₁.row x) < tB :=
        lt_of_le_of_lt (hbound.trans (hb_le x hxI)) (by omega)
      obtain ⟨c₀, hc₀⟩ := hB (r₀₁.row x) (hr01_ker x) hlt_dB
      obtain ⟨c, hc, hcw⟩ := hsB c₀ (by rwa [hc₀])
      refine ⟨c, hc.trans hc₀, ?_⟩
      simp only [hx, ↓reduceIte]
      exact hcw.trans (by rw [hc₀]; exact hfB hbound)
    · have hzero : r₀₁.row x = 0 := by
        apply hr01_zero x
        by_contra hnot
        push Not at hnot
        exact hx (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot.2⟩, hnot.1⟩)
      refine ⟨0, by simp [hzero], ?_⟩
      simp [hx]
  choose c₁₀ hc₁₀ hc₁₀w using hcol_ex
  choose c₀₁ hc₀₁ hc₀₁w using hrow_ex
  let e₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2 := Matrix.of fun u y => c₁₀ y u
  let e₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2 := Matrix.of fun x v => c₀₁ x v
  refine ⟨I₀, J₀, ofBlocks2 A B e₂₀ e₁₁ e₀₂, hI₀, hJ₀, ?_, ?_⟩
  · refine (tensor_d1_mulVec_ofBlocks2_eq_iff A B e₂₀ e₁₁ e₀₂ s).2 ⟨?_, ?_⟩
    · ext u y
      have h1 : (A.d 1 * e₂₀) u y = r₁₀ u y := by
        simpa [e₂₀, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col] using
          congrFun (hc₁₀ y) u
      change (A.d 1 * e₂₀) u y + (e₁₁ * (B.d 0)ᵀ) u y = s₁₀ u y
      rw [h1]
      change s₁₀ u y + (e₁₁ * (B.d 0)ᵀ) u y + (e₁₁ * (B.d 0)ᵀ) u y = s₁₀ u y
      rw [add_assoc, F2.add_self, add_zero]
    · ext x v
      have h1 : (e₀₂ * (B.d 1)ᵀ) x v = r₀₁ x v := by
        simpa [e₀₂, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.row, mul_comm] using
          congrFun (hc₀₁ x) v
      change (A.d 0 * e₁₁) x v + (e₀₂ * (B.d 1)ᵀ) x v = s₀₁ x v
      rw [h1]
      change (A.d 0 * e₁₁) x v + (s₀₁ x v + (A.d 0 * e₁₁) x v) = s₀₁ x v
      rw [add_left_comm, F2.add_self, add_zero]
  · rw [hammingNorm_ofBlocks2]
    have he20 : matrixWeight e₂₀ ≤ ∑ y ∈ Y', fA (hammingNorm (s₁₀.col y) + a₀) := by
      rw [matrixWeight_eq_sum_col_weights]
      refine (Finset.sum_le_sum fun y _ => hc₁₀w y).trans_eq ?_
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    have he02 : matrixWeight e₀₂ ≤ ∑ x ∈ X', fB (hammingNorm (s₀₁.row x) + b₀) := by
      rw [matrixWeight_eq_sum_row_weights]
      refine (Finset.sum_le_sum fun x _ => hc₀₁w x).trans_eq ?_
      simp only [Finset.sum_ite_mem, Finset.univ_inter]
    have he11' : matrixWeight e₁₁ ≤ a₀ * b₀ := he11_wt
    change matrixWeight e₂₀ + matrixWeight e₁₁ + matrixWeight e₀₂ ≤
      a₀ * b₀ + (∑ y ∈ Y', fA (hammingNorm (s₁₀.col y) + a₀)) +
        (∑ x ∈ X', fB (hammingNorm (s₀₁.row x) + b₀))
    omega

/-- **Quadratic soundness of two-factor products**: if `A.d 1` and `B.d 1` have zero soundness
function (e.g. two-term complexes `ofMatrix H₁` and `ofMatrix H₂`), then `(A.tensor B).d 1` is
`(min (min dA dB) (min tA tB), fun x => x ^ 2 / 4)`-sound. -/
theorem isSound_tensor_quad {A B : BasedComplex} {dA dB tA tB : ℕ}
    (hA : IsExactBelow (A.d 0) (A.d 1) dA) (hB : IsExactBelow (B.d 0) (B.d 1) dB)
    (hsA : IsSound (A.d 1) tA (fun _ => 0)) (hsB : IsSound (B.d 1) tB (fun _ => 0)) :
    IsSound ((A.tensor B).d 1) (min (min dA dB) (min tA tB)) (fun x => x ^ 2 / 4) := by
  intro e he
  set s := (A.tensor B).d 1 *ᵥ e
  have hs : (A.tensor B).d 0 *ᵥ s = 0 := by
    rw [Matrix.mulVec_mulVec, (A.tensor B).sq 0, Matrix.zero_mulVec]
  obtain ⟨I₀, J₀, e', _, _, he', hwt⟩ :=
    tensor_sound_lift hA hB hsA hsB monotone_const monotone_const s hs he
  refine ⟨e', he', ?_⟩
  simp only [Finset.sum_const_zero, add_zero] at hwt
  have ha0 : ∑ j ∈ J₀, hammingNorm ((block10 A B s).col j) ≤ matrixWeight (block10 A B s) := by
    rw [matrixWeight_eq_sum_col_weights]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hb0 : ∑ i ∈ I₀, hammingNorm ((block01 A B s).row i) ≤ matrixWeight (block01 A B s) := by
    rw [matrixWeight_eq_sum_row_weights]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hmul : hammingNorm e' ≤ matrixWeight (block10 A B s) * matrixWeight (block01 A B s) :=
    hwt.trans (Nat.mul_le_mul ha0 hb0)
  have hs_eq : hammingNorm s = matrixWeight (block10 A B s) + matrixWeight (block01 A B s) :=
    hammingNorm_cell1_eq A B s
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4), hs_eq]
  have h4 : 4 * (matrixWeight (block10 A B s) * matrixWeight (block01 A B s)) ≤
      (matrixWeight (block10 A B s) + matrixWeight (block01 A B s)) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((matrixWeight (block10 A B s) : ℤ) - matrixWeight (block01 A B s))]
  omega

/-- **Campbell's cubic soundness theorem for homological products** (Campbell 2019, Theorem 4;
Xu et al., arXiv:2407.18490, Appendix D, Prop. 4D homological product):
if `A` and `B` have metachecks exact below `dA, dB` and monotone quadratic soundness
(`4 * fA x ≤ x ^ 2`, `4 * fB x ≤ x ^ 2`) below `tA, tB`, then `(A.tensor B).d 1` is
`(min (min dA dB) (min tA tB), fun x => x ^ 3 / 4)`-sound. -/
theorem isSound_tensor_cubic {A B : BasedComplex} {dA dB tA tB : ℕ} {fA fB : ℕ → ℕ}
    (hA : IsExactBelow (A.d 0) (A.d 1) dA) (hB : IsExactBelow (B.d 0) (B.d 1) dB)
    (hsA : IsSound (A.d 1) tA fA) (hsB : IsSound (B.d 1) tB fB)
    (hfA : Monotone fA) (hfB : Monotone fB)
    (hquadA : ∀ x, 4 * fA x ≤ x ^ 2) (hquadB : ∀ x, 4 * fB x ≤ x ^ 2) :
    IsSound ((A.tensor B).d 1) (min (min dA dB) (min tA tB)) (fun x => x ^ 3 / 4) := by
  intro e he
  set s := (A.tensor B).d 1 *ᵥ e
  have hs : (A.tensor B).d 0 *ᵥ s = 0 := by
    rw [Matrix.mulVec_mulVec, (A.tensor B).sq 0, Matrix.zero_mulVec]
  obtain ⟨I₀, J₀, e', hI₀, hJ₀, he', hwt⟩ :=
    tensor_sound_lift hA hB hsA hsB hfA hfB s hs he
  refine ⟨e', he', ?_⟩
  set s₁₀ := block10 A B s
  set s₀₁ := block01 A B s
  set Y := Finset.univ.filter fun y => s₁₀.col y ≠ 0
  set X := Finset.univ.filter fun x => s₀₁.row x ≠ 0
  set Y' := Y \ J₀
  set X' := X \ I₀
  set a₀ := ∑ j ∈ J₀, hammingNorm (s₁₀.col j)
  set a₁ := ∑ y ∈ Y', hammingNorm (s₁₀.col y)
  set b₀ := ∑ i ∈ I₀, hammingNorm (s₀₁.row i)
  set b₁ := ∑ x ∈ X', hammingNorm (s₀₁.row x)
  have hJ₀_sub : J₀ ⊆ Y := fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ₀ j hj⟩
  have hI₀_sub : I₀ ⊆ X := fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI₀ i hi⟩
  have ha_eq : a₀ + a₁ = matrixWeight s₁₀ := by
    rw [matrixWeight_eq_sum_col_weights]
    have hY : ∑ y ∈ Y, hammingNorm (s₁₀.col y) = ∑ y, hammingNorm (s₁₀.col y) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have : s₁₀.col y = 0 := by
        by_contra hne
        exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      simp [this]
    rw [← hY, ← Finset.sum_sdiff hJ₀_sub, add_comm]
  have hb_eq : b₀ + b₁ = matrixWeight s₀₁ := by
    rw [matrixWeight_eq_sum_row_weights]
    have hX : ∑ x ∈ X, hammingNorm (s₀₁.row x) = ∑ x, hammingNorm (s₀₁.row x) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have : s₀₁.row x = 0 := by
        by_contra hne
        exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      simp [this]
    rw [← hX, ← Finset.sum_sdiff hI₀_sub, add_comm]
  have hposY : ∀ y ∈ Y', 1 ≤ hammingNorm (s₁₀.col y) := by
    intro y hy
    have hne : s₁₀.col y ≠ 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hy).1).2
    exact Nat.pos_of_ne_zero (fun h0 => hne (hammingNorm_eq_zero_iff.1 h0))
  have hposX : ∀ x ∈ X', 1 ≤ hammingNorm (s₀₁.row x) := by
    intro x hx
    have hne : s₀₁.row x ≠ 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hx).1).2
    exact Nat.pos_of_ne_zero (fun h0 => hne (hammingNorm_eq_zero_iff.1 h0))
  have h4A : 4 * (∑ y ∈ Y', fA (hammingNorm (s₁₀.col y) + a₀)) ≤ a₁ * (a₀ + a₁) ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun y _ => hquadA _).trans
      (sum_add_sq_le_mul_sq Y' (fun y => hammingNorm (s₁₀.col y)) a₀ hposY)
  have h4B : 4 * (∑ x ∈ X', fB (hammingNorm (s₀₁.row x) + b₀)) ≤ b₁ * (b₀ + b₁) ^ 2 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun x _ => hquadB _).trans
      (sum_add_sq_le_mul_sq X' (fun x => hammingNorm (s₀₁.row x)) b₀ hposX)
  have hs_eq : hammingNorm s = (a₀ + a₁) + (b₀ + b₁) := by
    rw [hammingNorm_cell1_eq, ha_eq, hb_eq]
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4), hs_eq]
  have harith := cubic_soundness_arith a₀ a₁ b₀ b₁
  omega

/-- Single-shot state preparation (Xu et al., arXiv:2407.18490, Appendix D, Prop. 4D homological
product) for `A.tensor B` under quadratic soundness of `A` and `B`:
`q = min (min dA dB) (min tA tB)` (in `Greedy.lean`'s doubled convention `2 * |u| < q`, i.e.
`|u| < q / 2`) and `f(x) = x ^ 3 / 4`. -/
theorem isSingleShotPrep_tensor_cubic {A B : BasedComplex} {dA dB tA tB : ℕ} {fA fB : ℕ → ℕ}
    (hA : IsExactBelow (A.d 0) (A.d 1) dA) (hB : IsExactBelow (B.d 0) (B.d 1) dB)
    (hsA : IsSound (A.d 1) tA fA) (hsB : IsSound (B.d 1) tB fB)
    (hfA : Monotone fA) (hfB : Monotone fB)
    (hquadA : ∀ x, 4 * fA x ≤ x ^ 2) (hquadB : ∀ x, 4 * fB x ≤ x ^ 2) :
    FTQC.Greedy.IsSingleShotPrep ((A.tensor B).d 1)
      (singleShotDecode ((A.tensor B).d 1) ((A.tensor B).d 0))
      (min (min dA dB) (min tA tB)) (fun x => x ^ 3 / 4) := by
  have hsound := isSound_tensor_cubic hA hB hsA hsB hfA hfB hquadA hquadB
  have hex := isExactBelow_tensor hA hB
  have hmono : Monotone (fun x : ℕ => x ^ 3 / 4) := fun x y hxy =>
    Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3)
  have hprep := FTQC.Greedy.isSingleShotPrep_of_isSound ((A.tensor B).sq 0) hex hsound hmono
  have hmin : min (min (min dA dB) (min tA tB)) (min dA dB) = min (min dA dB) (min tA tB) :=
    min_eq_left (min_le_left _ _)
  rwa [hmin] at hprep

/-! ### Part 4: Two-term complexes and 2D homological products -/

section TwoTerm

variable {r₁ n₁ r₂ n₂ : Type}
  [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- In a two-term complex `ofMatrix H`, `IsExactBelow (d 0) (d 1) d` says every kernel vector of
weight `< d` is `0`. -/
theorem isExactBelow_ofMatrix_iff (H : Matrix r₁ n₁ F2) (d : ℕ) :
    IsExactBelow ((ofMatrix H).d 0) ((ofMatrix H).d 1) d ↔
      ∀ x : n₁ → F2, H *ᵥ x = 0 → hammingNorm x < d → x = 0 := by
  constructor
  · intro h x hx hwt
    obtain ⟨e, he⟩ := h x hx hwt
    have : (ofMatrix H).d 1 *ᵥ e = 0 := by
      change (0 : Matrix n₁ Empty F2) *ᵥ e = 0
      exact Matrix.zero_mulVec e
    exact (he.symm.trans this)
  · intro h x hx hwt
    refine ⟨Empty.elim, ?_⟩
    rw [h x hx hwt]
    funext i
    change (∑ c : Empty, (0 : Matrix n₁ Empty F2) i c * Empty.elim c) = 0
    exact Finset.sum_empty

/-- From `d ≤ ClassicalCode.minDist (LinearCode.ofCheck H)` we obtain `IsExactBelow` for
`ofMatrix H`. -/
theorem isExactBelow_ofMatrix_of_minDist {H : Matrix r₁ n₁ F2} {d : ℕ}
    (hd : (d : WithTop ℕ) ≤ ClassicalCode.minDist (LinearCode.ofCheck H : Set (n₁ → F2))) :
    IsExactBelow ((ofMatrix H).d 0) ((ofMatrix H).d 1) d := by
  rw [isExactBelow_ofMatrix_iff]
  intro x hx hwt
  by_contra hne
  have hle := (LinearCode.natCast_le_minDist_iff (C := LinearCode.ofCheck H)).1 hd x hx hne
  omega

/-- Every two-term complex `ofMatrix H` is trivially `(t, fun _ => 0)`-sound at degree `1`. -/
theorem isSound_ofMatrix (H : Matrix r₁ n₁ F2) (t : ℕ) :
    IsSound ((ofMatrix H).d 1) t (fun _ => 0) := by
  intro e _
  refine ⟨0, ?_, by simp⟩
  have h0 : e = 0 := funext fun x => Empty.elim x
  rw [h0]

/-- Exactness of metachecks for a 2D product `(ofMatrix H₁).tensor (ofMatrix H₂)`. -/
theorem isExactBelow_tensor_ofMatrix {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {d₁ d₂ : ℕ}
    (h₁ : ∀ x : n₁ → F2, H₁ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ y : n₂ → F2, H₂ *ᵥ y = 0 → hammingNorm y < d₂ → y = 0) :
    IsExactBelow (((ofMatrix H₁).tensor (ofMatrix H₂)).d 0)
      (((ofMatrix H₁).tensor (ofMatrix H₂)).d 1) (min d₁ d₂) :=
  isExactBelow_tensor ((isExactBelow_ofMatrix_iff H₁ d₁).2 h₁)
    ((isExactBelow_ofMatrix_iff H₂ d₂).2 h₂)

/-- Quadratic soundness `(min d₁ d₂, fun x => x ^ 2 / 4)` for any 2D homological product
`(ofMatrix H₁).tensor (ofMatrix H₂)`. -/
theorem isSound_tensor_ofMatrix {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2} {d₁ d₂ : ℕ}
    (h₁ : ∀ x : n₁ → F2, H₁ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ y : n₂ → F2, H₂ *ᵥ y = 0 → hammingNorm y < d₂ → y = 0) :
    IsSound (((ofMatrix H₁).tensor (ofMatrix H₂)).d 1) (min d₁ d₂) (fun x => x ^ 2 / 4) := by
  have h := isSound_tensor_quad ((isExactBelow_ofMatrix_iff H₁ d₁).2 h₁)
    ((isExactBelow_ofMatrix_iff H₂ d₂).2 h₂) (isSound_ofMatrix H₁ d₁) (isSound_ofMatrix H₂ d₂)
  simpa using h

end TwoTerm

/-! ### Part 5: Weight-preserving basis equivalences and bounded dual complexes -/

private theorem tensorBlock_eq_left_of_eq (C₁ C₂ : BasedComplex) {a b a' b' : ℕ}
    (ha : a' = a + 1) (hb : b' = b) (x : C₁.Cell a) (y : C₂.Cell b)
    (x' : C₁.Cell a') (y' : C₂.Cell b') :
    tensorBlock C₁ C₂ a b a' b' (x, y) (x', y') =
      if y = hb ▸ y' then C₁.d a x (ha ▸ x') else 0 := by
  subst ha hb; simp [tensorBlock]

private theorem tensorBlock_eq_right_of_eq (C₁ C₂ : BasedComplex) {a b a' b' : ℕ}
    (ha : a' = a) (hb : b' = b + 1) (x : C₁.Cell a) (y : C₂.Cell b)
    (x' : C₁.Cell a') (y' : C₂.Cell b') :
    tensorBlock C₁ C₂ a b a' b' (x, y) (x', y') =
      if x = ha ▸ x' then C₂.d b y (hb ▸ y') else 0 := by
  subst ha hb; simp [tensorBlock]

private theorem tensor_cell_eqRec (C₁ C₂ : BasedComplex) {m n a b : ℕ}
    (hmn : m = n) (hm : a + b = m) (p : C₁.Cell a × C₂.Cell b) :
    hmn ▸ (⟨⟨(a, b), Finset.mem_antidiagonal.2 hm⟩, p⟩ : (C₁.tensor C₂).Cell m) =
      ⟨⟨(a, b), Finset.mem_antidiagonal.2 (hm.trans hmn)⟩, p⟩ := by
  subst hmn; rfl

private theorem tensor_d_eqRec_right (C₁ C₂ : BasedComplex) {m n a b a' b' : ℕ}
    (hmn : n = m + 1) (hm : a + b = m) (hn : a' + b' = n)
    (p : C₁.Cell a × C₂.Cell b) (q : C₁.Cell a' × C₂.Cell b') :
    (C₁.tensor C₂).d m ⟨⟨(a, b), Finset.mem_antidiagonal.2 hm⟩, p⟩
        (hmn ▸ (⟨⟨(a', b'), Finset.mem_antidiagonal.2 hn⟩, q⟩ : (C₁.tensor C₂).Cell n)) =
      tensorBlock C₁ C₂ a b a' b' p q := by
  subst hmn; rfl

private theorem tensor_cell_eq_eqRec_iff (C₁ C₂ : BasedComplex) {m n a b a' b' : ℕ}
    (hmn : n = m) (hm : a + b = m) (hn : a' + b' = n)
    (p : C₁.Cell a × C₂.Cell b) (q : C₁.Cell a' × C₂.Cell b') :
    (⟨⟨(a, b), Finset.mem_antidiagonal.2 hm⟩, p⟩ : (C₁.tensor C₂).Cell m) =
        hmn ▸ (⟨⟨(a', b'), Finset.mem_antidiagonal.2 hn⟩, q⟩ : (C₁.tensor C₂).Cell n) ↔
      (⟨⟨(a, b), Finset.mem_antidiagonal.2 hm⟩, p⟩ : (C₁.tensor C₂).Cell m) =
        ⟨⟨(a', b'), Finset.mem_antidiagonal.2 (hn.trans hmn)⟩, q⟩ := by
  subst hmn; rfl

private theorem prod_eqRec_heq {α β : ℕ → Type} {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (x : α a₁) (y : β b₁) :
    ((ha ▸ x, hb ▸ y) : α a₂ × β b₂) ≍ (x, y) := by
  cases ha; cases hb; rfl

private theorem eqRec_eq_cast {α : ℕ → Type} {a b : ℕ} (h : a = b) (x : α a) :
    h ▸ x = cast (congrArg α h) x := by
  cases h; rfl

private theorem basedComplex_d_congr_deg {C : BasedComplex} {a b a' b' : ℕ}
    (h1 : a = b) (h2 : a + 1 = a') (h3 : b + 1 = b') (h4 : a' = b')
    (r : C.Cell a) (c : C.Cell a') :
    C.d a r (h2.symm ▸ c) = C.d b (h1 ▸ r) (h3.symm ▸ (h4 ▸ c)) := by
  cases h1; cases h2; cases h3; rfl

/-- A weight-preserving basis isomorphism between two `BasedComplex`es: a bijection on `k`-cells in
every degree intertwining the boundary matrices. -/
structure BasisEquiv (C₁ C₂ : BasedComplex) where
  equiv : ∀ k, C₁.Cell k ≃ C₂.Cell k
  map_d : ∀ k, C₁.d k = (C₂.d k).submatrix (equiv k) (equiv (k + 1))

namespace BasisEquiv

def refl (C : BasedComplex) : BasisEquiv C C where
  equiv _ := Equiv.refl _
  map_d _ := by ext i j; rfl

def symm {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) : BasisEquiv C₂ C₁ where
  equiv k := (e.equiv k).symm
  map_d k := by
    ext i j
    have h := congrFun (congrFun (e.map_d k) ((e.equiv k).symm i)) ((e.equiv (k + 1)).symm j)
    simpa using h.symm

def trans {C₁ C₂ C₃ : BasedComplex} (e₁ : BasisEquiv C₁ C₂) (e₂ : BasisEquiv C₂ C₃) :
    BasisEquiv C₁ C₃ where
  equiv k := (e₁.equiv k).trans (e₂.equiv k)
  map_d k := by
    ext i j
    rw [e₁.map_d k, e₂.map_d k]
    rfl

theorem mulVec_comp {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) (k : ℕ)
    (x : C₂.Cell (k + 1) → F2) :
    C₁.d k *ᵥ (x ∘ e.equiv (k + 1)) = (C₂.d k *ᵥ x) ∘ e.equiv k := by
  funext i
  rw [e.map_d k, Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.mulVec, dotProduct]
  simpa [Matrix.submatrix_apply] using
    Equiv.sum_comp (e.equiv (k + 1)) (fun j => C₂.d k (e.equiv k i) j * x j)

theorem hammingNorm_comp {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) (k : ℕ)
    (x : C₂.Cell k → F2) :
    hammingNorm (x ∘ e.equiv k) = hammingNorm x := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i _ => e.equiv k i) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i₁ _ i₂ _ h; exact (e.equiv k).injective h
  · intro j hj
    exact ⟨(e.equiv k).symm j, by simpa using hj, (e.equiv k).apply_symm_apply j⟩

theorem isExactBelow_iff {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) (k w : ℕ) :
    IsExactBelow (C₁.d k) (C₁.d (k + 1)) w ↔ IsExactBelow (C₂.d k) (C₂.d (k + 1)) w := by
  have hfwd : ∀ {A B : BasedComplex} (f : BasisEquiv A B),
      IsExactBelow (A.d k) (A.d (k + 1)) w → IsExactBelow (B.d k) (B.d (k + 1)) w := by
    intro A B f h s hs hwt
    have hs' : A.d k *ᵥ (s ∘ f.equiv (k + 1)) = 0 := by
      rw [f.mulVec_comp, hs]; rfl
    have hwt' : hammingNorm (s ∘ f.equiv (k + 1)) < w := by
      rwa [f.hammingNorm_comp]
    obtain ⟨c, hc⟩ := h (s ∘ f.equiv (k + 1)) hs' hwt'
    refine ⟨c ∘ (f.equiv (k + 2)).symm, ?_⟩
    funext i
    have hmul := congrFun (f.mulVec_comp (k + 1) (c ∘ (f.equiv (k + 2)).symm))
      ((f.equiv (k + 1)).symm i)
    have hcomp : (c ∘ (f.equiv (k + 2)).symm) ∘ f.equiv (k + 2) = c := by
      funext j; simp
    rw [hcomp, hc] at hmul
    simpa using hmul.symm
  exact ⟨hfwd e, hfwd e.symm⟩

theorem isSound_iff {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) (k t : ℕ) (f : ℕ → ℕ) :
    IsSound (C₁.d k) t f ↔ IsSound (C₂.d k) t f := by
  have hfwd : ∀ {A B : BasedComplex} (φ : BasisEquiv A B),
      IsSound (A.d k) t f → IsSound (B.d k) t f := by
    intro A B φ h x hx
    have hsyn : A.d k *ᵥ (x ∘ φ.equiv (k + 1)) = (B.d k *ᵥ x) ∘ φ.equiv k :=
      φ.mulVec_comp k x
    have hwt : hammingNorm (A.d k *ᵥ (x ∘ φ.equiv (k + 1))) < t := by
      rw [hsyn, φ.hammingNorm_comp]; exact hx
    obtain ⟨y, hy, hyw⟩ := h (x ∘ φ.equiv (k + 1)) hwt
    refine ⟨y ∘ (φ.equiv (k + 1)).symm, ?_, ?_⟩
    · funext i
      have hmul := congrFun (φ.mulVec_comp k (y ∘ (φ.equiv (k + 1)).symm)) ((φ.equiv k).symm i)
      have hcomp : (y ∘ (φ.equiv (k + 1)).symm) ∘ φ.equiv (k + 1) = y := by
        funext j; simp
      rw [hcomp, hy, hsyn] at hmul
      simpa using hmul.symm
    · have hwy : hammingNorm (y ∘ (φ.equiv (k + 1)).symm) = hammingNorm y :=
        φ.symm.hammingNorm_comp (k + 1) y
      rw [hwy]
      rw [hsyn, φ.hammingNorm_comp] at hyw
      exact hyw
  exact ⟨hfwd e, hfwd e.symm⟩

theorem zDistGE_css_iff {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) (i d : ℕ) :
    (C₁.css i).ZDistGE d ↔ (C₂.css i).ZDistGE d := by
  have hfwd : ∀ {A B : BasedComplex} (φ : BasisEquiv A B),
      (A.css i).ZDistGE d → (B.css i).ZDistGE d := by
    intro A B φ h
    rw [css, CSSCode.zDistGE_ofCheck_iff] at h ⊢
    intro z hz hwt
    have hz' : A.d i *ᵥ (z ∘ φ.equiv (i + 1)) = 0 := by
      rw [φ.mulVec_comp, hz]; rfl
    have hwt' : hammingNorm (z ∘ φ.equiv (i + 1)) < d := by
      rwa [φ.hammingNorm_comp]
    have hmem := h (z ∘ φ.equiv (i + 1)) hz' hwt'
    rw [LinearCode.mem_ofGenerator] at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c ∘ (φ.equiv (i + 2)).symm, ?_⟩
    funext j
    have hc' : A.d (i + 1) *ᵥ c = z ∘ φ.equiv (i + 1) := by
      funext a
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using congrFun hc a
    have hmul := congrFun (φ.mulVec_comp (i + 1) (c ∘ (φ.equiv (i + 2)).symm))
      ((φ.equiv (i + 1)).symm j)
    have hcomp : (c ∘ (φ.equiv (i + 2)).symm) ∘ φ.equiv (i + 2) = c := by funext a; simp
    rw [hcomp, hc'] at hmul
    simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using hmul.symm
  exact ⟨hfwd e, hfwd e.symm⟩

theorem xDistGE_css_iff {C₁ C₂ : BasedComplex} (e : BasisEquiv C₁ C₂) (i d : ℕ) :
    (C₁.css i).XDistGE d ↔ (C₂.css i).XDistGE d := by
  have hfwd : ∀ {A B : BasedComplex} (φ : BasisEquiv A B),
      (A.css i).XDistGE d → (B.css i).XDistGE d := by
    intro A B φ h
    rw [css, CSSCode.xDistGE_ofCheck_iff] at h ⊢
    intro x hx hwt
    have hx' : (A.d (i + 1))ᵀ *ᵥ (x ∘ φ.equiv (i + 1)) = 0 := by
      funext a
      have hsub := φ.map_d (i + 1)
      rw [hsub, Matrix.mulVec, dotProduct]
      have heq := Equiv.sum_comp (φ.equiv (i + 1))
        (fun j => B.d (i + 1) j (φ.equiv (i + 2) a) * x j)
      simpa [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using
        heq.trans (congrFun hx (φ.equiv (i + 2) a))
    have hwt' : hammingNorm (x ∘ φ.equiv (i + 1)) < d := by rwa [φ.hammingNorm_comp]
    have hmem := h (x ∘ φ.equiv (i + 1)) hx' hwt'
    rw [LinearCode.mem_ofGenerator] at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c ∘ (φ.equiv i).symm, ?_⟩
    funext j
    have hcj := congrFun hc ((φ.equiv (i + 1)).symm j)
    rw [Matrix.vecMul, dotProduct, φ.map_d i] at hcj
    have hcj' : ∑ r, c r * B.d i (φ.equiv i r) j = x j := by simpa using hcj
    rw [← hcj']
    simpa [Matrix.vecMul, dotProduct] using
      (Equiv.sum_comp (φ.equiv i) (fun r => c ((φ.equiv i).symm r) * B.d i r j)).symm
  exact ⟨hfwd e, hfwd e.symm⟩

/-- Functoriality of `BasisEquiv` under `BasedComplex.tensor`. -/
def tensor {A₁ A₂ B₁ B₂ : BasedComplex} (e₁ : BasisEquiv A₁ A₂) (e₂ : BasisEquiv B₁ B₂) :
    BasisEquiv (A₁.tensor B₁) (A₂.tensor B₂) where
  equiv k := Equiv.sigmaCongrRight fun p => Equiv.prodCongr (e₁.equiv p.val.1) (e₂.equiv p.val.2)
  map_d k := by
    ext ⟨⟨⟨a, b⟩, hab⟩, ⟨x₁, y₁⟩⟩ ⟨⟨⟨a', b'⟩, hab'⟩, ⟨x₂, y₂⟩⟩
    change tensorBlock A₁ B₁ a b a' b' (x₁, y₁) (x₂, y₂) =
      tensorBlock A₂ B₂ a b a' b' (e₁.equiv a x₁, e₂.equiv b y₁)
        (e₁.equiv a' x₂, e₂.equiv b' y₂)
    by_cases h1 : a' = a + 1 ∧ b' = b
    · rcases h1 with ⟨ha', hb'⟩
      subst a'; subst b'
      rw [tensorBlock_succ_left, tensorBlock_succ_left]
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e₁.map_d a, (e₂.equiv b).injective.eq_iff]
    · by_cases h2 : a' = a ∧ b' = b + 1
      · rcases h2 with ⟨ha', hb'⟩
        subst a'; subst b'
        rw [tensorBlock_succ_right, tensorBlock_succ_right]
        simp [Matrix.kroneckerMap_apply, Matrix.one_apply, e₂.map_d b,
          (e₁.equiv a).injective.eq_iff]
      · rw [tensorBlock_eq_zero _ _ h1 h2, tensorBlock_eq_zero _ _ h1 h2]
        rfl

/-- Left unit equivalence `pointComplex.tensor C ≃ C`. -/
def pointTensorLeft (C : BasedComplex) : BasisEquiv (pointComplex.tensor C) C where
  equiv k :=
    { toFun := fun c =>
        match c with
        | ⟨⟨(0, b), h⟩, (_, y)⟩ =>
          cast (by have hb : 0 + b = k := Finset.mem_antidiagonal.1 h; congr 1; dsimp; omega) y
        | ⟨⟨(1, _), _⟩, (x, _)⟩ => Fin.elim0 x
        | ⟨⟨(_ + 2, _), _⟩, (x, _)⟩ => Empty.elim x
      invFun := fun y => ⟨Antidiag.mk 0 k (zero_add k), ((⟨0, Nat.zero_lt_one⟩ : Fin 1), y)⟩
      left_inv := fun c => by
        rcases c with ⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩
        have h : a + b = k := Finset.mem_antidiagonal.1 hab
        match a with
        | 0 =>
          have hb : b = k := by omega
          subst b
          have hx : x = (⟨0, Nat.zero_lt_one⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) x _
          subst x
          rfl
        | 1 => exact Fin.elim0 x
        | _ + 2 => exact Empty.elim x
      right_inv := fun y => rfl }
  map_d k := by
    ext ⟨⟨⟨a, b⟩, hab⟩, ⟨x₁, y₁⟩⟩ ⟨⟨⟨a', b'⟩, hab'⟩, ⟨x₂, y₂⟩⟩
    have h1 : a + b = k := Finset.mem_antidiagonal.1 hab
    have h2 : a' + b' = k + 1 := Finset.mem_antidiagonal.1 hab'
    match a, a' with
    | 0, 0 =>
      have hb : b = k := by omega
      have hb' : b' = k + 1 := by omega
      subst b; subst b'
      have hx : x₁ = x₂ := Subsingleton.elim (α := Fin 1) x₁ x₂
      subst x₁
      change tensorBlock pointComplex C 0 k 0 (k + 1) (x₂, y₁) (x₂, y₂) = C.d k y₁ y₂
      rw [tensorBlock_succ_right]
      simp [Matrix.kroneckerMap_apply]
    | 1, _ => exact Fin.elim0 x₁
    | _ + 2, _ => exact Empty.elim x₁
    | 0, 1 => exact Fin.elim0 x₂
    | 0, _ + 2 => exact Empty.elim x₂

private theorem tensorAssoc_map_d_aux (A B C : BasedComplex)
    {a b c a' b' c' : ℕ} (x : A.Cell a) (y : B.Cell b) (z : C.Cell c)
    (x' : A.Cell a') (y' : B.Cell b') (z' : C.Cell c') :
    tensorBlock (A.tensor B) C (a + b) c (a' + b') c'
        ((⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)), z)
        ((⟨⟨(a', b'), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
          (A.tensor B).Cell (a' + b')), z') =
      tensorBlock A (B.tensor C) a (b + c) a' (b' + c')
        (x, (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)))
        (x', (⟨⟨(b', c'), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ :
          (B.tensor C).Cell (b' + c'))) := by
  by_cases ha : a' = a + 1 ∧ b' = b ∧ c' = c
  · rcases ha with ⟨ha', hb', hc'⟩
    subst a'; subst b'; subst c'
    have hL := tensorBlock_eq_left_of_eq (A.tensor B) C (a := a + b) (b := c)
      (a' := a + 1 + b) (b' := c) (by omega) rfl
      (⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)) z
      (⟨⟨(a + 1, b), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ : (A.tensor B).Cell (a + 1 + b)) z'
    have hR := tensorBlock_eq_left_of_eq A (B.tensor C) (a := a) (b := b + c)
      (a' := a + 1) (b' := b + c) rfl rfl x
      (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)) x'
      (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ : (B.tensor C).Cell (b + c))
    have hd : (A.tensor B).d (a + b) ⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩
        ((show a + 1 + b = a + b + 1 by omega) ▸
          (⟨⟨(a + 1, b), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
            (A.tensor B).Cell (a + 1 + b))) =
        tensorBlock A B a b (a + 1) b (x, y) (x', y') :=
      tensor_d_eqRec_right A B (by omega) rfl rfl (x, y) (x', y')
    rw [hL, hR]
    simp only [hd, tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hyy : y = y' <;> by_cases hzz : z = z'
    · subst hyy; subst hzz
      simp only [↓reduceIte, mul_one]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    · simp only [hzz, ↓reduceIte]
      split_ifs with h
      · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2 hzz
      · rfl
    · simp only [hyy, hzz, ↓reduceIte, mul_zero]
      split_ifs with h
      · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1 hyy
      · rfl
    · simp only [hzz, ↓reduceIte]
      split_ifs with h
      · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1 hyy
      · rfl
  · by_cases hb : a' = a ∧ b' = b + 1 ∧ c' = c
    · rcases hb with ⟨ha', hb', hc'⟩
      subst a'; subst b'; subst c'
      have hL := tensorBlock_eq_left_of_eq (A.tensor B) C (a := a + b) (b := c)
        (a' := a + (b + 1)) (b' := c) (by omega) rfl
        (⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)) z
        (⟨⟨(a, b + 1), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
          (A.tensor B).Cell (a + (b + 1))) z'
      have hR := tensorBlock_eq_right_of_eq A (B.tensor C) (a := a) (b := b + c)
        (a' := a) (b' := b + 1 + c) rfl (by omega) x
        (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)) x'
        (⟨⟨(b + 1, c), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ : (B.tensor C).Cell (b + 1 + c))
      rw [hL, hR]
      have hdL : (A.tensor B).d (a + b)
          ⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩
          ((show a + (b + 1) = a + b + 1 by omega) ▸
            (⟨⟨(a, b + 1), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
              (A.tensor B).Cell (a + (b + 1)))) =
          tensorBlock A B a b a (b + 1) (x, y) (x', y') :=
        tensor_d_eqRec_right A B (by omega) rfl rfl (x, y) (x', y')
      have hdR : (B.tensor C).d (b + c)
          ⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩
          ((show b + 1 + c = b + c + 1 by omega) ▸
            (⟨⟨(b + 1, c), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ :
              (B.tensor C).Cell (b + 1 + c))) =
          tensorBlock B C b c (b + 1) c (y, z) (y', z') :=
        tensor_d_eqRec_right B C (by omega) rfl rfl (y, z) (y', z')
      simp only [hdL, hdR, tensorBlock_succ_right, tensorBlock_succ_left,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hxx : x = x' <;> by_cases hzz : z = z' <;> simp [hxx, hzz]
    · by_cases hc : a' = a ∧ b' = b ∧ c' = c + 1
      · rcases hc with ⟨ha', hb', hc'⟩
        subst a'; subst b'; subst c'
        have hL := tensorBlock_eq_right_of_eq (A.tensor B) C (a := a + b) (b := c)
          (a' := a + b) (b' := c + 1) rfl rfl
          (⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)) z
          (⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ : (A.tensor B).Cell (a + b)) z'
        have hR := tensorBlock_eq_right_of_eq A (B.tensor C) (a := a) (b := b + c)
          (a' := a) (b' := b + (c + 1)) rfl (by omega) x
          (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)) x'
          (⟨⟨(b, c + 1), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ :
            (B.tensor C).Cell (b + (c + 1)))
        have hdR : (B.tensor C).d (b + c)
            ⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩
            ((show b + (c + 1) = b + c + 1 by omega) ▸
              (⟨⟨(b, c + 1), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ :
                (B.tensor C).Cell (b + (c + 1)))) =
            tensorBlock B C b c b (c + 1) (y, z) (y', z') :=
          tensor_d_eqRec_right B C (by omega) rfl rfl (y, z) (y', z')
        rw [hL, hR]
        simp only [hdR, tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply]
        by_cases hxx : x = x' <;> by_cases hyy : y = y'
        · subst hxx; subst hyy
          simp only [↓reduceIte, one_mul]
          split_ifs with h
          · rfl
          · exact absurd rfl h
        · simp only [hxx, hyy, ↓reduceIte, zero_mul]
          split_ifs with h
          · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2 hyy
          · rfl
        · simp only [hxx, ↓reduceIte]
          split_ifs with h
          · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1 hxx
          · rfl
        · simp only [hxx, ↓reduceIte]
          split_ifs with h
          · exact absurd (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1 hxx
          · rfl
      · have hL : tensorBlock (A.tensor B) C (a + b) c (a' + b') c'
            ((⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)), z)
            ((⟨⟨(a', b'), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
              (A.tensor B).Cell (a' + b')), z') = 0 := by
          by_cases hL1 : a' + b' = a + b + 1 ∧ c' = c
          · have hE := tensorBlock_eq_left_of_eq (A.tensor B) C hL1.1 hL1.2
              (⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)) z
              (⟨⟨(a', b'), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
                (A.tensor B).Cell (a' + b')) z'
            rw [hE]
            split_ifs with hz
            · exact (tensor_d_eqRec_right A B hL1.1 rfl rfl (x, y) (x', y')).trans
                (by rw [tensorBlock_eq_zero A B (fun ⟨h1, h2⟩ => ha ⟨h1, h2, hL1.2⟩)
                  (fun ⟨h1, h2⟩ => hb ⟨h1, h2, hL1.2⟩)]; rfl)
            · rfl
          · by_cases hL2 : a' + b' = a + b ∧ c' = c + 1
            · have hE := tensorBlock_eq_right_of_eq (A.tensor B) C hL2.1 hL2.2
                (⟨⟨(a, b), Finset.mem_antidiagonal.2 rfl⟩, (x, y)⟩ : (A.tensor B).Cell (a + b)) z
                (⟨⟨(a', b'), Finset.mem_antidiagonal.2 rfl⟩, (x', y')⟩ :
                  (A.tensor B).Cell (a' + b')) z'
              rw [hE]
              split_ifs with hxy
              · exfalso
                have hxy' := (tensor_cell_eq_eqRec_iff A B hL2.1 rfl rfl (x, y) (x', y')).1 hxy
                have h1 := congrArg (fun p => p.1.val.1) hxy'
                have h2 := congrArg (fun p => p.1.val.2) hxy'
                exact hc ⟨h1.symm, h2.symm, hL2.2⟩
              · rfl
            · rw [tensorBlock_eq_zero _ _ hL1 hL2]; rfl
        have hR : tensorBlock A (B.tensor C) a (b + c) a' (b' + c')
            (x, (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)))
            (x', (⟨⟨(b', c'), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ :
              (B.tensor C).Cell (b' + c'))) = 0 := by
          by_cases hR1 : a' = a + 1 ∧ b' + c' = b + c
          · have hE := tensorBlock_eq_left_of_eq A (B.tensor C) hR1.1 hR1.2 x
              (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)) x'
              (⟨⟨(b', c'), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ : (B.tensor C).Cell (b' + c'))
            rw [hE]
            split_ifs with hyz
            · exfalso
              have hyz' := (tensor_cell_eq_eqRec_iff B C hR1.2 rfl rfl (y, z) (y', z')).1 hyz
              have h1 := congrArg (fun p => p.1.val.1) hyz'
              have h2 := congrArg (fun p => p.1.val.2) hyz'
              exact ha ⟨hR1.1, h1.symm, h2.symm⟩
            · rfl
          · by_cases hR2 : a' = a ∧ b' + c' = b + c + 1
            · have hE := tensorBlock_eq_right_of_eq A (B.tensor C) hR2.1 hR2.2 x
                (⟨⟨(b, c), Finset.mem_antidiagonal.2 rfl⟩, (y, z)⟩ : (B.tensor C).Cell (b + c)) x'
                (⟨⟨(b', c'), Finset.mem_antidiagonal.2 rfl⟩, (y', z')⟩ :
                  (B.tensor C).Cell (b' + c'))
              rw [hE]
              split_ifs with hx
              · exact (tensor_d_eqRec_right B C hR2.2 rfl rfl (y, z) (y', z')).trans
                  (by rw [tensorBlock_eq_zero B C (fun ⟨h1, h2⟩ => hb ⟨hR2.1, h1, h2⟩)
                    (fun ⟨h1, h2⟩ => hc ⟨hR2.1, h1, h2⟩)]; rfl)
              · rfl
            · rw [tensorBlock_eq_zero _ _ hR1 hR2]; rfl
        rw [hL, hR]

/-- Associativity equivalence `(A.tensor B).tensor C ≃ A.tensor (B.tensor C)`. -/
def tensorAssoc (A B C : BasedComplex) :
    BasisEquiv ((A.tensor B).tensor C) (A.tensor (B.tensor C)) where
  equiv k :=
    { toFun := fun ⟨⟨⟨ab, c⟩, habc⟩, ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩, z⟩⟩ =>
        have h1 : ab + c = k := Finset.mem_antidiagonal.1 habc
        have h2 : a + b = ab := Finset.mem_antidiagonal.1 hab
        ⟨Antidiag.mk a (b + c) (by omega), ⟨x, ⟨Antidiag.mk b c rfl, ⟨y, z⟩⟩⟩⟩
      invFun := fun ⟨⟨⟨a, bc⟩, habc⟩, ⟨x, ⟨⟨⟨b, c⟩, hbc⟩, ⟨y, z⟩⟩⟩⟩ =>
        have h1 : a + bc = k := Finset.mem_antidiagonal.1 habc
        have h2 : b + c = bc := Finset.mem_antidiagonal.1 hbc
        ⟨Antidiag.mk (a + b) c (by omega), ⟨⟨Antidiag.mk a b rfl, ⟨x, y⟩⟩, z⟩⟩
      left_inv := fun ⟨⟨⟨ab, c⟩, habc⟩, ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩, z⟩⟩ => by
        have h2 : a + b = ab := Finset.mem_antidiagonal.1 hab
        subst h2
        rfl
      right_inv := fun ⟨⟨⟨a, bc⟩, habc⟩, ⟨x, ⟨⟨⟨b, c⟩, hbc⟩, ⟨y, z⟩⟩⟩⟩ => by
        have h2 : b + c = bc := Finset.mem_antidiagonal.1 hbc
        subst h2
        rfl }
  map_d k := by
    ext ⟨⟨⟨ab, c⟩, habc⟩, ⟨⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩, z⟩⟩
        ⟨⟨⟨ab', c'⟩, habc'⟩, ⟨⟨⟨⟨a', b'⟩, hab'⟩, ⟨x', y'⟩⟩, z'⟩⟩
    have h2 : a + b = ab := Finset.mem_antidiagonal.1 hab
    have h4 : a' + b' = ab' := Finset.mem_antidiagonal.1 hab'
    subst h2; subst h4
    exact tensorAssoc_map_d_aux A B C x y z x' y' z'

/-- Reindexing rows and columns of `ofMatrix` gives a `BasisEquiv`. -/
def ofMatrixSubmatrix {r₁ n₁ r₂ n₂ : Type}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
    (H : Matrix r₂ n₂ F2) (er : r₁ ≃ r₂) (en : n₁ ≃ n₂) :
    BasisEquiv (ofMatrix (H.submatrix er en)) (ofMatrix H) where
  equiv
    | 0 => er
    | 1 => en
    | _ + 2 => Equiv.refl Empty
  map_d
    | 0 => rfl
    | _ + 1 => by ext i j; rfl

end BasisEquiv

/-- A `k`-cell of the bounded dual complex `C.dual N`: a proof `k ≤ N` paired with an
`(N - k)`-cell of `C`. -/
@[ext]
structure DualCell (N : ℕ) (C : BasedComplex) (k : ℕ) : Type where
  le : k ≤ N
  cell : C.Cell (N - k)

/-- Equivalence `DualCell N C k ≃ C.Cell (N - k)` when `k ≤ N`. -/
def DualCell.equiv (N : ℕ) (C : BasedComplex) {k : ℕ} (hk : k ≤ N) :
    DualCell N C k ≃ C.Cell (N - k) where
  toFun r := r.cell
  invFun x := ⟨hk, x⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeDualCell (N : ℕ) (C : BasedComplex) (k : ℕ) :
    Fintype (DualCell N C k) :=
  if hk : k ≤ N then
    Fintype.ofEquiv (C.Cell (N - k)) (DualCell.equiv N C hk).symm
  else
    @Fintype.ofIsEmpty _ ⟨fun r => absurd r.le hk⟩

instance instDecidableEqDualCell (N : ℕ) (C : BasedComplex) (k : ℕ) :
    DecidableEq (DualCell N C k) :=
  fun a b => decidable_of_iff (a.cell = b.cell)
    ⟨fun h => DualCell.ext h, fun h => congrArg DualCell.cell h⟩

/-- The bounded dual (cochain) complex `C.dual N` reversing degrees `0, …, N` to `N, …, 0` and
transposing the boundary matrices. -/
def dual (N : ℕ) (C : BasedComplex) : BasedComplex where
  Cell k := DualCell N C k
  fin k := inferInstance
  dec k := inferInstance
  d k := Matrix.of fun r c =>
    C.d (N - (k + 1)) c.cell ((show N - k = N - (k + 1) + 1 by have := c.le; omega) ▸ r.cell)
  sq k := by
    ext r c
    have h2 : k + 2 ≤ N := c.le
    have h1 : k + 1 ≤ N := by omega
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have hstep : N - (k + 1) = N - (k + 2) + 1 := by omega
    let eM : DualCell N C (k + 1) ≃ C.Cell (N - (k + 2) + 1) :=
      (DualCell.equiv N C h1).trans (Equiv.cast (congrArg C.Cell hstep))
    rw [← Equiv.sum_comp eM.symm]
    have hcast_eq : ∀ {a b : ℕ} (h : a = b) (x : C.Cell a), h ▸ x = cast (congrArg C.Cell h) x := by
      intro a b h x; cases h; rfl
    have hsum :
        (∑ m : C.Cell (N - (k + 2) + 1),
          C.d (N - (k + 1)) (eM.symm m).cell
            ((show N - k = N - (k + 1) + 1 by omega) ▸ r.cell) *
          C.d (N - (k + 2)) c.cell
            ((show N - (k + 1) = N - (k + 2) + 1 by omega) ▸ (eM.symm m).cell)) =
        ∑ m : C.Cell (N - (k + 2) + 1),
          C.d (N - (k + 2)) c.cell m *
            C.d (N - (k + 2) + 1) m ((show N - k = N - (k + 2) + 1 + 1 by omega) ▸ r.cell) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm]
      have hm1 : hstep ▸ (eM.symm m).cell = m := by
        rw [eqRec_eq_cast]
        simp only [eM, Equiv.symm_trans_apply, DualCell.equiv]
        exact (cast_cast _ _ m).trans (cast_eq _ m)
      rw [hm1]
      congr 1
      have hd_eq := basedComplex_d_congr_deg (C := C) hstep (show N - (k + 1) + 1 = N - k by omega)
        (show N - (k + 2) + 1 + 1 = N - k by omega) rfl (eM.symm m).cell r.cell
      rw [hm1] at hd_eq
      exact hd_eq
    rw [hsum]
    have hsq := congrFun (congrFun (C.sq (N - (k + 2))) c.cell)
      ((show N - k = N - (k + 2) + 1 + 1 by omega) ▸ r.cell)
    simpa [Matrix.mul_apply] using hsq

/-- In `C.dual N`, for `k + 1 ≤ N`, `d k` agrees with `(C.d (N - (k + 1)))ᵀ` up to the cell
identifications. -/
theorem dual_d_eq_transpose (N : ℕ) (C : BasedComplex) (k : ℕ) (h : k + 1 ≤ N) :
    (C.dual N).d k =
      ((C.d (N - (k + 1)))ᵀ).submatrix
        ((DualCell.equiv N C (by omega)).trans
          (Equiv.cast (congrArg C.Cell (show N - k = N - (k + 1) + 1 by omega))))
        (DualCell.equiv N C h) := by
  ext r c
  change C.d (N - (k + 1)) c.cell ((show N - k = N - (k + 1) + 1 by omega) ▸ r.cell) =
    C.d (N - (k + 1)) c.cell (cast (congrArg C.Cell (show N - k = N - (k + 1) + 1 by omega)) r.cell)
  congr 1
  exact eqRec_eq_cast _ _

/-- `IsExactBelow` for `(C.dual (M + 2)).d 0` / `d 1` is equivalent to `IsExactBelow` for
`(C.d (M + 1))ᵀ` / `(C.d M)ᵀ`. -/
theorem isExactBelow_dual_zero_iff (M : ℕ) (C : BasedComplex) (w : ℕ) :
    IsExactBelow ((C.dual (M + 2)).d 0) ((C.dual (M + 2)).d 1) w ↔
      IsExactBelow (C.d (M + 1))ᵀ (C.d M)ᵀ w := by
  let e0 : (C.dual (M + 2)).Cell 0 ≃ C.Cell (M + 2) := DualCell.equiv (M + 2) C (by omega)
  let e1 : (C.dual (M + 2)).Cell 1 ≃ C.Cell (M + 1) := DualCell.equiv (M + 2) C (by omega)
  let e2 : (C.dual (M + 2)).Cell 2 ≃ C.Cell M := DualCell.equiv (M + 2) C (by omega)
  have hd0 : (C.dual (M + 2)).d 0 = (C.d (M + 1))ᵀ.submatrix e0 e1 := by ext r c; rfl
  have hd1 : (C.dual (M + 2)).d 1 = (C.d M)ᵀ.submatrix e1 e2 := by ext r c; rfl
  have hcast : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (v : β → F2),
      hammingNorm (v ∘ e) = hammingNorm v := by
    intro α β _ _ e v
    simp only [hammingNorm]
    refine Finset.card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)
  constructor
  · intro h s hs hwt
    have hs' : (C.dual (M + 2)).d 0 *ᵥ (s ∘ e1) = 0 := by
      funext i
      rw [hd0, Matrix.mulVec, dotProduct]
      have := Equiv.sum_comp e1 (fun j => (C.d (M + 1))ᵀ (e0 i) j * s j)
      simpa [Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using
        this.trans (congrFun hs (e0 i))
    have hwt' : hammingNorm (s ∘ e1) < w := by rwa [hcast]
    obtain ⟨c, hc⟩ := h (s ∘ e1) hs' hwt'
    refine ⟨c ∘ e2.symm, ?_⟩
    funext j
    have hcj := congrFun hc (e1.symm j)
    rw [hd1, Matrix.mulVec, dotProduct] at hcj
    have := Equiv.sum_comp e2 (fun a => (C.d M)ᵀ j a * c (e2.symm a))
    simpa [Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using this.symm.trans hcj
  · intro h s hs hwt
    have hs' : (C.d (M + 1))ᵀ *ᵥ (s ∘ e1.symm) = 0 := by
      funext i
      have hi := congrFun hs (e0.symm i)
      rw [hd0, Matrix.mulVec, dotProduct] at hi
      have := Equiv.sum_comp e1 (fun j => (C.d (M + 1))ᵀ i j * s (e1.symm j))
      simpa [Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using this.symm.trans hi
    have hwt' : hammingNorm (s ∘ e1.symm) < w := by rwa [hcast]
    obtain ⟨c, hc⟩ := h (s ∘ e1.symm) hs' hwt'
    refine ⟨c ∘ e2, ?_⟩
    funext j
    rw [hd1, Matrix.mulVec, dotProduct]
    have := Equiv.sum_comp e2 (fun a => (C.d M)ᵀ (e1 j) a * c a)
    simpa [Matrix.submatrix_apply, Matrix.mulVec, dotProduct] using this.trans (congrFun hc (e1 j))

/-- `IsSound` for `(C.dual (M + 2)).d 1` is equivalent to `IsSound` for `(C.d M)ᵀ`. -/
theorem isSound_dual_one_iff (M : ℕ) (C : BasedComplex) (t : ℕ) (f : ℕ → ℕ) :
    IsSound ((C.dual (M + 2)).d 1) t f ↔ IsSound (C.d M)ᵀ t f := by
  let e1 : (C.dual (M + 2)).Cell 1 ≃ C.Cell (M + 1) := DualCell.equiv (M + 2) C (by omega)
  let e2 : (C.dual (M + 2)).Cell 2 ≃ C.Cell M := DualCell.equiv (M + 2) C (by omega)
  have hd1 : (C.dual (M + 2)).d 1 = (C.d M)ᵀ.submatrix e1 e2 := by ext r c; rfl
  have hcast : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (v : β → F2),
      hammingNorm (v ∘ e) = hammingNorm v := by
    intro α β _ _ e v
    simp only [hammingNorm]
    refine Finset.card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)
  have hmul : ∀ v : C.Cell M → F2,
      (C.dual (M + 2)).d 1 *ᵥ (v ∘ e2) = ((C.d M)ᵀ *ᵥ v) ∘ e1 := by
    intro v
    funext i
    rw [hd1, Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.mulVec, dotProduct]
    simpa [Matrix.submatrix_apply] using
      Equiv.sum_comp e2 (fun j => (C.d M)ᵀ (e1 i) j * v j)
  constructor
  · intro h v hv
    have hv' : hammingNorm ((C.dual (M + 2)).d 1 *ᵥ (v ∘ e2)) < t := by
      rw [hmul, hcast]; exact hv
    obtain ⟨w, hw, hww⟩ := h (v ∘ e2) hv'
    refine ⟨w ∘ e2.symm, ?_, ?_⟩
    · funext i
      have hi := congrFun (hmul (w ∘ e2.symm)) (e1.symm i)
      have hcomp : (w ∘ e2.symm) ∘ e2 = w := by funext a; simp
      rw [hcomp, hw, hmul] at hi
      simpa using hi.symm
    · rw [hcast]
      rw [hmul, hcast] at hww
      exact hww
  · intro h v hv
    have hsyn : (C.dual (M + 2)).d 1 *ᵥ v = ((C.d M)ᵀ *ᵥ (v ∘ e2.symm)) ∘ e1 := by
      have := hmul (v ∘ e2.symm)
      have hcomp : (v ∘ e2.symm) ∘ e2 = v := by funext a; simp
      rwa [hcomp] at this
    have hv' : hammingNorm ((C.d M)ᵀ *ᵥ (v ∘ e2.symm)) < t := by
      rw [hsyn, hcast] at hv; exact hv
    obtain ⟨w, hw, hww⟩ := h (v ∘ e2.symm) hv'
    refine ⟨w ∘ e2, ?_, ?_⟩
    · rw [hmul, hw, hsyn]
    · rw [hcast, hsyn, hcast]
      exact hww

/-- Dual of a two-term complex: `(ofMatrix H).dual 1 ≃ ofMatrix Hᵀ`. -/
def dualOfMatrix {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (H : Matrix r n F2) : BasisEquiv ((ofMatrix H).dual 1) (ofMatrix Hᵀ) where
  equiv
    | 0 => DualCell.equiv 1 (ofMatrix H) (by omega)
    | 1 => DualCell.equiv 1 (ofMatrix H) (by omega)
    | k + 2 =>
      { toFun := fun c => absurd c.le (by omega)
        invFun := Empty.elim
        left_inv := fun c => absurd c.le (by omega)
        right_inv := fun e => Empty.elim e }
  map_d
    | 0 => by ext i j; rfl
    | _ + 1 => by ext i j; exact absurd j.le (by omega)

/-- Bounded complexes: cells vanish above degree `N`. -/
def IsBounded (N : ℕ) (C : BasedComplex) : Prop :=
  ∀ k, N < k → IsEmpty (C.Cell k)

theorem isBounded_ofMatrix {r n : Type} [Fintype r] [Fintype n] [DecidableEq r] [DecidableEq n]
    (H : Matrix r n F2) : IsBounded 1 (ofMatrix H) := by
  intro k hk
  match k with
  | 0 => omega
  | 1 => omega
  | _ + 2 => exact ⟨Empty.elim⟩

theorem isBounded_tensor {N₁ N₂ : ℕ} {C₁ C₂ : BasedComplex}
    (h₁ : IsBounded N₁ C₁) (h₂ : IsBounded N₂ C₂) :
    IsBounded (N₁ + N₂) (C₁.tensor C₂) := by
  intro k hk
  refine ⟨fun c => ?_⟩
  rcases c with ⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩
  have hsum := Finset.mem_antidiagonal.1 hab
  by_cases ha : N₁ < a
  · exact (h₁ a ha).false x
  · exact (h₂ b (by omega)).false y

private theorem dual_d_eqRec_right (N : ℕ) (C : BasedComplex) {k m : ℕ}
    (hm : m = k + 1) (hk : k ≤ N) (hmN : m ≤ N)
    (r : C.Cell (N - k)) (c : C.Cell (N - m)) :
    (C.dual N).d k ⟨hk, r⟩ (hm ▸ (⟨hmN, c⟩ : (C.dual N).Cell m)) =
      C.d (N - (k + 1)) ((congrArg (N - ·) hm) ▸ c)
        ((show N - k = N - (k + 1) + 1 by omega) ▸ r) := by
  subst hm; rfl

private theorem dualTensor_map_d_aux {N₁ N₂ : ℕ} {C₁ C₂ : BasedComplex}
    {a b a' b' : ℕ} (ha : a ≤ N₁) (hb : b ≤ N₂) (ha' : a' ≤ N₁) (hb' : b' ≤ N₂)
    (x₁ : C₁.Cell a) (y₁ : C₂.Cell b) (x₂ : C₁.Cell a') (y₂ : C₂.Cell b') :
    tensorBlock C₁ C₂ a' b' a b (x₂, y₂) (x₁, y₁) =
      tensorBlock (C₁.dual N₁) (C₂.dual N₂) (N₁ - a) (N₂ - b) (N₁ - a') (N₂ - b')
        (⟨by omega, (show N₁ - (N₁ - a) = a by omega).symm ▸ x₁⟩,
         ⟨by omega, (show N₂ - (N₂ - b) = b by omega).symm ▸ y₁⟩)
        (⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ x₂⟩,
         ⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ y₂⟩) := by
  by_cases hL : a = a' + 1 ∧ b = b'
  · rcases hL with ⟨ha_eq, hb_eq⟩
    subst a; subst b
    have hsubA : N₁ - a' = N₁ - (a' + 1) + 1 := by omega
    have hR := tensorBlock_eq_left_of_eq (C₁.dual N₁) (C₂.dual N₂)
      (a := N₁ - (a' + 1)) (b := N₂ - b') (a' := N₁ - a') (b' := N₂ - b') hsubA rfl
      (⟨by omega, (show N₁ - (N₁ - (a' + 1)) = a' + 1 by omega).symm ▸ x₁⟩ :
        (C₁.dual N₁).Cell (N₁ - (a' + 1)))
      (⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ y₁⟩ :
        (C₂.dual N₂).Cell (N₂ - b'))
      (⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ x₂⟩ :
        (C₁.dual N₁).Cell (N₁ - a'))
      (⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ y₂⟩ :
        (C₂.dual N₂).Cell (N₂ - b'))
    rw [tensorBlock_succ_left]
    refine Eq.trans ?_ hR.symm
    have hd_rhs := dual_d_eqRec_right N₁ C₁ hsubA (by omega) (by omega)
      ((show N₁ - (N₁ - (a' + 1)) = a' + 1 by omega).symm ▸ x₁)
      ((show N₁ - (N₁ - a') = a' by omega).symm ▸ x₂)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hy : y₂ = y₁
    · subst y₁
      simp only [↓reduceIte, mul_one]
      rw [hd_rhs]
      have hA : N₁ - (N₁ - (a' + 1) + 1) = a' := by omega
      have hd_eq := basedComplex_d_congr_deg (C := C₁) hA.symm
        (show a' + 1 = N₁ - (N₁ - (a' + 1)) by omega)
        (show N₁ - (N₁ - (a' + 1) + 1) + 1 = N₁ - (N₁ - (a' + 1)) by omega) rfl x₂
        ((show N₁ - (N₁ - (a' + 1)) = a' + 1 by omega).symm ▸ x₁)
      have hl : (show a' + 1 = N₁ - (N₁ - (a' + 1)) by omega).symm ▸
          ((show N₁ - (N₁ - (a' + 1)) = a' + 1 by omega).symm ▸ x₁) = x₁ := by
        have htrans : ∀ {p q : ℕ} (h1 : p = q) (h2 : q = p) (u : C₁.Cell p),
            h2 ▸ (h1 ▸ u) = u := by intro p q h1 h2 u; cases h1; rfl
        exact htrans _ _ x₁
      have hr : (show N₁ - (N₁ - (a' + 1)) = N₁ - (N₁ - (a' + 1) + 1) + 1 by omega) ▸
          ((show N₁ - (N₁ - (a' + 1)) = a' + 1 by omega).symm ▸ x₁) =
          (show N₁ - (N₁ - (a' + 1) + 1) + 1 = N₁ - (N₁ - (a' + 1)) by omega).symm ▸
          ((show N₁ - (N₁ - (a' + 1)) = a' + 1 by omega).symm ▸ x₁) := rfl
      have hrec2 : (congrArg (N₁ - ·) hsubA) ▸ ((show N₁ - (N₁ - a') = a' by omega).symm ▸ x₂) =
          hA.symm ▸ x₂ := by
        have hcomp : ∀ {p q r : ℕ} (h1 : p = q) (h2 : q = r) (u : C₁.Cell p),
            h2 ▸ (h1 ▸ u) = (h1.trans h2) ▸ u := by intro p q r h1 h2 u; cases h1; cases h2; rfl
        exact hcomp _ _ x₂
      rw [hl] at hd_eq
      rw [hrec2, hr]
      split_ifs with heq
      · exact hd_eq
      · exact absurd rfl heq
    · have hy_ne : (⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ y₁⟩ :
          (C₂.dual N₂).Cell (N₂ - b')) ≠
          ⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ y₂⟩ := by
        intro h
        have hEq : N₂ - (N₂ - b') = b' := by omega
        have h' := congrArg (fun z : DualCell N₂ C₂ (N₂ - b') => hEq ▸ z.cell) h
        have htrans : ∀ {p q : ℕ} (h1 : p = q) (h2 : q = p) (u : C₂.Cell p),
            h2 ▸ (h1 ▸ u) = u := by intro p q h1 h2 u; cases h1; rfl
        simp only [htrans] at h'
        exact hy h'.symm
      simp only [hy, ↓reduceIte, mul_zero]
      split_ifs with heq
      · exact absurd heq hy_ne
      · rfl
  · by_cases hR : a = a' ∧ b = b' + 1
    · rcases hR with ⟨ha_eq, hb_eq⟩
      subst a; subst b
      have hsubB : N₂ - b' = N₂ - (b' + 1) + 1 := by omega
      have hR' := tensorBlock_eq_right_of_eq (C₁.dual N₁) (C₂.dual N₂)
        (a := N₁ - a') (b := N₂ - (b' + 1)) (a' := N₁ - a') (b' := N₂ - b') rfl hsubB
        (⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ x₁⟩ :
          (C₁.dual N₁).Cell (N₁ - a'))
        (⟨by omega, (show N₂ - (N₂ - (b' + 1)) = b' + 1 by omega).symm ▸ y₁⟩ :
          (C₂.dual N₂).Cell (N₂ - (b' + 1)))
        (⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ x₂⟩ :
          (C₁.dual N₁).Cell (N₁ - a'))
        (⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ y₂⟩ :
          (C₂.dual N₂).Cell (N₂ - b'))
      rw [tensorBlock_succ_right]
      refine Eq.trans ?_ hR'.symm
      have hd_rhs := dual_d_eqRec_right N₂ C₂ hsubB (by omega) (by omega)
        ((show N₂ - (N₂ - (b' + 1)) = b' + 1 by omega).symm ▸ y₁)
        ((show N₂ - (N₂ - b') = b' by omega).symm ▸ y₂)
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
      by_cases hx : x₂ = x₁
      · subst x₁
        simp only [↓reduceIte, one_mul]
        rw [hd_rhs]
        have hB : N₂ - (N₂ - (b' + 1) + 1) = b' := by omega
        have hd_eq := basedComplex_d_congr_deg (C := C₂) hB.symm
          (show b' + 1 = N₂ - (N₂ - (b' + 1)) by omega)
          (show N₂ - (N₂ - (b' + 1) + 1) + 1 = N₂ - (N₂ - (b' + 1)) by omega) rfl y₂
          ((show N₂ - (N₂ - (b' + 1)) = b' + 1 by omega).symm ▸ y₁)
        have hl : (show b' + 1 = N₂ - (N₂ - (b' + 1)) by omega).symm ▸
            ((show N₂ - (N₂ - (b' + 1)) = b' + 1 by omega).symm ▸ y₁) = y₁ := by
          have htrans : ∀ {p q : ℕ} (h1 : p = q) (h2 : q = p) (u : C₂.Cell p),
              h2 ▸ (h1 ▸ u) = u := by intro p q h1 h2 u; cases h1; rfl
          exact htrans _ _ y₁
        have hr : (show N₂ - (N₂ - (b' + 1)) = N₂ - (N₂ - (b' + 1) + 1) + 1 by omega) ▸
            ((show N₂ - (N₂ - (b' + 1)) = b' + 1 by omega).symm ▸ y₁) =
            (show N₂ - (N₂ - (b' + 1) + 1) + 1 = N₂ - (N₂ - (b' + 1)) by omega).symm ▸
            ((show N₂ - (N₂ - (b' + 1)) = b' + 1 by omega).symm ▸ y₁) := rfl
        have hrec2 : (congrArg (N₂ - ·) hsubB) ▸ ((show N₂ - (N₂ - b') = b' by omega).symm ▸ y₂) =
            hB.symm ▸ y₂ := by
          have hcomp : ∀ {p q r : ℕ} (h1 : p = q) (h2 : q = r) (u : C₂.Cell p),
              h2 ▸ (h1 ▸ u) = (h1.trans h2) ▸ u := by intro p q r h1 h2 u; cases h1; cases h2; rfl
          exact hcomp _ _ y₂
        rw [hl] at hd_eq
        rw [hrec2, hr]
        split_ifs with heq
        · exact hd_eq
        · exact absurd rfl heq
      · have hx_ne : (⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ x₁⟩ :
            (C₁.dual N₁).Cell (N₁ - a')) ≠
            ⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ x₂⟩ := by
          intro h
          have hEq : N₁ - (N₁ - a') = a' := by omega
          have h' := congrArg (fun z : DualCell N₁ C₁ (N₁ - a') => hEq ▸ z.cell) h
          have htrans : ∀ {p q : ℕ} (h1 : p = q) (h2 : q = p) (u : C₁.Cell p),
              h2 ▸ (h1 ▸ u) = u := by intro p q h1 h2 u; cases h1; rfl
          simp only [htrans] at h'
          exact hx h'.symm
        simp only [hx, ↓reduceIte, zero_mul]
        split_ifs with heq
        · exact absurd heq hx_ne
        · rfl
    · rw [tensorBlock_eq_zero C₁ C₂ hL hR,
        tensorBlock_eq_zero (C₁.dual N₁) (C₂.dual N₂) (by omega) (by omega)]
      rfl

/-- Dual of a tensor product of bounded complexes:
`(C₁.tensor C₂).dual (N₁ + N₂) ≃ (C₁.dual N₁).tensor (C₂.dual N₂)`. -/
def dualTensor {N₁ N₂ : ℕ} {C₁ C₂ : BasedComplex}
    (h₁ : IsBounded N₁ C₁) (h₂ : IsBounded N₂ C₂) :
    BasisEquiv ((C₁.tensor C₂).dual (N₁ + N₂)) ((C₁.dual N₁).tensor (C₂.dual N₂)) where
  equiv k :=
    { toFun := fun r =>
        match r.cell with
        | ⟨⟨(a, b), hab⟩, (x, y)⟩ =>
          if ha : a ≤ N₁ then
            if hb : b ≤ N₂ then
              have hsum : (N₁ - a) + (N₂ - b) = k := by
                have := Finset.mem_antidiagonal.1 hab; have := r.le; omega
              ⟨⟨(N₁ - a, N₂ - b), Finset.mem_antidiagonal.2 hsum⟩,
                (⟨by dsimp; omega, (show N₁ - (N₁ - a) = a by omega).symm ▸ x⟩,
                 ⟨by dsimp; omega, (show N₂ - (N₂ - b) = b by omega).symm ▸ y⟩)⟩
            else False.elim ((h₂ b (by omega)).false y)
          else False.elim ((h₁ a (by omega)).false x)
      invFun := fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨⟨hp, x⟩, ⟨hq, y⟩⟩⟩ =>
        have hsum : p + q = k := Finset.mem_antidiagonal.1 hpq
        have hp' : p ≤ N₁ := hp
        have hq' : q ≤ N₂ := hq
        ⟨by omega, ⟨⟨(N₁ - p, N₂ - q), Finset.mem_antidiagonal.2 (by omega)⟩, (x, y)⟩⟩
      left_inv := fun r => by
        rcases r with ⟨hk, ⟨⟨⟨a, b⟩, hab⟩, ⟨x, y⟩⟩⟩
        have hsum : a + b = N₁ + N₂ - k := Finset.mem_antidiagonal.1 hab
        have ha : a ≤ N₁ := by by_contra h; exact (h₁ a (by omega)).false x
        have hb : b ≤ N₂ := by by_contra h; exact (h₂ b (by omega)).false y
        dsimp only
        simp only [ha, hb, ↓reduceDIte]
        apply DualCell.ext
        refine Sigma.ext ?_ ?_
        · apply Subtype.ext
          simp [show N₁ - (N₁ - a) = a by omega, show N₂ - (N₂ - b) = b by omega]
        · exact prod_eqRec_heq (α := C₁.Cell) (β := C₂.Cell)
            (show a = N₁ - (N₁ - a) by omega) (show b = N₂ - (N₂ - b) by omega) x y
      right_inv := fun ⟨⟨⟨p, q⟩, hpq⟩, ⟨⟨hp, x⟩, ⟨hq, y⟩⟩⟩ => by
        have hsum : p + q = k := Finset.mem_antidiagonal.1 hpq
        have hp' : p ≤ N₁ := hp
        have hq' : q ≤ N₂ := hq
        dsimp only
        simp only [show N₁ - p ≤ N₁ by omega, show N₂ - q ≤ N₂ by omega, ↓reduceDIte]
        refine Sigma.ext ?_ ?_
        · apply Subtype.ext
          simp [show N₁ - (N₁ - p) = p by omega, show N₂ - (N₂ - q) = q by omega]
        · have hdual_heq : ∀ {a₁ a₂ b₁ b₂ : ℕ} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
              (l₁ : a₁ ≤ N₁) (l₂ : a₂ ≤ N₁) (m₁ : b₁ ≤ N₂) (m₂ : b₂ ≤ N₂)
              (u : C₁.Cell (N₁ - a₁)) (v : C₂.Cell (N₂ - b₁)),
              ((⟨l₂, (congrArg (N₁ - ·) h1) ▸ u⟩ : DualCell N₁ C₁ a₂),
               (⟨m₂, (congrArg (N₂ - ·) h2) ▸ v⟩ : DualCell N₂ C₂ b₂)) ≍
              ((⟨l₁, u⟩ : DualCell N₁ C₁ a₁), (⟨m₁, v⟩ : DualCell N₂ C₂ b₁)) := by
            intro a₁ a₂ b₁ b₂ h1 h2 l₁ l₂ m₁ m₂ u v; cases h1; cases h2; rfl
          exact hdual_heq (show p = N₁ - (N₁ - p) by omega) (show q = N₂ - (N₂ - q) by omega)
            hp' (by omega) hq' (by omega) x y }
  map_d k := by
    ext r c
    rcases r with ⟨hk0, ⟨⟨⟨a, b⟩, hab⟩, ⟨x₁, y₁⟩⟩⟩
    rcases c with ⟨hk1, ⟨⟨⟨a', b'⟩, hab'⟩, ⟨x₂, y₂⟩⟩⟩
    have ha : a ≤ N₁ := by by_contra h; exact (h₁ a (by omega)).false x₁
    have hb : b ≤ N₂ := by by_contra h; exact (h₂ b (by omega)).false y₁
    have ha' : a' ≤ N₁ := by by_contra h; exact (h₁ a' (by omega)).false x₂
    have hb' : b' ≤ N₂ := by by_contra h; exact (h₂ b' (by omega)).false y₂
    have hs1 : a + b = N₁ + N₂ - k := Finset.mem_antidiagonal.1 hab
    have hs2 : a' + b' = N₁ + N₂ - (k + 1) := Finset.mem_antidiagonal.1 hab'
    have hL_eq : (C₁.tensor C₂).d (N₁ + N₂ - (k + 1)) ⟨⟨(a', b'), hab'⟩, (x₂, y₂)⟩
        ((show N₁ + N₂ - k = N₁ + N₂ - (k + 1) + 1 by omega) ▸
          (⟨⟨(a, b), hab⟩, (x₁, y₁)⟩ : (C₁.tensor C₂).Cell (N₁ + N₂ - k))) =
        tensorBlock C₁ C₂ a' b' a b (x₂, y₂) (x₁, y₁) :=
      tensor_d_eqRec_right C₁ C₂ (by omega) hs2 hs1 (x₂, y₂) (x₁, y₁)
    refine hL_eq.trans ((dualTensor_map_d_aux ha hb ha' hb' x₁ y₁ x₂ y₂).trans ?_)
    let x₁' : DualCell N₁ C₁ (N₁ - a) :=
      ⟨by omega, (show N₁ - (N₁ - a) = a by omega).symm ▸ (x₁ : C₁.Cell a)⟩
    let y₁' : DualCell N₂ C₂ (N₂ - b) :=
      ⟨by omega, (show N₂ - (N₂ - b) = b by omega).symm ▸ (y₁ : C₂.Cell b)⟩
    let x₂' : DualCell N₁ C₁ (N₁ - a') :=
      ⟨by omega, (show N₁ - (N₁ - a') = a' by omega).symm ▸ (x₂ : C₁.Cell a')⟩
    let y₂' : DualCell N₂ C₂ (N₂ - b') :=
      ⟨by omega, (show N₂ - (N₂ - b') = b' by omega).symm ▸ (y₂ : C₂.Cell b')⟩
    have hrow : (⟨⟨(N₁ - a, N₂ - b), Finset.mem_antidiagonal.2 (by omega)⟩, (x₁', y₁')⟩ :
          ((C₁.dual N₁).tensor (C₂.dual N₂)).Cell k) =
        if ha0 : a ≤ N₁ then
          if hb0 : b ≤ N₂ then
            ⟨⟨(N₁ - a, N₂ - b), Finset.mem_antidiagonal.2 (by omega)⟩, (x₁', y₁')⟩
          else False.elim ((h₂ b (by omega)).false y₁)
        else False.elim ((h₁ a (by omega)).false x₁) := by
      simp only [ha, hb, ↓reduceDIte]
    have hcol : (⟨⟨(N₁ - a', N₂ - b'), Finset.mem_antidiagonal.2 (by omega)⟩, (x₂', y₂')⟩ :
          ((C₁.dual N₁).tensor (C₂.dual N₂)).Cell (k + 1)) =
        if ha0 : a' ≤ N₁ then
          if hb0 : b' ≤ N₂ then
            ⟨⟨(N₁ - a', N₂ - b'), Finset.mem_antidiagonal.2 (by omega)⟩, (x₂', y₂')⟩
          else False.elim ((h₂ b' (by omega)).false y₂)
        else False.elim ((h₁ a' (by omega)).false x₂) := by
      simp only [ha', hb', ↓reduceDIte]
    exact congrArg₂ (((C₁.dual N₁).tensor (C₂.dual N₂)).d k) hrow hcol

/-! ### Part 6: 4D homological product codes (Campbell 2019 Thm. 4; Xu et al. 2407.18490) -/

section HomProd4

variable {r₁ n₁ r₂ n₂ r₃ n₃ r₄ n₄ : Type}
  [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
  [Fintype r₃] [Fintype n₃] [Fintype r₄] [Fintype n₄]
  [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]
  [DecidableEq r₃] [DecidableEq n₃] [DecidableEq r₄] [DecidableEq n₄]

/-- The 4D homological product of four classical check matrices `H₁, H₂, H₃, H₄`, built as the
tensor product of two 2D homological products. -/
abbrev homProd4 (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (H₃ : Matrix r₃ n₃ F2) (H₄ : Matrix r₄ n₄ F2) : BasedComplex :=
  ((ofMatrix H₁).tensor (ofMatrix H₂)).tensor ((ofMatrix H₃).tensor (ofMatrix H₄))

/-- `X`-sector metacheck exactness for `homProd4 H₁ H₂ H₃ H₄`. -/
theorem isExactBelow_homProd4_X {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {H₃ : Matrix r₃ n₃ F2} {H₄ : Matrix r₄ n₄ F2} {d₁ d₂ d₃ d₄ : ℕ}
    (h₁ : ∀ x, H₁ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ x, H₂ *ᵥ x = 0 → hammingNorm x < d₂ → x = 0)
    (h₃ : ∀ x, H₃ *ᵥ x = 0 → hammingNorm x < d₃ → x = 0)
    (h₄ : ∀ x, H₄ *ᵥ x = 0 → hammingNorm x < d₄ → x = 0) :
    IsExactBelow ((homProd4 H₁ H₂ H₃ H₄).d 0) ((homProd4 H₁ H₂ H₃ H₄).d 1)
      (min (min d₁ d₂) (min d₃ d₄)) :=
  isExactBelow_tensor (isExactBelow_tensor_ofMatrix h₁ h₂) (isExactBelow_tensor_ofMatrix h₃ h₄)

/-- **Campbell 2019, Theorem 4 & Xu et al., arXiv:2407.18490, Appendix D**:
`X`-sector `(min (min d₁ d₂) (min d₃ d₄), fun x => x ^ 3 / 4)`-soundness for any 4D homological
product code `homProd4 H₁ H₂ H₃ H₄`. -/
theorem isSound_homProd4_X {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {H₃ : Matrix r₃ n₃ F2} {H₄ : Matrix r₄ n₄ F2} {d₁ d₂ d₃ d₄ : ℕ}
    (h₁ : ∀ x, H₁ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ x, H₂ *ᵥ x = 0 → hammingNorm x < d₂ → x = 0)
    (h₃ : ∀ x, H₃ *ᵥ x = 0 → hammingNorm x < d₃ → x = 0)
    (h₄ : ∀ x, H₄ *ᵥ x = 0 → hammingNorm x < d₄ → x = 0) :
    IsSound ((homProd4 H₁ H₂ H₃ H₄).d 1) (min (min d₁ d₂) (min d₃ d₄)) (fun x => x ^ 3 / 4) := by
  have h := isSound_tensor_cubic
    (isExactBelow_tensor_ofMatrix h₁ h₂) (isExactBelow_tensor_ofMatrix h₃ h₄)
    (isSound_tensor_ofMatrix h₁ h₂) (isSound_tensor_ofMatrix h₃ h₄)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 2))
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 2))
    (fun x => Nat.mul_div_le (x ^ 2) 4) (fun x => Nat.mul_div_le (x ^ 2) 4)
  simpa only [min_self] using h

/-- `X`-sector single-shot state preparation for `homProd4 H₁ H₂ H₃ H₄` with
`q = min (min d₁ d₂) (min d₃ d₄)` (i.e., `|u| < d_min / 2`) and `f(x) = x ^ 3 / 4`
(Xu et al., arXiv:2407.18490, Prop. 4D homological product). -/
theorem isSingleShotPrep_homProd4_X {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {H₃ : Matrix r₃ n₃ F2} {H₄ : Matrix r₄ n₄ F2} {d₁ d₂ d₃ d₄ : ℕ}
    (h₁ : ∀ x, H₁ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ x, H₂ *ᵥ x = 0 → hammingNorm x < d₂ → x = 0)
    (h₃ : ∀ x, H₃ *ᵥ x = 0 → hammingNorm x < d₃ → x = 0)
    (h₄ : ∀ x, H₄ *ᵥ x = 0 → hammingNorm x < d₄ → x = 0) :
    FTQC.Greedy.IsSingleShotPrep ((homProd4 H₁ H₂ H₃ H₄).d 1)
      (singleShotDecode ((homProd4 H₁ H₂ H₃ H₄).d 1) ((homProd4 H₁ H₂ H₃ H₄).d 0))
      (min (min d₁ d₂) (min d₃ d₄)) (fun x => x ^ 3 / 4) := by
  have h := isSingleShotPrep_tensor_cubic
    (isExactBelow_tensor_ofMatrix h₁ h₂) (isExactBelow_tensor_ofMatrix h₃ h₄)
    (isSound_tensor_ofMatrix h₁ h₂) (isSound_tensor_ofMatrix h₃ h₄)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 2))
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 2))
    (fun x => Nat.mul_div_le (x ^ 2) 4) (fun x => Nat.mul_div_le (x ^ 2) 4)
  simpa only [min_self] using h

/-- Dual basis equivalence `(homProd4 H₁ H₂ H₃ H₄).dual 4 ≃ homProd4 H₁ᵀ H₂ᵀ H₃ᵀ H₄ᵀ`. -/
def dualHomProd4 (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (H₃ : Matrix r₃ n₃ F2) (H₄ : Matrix r₄ n₄ F2) :
    BasisEquiv ((homProd4 H₁ H₂ H₃ H₄).dual 4) (homProd4 H₁ᵀ H₂ᵀ H₃ᵀ H₄ᵀ) :=
  let h12 := isBounded_tensor (isBounded_ofMatrix H₁) (isBounded_ofMatrix H₂)
  let h34 := isBounded_tensor (isBounded_ofMatrix H₃) (isBounded_ofMatrix H₄)
  (dualTensor h12 h34).trans
    (BasisEquiv.tensor
      ((dualTensor (isBounded_ofMatrix H₁) (isBounded_ofMatrix H₂)).trans
        (BasisEquiv.tensor (dualOfMatrix H₁) (dualOfMatrix H₂)))
      ((dualTensor (isBounded_ofMatrix H₃) (isBounded_ofMatrix H₄)).trans
        (BasisEquiv.tensor (dualOfMatrix H₃) (dualOfMatrix H₄))))

/-- `Z`-sector metacheck exactness for `homProd4 H₁ H₂ H₃ H₄`. -/
theorem isExactBelow_homProd4_Z {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {H₃ : Matrix r₃ n₃ F2} {H₄ : Matrix r₄ n₄ F2} {d₁ d₂ d₃ d₄ : ℕ}
    (h₁ : ∀ x, H₁ᵀ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ x, H₂ᵀ *ᵥ x = 0 → hammingNorm x < d₂ → x = 0)
    (h₃ : ∀ x, H₃ᵀ *ᵥ x = 0 → hammingNorm x < d₃ → x = 0)
    (h₄ : ∀ x, H₄ᵀ *ᵥ x = 0 → hammingNorm x < d₄ → x = 0) :
    IsExactBelow ((homProd4 H₁ H₂ H₃ H₄).d 3)ᵀ ((homProd4 H₁ H₂ H₃ H₄).d 2)ᵀ
      (min (min d₁ d₂) (min d₃ d₄)) := by
  rw [← isExactBelow_dual_zero_iff 2 (homProd4 H₁ H₂ H₃ H₄)]
  exact ((dualHomProd4 H₁ H₂ H₃ H₄).isExactBelow_iff 0 _).2 (isExactBelow_homProd4_X h₁ h₂ h₃ h₄)

/-- `Z`-sector `(min (min d₁ d₂) (min d₃ d₄), fun x => x ^ 3 / 4)`-soundness for
`homProd4 H₁ H₂ H₃ H₄`. -/
theorem isSound_homProd4_Z {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {H₃ : Matrix r₃ n₃ F2} {H₄ : Matrix r₄ n₄ F2} {d₁ d₂ d₃ d₄ : ℕ}
    (h₁ : ∀ x, H₁ᵀ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ x, H₂ᵀ *ᵥ x = 0 → hammingNorm x < d₂ → x = 0)
    (h₃ : ∀ x, H₃ᵀ *ᵥ x = 0 → hammingNorm x < d₃ → x = 0)
    (h₄ : ∀ x, H₄ᵀ *ᵥ x = 0 → hammingNorm x < d₄ → x = 0) :
    IsSound ((homProd4 H₁ H₂ H₃ H₄).d 2)ᵀ (min (min d₁ d₂) (min d₃ d₄)) (fun x => x ^ 3 / 4) := by
  rw [← isSound_dual_one_iff 2 (homProd4 H₁ H₂ H₃ H₄)]
  exact ((dualHomProd4 H₁ H₂ H₃ H₄).isSound_iff 1 _ _).2 (isSound_homProd4_X h₁ h₂ h₃ h₄)

/-- `Z`-sector single-shot state preparation for `homProd4 H₁ H₂ H₃ H₄`. -/
theorem isSingleShotPrep_homProd4_Z {H₁ : Matrix r₁ n₁ F2} {H₂ : Matrix r₂ n₂ F2}
    {H₃ : Matrix r₃ n₃ F2} {H₄ : Matrix r₄ n₄ F2} {d₁ d₂ d₃ d₄ : ℕ}
    (h₁ : ∀ x, H₁ᵀ *ᵥ x = 0 → hammingNorm x < d₁ → x = 0)
    (h₂ : ∀ x, H₂ᵀ *ᵥ x = 0 → hammingNorm x < d₂ → x = 0)
    (h₃ : ∀ x, H₃ᵀ *ᵥ x = 0 → hammingNorm x < d₃ → x = 0)
    (h₄ : ∀ x, H₄ᵀ *ᵥ x = 0 → hammingNorm x < d₄ → x = 0) :
    FTQC.Greedy.IsSingleShotPrep ((homProd4 H₁ H₂ H₃ H₄).d 2)ᵀ
      (singleShotDecode ((homProd4 H₁ H₂ H₃ H₄).d 2)ᵀ ((homProd4 H₁ H₂ H₃ H₄).d 3)ᵀ)
      (min (min d₁ d₂) (min d₃ d₄)) (fun x => x ^ 3 / 4) := by
  have h := FTQC.Greedy.isSingleShotPrep_of_isSound (isMetacheck_css_Z (homProd4 H₁ H₂ H₃ H₄) 1)
    (isExactBelow_homProd4_Z h₁ h₂ h₃ h₄) (isSound_homProd4_Z h₁ h₂ h₃ h₄)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
  simpa using h

end HomProd4

/-! ### Part 7: 3D and 4D toric codes: soundness, metacheck exactness, exact distance `L ^ 2`, and
unconditional multi-round single-shot stability -/

section Toric3D4D

private theorem ringRepCheck_ker_lt_eq_zero (L : ℕ) (hL : 2 ≤ L) :
    ∀ x : Fin L → F2, ringRepCheck L hL *ᵥ x = 0 → hammingNorm x < L → x = 0 :=
  (isExactBelow_ofMatrix_iff (ringRepCheck L hL) L).1
    (isExactBelow_ofMatrix_of_minDist (minDist_ofCheck_ringRepCheck L hL).ge)

private theorem ringRepCheck_transpose_ker_lt_eq_zero (L : ℕ) (hL : 2 ≤ L) :
    ∀ x : Fin L → F2, (ringRepCheck L hL)ᵀ *ᵥ x = 0 → hammingNorm x < L → x = 0 := by
  intro x hx hwt
  have hmem : x ∈ LinearCode.ofCheck (ringRepCheck L hL) := by
    rw [← ofCheck_ringRepCheck_transpose_eq L hL]
    exact hx
  exact ringRepCheck_ker_lt_eq_zero L hL x hmem hwt

/-- Basis equivalence `toric2D L hL ≃ (circleComplex L hL).tensor (circleComplex L hL)`. -/
def toric2DEquiv (L : ℕ) (hL : 2 ≤ L) :
    BasisEquiv (toric2D L hL) ((circleComplex L hL).tensor (circleComplex L hL)) :=
  BasisEquiv.tensor (BasisEquiv.pointTensorLeft (circleComplex L hL)) (BasisEquiv.refl _)

/-- Basis equivalence between `toric3D L hL` and
`((circleComplex L hL).tensor (circleComplex L hL)).tensor (circleComplex L hL)`. -/
def toric3DEquiv (L : ℕ) (hL : 2 ≤ L) :
    BasisEquiv (toric3D L hL)
      (((circleComplex L hL).tensor (circleComplex L hL)).tensor (circleComplex L hL)) :=
  BasisEquiv.tensor (toric2DEquiv L hL) (BasisEquiv.refl _)

/-- Basis equivalence between `toric4D L hL` and `homProd4 R R R R` (`R = ringRepCheck L hL`). -/
def toric4DEquiv (L : ℕ) (hL : 2 ≤ L) :
    BasisEquiv (toric4D L hL)
      (homProd4 (ringRepCheck L hL) (ringRepCheck L hL)
        (ringRepCheck L hL) (ringRepCheck L hL)) :=
  (BasisEquiv.tensor (toric3DEquiv L hL) (BasisEquiv.refl _)).trans
    (BasisEquiv.tensorAssoc ((circleComplex L hL).tensor (circleComplex L hL))
      (circleComplex L hL) (circleComplex L hL))

/-- Functoriality of `dual N` under `BasisEquiv`. -/
def BasisEquiv.dual {C₁ C₂ : BasedComplex} (N : ℕ) (e : BasisEquiv C₁ C₂) :
    BasisEquiv (C₁.dual N) (C₂.dual N) where
  equiv k :=
    { toFun := fun r => ⟨r.le, e.equiv (N - k) r.cell⟩
      invFun := fun r => ⟨r.le, (e.equiv (N - k)).symm r.cell⟩
      left_inv := fun r => DualCell.ext ((e.equiv (N - k)).symm_apply_apply r.cell)
      right_inv := fun r => DualCell.ext ((e.equiv (N - k)).apply_symm_apply r.cell) }
  map_d k := by
    ext r c
    have hEq : N - k = N - (k + 1) + 1 := by have := c.le; omega
    have hcomm : ∀ {a b : ℕ} (h : a = b) (x : C₁.Cell a),
        e.equiv b (h ▸ x) = h ▸ e.equiv a x := by
      intro a b h x; cases h; rfl
    change C₁.d (N - (k + 1)) c.cell (hEq ▸ r.cell) =
      C₂.d (N - (k + 1)) (e.equiv (N - (k + 1)) c.cell) (hEq ▸ e.equiv (N - k) r.cell)
    rw [← hcomm hEq r.cell, e.map_d (N - (k + 1))]
    rfl

/-- `Z`-sector metachecks of the 3D toric code `toric3D L hL` are exact below `L`. -/
theorem isExactBelow_toric3D_Z (L : ℕ) (hL : 2 ≤ L) :
    IsExactBelow ((toric3D L hL).d 2)ᵀ ((toric3D L hL).d 1)ᵀ L := by
  let R := ringRepCheck L hL
  let C3 := ((circleComplex L hL).tensor (circleComplex L hL)).tensor (circleComplex L hL)
  have h12 := isBounded_tensor (isBounded_ofMatrix R) (isBounded_ofMatrix R)
  have hdual : BasisEquiv (C3.dual 3) (((ofMatrix Rᵀ).tensor (ofMatrix Rᵀ)).tensor (ofMatrix Rᵀ)) :=
    (dualTensor h12 (isBounded_ofMatrix R)).trans
      (BasisEquiv.tensor
        ((dualTensor (isBounded_ofMatrix R) (isBounded_ofMatrix R)).trans
          (BasisEquiv.tensor (dualOfMatrix R) (dualOfMatrix R)))
        (dualOfMatrix R))
  have hC3 : IsExactBelow (C3.d 2)ᵀ (C3.d 1)ᵀ L := by
    rw [← isExactBelow_dual_zero_iff 1 C3]
    refine (hdual.isExactBelow_iff 0 L).2 ?_
    have h := isExactBelow_tensor
      (isExactBelow_tensor_ofMatrix (ringRepCheck_transpose_ker_lt_eq_zero L hL)
        (ringRepCheck_transpose_ker_lt_eq_zero L hL))
      ((isExactBelow_ofMatrix_iff Rᵀ L).2 (ringRepCheck_transpose_ker_lt_eq_zero L hL))
    simpa using h
  rw [← isExactBelow_dual_zero_iff 1 (toric3D L hL)]
  rw [((toric3DEquiv L hL).dual 3).isExactBelow_iff 0 L, isExactBelow_dual_zero_iff 1 C3]
  exact hC3

/-- `Z`-checks of the 3D toric code `toric3D L hL` are `(L, fun x => x ^ 3 / 4)`-sound. -/
theorem isSound_toric3D_Z (L : ℕ) (hL : 2 ≤ L) :
    IsSound ((toric3D L hL).d 1)ᵀ L (fun x => x ^ 3 / 4) := by
  let R := ringRepCheck L hL
  let C3 := ((circleComplex L hL).tensor (circleComplex L hL)).tensor (circleComplex L hL)
  have h12 := isBounded_tensor (isBounded_ofMatrix R) (isBounded_ofMatrix R)
  have hdual : BasisEquiv (C3.dual 3) (((ofMatrix Rᵀ).tensor (ofMatrix Rᵀ)).tensor (ofMatrix Rᵀ)) :=
    (dualTensor h12 (isBounded_ofMatrix R)).trans
      (BasisEquiv.tensor
        ((dualTensor (isBounded_ofMatrix R) (isBounded_ofMatrix R)).trans
          (BasisEquiv.tensor (dualOfMatrix R) (dualOfMatrix R)))
        (dualOfMatrix R))
  have hC3 : IsSound (C3.d 1)ᵀ L (fun x => x ^ 3 / 4) := by
    rw [← isSound_dual_one_iff 1 C3]
    refine (hdual.isSound_iff 1 L (fun x => x ^ 3 / 4)).2 ?_
    have h := isSound_tensor_cubic
      (isExactBelow_tensor_ofMatrix (ringRepCheck_transpose_ker_lt_eq_zero L hL)
        (ringRepCheck_transpose_ker_lt_eq_zero L hL))
      ((isExactBelow_ofMatrix_iff Rᵀ L).2 (ringRepCheck_transpose_ker_lt_eq_zero L hL))
      (isSound_tensor_ofMatrix (ringRepCheck_transpose_ker_lt_eq_zero L hL)
        (ringRepCheck_transpose_ker_lt_eq_zero L hL))
      (isSound_ofMatrix Rᵀ L)
      (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 2))
      monotone_const
      (fun x => Nat.mul_div_le (x ^ 2) 4)
      (fun _ => Nat.zero_le _)
    simpa using h
  rw [← isSound_dual_one_iff 1 (toric3D L hL)]
  rw [((toric3DEquiv L hL).dual 3).isSound_iff 1 L (fun x => x ^ 3 / 4),
    isSound_dual_one_iff 1 C3]
  exact hC3

/-- Single-shot `Z`-sector state preparation for the 3D toric code `toric3D L hL`. -/
theorem isSingleShotPrep_toric3D_Z (L : ℕ) (hL : 2 ≤ L) :
    FTQC.Greedy.IsSingleShotPrep ((toric3D L hL).d 1)ᵀ
      (singleShotDecode ((toric3D L hL).d 1)ᵀ ((toric3D L hL).d 2)ᵀ) L (fun x => x ^ 3 / 4) := by
  have h := FTQC.Greedy.isSingleShotPrep_of_isSound (isMetacheck_toric3D_Z L hL)
    (isExactBelow_toric3D_Z L hL) (isSound_toric3D_Z L hL)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
  simpa using h

/-- `X`-metachecks of the 4D toric code `toric4D L hL` are exact below `L`. -/
theorem isExactBelow_toric4D_X (L : ℕ) (hL : 2 ≤ L) :
    IsExactBelow ((toric4D L hL).d 0) ((toric4D L hL).d 1) L := by
  refine ((toric4DEquiv L hL).isExactBelow_iff 0 L).2 ?_
  have h := isExactBelow_homProd4_X
    (ringRepCheck_ker_lt_eq_zero L hL) (ringRepCheck_ker_lt_eq_zero L hL)
    (ringRepCheck_ker_lt_eq_zero L hL) (ringRepCheck_ker_lt_eq_zero L hL)
  simpa using h

/-- `X`-checks of the 4D toric code `toric4D L hL` are `(L, fun x => x ^ 3 / 4)`-sound. -/
theorem isSound_toric4D_X (L : ℕ) (hL : 2 ≤ L) :
    IsSound ((toric4D L hL).d 1) L (fun x => x ^ 3 / 4) := by
  refine ((toric4DEquiv L hL).isSound_iff 1 L (fun x => x ^ 3 / 4)).2 ?_
  have h := isSound_homProd4_X
    (ringRepCheck_ker_lt_eq_zero L hL) (ringRepCheck_ker_lt_eq_zero L hL)
    (ringRepCheck_ker_lt_eq_zero L hL) (ringRepCheck_ker_lt_eq_zero L hL)
  simpa using h

/-- `Z`-metachecks of the 4D toric code `toric4D L hL` are exact below `L`. -/
theorem isExactBelow_toric4D_Z (L : ℕ) (hL : 2 ≤ L) :
    IsExactBelow ((toric4D L hL).d 3)ᵀ ((toric4D L hL).d 2)ᵀ L := by
  rw [← isExactBelow_dual_zero_iff 2 (toric4D L hL)]
  rw [((toric4DEquiv L hL).dual 4).isExactBelow_iff 0 L,
    isExactBelow_dual_zero_iff 2 _]
  have h := isExactBelow_homProd4_Z
    (ringRepCheck_transpose_ker_lt_eq_zero L hL) (ringRepCheck_transpose_ker_lt_eq_zero L hL)
    (ringRepCheck_transpose_ker_lt_eq_zero L hL) (ringRepCheck_transpose_ker_lt_eq_zero L hL)
  simpa using h

/-- `Z`-checks of the 4D toric code `toric4D L hL` are `(L, fun x => x ^ 3 / 4)`-sound. -/
theorem isSound_toric4D_Z (L : ℕ) (hL : 2 ≤ L) :
    IsSound ((toric4D L hL).d 2)ᵀ L (fun x => x ^ 3 / 4) := by
  rw [← isSound_dual_one_iff 2 (toric4D L hL)]
  rw [((toric4DEquiv L hL).dual 4).isSound_iff 1 L (fun x => x ^ 3 / 4),
    isSound_dual_one_iff 2 _]
  have h := isSound_homProd4_Z
    (ringRepCheck_transpose_ker_lt_eq_zero L hL) (ringRepCheck_transpose_ker_lt_eq_zero L hL)
    (ringRepCheck_transpose_ker_lt_eq_zero L hL) (ringRepCheck_transpose_ker_lt_eq_zero L hL)
  simpa using h

/-- Single-shot `X`-sector state preparation for the 4D toric code `toric4D L hL`. -/
theorem isSingleShotPrep_toric4D_X (L : ℕ) (hL : 2 ≤ L) :
    FTQC.Greedy.IsSingleShotPrep ((toric4D L hL).d 1)
      (singleShotDecode ((toric4D L hL).d 1) ((toric4D L hL).d 0)) L (fun x => x ^ 3 / 4) := by
  have h := FTQC.Greedy.isSingleShotPrep_of_isSound (isMetacheck_toric4D_X L hL)
    (isExactBelow_toric4D_X L hL) (isSound_toric4D_X L hL)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
  simpa using h

/-- Single-shot `Z`-sector state preparation for the 4D toric code `toric4D L hL`. -/
theorem isSingleShotPrep_toric4D_Z (L : ℕ) (hL : 2 ≤ L) :
    FTQC.Greedy.IsSingleShotPrep ((toric4D L hL).d 2)ᵀ
      (singleShotDecode ((toric4D L hL).d 2)ᵀ ((toric4D L hL).d 3)ᵀ) L (fun x => x ^ 3 / 4) := by
  have h := FTQC.Greedy.isSingleShotPrep_of_isSound (isMetacheck_toric4D_Z L hL)
    (isExactBelow_toric4D_Z L hL) (isSound_toric4D_Z L hL)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
  simpa using h

/-! #### Exact distance `L ^ 2` of the 4D toric code -/

section Toric4DDistance

variable (L : ℕ) (hL : 2 ≤ L)

private abbrev T2 (L : ℕ) (hL : 2 ≤ L) : BasedComplex :=
  (circleComplex L hL).tensor (circleComplex L hL)

private abbrev T4 (L : ℕ) (hL : 2 ≤ L) : BasedComplex :=
  (T2 L hL).tensor (T2 L hL)

private theorem ringRepCheck_mulVec_one : ringRepCheck L hL *ᵥ (fun _ => 1) = 0 := by
  have h : (fun _ : Fin L => (1 : F2)) ∈ LinearCode.ofCheck (ringRepCheck L hL) := by
    rw [ofCheck_ringRepCheck_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact h

private theorem ringRepCheck_transpose_mulVec_one :
    (ringRepCheck L hL)ᵀ *ᵥ (fun _ => 1) = 0 := by
  have h : (fun _ : Fin L => (1 : F2)) ∈ LinearCode.ofCheck (ringRepCheck L hL)ᵀ := by
    rw [ofCheck_ringRepCheck_transpose_eq, ofCheck_ringRepCheck_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact h

private theorem ringRepCheck_row_sum (i : Fin L) : ∑ j : Fin L, ringRepCheck L hL i j = 0 := by
  have h := congrFun (ringRepCheck_mulVec_one L hL) i
  simpa [Matrix.mulVec, dotProduct] using h

private theorem ringRepCheck_col_sum (j : Fin L) : ∑ i : Fin L, ringRepCheck L hL i j = 0 := by
  have h := congrFun (ringRepCheck_transpose_mulVec_one L hL) j
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using h

/-- Every `2`-cycle of `T2 L hL` is constant (`0` or all-`1`), so any `2`-cycle of weight
`< L ^ 2` is zero. -/
private theorem ker_T2_d1_eq_zero_of_lt (v : (T2 L hL).Cell 2 → F2)
    (hv : (T2 L hL).d 1 *ᵥ v = 0) (hwt : hammingNorm v < L ^ 2) : v = 0 := by
  have hconst : ∀ a b : Fin L, v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩ =
      v ⟨Antidiag.mk 1 1 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ := by
    have hrow : ∀ a : Fin L,
        ringRepCheck L hL *ᵥ (fun b => v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩) = 0 := by
      intro a
      funext r
      let a' : (circleComplex L hL).Cell 1 := a
      let r' : (circleComplex L hL).Cell 0 := r
      have h10 := congrFun hv ⟨Antidiag.mk 1 0 rfl, (a', r')⟩
      simp only [Matrix.mulVec, dotProduct] at h10
      rw [← Equiv.sum_comp (cell2Equiv (circleComplex L hL)
        (circleComplex L hL)).symm, Fintype.sum_sum_type, Fintype.sum_sum_type] at h10
      simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr,
        Fintype.sum_prod_type] at h10
      have h20 : ∑ x : (circleComplex L hL).Cell 2, ∑ y : (circleComplex L hL).Cell 0,
          (T2 L hL).d 1 ⟨Antidiag.mk 1 0 rfl, (a', r')⟩ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ *
            v ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ = 0 :=
        Finset.sum_eq_zero fun x _ => Empty.elim x
      have h02 : ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 2,
          (T2 L hL).d 1 ⟨Antidiag.mk 1 0 rfl, (a', r')⟩ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ *
            v ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => Empty.elim y
      have hmid : ∑ x : (circleComplex L hL).Cell 1, ∑ y : (circleComplex L hL).Cell 1,
          (T2 L hL).d 1 ⟨Antidiag.mk 1 0 rfl, (a', r')⟩ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
            v ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ = 0 := by
        have hsum_eq := (congrArg₂ (· + ·) h20
          (congrArg₂ (· + ·) (rfl : (∑ x, ∑ y, (T2 L hL).d 1 ⟨Antidiag.mk 1 0 rfl, (a', r')⟩
            ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
              v ⟨Antidiag.mk 1 1 rfl, (x, y)⟩) = _) h02)).symm.trans h10
        rw [zero_add, add_zero] at hsum_eq
        exact hsum_eq
      simp only [T2, tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_right,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul] at hmid
      rw [Finset.sum_comm] at hmid
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmid
      exact hmid
    have hcol : ∀ b : Fin L,
        ringRepCheck L hL *ᵥ (fun a => v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩) = 0 := by
      intro b
      funext r
      let b' : (circleComplex L hL).Cell 1 := b
      let r' : (circleComplex L hL).Cell 0 := r
      have h01 := congrFun hv ⟨Antidiag.mk 0 1 rfl, (r', b')⟩
      simp only [Matrix.mulVec, dotProduct] at h01
      rw [← Equiv.sum_comp (cell2Equiv (circleComplex L hL)
        (circleComplex L hL)).symm, Fintype.sum_sum_type, Fintype.sum_sum_type] at h01
      simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr,
        Fintype.sum_prod_type] at h01
      have h20 : ∑ x : (circleComplex L hL).Cell 2, ∑ y : (circleComplex L hL).Cell 0,
          (T2 L hL).d 1 ⟨Antidiag.mk 0 1 rfl, (r', b')⟩ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ *
            v ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ = 0 :=
        Finset.sum_eq_zero fun x _ => Empty.elim x
      have h02 : ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 2,
          (T2 L hL).d 1 ⟨Antidiag.mk 0 1 rfl, (r', b')⟩ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ *
            v ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => Empty.elim y
      have hmid : ∑ x : (circleComplex L hL).Cell 1, ∑ y : (circleComplex L hL).Cell 1,
          (T2 L hL).d 1 ⟨Antidiag.mk 0 1 rfl, (r', b')⟩ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
            v ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ = 0 := by
        have hsum_eq := (congrArg₂ (· + ·) h20
          (congrArg₂ (· + ·) (rfl : (∑ x, ∑ y, (T2 L hL).d 1 ⟨Antidiag.mk 0 1 rfl, (r', b')⟩
            ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
              v ⟨Antidiag.mk 1 1 rfl, (x, y)⟩) = _) h02)).symm.trans h01
        rw [zero_add, add_zero] at hsum_eq
        exact hsum_eq
      simp only [T2, tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_left,
        Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hmid
      exact hmid
    intro a b
    have hr := hrow a
    rw [← LinearCode.mem_ofCheck, ofCheck_ringRepCheck_eq_span, Submodule.mem_span_singleton] at hr
    obtain ⟨c₁, hc₁⟩ := hr
    have hc := hcol ⟨0, by omega⟩
    rw [← LinearCode.mem_ofCheck, ofCheck_ringRepCheck_eq_span, Submodule.mem_span_singleton] at hc
    obtain ⟨c₂, hc₂⟩ := hc
    have h1 := congrFun hc₁ b
    have h2 := congrFun hc₁ ⟨0, by omega⟩
    have h3 := congrFun hc₂ a
    have h4 := congrFun hc₂ ⟨0, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_one] at h1 h2 h3 h4
    rw [← h1, h2, ← h3, h4]
  have hzero : v ⟨Antidiag.mk 1 1 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ = 0 := by
    by_contra hne
    have h1 : v ⟨Antidiag.mk 1 1 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ = 1 :=
      F2.eq_one_of_ne_zero hne
    have hge : L ^ 2 ≤ hammingNorm v := by
      have hsum : hammingNorm v = ∑ a : Fin L, ∑ b : Fin L,
          if v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩ ≠ 0 then 1 else 0 := by
        rw [hammingNorm, Finset.card_filter,
          ← Equiv.sum_comp (cell2Equiv (circleComplex L hL) (circleComplex L hL)).symm,
          Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr,
          Fintype.sum_prod_type]
        have h20 : ∑ x : (circleComplex L hL).Cell 2, ∑ y : (circleComplex L hL).Cell 0,
            (if v ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ ≠ 0 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => Empty.elim x
        have h02 : ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 2,
            (if v ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ ≠ 0 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => Empty.elim y
        have hmid :
            (∑ x : (circleComplex L hL).Cell 2, ∑ y : (circleComplex L hL).Cell 0,
              if v ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ ≠ 0 then 1 else 0) +
            ((∑ x : (circleComplex L hL).Cell 1, ∑ y : (circleComplex L hL).Cell 1,
              if v ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ ≠ 0 then 1 else 0) +
            (∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 2,
              if v ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ ≠ 0 then 1 else 0)) =
            ∑ a : Fin L, ∑ b : Fin L,
              if v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩ ≠ 0 then 1 else 0 := by
          rw [h20, h02, zero_add, add_zero]; rfl
        exact hmid
      rw [hsum]
      calc L ^ 2 = ∑ _a : Fin L, ∑ _b : Fin L, 1 := by rw [pow_two]; simp
        _ = ∑ a : Fin L, ∑ b : Fin L, if v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩ ≠ 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            have h1' : v ⟨Antidiag.mk 1 1 rfl, (a, b)⟩ = 1 := (hconst a b).trans h1
            simp [h1']
        _ ≤ _ := le_rfl
    omega
  funext ⟨⟨⟨a, b⟩, hab⟩, p⟩
  have h := Finset.mem_antidiagonal.1 hab
  match a, b with
  | 1, 1 => exact (hconst p.1 p.2).trans hzero
  | 2, 0 => exact Empty.elim p.1
  | 0, 2 => exact Empty.elim p.2
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, _ + 3 => omega
  | 1, 0 => omega
  | 1, _ + 2 => omega
  | 2, _ + 1 => omega
  | _ + 3, _ => omega

/-- The `0`-cocycle `1` on `(T2 L hL).Cell 0`. -/
private def t2Co0 : (T2 L hL).Cell 0 → F2 := fun _ => 1

private theorem t2Co0_cocycle : ((T2 L hL).d 0)ᵀ *ᵥ t2Co0 L hL = 0 := by
  funext c
  rcases c with ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩
  have h := Finset.mem_antidiagonal.1 hab
  have hsum0 : ∀ f : (T2 L hL).Cell 0 → F2,
      ∑ r : (T2 L hL).Cell 0, f r =
        ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 0,
          f ⟨Antidiag.mk 0 0 rfl, (x, y)⟩ := by
    intro f
    let e0 : (T2 L hL).Cell 0 ≃ (circleComplex L hL).Cell 0 × (circleComplex L hL).Cell 0 :=
      { toFun := fun ⟨⟨⟨i, j⟩, hij⟩, p⟩ =>
          match i, j with
          | 0, 0 => p
          | 0, _ + 1 => absurd (Finset.mem_antidiagonal.1 hij) (by omega)
          | _ + 1, _ => absurd (Finset.mem_antidiagonal.1 hij) (by omega)
        invFun := fun p => ⟨Antidiag.mk 0 0 rfl, p⟩
        left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, p⟩ => by
          have := Finset.mem_antidiagonal.1 hij
          match i, j with
          | 0, 0 => rfl
          | 0, _ + 1 => omega
          | _ + 1, _ => omega
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
    rfl
  simp only [Matrix.mulVec, dotProduct]
  rw [hsum0]
  match a, b with
  | 1, 0 =>
    simp only [T2, Matrix.transpose_apply, t2Co0, mul_one, tensor, Matrix.of_apply, Antidiag.mk,
      tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ringRepCheck_col_sum L hL u
  | 0, 1 =>
    simp only [T2, Matrix.transpose_apply, t2Co0, mul_one, tensor, Matrix.of_apply, Antidiag.mk,
      tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ringRepCheck_col_sum L hL v
  | 0, 0 => omega
  | 0, _ + 2 => omega
  | 1, _ + 1 => omega
  | _ + 2, _ => omega

/-- The `L` pairwise-disjoint horizontal `1`-cocycles of `T2 L hL`, indexed by `k : Fin L`. -/
private def t2CoH (k : Fin L) : (T2 L hL).Cell 1 → F2 :=
  ofBlocks1 (circleComplex L hL) (circleComplex L hL)
    (Matrix.of fun (i : Fin L) _ => if i = k then 1 else 0) 0

/-- The `L` pairwise-disjoint vertical `1`-cocycles of `T2 L hL`, indexed by `k : Fin L`. -/
private def t2CoV (k : Fin L) : (T2 L hL).Cell 1 → F2 :=
  ofBlocks1 (circleComplex L hL) (circleComplex L hL)
    0 (Matrix.of fun _ (j : Fin L) => if j = k then 1 else 0)

private theorem t2CoH_cocycle (k : Fin L) : ((T2 L hL).d 1)ᵀ *ᵥ t2CoH L hL k = 0 := by
  funext ⟨⟨⟨a, b⟩, hab⟩, p⟩
  have h := Finset.mem_antidiagonal.1 hab
  match a, b with
  | 1, 1 =>
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (cell1Equiv (circleComplex L hL) (circleComplex L hL)).symm,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr, t2CoH, ofBlocks1_10, ofBlocks1_01,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [T2, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
      tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let p1 : Fin L := p.1
    change (∑ x : Fin L, ringRepCheck L hL x p.2 * (if p1 = k then (1 : F2) else 0)) = 0
    split_ifs with hp
    · simpa only [mul_one] using ringRepCheck_col_sum L hL p.2
    · simp
  | 2, 0 => exact Empty.elim p.1
  | 0, 2 => exact Empty.elim p.2
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, _ + 3 => omega
  | 1, 0 => omega
  | 1, _ + 2 => omega
  | 2, _ + 1 => omega
  | _ + 3, _ => omega

private theorem t2CoV_cocycle (k : Fin L) : ((T2 L hL).d 1)ᵀ *ᵥ t2CoV L hL k = 0 := by
  funext ⟨⟨⟨a, b⟩, hab⟩, p⟩
  have h := Finset.mem_antidiagonal.1 hab
  match a, b with
  | 1, 1 =>
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (cell1Equiv (circleComplex L hL) (circleComplex L hL)).symm,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr, t2CoV, ofBlocks1_10, ofBlocks1_01,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    simp only [T2, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
      tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
      mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    let p2 : Fin L := p.2
    change (∑ x : Fin L, ringRepCheck L hL x p.1 * (if p2 = k then (1 : F2) else 0)) = 0
    split_ifs with hp
    · simpa only [mul_one] using ringRepCheck_col_sum L hL p.1
    · simp
  | 2, 0 => exact Empty.elim p.1
  | 0, 2 => exact Empty.elim p.2
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, _ + 3 => omega
  | 1, 0 => omega
  | 1, _ + 2 => omega
  | 2, _ + 1 => omega
  | _ + 3, _ => omega

/-- Adjacent horizontal cocycles differ by a coboundary `((T2 L hL).d 0)ᵀ *ᵥ g`, hence all
`t2CoH L hL k` are cohomologous. -/
private theorem t2CoH_cohomologous (k : Fin L) :
    ∃ g : (T2 L hL).Cell 0 → F2, t2CoH L hL k + t2CoH L hL ⟨0, by omega⟩ =
      ((T2 L hL).d 0)ᵀ *ᵥ g := by
  have hstep : ∀ i : ℕ, (hi : i + 1 < L) →
      ∃ g : (T2 L hL).Cell 0 → F2,
        t2CoH L hL ⟨i + 1, hi⟩ + t2CoH L hL ⟨i, by omega⟩ = ((T2 L hL).d 0)ᵀ *ᵥ g := by
    intro i hi
    let i0 : (circleComplex L hL).Cell 0 := (⟨i, by omega⟩ : Fin L)
    refine ⟨fun c => match c with
      | ⟨⟨(0, 0), _⟩, (x, _)⟩ => if x = i0 then 1 else 0
      | _ => 0, ?_⟩
    have hsum0 : ∀ f : (T2 L hL).Cell 0 → F2,
        ∑ r : (T2 L hL).Cell 0, f r =
          ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 0,
            f ⟨Antidiag.mk 0 0 rfl, (x, y)⟩ := by
      intro f
      let e0 : (T2 L hL).Cell 0 ≃ (circleComplex L hL).Cell 0 × (circleComplex L hL).Cell 0 :=
        { toFun := fun ⟨⟨⟨a, b⟩, hab⟩, p⟩ =>
            match a, b with
            | 0, 0 => p
            | 0, _ + 1 => absurd (Finset.mem_antidiagonal.1 hab) (by omega)
            | _ + 1, _ => absurd (Finset.mem_antidiagonal.1 hab) (by omega)
          invFun := fun p => ⟨Antidiag.mk 0 0 rfl, p⟩
          left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, p⟩ => by
            have := Finset.mem_antidiagonal.1 hab
            match a, b with
            | 0, 0 => rfl
            | 0, _ + 1 => omega
            | _ + 1, _ => omega
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]; rfl
    funext ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 =>
      let u' : Fin L := u
      change (if u' = ⟨i + 1, hi⟩ then (1 : F2) else 0) + (if u' = ⟨i, by omega⟩ then 1 else 0) =
        (((T2 L hL).d 0)ᵀ *ᵥ _) ⟨Antidiag.mk 1 0 rfl, (u, v)⟩
      simp only [Matrix.mulVec, dotProduct]
      rw [hsum0]
      simp only [T2, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
        tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change (if u' = ⟨i + 1, hi⟩ then (1 : F2) else 0) + (if u' = ⟨i, by omega⟩ then 1 else 0) =
        if u' = ⟨i, by omega⟩ ∨ u' = ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
      have hmod : (⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i + 1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hmod]
      by_cases h1 : u' = ⟨i + 1, hi⟩
      · have hne : (⟨i + 1, hi⟩ : Fin L) ≠ ⟨i, by omega⟩ := fun h =>
          absurd (congrArg Fin.val h) (by dsimp; omega)
        simp [h1, hne]
      · by_cases h2 : u' = ⟨i, by omega⟩
        · simp [h2]
        · simp [h1, h2]
    | 0, 1 =>
      change (0 : F2) + 0 = (((T2 L hL).d 0)ᵀ *ᵥ _) ⟨Antidiag.mk 0 1 rfl, (u, v)⟩
      rw [add_zero]
      simp only [Matrix.mulVec, dotProduct]
      rw [hsum0]
      simp only [T2, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
        tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs
      · exact (ringRepCheck_col_sum L hL v).symm
      · simp
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact ⟨0, by simp [F2.vec_add_self]⟩
  | succ k ih =>
    obtain ⟨g₁, hg₁⟩ := ih (by omega)
    obtain ⟨g₂, hg₂⟩ := hstep k hk
    refine ⟨g₂ + g₁, ?_⟩
    rw [Matrix.mulVec_add, ← hg₂, ← hg₁]
    funext c
    simp only [Pi.add_apply]
    have : t2CoH L hL ⟨k + 1, hk⟩ c + t2CoH L hL ⟨k, by omega⟩ c +
        (t2CoH L hL ⟨k, by omega⟩ c + t2CoH L hL ⟨0, by omega⟩ c) =
        t2CoH L hL ⟨k + 1, hk⟩ c + t2CoH L hL ⟨0, by omega⟩ c := by
      rw [add_assoc, ← add_assoc (t2CoH L hL ⟨k, by omega⟩ c), F2.add_self, zero_add]
    exact this.symm

/-- All vertical cocycles `t2CoV L hL k` are cohomologous. -/
private theorem t2CoV_cohomologous (k : Fin L) :
    ∃ g : (T2 L hL).Cell 0 → F2, t2CoV L hL k + t2CoV L hL ⟨0, by omega⟩ =
      ((T2 L hL).d 0)ᵀ *ᵥ g := by
  have hstep : ∀ i : ℕ, (hi : i + 1 < L) →
      ∃ g : (T2 L hL).Cell 0 → F2,
        t2CoV L hL ⟨i + 1, hi⟩ + t2CoV L hL ⟨i, by omega⟩ = ((T2 L hL).d 0)ᵀ *ᵥ g := by
    intro i hi
    let i0 : (circleComplex L hL).Cell 0 := (⟨i, by omega⟩ : Fin L)
    refine ⟨fun c => match c with
      | ⟨⟨(0, 0), _⟩, (_, y)⟩ => if y = i0 then 1 else 0
      | _ => 0, ?_⟩
    have hsum0 : ∀ f : (T2 L hL).Cell 0 → F2,
        ∑ r : (T2 L hL).Cell 0, f r =
          ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 0,
            f ⟨Antidiag.mk 0 0 rfl, (x, y)⟩ := by
      intro f
      let e0 : (T2 L hL).Cell 0 ≃ (circleComplex L hL).Cell 0 × (circleComplex L hL).Cell 0 :=
        { toFun := fun ⟨⟨⟨a, b⟩, hab⟩, p⟩ =>
            match a, b with
            | 0, 0 => p
            | 0, _ + 1 => absurd (Finset.mem_antidiagonal.1 hab) (by omega)
            | _ + 1, _ => absurd (Finset.mem_antidiagonal.1 hab) (by omega)
          invFun := fun p => ⟨Antidiag.mk 0 0 rfl, p⟩
          left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, p⟩ => by
            have := Finset.mem_antidiagonal.1 hab
            match a, b with
            | 0, 0 => rfl
            | 0, _ + 1 => omega
            | _ + 1, _ => omega
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]; rfl
    funext ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 =>
      change (0 : F2) + 0 = (((T2 L hL).d 0)ᵀ *ᵥ _) ⟨Antidiag.mk 1 0 rfl, (u, v)⟩
      rw [add_zero]
      simp only [Matrix.mulVec, dotProduct]
      rw [hsum0]
      simp only [T2, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
        tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs
      · exact (ringRepCheck_col_sum L hL u).symm
      · simp
    | 0, 1 =>
      let v' : Fin L := v
      change (if v' = ⟨i + 1, hi⟩ then (1 : F2) else 0) + (if v' = ⟨i, by omega⟩ then 1 else 0) =
        (((T2 L hL).d 0)ᵀ *ᵥ _) ⟨Antidiag.mk 0 1 rfl, (u, v)⟩
      simp only [Matrix.mulVec, dotProduct]
      rw [hsum0]
      simp only [T2, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
        tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
        zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change (if v' = ⟨i + 1, hi⟩ then (1 : F2) else 0) + (if v' = ⟨i, by omega⟩ then 1 else 0) =
        if v' = ⟨i, by omega⟩ ∨ v' = ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ then 1 else 0
      have hmod : (⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i + 1, hi⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi)
      rw [hmod]
      by_cases h1 : v' = ⟨i + 1, hi⟩
      · have hne : (⟨i + 1, hi⟩ : Fin L) ≠ ⟨i, by omega⟩ := fun h =>
          absurd (congrArg Fin.val h) (by dsimp; omega)
        simp [h1, hne]
      · by_cases h2 : v' = ⟨i, by omega⟩
        · simp [h2]
        · simp [h1, h2]
    | 0, 0 => omega
    | 0, _ + 2 => omega
    | 1, _ + 1 => omega
    | _ + 2, _ => omega
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact ⟨0, by simp [F2.vec_add_self]⟩
  | succ k ih =>
    obtain ⟨g₁, hg₁⟩ := ih (by omega)
    obtain ⟨g₂, hg₂⟩ := hstep k hk
    refine ⟨g₂ + g₁, ?_⟩
    rw [Matrix.mulVec_add, ← hg₂, ← hg₁]
    funext c
    simp only [Pi.add_apply]
    have : t2CoV L hL ⟨k + 1, hk⟩ c + t2CoV L hL ⟨k, by omega⟩ c +
        (t2CoV L hL ⟨k, by omega⟩ c + t2CoV L hL ⟨0, by omega⟩ c) =
        t2CoV L hL ⟨k + 1, hk⟩ c + t2CoV L hL ⟨0, by omega⟩ c := by
      rw [add_assoc, ← add_assoc (t2CoV L hL ⟨k, by omega⟩ c), F2.add_self, zero_add]
    exact this.symm

/-- Extract the three matrix blocks `(2, 0)`, `(1, 1)`, `(0, 2)` of a `2`-chain of `T4 L hL`. -/
private def t4Block20 (z : (T4 L hL).Cell 2 → F2) :
    Matrix ((T2 L hL).Cell 2) ((T2 L hL).Cell 0) F2 :=
  Matrix.of fun u v => z ⟨Antidiag.mk 2 0 rfl, (u, v)⟩

private def t4Block11 (z : (T4 L hL).Cell 2 → F2) :
    Matrix ((T2 L hL).Cell 1) ((T2 L hL).Cell 1) F2 :=
  Matrix.of fun u v => z ⟨Antidiag.mk 1 1 rfl, (u, v)⟩

private def t4Block02 (z : (T4 L hL).Cell 2 → F2) :
    Matrix ((T2 L hL).Cell 0) ((T2 L hL).Cell 2) F2 :=
  Matrix.of fun u v => z ⟨Antidiag.mk 0 2 rfl, (u, v)⟩

private theorem t4_d1_mulVec_eq_zero_iff (z : (T4 L hL).Cell 2 → F2) :
    (T4 L hL).d 1 *ᵥ z = 0 ↔
      (T2 L hL).d 1 * t4Block20 L hL z = t4Block11 L hL z * ((T2 L hL).d 0)ᵀ ∧
      (T2 L hL).d 0 * t4Block11 L hL z = t4Block02 L hL z * ((T2 L hL).d 1)ᵀ := by
  have hz : z = ofBlocks2 (T2 L hL) (T2 L hL)
      (t4Block20 L hL z) (t4Block11 L hL z) (t4Block02 L hL z) := by
    funext ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, 2 => rfl
    | 0, 0 => omega
    | 0, 1 => omega
    | 0, _ + 3 => omega
    | 1, 0 => omega
    | 1, _ + 2 => omega
    | 2, _ + 1 => omega
    | _ + 3, _ => omega
  conv_lhs => rw [hz]
  rw [tensor_d1_mulVec_ofBlocks2_eq_iff]
  have h10 : block10 (T2 L hL) (T2 L hL) 0 = 0 := rfl
  have h01 : block01 (T2 L hL) (T2 L hL) 0 = 0 := rfl
  have hmat_add : ∀ {α β : Type} (X Y : Matrix α β F2), X + Y = 0 ↔ X = Y := fun X Y => by
    constructor
    · intro h
      ext i j
      exact CharTwo.add_eq_zero.1 (congrFun (congrFun h i) j)
    · rintro rfl
      ext i j
      exact F2.add_self _
  rw [h10, h01]
  exact and_congr (hmat_add _ _) (hmat_add _ _)

private theorem t4_hammingNorm_eq (z : (T4 L hL).Cell 2 → F2) :
    hammingNorm z =
      matrixWeight (t4Block20 L hL z) + matrixWeight (t4Block11 L hL z) +
        matrixWeight (t4Block02 L hL z) := by
  have hz : z = ofBlocks2 (T2 L hL) (T2 L hL)
      (t4Block20 L hL z) (t4Block11 L hL z) (t4Block02 L hL z) := by
    funext ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have h := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 2, 0 => rfl
    | 1, 1 => rfl
    | 0, 2 => rfl
    | 0, 0 => omega
    | 0, 1 => omega
    | 0, _ + 3 => omega
    | 1, 0 => omega
    | 1, _ + 2 => omega
    | 2, _ + 1 => omega
    | _ + 3, _ => omega
  conv_lhs => rw [hz]
  exact hammingNorm_ofBlocks2 _ _ _ _ _

/-- Point `2`-cocycle supported on the single `2`-cell `(0, 0)` of `T2 L hL`. -/
private noncomputable def t2Pt2 : (T2 L hL).Cell 2 → F2 :=
  open Classical in
  fun c => if c = ⟨Antidiag.mk 1 1 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ then 1 else 0

/-- The `6` explicit basis `2`-cocycles of `T4 L hL`. -/
private noncomputable def t4Cocycle (m : Fin 6) : (T4 L hL).Cell 2 → F2 :=
  let z0 : Fin L := ⟨0, by omega⟩
  let pt2 := t2Pt2 L hL
  let c0 := t2Co0 L hL
  let cH := t2CoH L hL z0
  let cV := t2CoV L hL z0
  match m with
  | 0 => ofBlocks2 (T2 L hL) (T2 L hL) (Matrix.of fun u v => pt2 u * c0 v) 0 0
  | 1 => ofBlocks2 (T2 L hL) (T2 L hL) 0 0 (Matrix.of fun u v => c0 u * pt2 v)
  | 2 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cH u * cH v) 0
  | 3 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cH u * cV v) 0
  | 4 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cV u * cH v) 0
  | 5 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cV u * cV v) 0

private theorem t4Cocycle_isCocycle (m : Fin 6) :
    ((T4 L hL).d 2)ᵀ *ᵥ t4Cocycle L hL m = 0 := by
  have hT2_empty : ∀ k, 2 < k → IsEmpty ((T2 L hL).Cell k) :=
    isBounded_tensor (isBounded_ofMatrix (ringRepCheck L hL))
      (isBounded_ofMatrix (ringRepCheck L hL))
  have hof2_cocycle :
      ∀ (e₂₀ : Matrix ((T2 L hL).Cell 2) ((T2 L hL).Cell 0) F2)
        (e₁₁ : Matrix ((T2 L hL).Cell 1) ((T2 L hL).Cell 1) F2)
        (e₀₂ : Matrix ((T2 L hL).Cell 0) ((T2 L hL).Cell 2) F2),
        (∀ x' y', ∑ v, (T2 L hL).d 0 v y' * e₂₀ x' v = 0) →
        (∀ x' y', ∑ u, (T2 L hL).d 1 u x' * e₁₁ u y' = 0) →
        (∀ x' y', ∑ v, (T2 L hL).d 1 v y' * e₁₁ x' v = 0) →
        (∀ x' y', ∑ u, (T2 L hL).d 0 u x' * e₀₂ u y' = 0) →
        ((T4 L hL).d 2)ᵀ *ᵥ ofBlocks2 (T2 L hL) (T2 L hL) e₂₀ e₁₁ e₀₂ = 0 := by
    intro e₂₀ e₁₁ e₀₂ h20R h11L h11R h02L
    funext ⟨⟨⟨a', b'⟩, hab'⟩, ⟨x', y'⟩⟩
    have hsum' : a' + b' = 3 := Finset.mem_antidiagonal.1 hab'
    by_cases ha3 : 2 < a'
    · exact ((hT2_empty a' ha3).false x').elim
    by_cases hb3 : 2 < b'
    · exact ((hT2_empty b' hb3).false y').elim
    simp only [Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp (cell2Equiv (T2 L hL) (T2 L hL)).symm, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr,
      ofBlocks2_20, ofBlocks2_11, ofBlocks2_02]
    match a', b' with
    | 2, 1 =>
      have s20 : ∑ u : (T2 L hL).Cell 2, ∑ v : (T2 L hL).Cell 0,
          ((T4 L hL).d 2)ᵀ ⟨⟨(2, 1), hab'⟩, (x', y')⟩
            ⟨Antidiag.mk 2 0 rfl, (u, v)⟩ * e₂₀ u v = 0 := by
        simp only [T4, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
          tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
          zero_mul]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h20R x' y'
      have s11 : ∑ u : (T2 L hL).Cell 1, ∑ v : (T2 L hL).Cell 1,
          ((T4 L hL).d 2)ᵀ ⟨⟨(2, 1), hab'⟩, (x', y')⟩
            ⟨Antidiag.mk 1 1 rfl, (u, v)⟩ * e₁₁ u v = 0 := by
        simp only [T4, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
          tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h11L x' y'
      have s02 : ∑ u : (T2 L hL).Cell 0, ∑ v : (T2 L hL).Cell 2,
          ((T4 L hL).d 2)ᵀ ⟨⟨(2, 1), hab'⟩, (x', y')⟩
            ⟨Antidiag.mk 0 2 rfl, (u, v)⟩ * e₀₂ u v = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
          change tensorBlock (T2 L hL) (T2 L hL) 0 2 2 1 (u, v) (x', y') * _ = 0
          rw [tensorBlock_eq_zero _ _ (by omega) (by omega), Matrix.zero_apply, zero_mul]
      exact (congrArg₂ (· + ·) s20 (congrArg₂ (· + ·) s11 s02)).trans (by simp; rfl)
    | 1, 2 =>
      have s20 : ∑ u : (T2 L hL).Cell 2, ∑ v : (T2 L hL).Cell 0,
          ((T4 L hL).d 2)ᵀ ⟨⟨(1, 2), hab'⟩, (x', y')⟩
            ⟨Antidiag.mk 2 0 rfl, (u, v)⟩ * e₂₀ u v = 0 :=
        Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
          change tensorBlock (T2 L hL) (T2 L hL) 2 0 1 2 (u, v) (x', y') * _ = 0
          rw [tensorBlock_eq_zero _ _ (by omega) (by omega), Matrix.zero_apply, zero_mul]
      have s11 : ∑ u : (T2 L hL).Cell 1, ∑ v : (T2 L hL).Cell 1,
          ((T4 L hL).d 2)ᵀ ⟨⟨(1, 2), hab'⟩, (x', y')⟩
            ⟨Antidiag.mk 1 1 rfl, (u, v)⟩ * e₁₁ u v = 0 := by
        simp only [T4, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
          tensorBlock_succ_right, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
          zero_mul]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h11R x' y'
      have s02 : ∑ u : (T2 L hL).Cell 0, ∑ v : (T2 L hL).Cell 2,
          ((T4 L hL).d 2)ᵀ ⟨⟨(1, 2), hab'⟩, (x', y')⟩
            ⟨Antidiag.mk 0 2 rfl, (u, v)⟩ * e₀₂ u v = 0 := by
        simp only [T4, Matrix.transpose_apply, tensor, Matrix.of_apply, Antidiag.mk,
          tensorBlock_succ_left, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact h02L x' y'
      exact (congrArg₂ (· + ·) s20 (congrArg₂ (· + ·) s11 s02)).trans (by simp; rfl)
    | 0, 0 | 0, 1 | 0, 2 | 0, _ + 3 | 1, 0 | 1, 1 | 1, _ + 3 | 2, 0 | 2, 2 | 2, _ + 3 | _ + 3, _ =>
      omega
  have houterL : ∀ {k : ℕ} {γ : Type} (α : (T2 L hL).Cell k → F2) (β : γ → F2),
      ((T2 L hL).d k)ᵀ *ᵥ α = 0 →
      ∀ x' y', ∑ u, (T2 L hL).d k u x' * (α u * β y') = 0 := by
    intro k γ α β hα x' y'
    calc ∑ u, (T2 L hL).d k u x' * (α u * β y')
        = (((T2 L hL).d k)ᵀ *ᵥ α) x' * β y' := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [hα, Pi.zero_apply, zero_mul]
  have houterR : ∀ {k : ℕ} {γ : Type} (α : γ → F2) (β : (T2 L hL).Cell k → F2),
      ((T2 L hL).d k)ᵀ *ᵥ β = 0 →
      ∀ x' y', ∑ v, (T2 L hL).d k v y' * (α x' * β v) = 0 := by
    intro k γ α β hβ x' y'
    calc ∑ v, (T2 L hL).d k v y' * (α x' * β v)
        = α x' * (((T2 L hL).d k)ᵀ *ᵥ β) y' := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = 0 := by rw [hβ, Pi.zero_apply, mul_zero]
  fin_cases m
  · dsimp only [t4Cocycle]
    exact hof2_cocycle _ _ _
      (fun x' y' => houterR _ _ (t2Co0_cocycle L hL) x' y')
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
  · dsimp only [t4Cocycle]
    exact hof2_cocycle _ _ _
      (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun x' y' => houterL _ _ (t2Co0_cocycle L hL) x' y')
  · dsimp only [t4Cocycle]
    exact hof2_cocycle _ _ _
      (fun _ _ => by simp)
      (fun x' y' => houterL _ _ (t2CoH_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun x' y' => houterR _ _ (t2CoH_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun _ _ => by simp)
  · dsimp only [t4Cocycle]
    exact hof2_cocycle _ _ _
      (fun _ _ => by simp)
      (fun x' y' => houterL _ _ (t2CoH_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun x' y' => houterR _ _ (t2CoV_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun _ _ => by simp)
  · dsimp only [t4Cocycle]
    exact hof2_cocycle _ _ _
      (fun _ _ => by simp)
      (fun x' y' => houterL _ _ (t2CoV_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun x' y' => houterR _ _ (t2CoH_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun _ _ => by simp)
  · dsimp only [t4Cocycle]
    exact hof2_cocycle _ _ _
      (fun _ _ => by simp)
      (fun x' y' => houterL _ _ (t2CoV_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun x' y' => houterR _ _ (t2CoV_cocycle L hL ⟨0, by omega⟩) x' y')
      (fun _ _ => by simp)

/-- The `6` dual basis `2`-cycles of `T4 L hL`, each of weight `L ^ 2`. -/
private def t2CycH : (T2 L hL).Cell 1 → F2 :=
  ofBlocks1 (circleComplex L hL) (circleComplex L hL)
    (Matrix.of fun _ (j : Fin L) => if j = ⟨0, by omega⟩ then 1 else 0) 0

private def t2CycV : (T2 L hL).Cell 1 → F2 :=
  ofBlocks1 (circleComplex L hL) (circleComplex L hL)
    0 (Matrix.of fun (i : Fin L) _ => if i = ⟨0, by omega⟩ then 1 else 0)

private def t2Cyc2 : (T2 L hL).Cell 2 → F2 := fun _ => 1

private noncomputable def t2Pt0 : (T2 L hL).Cell 0 → F2 :=
  open Classical in
  fun c => if c = ⟨Antidiag.mk 0 0 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ then 1 else 0

private theorem t2CycH_cycle : (T2 L hL).d 0 *ᵥ t2CycH L hL = 0 := by
  rw [tensor_d0_mulVec_eq_zero_iff]
  ext u v
  have h01 : block01 (circleComplex L hL) (circleComplex L hL) (t2CycH L hL) = 0 := rfl
  rw [h01, Matrix.zero_mul, Matrix.zero_apply]
  simp only [Matrix.mul_apply, block10, t2CycH, Matrix.of_apply]
  let v' : Fin L := v
  change (∑ j : Fin L, ringRepCheck L hL u j * (if v' = ⟨0, by omega⟩ then (1 : F2) else 0)) = 0
  split_ifs
  · simpa only [mul_one] using ringRepCheck_row_sum L hL u
  · simp

private theorem t2CycV_cycle : (T2 L hL).d 0 *ᵥ t2CycV L hL = 0 := by
  rw [tensor_d0_mulVec_eq_zero_iff]
  ext u v
  have h10 : block10 (circleComplex L hL) (circleComplex L hL) (t2CycV L hL) = 0 := rfl
  rw [h10, Matrix.mul_zero, Matrix.zero_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, block01, t2CycV, Matrix.of_apply]
  let u' : Fin L := u
  change (0 : F2) =
    ∑ j : Fin L, (if u' = ⟨0, by omega⟩ then (1 : F2) else 0) * ringRepCheck L hL v j
  split_ifs
  · simpa only [one_mul] using (ringRepCheck_row_sum L hL v).symm
  · simp

private theorem t2Cyc2_cycle : (T2 L hL).d 1 *ᵥ t2Cyc2 L hL = 0 := by
  funext ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩
  have h := Finset.mem_antidiagonal.1 hab
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (cell2Equiv (circleComplex L hL) (circleComplex L hL)).symm,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr,
    Fintype.sum_prod_type]
  have h20 : ∑ x : (circleComplex L hL).Cell 2, ∑ y : (circleComplex L hL).Cell 0,
      (T2 L hL).d 1 ⟨⟨(a, b), hab⟩, (u, v)⟩ ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ *
        t2Cyc2 L hL ⟨Antidiag.mk 2 0 rfl, (x, y)⟩ = 0 :=
    Finset.sum_eq_zero fun x _ => Empty.elim x
  have h02 : ∑ x : (circleComplex L hL).Cell 0, ∑ y : (circleComplex L hL).Cell 2,
      (T2 L hL).d 1 ⟨⟨(a, b), hab⟩, (u, v)⟩ ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ *
        t2Cyc2 L hL ⟨Antidiag.mk 0 2 rfl, (x, y)⟩ = 0 :=
    Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun y _ => Empty.elim y
  have hmid :
      (∑ x : (circleComplex L hL).Cell 1, ∑ y : (circleComplex L hL).Cell 1,
        (T2 L hL).d 1 ⟨⟨(a, b), hab⟩, (u, v)⟩ ⟨Antidiag.mk 1 1 rfl, (x, y)⟩ *
          t2Cyc2 L hL ⟨Antidiag.mk 1 1 rfl, (x, y)⟩) = 0 := by
    match a, b with
    | 1, 0 =>
      simp only [T2, t2Cyc2, mul_one, tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_right,
        Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact ringRepCheck_row_sum L hL v
    | 0, 1 =>
      simp only [T2, t2Cyc2, mul_one, tensor, Matrix.of_apply, Antidiag.mk, tensorBlock_succ_left,
        Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact ringRepCheck_row_sum L hL u
    | 0, 0 => omega | 0, _ + 2 => omega | 1, _ + 1 => omega | _ + 2, _ => omega
  exact (congrArg₂ (· + ·) h20 (congrArg₂ (· + ·) hmid h02)).trans (by simp; rfl)

private noncomputable def t4Cycle (m : Fin 6) : (T4 L hL).Cell 2 → F2 :=
  let c2 := t2Cyc2 L hL
  let p0 := t2Pt0 L hL
  let cH := t2CycH L hL
  let cV := t2CycV L hL
  match m with
  | 0 => ofBlocks2 (T2 L hL) (T2 L hL) (Matrix.of fun u v => c2 u * p0 v) 0 0
  | 1 => ofBlocks2 (T2 L hL) (T2 L hL) 0 0 (Matrix.of fun u v => p0 u * c2 v)
  | 2 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cH u * cH v) 0
  | 3 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cH u * cV v) 0
  | 4 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cV u * cH v) 0
  | 5 => ofBlocks2 (T2 L hL) (T2 L hL) 0 (Matrix.of fun u v => cV u * cV v) 0

private theorem t4Cycle_isCycle (m : Fin 6) : (T4 L hL).d 1 *ᵥ t4Cycle L hL m = 0 := by
  have h00 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (A : Matrix α β F2) (u : β → F2) (v : γ → F2),
      A *ᵥ u = 0 → A * (Matrix.of fun i j => u i * v j) = 0 := by
    intro α β γ _ _ _ A u v hu
    ext a c
    calc (A * Matrix.of fun i j => u i * v j) a c
        = (A *ᵥ u) a * v c := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
      _ = 0 := by rw [hu, Pi.zero_apply, zero_mul]
  have h00R : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (B : Matrix γ β F2) (u : α → F2) (v : β → F2),
      B *ᵥ v = 0 → (Matrix.of fun i j => u i * v j) * Bᵀ = 0 := by
    intro α β γ _ _ _ B u v hv
    ext a c
    calc ((Matrix.of fun i j => u i * v j) * Bᵀ) a c
        = u a * (B *ᵥ v) c := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec,
            dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hv, Pi.zero_apply, mul_zero]
  rw [t4_d1_mulVec_eq_zero_iff]
  fin_cases m
  · constructor
    · change (T2 L hL).d 1 * Matrix.of (fun u v => t2Cyc2 L hL u * t2Pt0 L hL v) =
        0 * ((T2 L hL).d 0)ᵀ
      rw [Matrix.zero_mul]
      exact h00 _ _ _ (t2Cyc2_cycle L hL)
    · change (T2 L hL).d 0 * 0 = 0 * ((T2 L hL).d 1)ᵀ
      simp
  · constructor
    · change (T2 L hL).d 1 * 0 = 0 * ((T2 L hL).d 0)ᵀ
      simp
    · change (T2 L hL).d 0 * 0 =
        Matrix.of (fun u v => t2Pt0 L hL u * t2Cyc2 L hL v) * ((T2 L hL).d 1)ᵀ
      rw [Matrix.mul_zero]
      exact (h00R _ _ _ (t2Cyc2_cycle L hL)).symm
  · exact ⟨by
        change (T2 L hL).d 1 * 0 =
          Matrix.of (fun u v => t2CycH L hL u * t2CycH L hL v) * ((T2 L hL).d 0)ᵀ
        rw [Matrix.mul_zero]; exact (h00R _ _ _ (t2CycH_cycle L hL)).symm,
      by
        change (T2 L hL).d 0 * Matrix.of (fun u v => t2CycH L hL u * t2CycH L hL v) =
          0 * ((T2 L hL).d 1)ᵀ
        rw [Matrix.zero_mul]; exact h00 _ _ _ (t2CycH_cycle L hL)⟩
  · exact ⟨by
        change (T2 L hL).d 1 * 0 =
          Matrix.of (fun u v => t2CycH L hL u * t2CycV L hL v) * ((T2 L hL).d 0)ᵀ
        rw [Matrix.mul_zero]; exact (h00R _ _ _ (t2CycV_cycle L hL)).symm,
      by
        change (T2 L hL).d 0 * Matrix.of (fun u v => t2CycH L hL u * t2CycV L hL v) =
          0 * ((T2 L hL).d 1)ᵀ
        rw [Matrix.zero_mul]; exact h00 _ _ _ (t2CycH_cycle L hL)⟩
  · exact ⟨by
        change (T2 L hL).d 1 * 0 =
          Matrix.of (fun u v => t2CycV L hL u * t2CycH L hL v) * ((T2 L hL).d 0)ᵀ
        rw [Matrix.mul_zero]; exact (h00R _ _ _ (t2CycH_cycle L hL)).symm,
      by
        change (T2 L hL).d 0 * Matrix.of (fun u v => t2CycV L hL u * t2CycH L hL v) =
          0 * ((T2 L hL).d 1)ᵀ
        rw [Matrix.zero_mul]; exact h00 _ _ _ (t2CycV_cycle L hL)⟩
  · exact ⟨by
        change (T2 L hL).d 1 * 0 =
          Matrix.of (fun u v => t2CycV L hL u * t2CycV L hL v) * ((T2 L hL).d 0)ᵀ
        rw [Matrix.mul_zero]; exact (h00R _ _ _ (t2CycV_cycle L hL)).symm,
      by
        change (T2 L hL).d 0 * Matrix.of (fun u v => t2CycV L hL u * t2CycV L hL v) =
          0 * ((T2 L hL).d 1)ᵀ
        rw [Matrix.zero_mul]; exact h00 _ _ _ (t2CycV_cycle L hL)⟩

/-- Helper for dot products of `ofBlocks2` vectors on `T4 L hL`. -/
private theorem dotProduct_ofBlocks2 (A B : BasedComplex)
    (e₂₀ f₂₀ : Matrix (A.Cell 2) (B.Cell 0) F2)
    (e₁₁ f₁₁ : Matrix (A.Cell 1) (B.Cell 1) F2)
    (e₀₂ f₀₂ : Matrix (A.Cell 0) (B.Cell 2) F2) :
    ofBlocks2 A B e₂₀ e₁₁ e₀₂ ⬝ᵥ ofBlocks2 A B f₂₀ f₁₁ f₀₂ =
      (∑ u, ∑ v, e₂₀ u v * f₂₀ u v) +
      (∑ u, ∑ v, e₁₁ u v * f₁₁ u v) +
      (∑ u, ∑ v, e₀₂ u v * f₀₂ u v) := by
  rw [dotProduct, ← Equiv.sum_comp (cell2Equiv A B).symm, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [cell2Equiv_symm_inl, cell2Equiv_symm_inr_inl, cell2Equiv_symm_inr_inr,
    ofBlocks2_20, ofBlocks2_11, ofBlocks2_02]
  abel

private theorem dotProduct_outer {α β : Type*} [Fintype α] [Fintype β]
    (a₁ a₂ : α → F2) (b₁ b₂ : β → F2) :
    ∑ u : α, ∑ v : β, (a₁ u * b₁ v) * (a₂ u * b₂ v) = (a₁ ⬝ᵥ a₂) * (b₁ ⬝ᵥ b₂) := by
  rw [dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Exact Kronecker duality `t4Cocycle i ⬝ᵥ t4Cycle j = δ_{i, j}` for all `L ≥ 2`. -/
private theorem t4Cocycle_dot_t4Cycle (i j : Fin 6) :
    t4Cocycle L hL i ⬝ᵥ t4Cycle L hL j = if i = j then 1 else 0 := by
  let z0 : Fin L := ⟨0, by omega⟩
  have hHH : t2CoH L hL z0 ⬝ᵥ t2CycH L hL = 1 := by
    rw [dotProduct, ← Equiv.sum_comp (cell1Equiv (circleComplex L hL) (circleComplex L hL)).symm,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr, t2CoH, t2CycH, ofBlocks1_10, ofBlocks1_01,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    change (∑ x : Fin L, ∑ y : Fin L,
      (if x = z0 then (1 : F2) else 0) * (if y = z0 then 1 else 0)) = 1
    simp
  have hHV : t2CoH L hL z0 ⬝ᵥ t2CycV L hL = 0 := by
    rw [dotProduct, ← Equiv.sum_comp (cell1Equiv (circleComplex L hL) (circleComplex L hL)).symm,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr, t2CoH, t2CycV, ofBlocks1_10, ofBlocks1_01,
      Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hVH : t2CoV L hL z0 ⬝ᵥ t2CycH L hL = 0 := by
    rw [dotProduct, ← Equiv.sum_comp (cell1Equiv (circleComplex L hL) (circleComplex L hL)).symm,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr, t2CoV, t2CycH, ofBlocks1_10, ofBlocks1_01,
      Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  have hVV : t2CoV L hL z0 ⬝ᵥ t2CycV L hL = 1 := by
    rw [dotProduct, ← Equiv.sum_comp (cell1Equiv (circleComplex L hL) (circleComplex L hL)).symm,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cell1Equiv_symm_inl, cell1Equiv_symm_inr, t2CoV, t2CycV, ofBlocks1_10, ofBlocks1_01,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    change (∑ x : Fin L, ∑ y : Fin L,
      (if y = z0 then (1 : F2) else 0) * (if x = z0 then 1 else 0)) = 1
    simp
  have h20 : t2Pt2 L hL ⬝ᵥ t2Cyc2 L hL = 1 := by
    simp only [dotProduct, t2Pt2, t2Cyc2, mul_one]
    rw [Finset.sum_eq_single ⟨Antidiag.mk 1 1 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩]
    · simp; rfl
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h00 : t2Co0 L hL ⬝ᵥ t2Pt0 L hL = 1 := by
    simp only [dotProduct, t2Co0, t2Pt0, one_mul]
    rw [Finset.sum_eq_single ⟨Antidiag.mk 0 0 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩]
    · simp; rfl
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  fin_cases i <;> fin_cases j <;>
    simp only [t4Cocycle, t4Cycle, dotProduct_ofBlocks2, Matrix.of_apply, Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, dotProduct_outer,
      hHH, hHV, hVH, hVV, h20, h00, z0, mul_one, mul_zero] <;>
    rfl

/-- Weight of `t4Cycle L hL 0` is `L ^ 2`. -/
private theorem hammingNorm_t4Cycle_zero : hammingNorm (t4Cycle L hL 0) = L ^ 2 := by
  rw [t4_hammingNorm_eq]
  have h11 : matrixWeight (t4Block11 L hL (t4Cycle L hL 0)) = 0 := by
    change matrixWeight (0 : Matrix ((T2 L hL).Cell 1) ((T2 L hL).Cell 1) F2) = 0
    simp [matrixWeight, hammingNorm]
  have h02 : matrixWeight (t4Block02 L hL (t4Cycle L hL 0)) = 0 := by
    change matrixWeight (0 : Matrix ((T2 L hL).Cell 0) ((T2 L hL).Cell 2) F2) = 0
    simp [matrixWeight, hammingNorm]
  rw [h11, h02, add_zero, add_zero]
  have h20 : matrixWeight (t4Block20 L hL (t4Cycle L hL 0)) = Fintype.card ((T2 L hL).Cell 2) := by
    classical
    change matrixWeight (Matrix.of fun u v => t2Cyc2 L hL u * t2Pt0 L hL v) =
      Fintype.card ((T2 L hL).Cell 2)
    simp only [matrixWeight, hammingNorm, Finset.card_filter, Fintype.sum_prod_type,
      Matrix.of_apply, t2Cyc2, one_mul, t2Pt0, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not]
    have hone : ∀ _u : (T2 L hL).Cell 2,
        (∑ v : (T2 L hL).Cell 0,
          if v = ⟨Antidiag.mk 0 0 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ then (1 : ℕ) else 0) =
        1 := by
      intro _
      rw [Finset.sum_eq_single ⟨Antidiag.mk 0 0 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩]
      · simp; rfl
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum : (∑ _u : (T2 L hL).Cell 2, ∑ v : (T2 L hL).Cell 0,
        if v = ⟨Antidiag.mk 0 0 rfl, (⟨0, by omega⟩, ⟨0, by omega⟩)⟩ then (1 : ℕ) else 0) =
        Fintype.card ((T2 L hL).Cell 2) := by
      rw [Finset.sum_congr rfl fun u _ => hone u, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_univ]
    exact hsum
  rw [h20]
  have hcard : Fintype.card ((T2 L hL).Cell 2) = Fintype.card ((toric2D L hL).Cell 2) :=
    Fintype.card_congr ((toric2DEquiv L hL).symm.equiv 2)
  rw [hcard, card_cell_toricComplex]
  simp

/-- Every `2`-cycle of `T4 L hL` of weight `< L ^ 2` pairs to `0` with all `6` basis cocycles. -/
private theorem t4Cocycle_dot_eq_zero_of_lt (z : (T4 L hL).Cell 2 → F2)
    (hz : (T4 L hL).d 1 *ᵥ z = 0) (hwt : hammingNorm z < L ^ 2) (m : Fin 6) :
    t4Cocycle L hL m ⬝ᵥ z = 0 := by
  obtain ⟨heq1, heq2⟩ := (t4_d1_mulVec_eq_zero_iff L hL z).1 hz
  have hwt' := hwt
  rw [t4_hammingNorm_eq] at hwt'
  set z20 := t4Block20 L hL z
  set z11 := t4Block11 L hL z
  set z02 := t4Block02 L hL z
  have hz_eq : z = ofBlocks2 (T2 L hL) (T2 L hL) z20 z11 z02 := by
    funext ⟨⟨⟨a, b⟩, hab⟩, p⟩
    have := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 2, 0 => rfl | 1, 1 => rfl | 0, 2 => rfl
    | 0, 0 => omega | 0, 1 => omega | 0, _ + 3 => omega
    | 1, 0 => omega | 1, _ + 2 => omega | 2, _ + 1 => omega | _ + 3, _ => omega
  have hT2_exact : IsExactBelow ((T2 L hL).d 0) ((T2 L hL).d 1) L := by
    have h := isExactBelow_tensor_ofMatrix
      (ringRepCheck_ker_lt_eq_zero L hL) (ringRepCheck_ker_lt_eq_zero L hL)
    rw [min_self] at h
    exact h
  have h11_vanish : ∀ (α : (T2 L hL).Cell 1 → F2) (β : Fin L → (T2 L hL).Cell 1 → F2),
      ((T2 L hL).d 1)ᵀ *ᵥ α = 0 →
      (∀ k, ((T2 L hL).d 1)ᵀ *ᵥ β k = 0) →
      (∀ k, ∃ g, β k + β ⟨0, by omega⟩ = ((T2 L hL).d 0)ᵀ *ᵥ g) →
      (∀ k₁ k₂ c, β k₁ c ≠ 0 → β k₂ c ≠ 0 → k₁ = k₂) →
      ∑ u, ∑ v, (α u * β ⟨0, by omega⟩ v) * z11 u v = 0 := by
    intro α β hα hβ hcoh hdisj
    have hinv : ∀ k : Fin L, α ⬝ᵥ (z11 *ᵥ β k) = α ⬝ᵥ (z11 *ᵥ β ⟨0, by omega⟩) := by
      intro k
      obtain ⟨g, hg⟩ := hcoh k
      have hdiff : α ⬝ᵥ (z11 *ᵥ β k) + α ⬝ᵥ (z11 *ᵥ β ⟨0, by omega⟩) = 0 := by
        rw [← dotProduct_add, ← Matrix.mulVec_add, hg, Matrix.mulVec_mulVec, ← heq1,
          ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.transpose_transpose ((T2 L hL).d 1),
          Matrix.vecMul_transpose, hα, zero_dotProduct]
      exact CharTwo.add_eq_zero.1 hdiff
    have hsum_wt : ∑ k : Fin L, hammingNorm (z11 *ᵥ β k) ≤ matrixWeight z11 := by
      have hrow_bound : ∀ k : Fin L, hammingNorm (z11 *ᵥ β k) ≤
          ∑ v ∈ Finset.univ.filter (fun v => β k v ≠ 0), hammingNorm (z11.col v) := by
        intro k
        have heq_vec : z11 *ᵥ β k =
            ∑ v ∈ Finset.univ.filter (fun v => β k v ≠ 0), z11.col v := by
          funext u
          rw [Matrix.mulVec, dotProduct, Finset.sum_apply, ← Finset.sum_filter_add_sum_filter_not
            Finset.univ (fun v => β k v ≠ 0)]
          have h0 : ∑ v ∈ Finset.univ.filter (fun v => ¬β k v ≠ 0), z11 u v * β k v = 0 :=
            Finset.sum_eq_zero fun v hv => by
              have : β k v = 0 := not_not.1 (Finset.mem_filter.1 hv).2
              simp [this]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun v hv => ?_
          have h1 : β k v = 1 := F2.eq_one_of_ne_zero (Finset.mem_filter.1 hv).2
          simp [h1, Matrix.col]
        rw [heq_vec]
        exact hammingNorm_sum_le _ _
      calc ∑ k : Fin L, hammingNorm (z11 *ᵥ β k)
          ≤ ∑ k : Fin L, ∑ v ∈ Finset.univ.filter (fun v => β k v ≠ 0), hammingNorm (z11.col v) :=
            Finset.sum_le_sum fun k _ => hrow_bound k
        _ = ∑ v ∈ Finset.univ.biUnion (fun k : Fin L => Finset.univ.filter (fun v => β k v ≠ 0)),
              hammingNorm (z11.col v) := by
            rw [Finset.sum_biUnion]
            intro k₁ _ k₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro v hv₁ hv₂
            exact hne (hdisj k₁ k₂ v (Finset.mem_filter.1 hv₁).2 (Finset.mem_filter.1 hv₂).2)
        _ ≤ ∑ v : (T2 L hL).Cell 1, hammingNorm (z11.col v) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = matrixWeight z11 := (matrixWeight_eq_sum_col_weights z11).symm
    have hex_k : ∃ k : Fin L, hammingNorm (z11 *ᵥ β k) < L := by
      by_contra hall
      push Not at hall
      have hge : L ^ 2 ≤ ∑ k : Fin L, hammingNorm (z11 *ᵥ β k) := by
        calc L ^ 2 = ∑ _k : Fin L, L := by rw [pow_two]; simp
          _ ≤ ∑ k : Fin L, hammingNorm (z11 *ᵥ β k) := Finset.sum_le_sum fun k _ => hall k
      omega
    obtain ⟨k, hk⟩ := hex_k
    have hker : (T2 L hL).d 0 *ᵥ (z11 *ᵥ β k) = 0 := by
      rw [Matrix.mulVec_mulVec, heq2, ← Matrix.mulVec_mulVec, hβ k, Matrix.mulVec_zero]
    obtain ⟨w, hw⟩ := hT2_exact (z11 *ᵥ β k) hker hk
    have hpair : α ⬝ᵥ (z11 *ᵥ β k) = 0 := by
      rw [← hw, dotProduct_mulVec, ← Matrix.transpose_transpose ((T2 L hL).d 1),
        Matrix.vecMul_transpose, hα, zero_dotProduct]
    have heq_sum : ∑ u, ∑ v, (α u * β ⟨0, by omega⟩ v) * z11 u v =
        α ⬝ᵥ (z11 *ᵥ β ⟨0, by omega⟩) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [heq_sum, ← hinv k, hpair]
  have hdisjH : ∀ k₁ k₂ c, t2CoH L hL k₁ c ≠ 0 → t2CoH L hL k₂ c ≠ 0 → k₁ = k₂ := by
    intro k₁ k₂ ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩ h1 h2
    have := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 =>
      let u' : Fin L := u
      change (if u' = k₁ then (1 : F2) else 0) ≠ 0 at h1
      change (if u' = k₂ then (1 : F2) else 0) ≠ 0 at h2
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
      exact h1.symm.trans h2
    | 0, 1 => exact absurd rfl h1
    | 0, 0 => omega | 0, _ + 2 => omega | 1, _ + 1 => omega | _ + 2, _ => omega
  have hdisjV : ∀ k₁ k₂ c, t2CoV L hL k₁ c ≠ 0 → t2CoV L hL k₂ c ≠ 0 → k₁ = k₂ := by
    intro k₁ k₂ ⟨⟨⟨a, b⟩, hab⟩, ⟨u, v⟩⟩ h1 h2
    have := Finset.mem_antidiagonal.1 hab
    match a, b with
    | 1, 0 => exact absurd rfl h1
    | 0, 1 =>
      let v' : Fin L := v
      change (if v' = k₁ then (1 : F2) else 0) ≠ 0 at h1
      change (if v' = k₂ then (1 : F2) else 0) ≠ 0 at h2
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
      exact h1.symm.trans h2
    | 0, 0 => omega | 0, _ + 2 => omega | 1, _ + 1 => omega | _ + 2, _ => omega
  rw [hz_eq]
  fin_cases m
  · simp only [t4Cocycle, dotProduct_ofBlocks2, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, Matrix.of_apply]
    set v := z20 *ᵥ t2Co0 L hL
    have hv_ker : (T2 L hL).d 1 *ᵥ v = 0 := by
      rw [Matrix.mulVec_mulVec, heq1, ← Matrix.mulVec_mulVec, t2Co0_cocycle, Matrix.mulVec_zero]
    have hv_wt : hammingNorm v ≤ matrixWeight z20 := by
      rw [matrixWeight_eq_sum_row_weights]
      have h1 : hammingNorm v = ∑ u, if v u ≠ 0 then 1 else 0 := by
        simp [hammingNorm, Finset.card_filter]
      rw [h1]
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with hu
      · have hrow : z20.row u ≠ 0 := by
          intro h0
          apply hu
          simp [v, Matrix.mulVec, dotProduct, show ∀ j, z20 u j = 0 from fun j => congrFun h0 j]
        exact Nat.pos_of_ne_zero (fun h0 => hrow (hammingNorm_eq_zero_iff.1 h0))
      · exact Nat.zero_le _
    have hv0 : v = 0 := ker_T2_d1_eq_zero_of_lt L hL v hv_ker (by omega)
    have hsum : ∑ u, ∑ y, (t2Pt2 L hL u * t2Co0 L hL y) * z20 u y = t2Pt2 L hL ⬝ᵥ v := by
      simp only [dotProduct, v, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hsum, hv0, dotProduct_zero]
  · simp only [t4Cocycle, dotProduct_ofBlocks2, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, Matrix.of_apply]
    set w := z02ᵀ *ᵥ t2Co0 L hL
    have hw_ker : (T2 L hL).d 1 *ᵥ w = 0 := by
      have htr := congrArg Matrix.transpose heq2
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at htr
      rw [Matrix.mulVec_mulVec, ← htr, ← Matrix.mulVec_mulVec, t2Co0_cocycle, Matrix.mulVec_zero]
    have hw_wt : hammingNorm w ≤ matrixWeight z02 := by
      rw [matrixWeight_eq_sum_col_weights]
      have h1 : hammingNorm w = ∑ y, if w y ≠ 0 then 1 else 0 := by
        simp [hammingNorm, Finset.card_filter]
      rw [h1]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with hy
      · have hcol : z02.col y ≠ 0 := by
          intro h0
          apply hy
          simp [w, Matrix.mulVec, dotProduct, show ∀ i, z02 i y = 0 from fun i => congrFun h0 i]
        exact Nat.pos_of_ne_zero (fun h0 => hcol (hammingNorm_eq_zero_iff.1 h0))
      · exact Nat.zero_le _
    have hw0 : w = 0 := ker_T2_d1_eq_zero_of_lt L hL w hw_ker (by omega)
    have hsum : ∑ u, ∑ y, (t2Co0 L hL u * t2Pt2 L hL y) * z02 u y = t2Pt2 L hL ⬝ᵥ w := by
      rw [Finset.sum_comm]
      simp only [dotProduct, w, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => by ring
    rw [hsum, hw0, dotProduct_zero]
  · simp only [t4Cocycle, dotProduct_ofBlocks2, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Matrix.of_apply]
    exact h11_vanish _ _ (t2CoH_cocycle L hL ⟨0, by omega⟩) (t2CoH_cocycle L hL)
      (t2CoH_cohomologous L hL) hdisjH
  · simp only [t4Cocycle, dotProduct_ofBlocks2, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Matrix.of_apply]
    exact h11_vanish _ _ (t2CoH_cocycle L hL ⟨0, by omega⟩) (t2CoV_cocycle L hL)
      (t2CoV_cohomologous L hL) hdisjV
  · simp only [t4Cocycle, dotProduct_ofBlocks2, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Matrix.of_apply]
    exact h11_vanish _ _ (t2CoV_cocycle L hL ⟨0, by omega⟩) (t2CoH_cocycle L hL)
      (t2CoH_cohomologous L hL) hdisjH
  · simp only [t4Cocycle, dotProduct_ofBlocks2, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, add_zero, Matrix.of_apply]
    exact h11_vanish _ _ (t2CoV_cocycle L hL ⟨0, by omega⟩) (t2CoV_cocycle L hL)
      (t2CoV_cohomologous L hL) hdisjV

/-- A `2`-cycle of `T4 L hL` lies in `im ((T4 L hL).d 2)` iff it pairs to `0` with all `6` basis
cocycles. -/
private theorem t4_mem_boundaries_iff (z : (T4 L hL).Cell 2 → F2) (hz : (T4 L hL).d 1 *ᵥ z = 0) :
    z ∈ (T4 L hL).boundaries 2 ↔ ∀ m : Fin 6, t4Cocycle L hL m ⬝ᵥ z = 0 := by
  let Φ : (T4 L hL).cycles 2 →ₗ[F2] (Fin 6 → F2) :=
    { toFun := fun v m => t4Cocycle L hL m ⬝ᵥ v.val
      map_add' := fun u v => funext fun m => dotProduct_add _ _ _
      map_smul' := fun r u => funext fun m => dotProduct_smul _ _ _ }
  let Bsub : Submodule F2 ((T4 L hL).cycles 2) :=
    ((T4 L hL).boundaries 2).comap ((T4 L hL).cycles 2).subtype
  have hle : Bsub ≤ LinearMap.ker Φ := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    funext m
    change t4Cocycle L hL m ⬝ᵥ v = 0
    have hv_eq : (T4 L hL).d 2 *ᵥ w = v := hw
    rw [← hv_eq, dotProduct_mulVec, ← Matrix.transpose_transpose ((T4 L hL).d 2),
      Matrix.vecMul_transpose, t4Cocycle_isCocycle, zero_dotProduct]
  have hsurj : Function.Surjective Φ := by
    intro y
    refine ⟨⟨∑ j : Fin 6, y j • t4Cycle L hL j,
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (t4Cycle_isCycle L hL j)⟩, ?_⟩
    funext m
    change t4Cocycle L hL m ⬝ᵥ ∑ j : Fin 6, y j • t4Cycle L hL j = y m
    rw [dotProduct_sum]
    simp only [dotProduct_smul, smul_eq_mul, t4Cocycle_dot_t4Cycle, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hker_dim : Module.finrank F2 (LinearMap.ker Φ) + 6 =
      Module.finrank F2 ((T4 L hL).cycles 2) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at h1
    omega
  have hbetti : (T4 L hL).betti 2 = 6 := by
    have heq : (T4 L hL).betti 2 = (toric4D L hL).betti 2 := by
      have h1 : (T4 L hL).betti 2 + ((T4 L hL).d 1).rank + ((T4 L hL).d 2).rank =
          Fintype.card ((T4 L hL).Cell 2) := (T4 L hL).betti_succ_add_ranks 1
      have h2 : (toric4D L hL).betti 2 + ((toric4D L hL).d 1).rank + ((toric4D L hL).d 2).rank =
          Fintype.card ((toric4D L hL).Cell 2) := (toric4D L hL).betti_succ_add_ranks 1
      have hcard : Fintype.card ((T4 L hL).Cell 2) = Fintype.card ((toric4D L hL).Cell 2) :=
        Fintype.card_congr ((toric4DEquiv L hL).symm.equiv 2)
      have hrk : ∀ k, ((T4 L hL).d k).rank = ((toric4D L hL).d k).rank := by
        intro k
        change ((homProd4 (ringRepCheck L hL) (ringRepCheck L hL)
          (ringRepCheck L hL) (ringRepCheck L hL)).d k).rank = _
        rw [(toric4DEquiv L hL).symm.map_d k]
        exact Matrix.rank_submatrix _ _ _
      rw [hrk 1, hrk 2, hcard] at h1
      omega
    rw [heq, betti_toricComplex]
    rfl
  have hB_dim : Module.finrank F2 Bsub = ((T4 L hL).d 2).rank := by
    have hmap : Bsub.map ((T4 L hL).cycles 2).subtype = (T4 L hL).boundaries 2 :=
      Submodule.map_comap_eq_self
        (by rw [Submodule.range_subtype]; exact (T4 L hL).boundaries_le_cycles 2)
    rw [← Submodule.finrank_map_subtype_eq, hmap, finrank_boundaries]
  have hbar := (T4 L hL).betti_add_rank 2
  rw [hbetti] at hbar
  have heq_sub : Bsub = LinearMap.ker Φ :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem_iff : (⟨z, hz⟩ : (T4 L hL).cycles 2) ∈ Bsub ↔
      (⟨z, hz⟩ : (T4 L hL).cycles 2) ∈ LinearMap.ker Φ := by
    rw [heq_sub]
  simpa [Bsub, Φ, funext_iff] using hmem_iff

/-- `Z`-distance lower bound `L ^ 2` for `(T4 L hL).css 1`. -/
private theorem zDistGE_T4 : ((T4 L hL).css 1).ZDistGE (L ^ 2) := by
  rw [css, CSSCode.zDistGE_ofCheck_iff]
  intro z hz hwt
  have hmem : z ∈ (T4 L hL).boundaries 2 :=
    (t4_mem_boundaries_iff L hL z hz).2 (t4Cocycle_dot_eq_zero_of_lt L hL z hz hwt)
  obtain ⟨e, he⟩ := hmem
  rw [LinearCode.mem_ofGenerator]
  refine ⟨e, ?_⟩
  funext i
  simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using congrFun he i

/-- Exact `Z`-distance `L ^ 2` for `(T4 L hL).css 1`. -/
private theorem zDistance_T4 : ((T4 L hL).css 1).zDistance = L ^ 2 := by
  refine le_antisymm ?_ (CSSCode.le_zDistance_iff.2 (zDistGE_T4 L hL))
  have hmem : t4Cycle L hL 0 ∈ ((T4 L hL).css 1).C_X.dual := by
    rw [css, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact t4Cycle_isCycle L hL 0
  have hnot : t4Cycle L hL 0 ∉ ((T4 L hL).css 1).C_Z := by
    intro hC
    rw [css, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator] at hC
    obtain ⟨e, he⟩ := hC
    have hbd : t4Cycle L hL 0 ∈ (T4 L hL).boundaries 2 := ⟨e, funext fun i => by
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using congrFun he i⟩
    have h0 := (t4_mem_boundaries_iff L hL _ (t4Cycle_isCycle L hL 0)).1 hbd 0
    rw [t4Cocycle_dot_t4Cycle] at h0
    simp at h0
  have hle := CSSCode.zDistance_le hmem hnot
  rw [hammingNorm_t4Cycle_zero L hL] at hle
  simpa [Nat.cast_pow] using hle

/-- Self-duality of `toric4D L hL` (`(toric4D L hL).dual 4 ≃ toric4D L hL`), swapping `X` and `Z`
sectors at degree `2`. -/
private def circleDualEquiv :
    BasisEquiv ((circleComplex L hL).dual 1) (circleComplex L hL) :=
  (dualOfMatrix (ringRepCheck L hL)).trans
    (by
      have h : (ringRepCheck L hL)ᵀ =
          (ringRepCheck L hL).submatrix (finRotate L).symm (Equiv.refl _) :=
        ringRepCheck_transpose_eq_submatrix L hL
      exact h ▸ BasisEquiv.ofMatrixSubmatrix (ringRepCheck L hL) (finRotate L).symm (Equiv.refl _))

/-- `((C.dual 4).css 1).ZDistGE d ↔ (C.css 1).XDistGE d`. -/
private theorem zDistGE_dual4_iff_xDistGE (C : BasedComplex) (d : ℕ) :
    ((C.dual 4).css 1).ZDistGE d ↔ (C.css 1).XDistGE d := by
  let e1 : (C.dual 4).Cell 1 ≃ C.Cell 3 := DualCell.equiv 4 C (by omega)
  let e2 : (C.dual 4).Cell 2 ≃ C.Cell 2 := DualCell.equiv 4 C (by omega)
  let e3 : (C.dual 4).Cell 3 ≃ C.Cell 1 := DualCell.equiv 4 C (by omega)
  have hd1 : (C.dual 4).d 1 = (C.d 2)ᵀ.submatrix e1 e2 := by ext r c; rfl
  have hd2 : (C.dual 4).d 2 = (C.d 1)ᵀ.submatrix e2 e3 := by ext r c; rfl
  have hcast : ∀ {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (v : β → F2),
      hammingNorm (v ∘ e) = hammingNorm v := by
    intro α β _ _ e v
    simp only [hammingNorm]
    refine Finset.card_bij (fun i _ => e i) (fun i hi => by simpa using hi)
      (fun _ _ _ _ h => e.injective h)
      (fun j hj => ⟨e.symm j, by simpa using hj, e.apply_symm_apply j⟩)
  rw [css, css, CSSCode.zDistGE_ofCheck_iff, CSSCode.xDistGE_ofCheck_iff]
  constructor
  · intro h x hx hwt
    have hx' : (C.dual 4).d 1 *ᵥ (x ∘ e2) = 0 := by
      funext i
      rw [hd1, Matrix.mulVec, dotProduct]
      have := Equiv.sum_comp e2 (fun j => (C.d 2)ᵀ (e1 i) j * x j)
      simpa [Matrix.submatrix_apply, Matrix.mulVec, dotProduct, e1, e2] using
        this.trans (congrFun hx (e1 i))
    have hmem := h (x ∘ e2) hx' (by rwa [hcast])
    rw [LinearCode.mem_ofGenerator] at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c ∘ e3.symm, ?_⟩
    funext j
    have hcj := congrFun hc (e2.symm j)
    dsimp only [Function.comp_apply] at hcj
    rw [e2.apply_symm_apply] at hcj
    rw [Matrix.vecMul, dotProduct, hd2] at hcj
    have := Equiv.sum_comp e3 (fun r => c (e3.symm r) * C.d 1 r j)
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply] using
      this.symm.trans hcj
  · intro h z hz hwt
    have hz' : (C.d 2)ᵀ *ᵥ (z ∘ e2.symm) = 0 := by
      funext i
      have hi := congrFun hz (e1.symm i)
      rw [hd1, Matrix.mulVec, dotProduct] at hi
      have := Equiv.sum_comp e2 (fun j => (C.d 2)ᵀ i j * z (e2.symm j))
      simpa [Matrix.submatrix_apply, Matrix.mulVec, dotProduct, e1, e2] using this.symm.trans hi
    have hmem := h (z ∘ e2.symm) hz' (by rwa [hcast])
    rw [LinearCode.mem_ofGenerator] at hmem ⊢
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c ∘ e3, ?_⟩
    funext j
    rw [Matrix.vecMul, dotProduct, hd2]
    have hcj := congrFun hc (e2 j)
    dsimp only [Function.comp_apply] at hcj
    rw [e2.symm_apply_apply] at hcj
    have := Equiv.sum_comp e3 (fun r => c r * C.d 1 r (e2 j))
    simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply] using
      this.trans hcj

/-- The 4D toric code `(toric4D L hL).css 1` has `Z`-distance at least `L ^ 2`. -/
theorem zDistGE_toric4D_css : ((toric4D L hL).css 1).ZDistGE (L ^ 2) :=
  ((toric4DEquiv L hL).zDistGE_css_iff 1 (L ^ 2)).2 (zDistGE_T4 L hL)

/-- The 4D toric code `(toric4D L hL).css 1` has `X`-distance at least `L ^ 2`. -/
theorem xDistGE_toric4D_css : ((toric4D L hL).css 1).XDistGE (L ^ 2) := by
  rw [← zDistGE_dual4_iff_xDistGE]
  let hself : BasisEquiv ((toric4D L hL).dual 4) (T4 L hL) :=
    ((toric4DEquiv L hL).dual 4).trans
      ((dualHomProd4 (ringRepCheck L hL) (ringRepCheck L hL)
          (ringRepCheck L hL) (ringRepCheck L hL)).trans
        (BasisEquiv.tensor
          (BasisEquiv.tensor
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL))
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL)))
          (BasisEquiv.tensor
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL))
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL)))))
  exact (hself.zDistGE_css_iff 1 (L ^ 2)).2 (zDistGE_T4 L hL)

/-- Exact `Z`-distance of the 4D toric code: `((toric4D L hL).css 1).zDistance = L ^ 2`. -/
theorem zDistance_toric4D_css : ((toric4D L hL).css 1).zDistance = L ^ 2 := by
  have hiff : ∀ d, ((toric4D L hL).css 1).ZDistGE d ↔ ((T4 L hL).css 1).ZDistGE d :=
    fun d => (toric4DEquiv L hL).zDistGE_css_iff 1 d
  refine le_antisymm ?_ (CSSCode.le_zDistance_iff.2 (zDistGE_toric4D_css L hL))
  by_contra hlt
  push Not at hlt
  have hge : ((L ^ 2 + 1 : ℕ) : ℕ∞) ≤ ((toric4D L hL).css 1).zDistance := by
    cases hd : ((toric4D L hL).css 1).zDistance with
    | top => exact le_top
    | coe m =>
      rw [hd, ← Nat.cast_pow] at hlt
      exact ENat.natCast_le_natCast.2 (by have := ENat.natCast_lt_natCast.1 hlt; omega)
  have hT4 := (hiff (L ^ 2 + 1)).1 (CSSCode.le_zDistance_iff.1 hge)
  have hle := CSSCode.le_zDistance_iff.2 hT4
  rw [zDistance_T4 L hL, ← Nat.cast_pow] at hle
  have := ENat.natCast_le_natCast.1 hle
  omega

/-- Exact `X`-distance of the 4D toric code: `((toric4D L hL).css 1).xDistance = L ^ 2`. -/
theorem xDistance_toric4D_css : ((toric4D L hL).css 1).xDistance = L ^ 2 := by
  let hself : BasisEquiv ((toric4D L hL).dual 4) (T4 L hL) :=
    ((toric4DEquiv L hL).dual 4).trans
      ((dualHomProd4 (ringRepCheck L hL) (ringRepCheck L hL)
          (ringRepCheck L hL) (ringRepCheck L hL)).trans
        (BasisEquiv.tensor
          (BasisEquiv.tensor
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL))
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL)))
          (BasisEquiv.tensor
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL))
            ((dualOfMatrix (ringRepCheck L hL)).symm.trans (circleDualEquiv L hL)))))
  have hiff : ∀ d, ((toric4D L hL).css 1).XDistGE d ↔ ((T4 L hL).css 1).ZDistGE d :=
    fun d => (zDistGE_dual4_iff_xDistGE (toric4D L hL) d).symm.trans (hself.zDistGE_css_iff 1 d)
  refine le_antisymm ?_ (CSSCode.le_xDistance_iff.2 (xDistGE_toric4D_css L hL))
  by_contra hlt
  push Not at hlt
  have hge : ((L ^ 2 + 1 : ℕ) : ℕ∞) ≤ ((toric4D L hL).css 1).xDistance := by
    cases hd : ((toric4D L hL).css 1).xDistance with
    | top => exact le_top
    | coe m =>
      rw [hd, ← Nat.cast_pow] at hlt
      exact ENat.natCast_le_natCast.2 (by have := ENat.natCast_lt_natCast.1 hlt; omega)
  have hT4 := (hiff (L ^ 2 + 1)).1 (CSSCode.le_xDistance_iff.1 hge)
  have hle := CSSCode.le_zDistance_iff.2 hT4
  rw [zDistance_T4 L hL, ← Nat.cast_pow] at hle
  have := ENat.natCast_le_natCast.1 hle
  omega

/-- **Exact distance of the 4D toric code**:
`((toric4D L hL).css 1).toStabCode.distance = L ^ 2`. -/
theorem distance_toric4D_css : ((toric4D L hL).css 1).toStabCode.distance = L ^ 2 := by
  rw [CSSCode.distance_toStabCode, xDistance_toric4D_css L hL, zDistance_toric4D_css L hL, min_self]

/-- **Unconditional multi-round single-shot stability for `X` errors in the 4D toric code**:
with per-round data errors of weight `≤ we` and syndrome errors of weight `≤ wu` satisfying
`2 * wu < L` and `2 * ((2 * wu) ^ 3 / 4 + we) + 2 * ((2 * wu) ^ 3 / 4) < L ^ 2`, after any number
`T` of noisy rounds the residual `X` error is equivalent modulo `X`-stabilizers to an error of
weight at most `(2 * wu) ^ 3 / 4`. -/
theorem toric4D_singleShot_multiRound_bounded_X {we wu : ℕ}
    (e : ℕ → (toric4D L hL).Cell 2 → F2) (u : ℕ → (toric4D L hL).Cell 3 → F2)
    (he : ∀ τ, hammingNorm (e τ) ≤ we) (hu : ∀ τ, hammingNorm (u τ) ≤ wu)
    (huL : 2 * wu < L)
    (hwd : 2 * ((2 * wu) ^ 3 / 4 + we) + 2 * ((2 * wu) ^ 3 / 4) < L ^ 2) (T : ℕ) :
    ∃ r : (toric4D L hL).Cell 2 → F2, hammingNorm r ≤ (2 * wu) ^ 3 / 4 ∧
      singleShotMultiRound ((toric4D L hL).d 2)ᵀ ((toric4D L hL).d 3)ᵀ e u T + r ∈
        ((toric4D L hL).css 1).C_X :=
  CSSCode.singleShot_multiRound_bounded ((toric4D L hL).d 1) ((toric4D L hL).d 2)ᵀ
    (by rw [Matrix.transpose_transpose]; exact (toric4D L hL).sq 1)
    (xDistGE_toric4D_css L hL) (isMetacheck_toric4D_Z L hL) (isExactBelow_toric4D_Z L hL)
    (isSound_toric4D_Z L hL) (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
    e u he hu huL huL hwd T

/-- **Unconditional multi-round single-shot correctness with ideal final round for `X` errors in
the 4D toric code**. -/
theorem toric4D_singleShot_multiRound_idealFinal_correct_X {we wu : ℕ}
    (e : ℕ → (toric4D L hL).Cell 2 → F2) (u : ℕ → (toric4D L hL).Cell 3 → F2)
    (he : ∀ τ, hammingNorm (e τ) ≤ we) (hu : ∀ τ, hammingNorm (u τ) ≤ wu)
    (huL : 2 * wu < L)
    (hwd : 2 * ((2 * wu) ^ 3 / 4 + we) + 2 * ((2 * wu) ^ 3 / 4) < L ^ 2) (T : ℕ) :
    singleShotMultiRound ((toric4D L hL).d 2)ᵀ ((toric4D L hL).d 3)ᵀ e u T + e T +
        LinearCode.minWeightDecoder ((toric4D L hL).d 2)ᵀ
          (((toric4D L hL).d 2)ᵀ *ᵥ
            (singleShotMultiRound ((toric4D L hL).d 2)ᵀ ((toric4D L hL).d 3)ᵀ e u T + e T)) ∈
      ((toric4D L hL).css 1).C_X :=
  CSSCode.singleShot_multiRound_idealFinal_correct ((toric4D L hL).d 1) ((toric4D L hL).d 2)ᵀ
    (by rw [Matrix.transpose_transpose]; exact (toric4D L hL).sq 1)
    (xDistGE_toric4D_css L hL) (isMetacheck_toric4D_Z L hL) (isExactBelow_toric4D_Z L hL)
    (isSound_toric4D_Z L hL) (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
    e u he hu huL huL hwd T

/-- **Unconditional multi-round single-shot stability for `Z` errors in the 4D toric code**. -/
theorem toric4D_singleShot_multiRound_bounded_Z {we wu : ℕ}
    (e : ℕ → (toric4D L hL).Cell 2 → F2) (u : ℕ → (toric4D L hL).Cell 1 → F2)
    (he : ∀ τ, hammingNorm (e τ) ≤ we) (hu : ∀ τ, hammingNorm (u τ) ≤ wu)
    (huL : 2 * wu < L)
    (hwd : 2 * ((2 * wu) ^ 3 / 4 + we) + 2 * ((2 * wu) ^ 3 / 4) < L ^ 2) (T : ℕ) :
    ∃ r : (toric4D L hL).Cell 2 → F2, hammingNorm r ≤ (2 * wu) ^ 3 / 4 ∧
      singleShotMultiRound ((toric4D L hL).d 1) ((toric4D L hL).d 0) e u T + r ∈
        ((toric4D L hL).css 1).C_Z :=
  _root_.singleShot_multiRound_bounded
    (fun z hz => by
      rw [LinearCode.mem_ofGenerator] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, (toric4D L hL).sq 1, Matrix.zero_mulVec])
    ((CSSCode.zDistGE_ofCheck_iff ((toric4D L hL).d 1) ((toric4D L hL).d 2)ᵀ
      (by rw [Matrix.transpose_transpose]; exact (toric4D L hL).sq 1)).1
      (zDistGE_toric4D_css L hL))
    (isMetacheck_toric4D_X L hL) (isExactBelow_toric4D_X L hL) (isSound_toric4D_X L hL)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
    e u he hu huL huL hwd T

/-- **Unconditional multi-round single-shot correctness with ideal final round for `Z` errors in
the 4D toric code**. -/
theorem toric4D_singleShot_multiRound_idealFinal_correct_Z {we wu : ℕ}
    (e : ℕ → (toric4D L hL).Cell 2 → F2) (u : ℕ → (toric4D L hL).Cell 1 → F2)
    (he : ∀ τ, hammingNorm (e τ) ≤ we) (hu : ∀ τ, hammingNorm (u τ) ≤ wu)
    (huL : 2 * wu < L)
    (hwd : 2 * ((2 * wu) ^ 3 / 4 + we) + 2 * ((2 * wu) ^ 3 / 4) < L ^ 2) (T : ℕ) :
    singleShotMultiRound ((toric4D L hL).d 1) ((toric4D L hL).d 0) e u T + e T +
        LinearCode.minWeightDecoder ((toric4D L hL).d 1)
          (((toric4D L hL).d 1) *ᵥ
            (singleShotMultiRound ((toric4D L hL).d 1) ((toric4D L hL).d 0) e u T + e T)) ∈
      ((toric4D L hL).css 1).C_Z :=
  _root_.singleShot_multiRound_idealFinal_correct
    (fun z hz => by
      rw [LinearCode.mem_ofGenerator] at hz
      obtain ⟨c, rfl⟩ := hz
      rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec, (toric4D L hL).sq 1, Matrix.zero_mulVec])
    ((CSSCode.zDistGE_ofCheck_iff ((toric4D L hL).d 1) ((toric4D L hL).d 2)ᵀ
      (by rw [Matrix.transpose_transpose]; exact (toric4D L hL).sq 1)).1
      (zDistGE_toric4D_css L hL))
    (isMetacheck_toric4D_X L hL) (isExactBelow_toric4D_X L hL) (isSound_toric4D_X L hL)
    (fun _ _ hxy => Nat.div_le_div_right (Nat.pow_le_pow_left hxy 3))
    e u he hu huL huL hwd T

end Toric4DDistance

end Toric3D4D

end BasedComplex
