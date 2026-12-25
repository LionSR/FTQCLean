/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Singleton
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Rank-metric codes and Gabidulin codes

For a field extension `L / K`, the **rank weight** of `x ∈ L^n` is the dimension over `K` of the
span of its entries (`rankWeight`). Equivalently, it is the rank of the `m × n` matrix over `K`
obtained by expanding the entries in a basis of `L`. It is at most the Hamming weight
(`rankWeight_le_hammingNorm`) and subadditive (`rankWeight_add_le`). Hence every `L`-linear code
whose nonzero words have rank weight at least `d` satisfies the **rank Singleton bound**
`d + k ≤ n + 1` (`rank_singleton_bound`). Codes meeting it are *maximum rank distance* (MRD).

**Gabidulin codes** (Delsarte 1978; Gabidulin, *Theory of codes with maximum rank distance*,
Probl. Peredachi Inf. 21 (1985)). Let `K = 𝔽_q`, let `σ x = x ^ q` be the Frobenius of `L / K`,
and let `g₁, …, gₙ ∈ L` be linearly independent over `K`. The Gabidulin code `Gab_k(g)` consists
of the words `(f(g₁), …, f(gₙ))` for the *linearized polynomials* `f = ∑_{i < k} aᵢ σ^i` of
`q`-degree `< k` (`Gabidulin.code`).

* A nonzero linearized polynomial of `q`-degree `< k` is a `K`-linear map `L → L`. Its kernel is
  the root set of the ordinary polynomial `∑ aᵢ X^{q^i}`, of degree `≤ q^{k-1}`, so it has
  dimension `≤ k - 1` over `K` (`Gabidulin.finrank_ker_le`).
* The entries of the codeword span `f(span_K g)`, of dimension `n - dim(ker f ∩ span g) ≥
  n - k + 1` (`Gabidulin.le_rankWeight`).
* So for `k ≤ n` the code has dimension `k` (`Gabidulin.finrank_code`) and rank distance
  `n - k + 1`: it is MRD (`Gabidulin.isMRD`). Taking `g` a part of a basis gives MRD codes for
  every `1 ≤ k ≤ n ≤ [L : K]` (`Gabidulin.exists_mrd`).
-/

open Finset Module Polynomial

/-! ### Rank weight -/

section RankWeight

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- The rank weight of `x ∈ L^ι` over `K`: the dimension of the `K`-span of its entries. -/
noncomputable def rankWeight (x : ι → L) : ℕ := finrank K (Submodule.span K (Set.range x))

theorem rankWeight_zero : rankWeight K (0 : ι → L) = 0 := by
  have : Submodule.span K (Set.range (0 : ι → L)) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨i, rfl⟩
    rfl
  rw [rankWeight, this, finrank_bot]

theorem rankWeight_add_le [FiniteDimensional K L] (x y : ι → L) :
    rankWeight K (x + y) ≤ rankWeight K x + rankWeight K y := by
  unfold rankWeight
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rw [Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨i, rfl⟩)

theorem rankWeight_le_finrank [FiniteDimensional K L] (x : ι → L) :
    rankWeight K x ≤ finrank K L :=
  Submodule.finrank_le _

variable [Fintype ι]

/-- The rank weight is at most the Hamming weight. -/
theorem rankWeight_le_hammingNorm [DecidableEq L] (x : ι → L) : rankWeight K x ≤ hammingNorm x := by
  classical
  have h : Submodule.span K (Set.range x) =
      Submodule.span K ((univ.filter fun i => x i ≠ 0).image x : Set L) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨i, rfl⟩
      by_cases hi : x i = 0
      · rw [hi]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span (by simpa using ⟨i, hi, rfl⟩)
    · intro z hz
      simp only [coe_image, coe_filter, Set.mem_image] at hz
      obtain ⟨i, -, rfl⟩ := hz
      exact ⟨i, rfl⟩
  unfold rankWeight
  rw [h]
  exact (finrank_span_finset_le_card _).trans card_image_le

/-- A nonzero `L`-linear code contains a nonzero word of Hamming weight at most `n + 1 - k`. -/
theorem exists_hammingNorm_le [DecidableEq L] (C : LinearCode L ι) (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x + finrank L C ≤ Fintype.card ι + 1 := by
  have hk0 : finrank L C ≠ 0 := fun h => hC (Submodule.finrank_eq_zero.1 h)
  have hkn : finrank L C ≤ Fintype.card ι := by simpa using Submodule.finrank_le C
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (n := finrank L C - 1) (by simp; omega)
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := LinearCode.restrictTo C S)
    (by rw [LinearCode.finrank_coord, hS]; omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw := LinearCode.hammingNorm_le_card_sub (x := x.val) (S := S) fun i hi =>
    congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
  refine ⟨x.val, x.property, fun h => hx0 (Subtype.ext h), ?_⟩
  omega

/-- **The rank Singleton bound.** If every nonzero word of a nonzero `L`-linear code has rank
weight at least `d`, then `d + k ≤ n + 1`. -/
theorem rank_singleton_bound (C : LinearCode L ι) (hC : C ≠ ⊥) {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ rankWeight K x) : d + finrank L C ≤ Fintype.card ι + 1 := by
  classical
  obtain ⟨x, hx, hx0, hw⟩ := exists_hammingNorm_le C hC
  have := (hd x hx hx0).trans (rankWeight_le_hammingNorm x)
  omega

end RankWeight

/-! ### Gabidulin codes -/

namespace Gabidulin

variable {K L ι : Type*} [Field K] [Fintype K] [Field L] [Finite L] [Algebra K L]

variable (K L) in
/-- The Frobenius `x ↦ x ^ q` of `L / K`. -/
noncomputable def frob : L ≃ₐ[K] L := FiniteField.frobeniusAlgEquivOfAlgebraic K L

theorem frob_pow_apply (i : ℕ) (z : L) : (frob K L ^ i) z = z ^ (Fintype.card K ^ i) := by
  rw [AlgEquiv.coe_pow, frob, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]

/-- The linearized polynomial `∑_{i < k} aᵢ x^{q^i}`, as a `K`-linear map `L → L`. -/
noncomputable def linMap {k : ℕ} (a : Fin k → L) : L →ₗ[K] L :=
  ∑ i, a i • ((frob K L ^ (i : ℕ)).toLinearMap)

theorem linMap_apply {k : ℕ} (a : Fin k → L) (z : L) :
    linMap (K := K) a z = ∑ i, a i * z ^ (Fintype.card K ^ (i : ℕ)) := by
  simp [linMap, LinearMap.sum_apply, frob_pow_apply]

/-- The ordinary polynomial `∑_{i < k} aᵢ X^{q^i}`. -/
noncomputable def poly {k : ℕ} (a : Fin k → L) : L[X] :=
  ∑ i, C (a i) * X ^ (Fintype.card K ^ (i : ℕ))

omit [Field K] [Finite L] [Algebra K L] in
theorem eval_poly {k : ℕ} (a : Fin k → L) (z : L) :
    (poly (K := K) a).eval z = ∑ i, a i * z ^ (Fintype.card K ^ (i : ℕ)) := by
  simp [poly, eval_finsetSum]

omit [Finite L] [Algebra K L] in
theorem coeff_poly {k : ℕ} (a : Fin k → L) (j : Fin k) :
    (poly (K := K) a).coeff (Fintype.card K ^ (j : ℕ)) = a j := by
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have h : Fintype.card K ^ (j : ℕ) ≠ Fintype.card K ^ (i : ℕ) := fun h =>
      hij (Fin.ext (Nat.pow_right_injective hq h).symm)
    simp only [h, ↓reduceIte]
  · simp

omit [Finite L] [Algebra K L] in
theorem poly_ne_zero {k : ℕ} {a : Fin k → L} (ha : a ≠ 0) : poly (K := K) a ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  intro h
  have := coeff_poly (K := K) a j
  rw [h, coeff_zero] at this
  exact hj this.symm

omit [Finite L] [Algebra K L] in
theorem natDegree_poly_le {k : ℕ} (a : Fin k → L) :
    (poly (K := K) a).natDegree ≤ Fintype.card K ^ (k - 1) := by
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine (natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.pow_le_pow_right hq (by omega)

/-- **The kernel of a linearized polynomial.** A nonzero linearized polynomial of `q`-degree
`< k` has a kernel of dimension at most `k - 1` over `K`. -/
theorem finrank_ker_le {k : ℕ} {a : Fin k → L} (ha : a ≠ 0) :
    finrank K (LinearMap.ker (linMap (K := K) a)) ≤ k - 1 := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hP := poly_ne_zero (K := K) ha
  have hcard : Nat.card (LinearMap.ker (linMap (K := K) a)) ≤ Fintype.card K ^ (k - 1) := by
    have hinj : Function.Injective (fun z : LinearMap.ker (linMap (K := K) a) =>
        (⟨z.val, by
          rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_poly, ← linMap_apply]
          exact z.property⟩ : (poly (K := K) a).roots.toFinset)) :=
      fun z w h => by
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_poly_le a))
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card] at hcard
  exact (Nat.pow_le_pow_iff_right hq).1 hcard

/-- The encoder of the Gabidulin code: `a ↦ (f_a(g_j))_j`. -/
noncomputable def encode (g : ι → L) (k : ℕ) : (Fin k → L) →ₗ[L] (ι → L) where
  toFun a j := linMap (K := K) a (g j)
  map_add' a b := by
    funext j
    simp only [linMap_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    simp only [linMap_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      mul_assoc]

variable (K) in
/-- The **Gabidulin code** `Gab_k(g)`. -/
noncomputable def code (g : ι → L) (k : ℕ) : LinearCode L ι :=
  LinearMap.range (encode (K := K) g k)

theorem span_encode (g : ι → L) {k : ℕ} (a : Fin k → L) :
    Submodule.span K (Set.range (encode (K := K) g k a)) =
      (Submodule.span K (Set.range g)).map (linMap (K := K) a) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

variable [Fintype ι]

/-- **Rank weight of Gabidulin codewords.** For `g` linearly independent over `K`, every
nonzero message is encoded into a word of rank weight at least `n - k + 1`. -/
theorem le_rankWeight {g : ι → L} (hg : LinearIndependent K g) {k : ℕ} {a : Fin k → L}
    (ha : a ≠ 0) : Fintype.card ι + 1 ≤ rankWeight K (encode (K := K) g k a) + k := by
  set W := Submodule.span K (Set.range g)
  have hW : finrank K W = Fintype.card ι := finrank_span_eq_card hg
  set f := (linMap (K := K) a).domRestrict W
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = W.map (linMap (K := K) a) := by
    rw [LinearMap.range_domRestrict]
  have hker : finrank K (LinearMap.ker f) ≤ k - 1 := by
    let e : LinearMap.ker f →ₗ[K] LinearMap.ker (linMap (K := K) a) :=
      { toFun := fun z => ⟨z.val.val, by
          have := z.property
          rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at this
          exact this⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective e := fun z w h => by
      have h' : z.val.val = w.val.val :=
        congrArg (fun u : LinearMap.ker (linMap (K := K) a) => u.val) h
      exact Subtype.ext (Subtype.ext h')
    exact (LinearMap.finrank_le_finrank_of_injective (f := e) hinj).trans (finrank_ker_le ha)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact absurd (Subsingleton.elim a 0) ha
    · exact hk
  unfold rankWeight
  rw [span_encode, ← hrange]
  omega

theorem encode_injective {g : ι → L} (hg : LinearIndependent K g) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : Function.Injective (encode (K := K) g k) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  by_contra ha0
  have h := le_rankWeight hg ha0
  rw [LinearMap.mem_ker.1 ha, rankWeight_zero] at h
  omega

/-- The Gabidulin code has dimension `k` for `k ≤ n`. -/
theorem finrank_code {g : ι → L} (hg : LinearIndependent K g) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : finrank L (code K g k) = k := by
  rw [code, LinearMap.finrank_range_of_inj (encode_injective hg hk), Module.finrank_fin_fun]

/-- Every nonzero Gabidulin codeword has rank weight at least `n - k + 1`. -/
theorem le_rankWeight_of_mem {g : ι → L} (hg : LinearIndependent K g) {k : ℕ} {x : ι → L}
    (hx : x ∈ code K g k) (hx0 : x ≠ 0) : Fintype.card ι + 1 ≤ rankWeight K x + k := by
  obtain ⟨a, rfl⟩ := hx
  refine le_rankWeight hg fun ha => hx0 ?_
  rw [ha, map_zero]

/-- **Gabidulin codes are MRD.** For `1 ≤ k ≤ n` and `g` linearly independent over `K`, the
Gabidulin code has dimension `k`, every nonzero word has rank weight at least `n - k + 1`, and
some nonzero word has rank weight exactly `n - k + 1`. -/
theorem isMRD {g : ι → L} (hg : LinearIndependent K g) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ Fintype.card ι) :
    finrank L (code K g k) = k ∧
      (∀ x ∈ code K g k, x ≠ 0 → Fintype.card ι + 1 ≤ rankWeight K x + k) ∧
      ∃ x ∈ code K g k, x ≠ 0 ∧ rankWeight K x + k = Fintype.card ι + 1 := by
  classical
  have hdim := finrank_code hg hk
  refine ⟨hdim, fun x hx hx0 => le_rankWeight_of_mem hg hx hx0, ?_⟩
  have hC : code K g k ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨x, hx, hx0, hw⟩ := exists_hammingNorm_le (code K g k) hC
  refine ⟨x, hx, hx0, le_antisymm ?_ (le_rankWeight_of_mem hg hx hx0)⟩
  have := rankWeight_le_hammingNorm (K := K) x
  omega

omit [Fintype K] in
/-- **Existence of MRD codes.** For `1 ≤ k ≤ n ≤ m = [L : K]` there is an `L`-linear code of
length `n` and dimension `k` whose nonzero words all have rank weight at least `n - k + 1`. -/
theorem exists_mrd [Finite K] {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hn : Fintype.card ι ≤ finrank K L) :
    ∃ C : LinearCode L ι, finrank L C = k ∧
      ∀ x ∈ C, x ≠ 0 → Fintype.card ι + 1 ≤ rankWeight K x + k := by
  cases nonempty_fintype K
  let b := Module.finBasis K L
  let emb : ι → Fin (finrank K L) := fun i => Fin.castLE hn (Fintype.equivFin ι i)
  have hemb : Function.Injective emb := fun i j h =>
    (Fintype.equivFin ι).injective (Fin.castLE_injective hn h)
  have hg : LinearIndependent K (b ∘ emb) := b.linearIndependent.comp _ hemb
  obtain ⟨hdim, hd, -⟩ := isMRD hg hk1 hk
  exact ⟨code K (b ∘ emb) k, hdim, hd⟩

end Gabidulin
