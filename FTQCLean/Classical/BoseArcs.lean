/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.MDSLength
import FTQCLean.Classical.Puncturing
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Bose's theorem: three-dimensional MDS codes over `GF(q)`, `q` odd, have length at most `q + 1`

An **arc** in the projective plane over `GF(q)` is a family of vectors `g_i ∈ GF(q)³` any three of
which are linearly independent, i.e. `g_i · (g_j × g_k) ≠ 0` for distinct `i, j, k`. The columns of
a generator matrix of a `[n, 3, n - 2]_q` MDS code form an arc, and conversely.

* `Arc.card_le`: an arc has at most `q + 2` points.
* `Arc.card_le_of_odd` (**Bose**, 1947): for odd `q`, an arc has at most `q + 1` points.
* `LinearCode.card_le_of_mds_three`: a `[n, 3, n - 2]_q` MDS code with `q` odd has
  `n ≤ q + 1`. This is the MDS conjecture for codes of dimension `3`.
* `LinearCode.card_le_of_mds_odd`, `LinearCode.IsMDS.card_le_of_odd`: for `q` odd, an MDS code
  of dimension `k ≥ 3` has `n ≤ q + k - 2` (shorten to dimension `3`), one better than Bush's
  bound `LinearCode.IsMDS.card_le`; dually `k ≤ q - 2` when `n - k ≥ 3`
  (`LinearCode.IsMDS.finrank_le_of_odd`).

**Proof.** Fix a point `g_a`. The functionals vanishing at `g_a` form a plane with `q² - 1` nonzero
elements; for each other point `g_j` the nonzero multiples of `g_a × g_j` are the `q - 1` nonzero
functionals vanishing at `g_a` and `g_j`, and these sets are disjoint for different `j`, because a
nonzero functional vanishes at no three points of an arc. So `(n - 1)(q - 1) ≤ q² - 1`. If
`n = q + 2` the sets cover the plane: every nonzero functional vanishing at one point of the arc
vanishes at exactly one other point (`Arc.exists_ne_of_card_eq`). Now take `Q = g_a + g_b`, which
is not proportional to any point. For each `i` the functional `Q × g_i` vanishes at `g_i`, hence
at exactly one other point `g_{σ i}`, and `Q × g_{σ i}` vanishes at `g_i` (scalar triple product).
So `σ` is a fixed-point-free involution, `n` is even and `q = n - 2` is even.

## References

* R. C. Bose, *Mathematical theory of the symmetrical factorial design*, Sankhyā 8 (1947).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §7.
-/

open Finset Module Matrix

namespace Arc

variable {K : Type*} [Field K]

/-- A functional vanishing at `x` and `y`, with `x × y ≠ 0`, is a multiple of `x × y`. -/
theorem exists_smul_cross {f x y : Fin 3 → K} (hfx : f ⬝ᵥ x = 0) (hfy : f ⬝ᵥ y = 0)
    (hxy : x ⨯₃ y ≠ 0) : ∃ a : K, a • (x ⨯₃ y) = f := by
  have h1 : f ⨯₃ (x ⨯₃ y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hfy, dotProduct_comm x f, hfx, zero_smul, zero_smul,
      sub_zero]
  have h2 : (x ⨯₃ y) ⨯₃ f = 0 := by rw [← cross_anticomm, h1, neg_zero]
  have h3 : ¬ LinearIndependent K ![x ⨯₃ y, f] :=
    fun h => (crossProduct_ne_zero_iff_linearIndependent.2 h) h2
  rw [LinearIndependent.pair_iff' hxy, not_forall_not] at h3
  exact h3

/-- A functional vanishing at three independent vectors is zero. -/
theorem eq_zero_of_three {f x y z : Fin 3 → K} (hfx : f ⬝ᵥ x = 0) (hfy : f ⬝ᵥ y = 0)
    (hfz : f ⬝ᵥ z = 0) (h : x ⬝ᵥ y ⨯₃ z ≠ 0) : f = 0 := by
  have hyz : y ⨯₃ z ≠ 0 := fun h0 => h (by rw [h0, dotProduct_zero])
  obtain ⟨a, rfl⟩ := exists_smul_cross hfy hfz hyz
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm] at hfx
  rcases mul_eq_zero.1 hfx with ha | ha
  · rw [ha, zero_smul]
  · exact absurd ha h

variable {ι : Type*}

/-- The arc condition: any three of the vectors are linearly independent. -/
def IsArc (g : ι → Fin 3 → K) : Prop :=
  ∀ i j k, i ≠ j → j ≠ k → i ≠ k → g i ⬝ᵥ g j ⨯₃ g k ≠ 0

theorem IsArc.cross_ne_zero {g : ι → Fin 3 → K} (hg : IsArc g) {i j k : ι} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) : g i ⨯₃ g j ≠ 0 := by
  intro h0
  have := hg k i j (Ne.symm hik) hij (Ne.symm hjk)
  rw [h0, dotProduct_zero] at this
  exact this rfl

/-- There are `q²` functionals vanishing at a nonzero vector. -/
theorem card_filter_dotProduct_eq_zero [Fintype K] [DecidableEq K] {g : Fin 3 → K} (hg : g ≠ 0) :
    #(univ.filter fun f : Fin 3 → K => f ⬝ᵥ g = 0) = Fintype.card K ^ 2 := by
  classical
  let l : (Fin 3 → K) →ₗ[K] K :=
    { toFun := fun f => f ⬝ᵥ g
      map_add' := fun a b => add_dotProduct a b g
      map_smul' := fun c a => smul_dotProduct c a g }
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  have hsurj : Function.Surjective l := fun c => ⟨Pi.single i (c / g i), by
    simp [l, single_dotProduct, div_mul_cancel₀ c hi]⟩
  have h := LinearMap.finrank_range_add_finrank_ker l
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  have hker : finrank K (LinearMap.ker l) = 2 := by omega
  have : (univ.filter fun f : Fin 3 → K => f ⬝ᵥ g = 0) =
      univ.filter fun f => f ∈ LinearMap.ker l := by
    ext f
    simp [l]
  rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, hker]

/-- The nonzero multiples of `g_a × g_j`, `j ≠ a`: the nonzero functionals vanishing at `g_a`
and `g_j`. -/
def lineSet [Fintype K] [DecidableEq K] (g : ι → Fin 3 → K) (a j : ι) : Finset (Fin 3 → K) :=
  (univ.filter fun c : K => c ≠ 0).image fun c => c • (g a ⨯₃ g j)

/-- The nonzero functionals vanishing at `g_a`. -/
def pencil [Fintype K] [DecidableEq K] (g : ι → Fin 3 → K) (a : ι) : Finset (Fin 3 → K) :=
  univ.filter fun f => f ≠ 0 ∧ f ⬝ᵥ g a = 0

theorem card_pencil_le [Fintype K] [DecidableEq K] {g : ι → Fin 3 → K} {a : ι} (ha : g a ≠ 0) :
    #(pencil g a) + 1 ≤ Fintype.card K ^ 2 := by
  rw [← card_filter_dotProduct_eq_zero ha]
  convert_to #(pencil g a) + 1 ≤ #(univ.filter fun f : Fin 3 → K => f ⬝ᵥ g a = 0)
  have h0 : (0 : Fin 3 → K) ∉ pencil g a := by simp [pencil]
  have : insert 0 (pencil g a) ⊆ univ.filter fun f : Fin 3 → K => f ⬝ᵥ g a = 0 := by
    intro f hf
    rcases mem_insert.1 hf with rfl | hf
    · simp
    · simp only [pencil, mem_filter] at hf
      simp [hf.2.2]
  have := card_le_card this
  rw [card_insert_of_notMem h0] at this
  exact this

theorem card_lineSet [Fintype K] [DecidableEq K] {g : ι → Fin 3 → K} {a j : ι}
    (h : g a ⨯₃ g j ≠ 0) :
    #(lineSet g a j) = Fintype.card K - 1 := by
  rw [lineSet, card_image_of_injective _ (smul_left_injective K h), filter_ne' univ (0 : K),
    card_erase_of_mem (mem_univ _), card_univ]

theorem mem_lineSet [Fintype K] [DecidableEq K] {g : ι → Fin 3 → K} {a j : ι} (h : g a ⨯₃ g j ≠ 0)
    {f : Fin 3 → K}
    (hf : f ∈ lineSet g a j) : f ≠ 0 ∧ f ⬝ᵥ g a = 0 ∧ f ⬝ᵥ g j = 0 := by
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hf
  have hc0 : c ≠ 0 := (mem_filter.1 hc).2
  refine ⟨smul_ne_zero hc0 h, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]

/-- Swapping the outer two vectors of a scalar triple product changes its sign. -/
theorem triple_swap (u v w : Fin 3 → K) : u ⬝ᵥ v ⨯₃ w = -(w ⬝ᵥ v ⨯₃ u) := by
  simp_rw [cross_apply, vec3_dotProduct]
  norm_num
  ring

theorem exists_third [Fintype ι] (h3 : 3 ≤ Fintype.card ι) (a j : ι) : ∃ k, k ≠ a ∧ k ≠ j := by
  classical
  have : 0 < #((univ.erase a).erase j) := by
    have h1 := card_erase_le (s := univ.erase a) (a := j)
    have h2 := pred_card_le_card_erase (s := univ.erase a) (a := j)
    rw [card_erase_of_mem (mem_univ a), card_univ] at h2
    omega
  obtain ⟨k, hk⟩ := card_pos.1 this
  exact ⟨k, (mem_erase.1 (mem_erase.1 hk).2).1, (mem_erase.1 hk).1⟩

variable {g : ι → Fin 3 → K}

theorem IsArc.cross_ne_zero' [Fintype ι] (hg : IsArc g) (h3 : 3 ≤ Fintype.card ι) {i j : ι}
    (hij : i ≠ j) :
    g i ⨯₃ g j ≠ 0 := by
  classical
  obtain ⟨k, hki, hkj⟩ := exists_third h3 i j
  exact hg.cross_ne_zero hij (Ne.symm hkj) (Ne.symm hki)

theorem IsArc.ne_zero [Fintype ι] (hg : IsArc g) (h3 : 3 ≤ Fintype.card ι) (i : ι) : g i ≠ 0 := by
  classical
  obtain ⟨j, hji, -⟩ := exists_third h3 i i
  intro h0
  apply hg.cross_ne_zero' h3 (Ne.symm hji)
  rw [h0, map_zero, LinearMap.zero_apply]

/-- The sets of functionals through `g_a` and the other points are disjoint and lie in the
pencil at `g_a`; so their union has `(n - 1)(q - 1)` elements. -/
theorem card_biUnion_lineSet [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (hg : IsArc g) (h3 : 3 ≤ Fintype.card ι) (a : ι) :
    #((univ.erase a).biUnion (lineSet g a)) = (Fintype.card ι - 1) * (Fintype.card K - 1) := by
  rw [card_biUnion]
  · rw [sum_congr rfl fun j hj => card_lineSet (hg.cross_ne_zero' h3 (mem_erase.1 hj).1.symm),
      sum_const, card_erase_of_mem (mem_univ a), card_univ, smul_eq_mul]
  · intro j hj k hk hjk
    rw [Function.onFun, disjoint_left]
    intro f hf hf'
    obtain ⟨hf0, hfa, hfj⟩ := mem_lineSet (hg.cross_ne_zero' h3 (mem_erase.1 hj).1.symm) hf
    obtain ⟨-, -, hfk⟩ := mem_lineSet (hg.cross_ne_zero' h3 (mem_erase.1 hk).1.symm) hf'
    exact hf0 (eq_zero_of_three hfa hfj hfk
      (hg a j k (mem_erase.1 hj).1.symm hjk (mem_erase.1 hk).1.symm))

theorem biUnion_lineSet_subset [Fintype K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (hg : IsArc g) (h3 : 3 ≤ Fintype.card ι) (a : ι) :
    (univ.erase a).biUnion (lineSet g a) ⊆ pencil g a := by
  intro f hf
  obtain ⟨j, hj, hf⟩ := mem_biUnion.1 hf
  obtain ⟨hf0, hfa, -⟩ := mem_lineSet (hg.cross_ne_zero' h3 (mem_erase.1 hj).1.symm) hf
  simp [pencil, hf0, hfa]

/-- **An arc has at most `q + 2` points.** -/
theorem card_le [Fintype K] [Fintype ι] (hg : IsArc g) : Fintype.card ι ≤ Fintype.card K + 2 := by
  classical
  rcases lt_or_ge (Fintype.card ι) 3 with h3 | h3
  · omega
  obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h1 := card_biUnion_lineSet hg h3 a
  have h2 := card_le_card (biUnion_lineSet_subset hg h3 a)
  have h4 := card_pencil_le (hg.ne_zero h3 a)
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card K = r + 2 :=
    ⟨Fintype.card K - 2, by have := Fintype.one_lt_card (α := K); omega⟩
  rw [hr] at h1 h4 ⊢
  have hr1 : r + 2 - 1 = r + 1 := by omega
  rw [hr1] at h1
  have h5 : (Fintype.card ι - 1) * (r + 1) ≤ (r + 3) * (r + 1) := by nlinarith
  have := Nat.le_of_mul_le_mul_right h5 (by omega)
  omega

/-- **No tangents.** If an arc has `q + 2` points, every nonzero functional vanishing at one
point vanishes at another. -/
theorem exists_ne_of_card_eq [Fintype K] [Fintype ι] (hg : IsArc g)
    (hn : Fintype.card ι = Fintype.card K + 2) (a : ι)
    {f : Fin 3 → K} (hf0 : f ≠ 0) (hfa : f ⬝ᵥ g a = 0) : ∃ j, j ≠ a ∧ f ⬝ᵥ g j = 0 := by
  classical
  have h3 : 3 ≤ Fintype.card ι := by have := Fintype.one_lt_card (α := K); omega
  have h1 := card_biUnion_lineSet hg h3 a
  have h4 := card_pencil_le (hg.ne_zero h3 a)
  have heq : (univ.erase a).biUnion (lineSet g a) = pencil g a := by
    refine eq_of_subset_of_card_le (biUnion_lineSet_subset hg h3 a) ?_
    rw [h1, hn]
    obtain ⟨r, hr⟩ : ∃ r, Fintype.card K = r + 2 :=
      ⟨Fintype.card K - 2, by have := Fintype.one_lt_card (α := K); omega⟩
    rw [hr] at h4 ⊢
    have hr1 : r + 2 - 1 = r + 1 := by omega
    rw [hr1, show r + 2 + 2 - 1 = r + 3 by omega]
    nlinarith
  have hf : f ∈ pencil g a := by simp [pencil, hf0, hfa]
  rw [← heq] at hf
  obtain ⟨j, hj, hfj⟩ := mem_biUnion.1 hf
  exact ⟨j, (mem_erase.1 hj).1,
    (mem_lineSet (hg.cross_ne_zero' h3 (mem_erase.1 hj).1.symm) hfj).2.2⟩

/-- **An arc of `q + 2` points has an even number of points.** -/
theorem even_card [Fintype K] [Fintype ι] (hg : IsArc g)
    (hn : Fintype.card ι = Fintype.card K + 2) :
    2 ∣ Fintype.card ι := by
  classical
  have h3 : 3 ≤ Fintype.card ι := by have := Fintype.one_lt_card (α := K); omega
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  set Q := g a + g b with hQdef
  have hQ : ∀ i, Q ⨯₃ g i ≠ 0 := by
    intro i
    by_cases hia : i = a
    · subst hia
      rw [hQdef, map_add, LinearMap.add_apply, cross_self, zero_add]
      exact hg.cross_ne_zero' h3 (Ne.symm hab)
    by_cases hib : i = b
    · subst hib
      rw [hQdef, map_add, LinearMap.add_apply, cross_self, add_zero]
      exact hg.cross_ne_zero' h3 hab
    intro h0
    have := congrArg (g a ⬝ᵥ ·) h0
    simp only [hQdef, map_add, LinearMap.add_apply, dotProduct_add, dot_self_cross, zero_add,
      dotProduct_zero] at this
    exact hg a b i hab (Ne.symm hib) (Ne.symm hia) this
  have hφ : ∀ i, (Q ⨯₃ g i) ⬝ᵥ g i = 0 := fun i => by rw [dotProduct_comm, dot_cross_self]
  have hex := fun i => exists_ne_of_card_eq hg hn i (hQ i) (hφ i)
  choose σ hσne hσ using hex
  have huniq : ∀ i j, j ≠ i → (Q ⨯₃ g i) ⬝ᵥ g j = 0 → j = σ i := by
    intro i j hji hj
    by_contra hne
    exact hQ i (eq_zero_of_three (hφ i) hj (hσ i)
      (hg i j (σ i) (Ne.symm hji) hne (Ne.symm (hσne i))))
  have hinv : ∀ i, σ (σ i) = i := by
    intro i
    refine (huniq (σ i) i (Ne.symm (hσne i)) ?_).symm
    have e1 : (Q ⨯₃ g (σ i)) ⬝ᵥ g i = g i ⬝ᵥ Q ⨯₃ g (σ i) := dotProduct_comm _ _
    have e3 : g (σ i) ⬝ᵥ Q ⨯₃ g i = (Q ⨯₃ g i) ⬝ᵥ g (σ i) := dotProduct_comm _ _
    rw [e1, triple_swap, e3, hσ i, neg_zero]
  let f : Function.End ι := σ
  have hf2 : f ^ 2 ^ 1 = 1 := by
    rw [pow_one, sq]
    funext i
    exact hinv i
  have := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hf2
  have hfix : Fintype.card (Function.fixedPoints f) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun ⟨i, hi⟩ => hσne i hi⟩
  rw [hfix] at this
  exact Nat.dvd_of_mod_eq_zero this

/-- **Bose's theorem.** Over `GF(q)` with `q` odd, an arc has at most `q + 1` points. -/
theorem card_le_of_odd [Fintype K] [Fintype ι] (hg : IsArc g) (hq : Odd (Fintype.card K)) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  by_contra h
  have hn : Fintype.card ι = Fintype.card K + 2 := by have := card_le hg; omega
  have := even_card hg hn
  obtain ⟨m, hm⟩ := hq
  omega

end Arc

namespace LinearCode

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {ι : Type*} [Fintype ι]

/-- **The MDS conjecture in dimension 3.** A `[n, 3, n - 2]_q` code with `q` odd has
`n ≤ q + 1`. -/
theorem card_le_of_mds_three (C : LinearCode K ι) (hk : finrank K C = 3)
    (hd : ∀ x ∈ C, x ≠ 0 → Fintype.card ι - 2 ≤ hammingNorm x) (hq : Odd (Fintype.card K)) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  classical
  set b := Module.finBasisOfFinrankEq K C hk
  refine Arc.card_le_of_odd (g := fun i l => (b l : ι → K) i) ?_ hq
  intro i j k hij hjk hik h0
  rw [triple_product_eq_det] at h0
  obtain ⟨m, hm0, hm⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set x : ι → K := ∑ l, m l • (b l : ι → K) with hx
  have hxC : x ∈ C := C.sum_mem fun l _ => C.smul_mem _ (b l).property
  have hx0 : x ≠ 0 := by
    intro h
    apply hm0
    have hsum : ∑ l, m l • b l = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa [hx] using h
    funext l
    exact Fintype.linearIndependent_iff.1 b.linearIndependent m hsum l
  have hxi : ∀ r : Fin 3, x (![i, j, k] r) = 0 := by
    intro r
    have := congrFun hm r
    simp only [mulVec, dotProduct, Pi.zero_apply] at this
    rw [hx, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← this]
    fin_cases r <;> simp [mul_comm]
  have hwt : hammingNorm x ≤ Fintype.card ι - 3 := by
    have hsub : (univ.filter fun l => x l ≠ 0) ⊆ ((univ.erase i).erase j).erase k := by
      intro l hl
      have hl' := (mem_filter.1 hl).2
      simp only [mem_erase, mem_univ, and_true]
      refine ⟨fun h => hl' (h ▸ hxi 2), fun h => hl' (h ▸ hxi 1), fun h => hl' (h ▸ hxi 0)⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (by simp [hik.symm, hjk.symm]), card_erase_of_mem (by simp [hij.symm]),
      card_erase_of_mem (mem_univ i), card_univ] at this
    simp only [hammingNorm]
    omega
  have h3 : 3 ≤ Fintype.card ι := by
    have := card_le_univ ({i, j, k} : Finset ι)
    rw [card_insert_of_notMem (by simp [hij, hik]), card_insert_of_notMem (by simp [hjk]),
      card_singleton] at this
    omega
  have := hd x hxC hx0
  omega

omit [Fintype K] in
/-- The nonzero words of a linear MDS code have weight at least `n + 1 - k`. -/
theorem IsMDS.le_hammingNorm {C : LinearCode K ι} (hC : IsMDS C) {x : ι → K} (hx : x ∈ C)
    (hx0 : x ≠ 0) : Fintype.card ι + 1 - finrank K C ≤ hammingNorm x := by
  have h1 := minDist_le_hammingNorm C hx hx0
  have h2 : ClassicalCode.minDist (C : Set (ι → K)) = (Fintype.card ι + 1 - finrank K C : ℕ) := by
    have := hC
    rw [IsMDS] at this
    obtain ⟨d, hd⟩ : ∃ d : ℕ, ClassicalCode.minDist (C : Set (ι → K)) = d := by
      refine ⟨(ClassicalCode.minDist (C : Set (ι → K))).toNat, (ENat.natCast_toNat ?_).symm⟩
      intro h
      rw [h, top_add] at this
      exact ENat.top_ne_natCast _ (by exact_mod_cast this)
    rw [hd] at this ⊢
    have : d + finrank K C = Fintype.card ι + 1 := by exact_mod_cast this
    congr 1
    omega
  rw [h2] at h1
  exact_mod_cast h1

/-- **Bose's theorem for MDS codes of dimension 3**: `n ≤ q + 1` for `q` odd. -/
theorem IsMDS.card_le_of_finrank_eq_three {C : LinearCode K ι} (hC : IsMDS C)
    (hk : finrank K C = 3) (hq : Odd (Fintype.card K)) : Fintype.card ι ≤ Fintype.card K + 1 :=
  card_le_of_mds_three C hk (fun x hx hx0 => by
    have := hC.le_hammingNorm hx hx0
    rw [hk] at this
    omega) hq

/-- **Bose's theorem for MDS codes of codimension 3**: an `[n, n - 3, 4]_q` MDS code with `q` odd
has `n ≤ q + 1`. -/
theorem IsMDS.card_le_of_codim_three {C : LinearCode K ι} (hC : IsMDS C)
    (hk : finrank K C + 3 = Fintype.card ι) (hq : Odd (Fintype.card K)) :
    Fintype.card ι ≤ Fintype.card K + 1 := by
  have h1 := finrank_dual_add_finrank C
  exact (hC.dual (by omega)).card_le_of_finrank_eq_three (by omega) hq

omit [Fintype K] in
/-- A code of length `m ≥ 3` whose nonzero words have weight at least `m - 2` has dimension at
most `3`. -/
theorem finrank_le_three {ι' : Type*} [Fintype ι'] (C : LinearCode K ι') (hm : 3 ≤ Fintype.card ι')
    (hd : ∀ x ∈ C, x ≠ 0 → Fintype.card ι' - 2 ≤ hammingNorm x) : finrank K C ≤ 3 := by
  classical
  by_contra hlt
  obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset ι')) (n := 3)
    (by rw [card_univ]; exact hm)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (van (K := K) R)
  have h2 := finrank_van (K := K) R
  have h3 := Submodule.finrank_le (C ⊔ van (K := K) R)
  rw [Module.finrank_fintype_fun_eq_card] at h3
  have hpos : 0 < finrank K ↥(C ⊓ van R) := by omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 hpos)
  obtain ⟨hxC, hxR⟩ := Submodule.mem_inf.1 hx
  have := hd x hxC hx0
  have := hammingNorm_le_card_sub (mem_van.1 hxR)
  omega

/-- **Bose's bound for MDS codes of dimension `k ≥ 3`**: for `q` odd, `n ≤ q + k - 2`. Shorten
`k - 3` times to a `[n - k + 3, 3]` MDS code and apply Bose's theorem. -/
theorem card_le_of_mds_odd (C : LinearCode K ι) (hk : 3 ≤ finrank K C)
    (hd : ∀ x ∈ C, x ≠ 0 → Fintype.card ι + 1 - finrank K C ≤ hammingNorm x)
    (hq : Odd (Fintype.card K)) : Fintype.card ι + 2 ≤ Fintype.card K + finrank K C := by
  classical
  set k := finrank K C with hkdef
  have hkn : k ≤ Fintype.card ι := by simpa using Submodule.finrank_le C
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := k - 3)
    (by rw [card_univ]; omega)
  set T := Sᶜ with hT
  have hTcard : #T + (k - 3) = Fintype.card ι := by rw [hT, card_compl, ← hS]; omega
  set W := C ⊓ van S with hW
  have hWdim : k ≤ finrank K W + (k - 3) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq C (van (K := K) S)
    have h2 := finrank_van (K := K) S
    have h3 := Submodule.finrank_le (C ⊔ van (K := K) S)
    rw [Module.finrank_fintype_fun_eq_card] at h3
    rw [← hW] at h1
    omega
  set C' : LinearCode K T := W.map (restrictWord T) with hC'
  -- restriction to `T` is injective on `W` and preserves weights
  have hwt : ∀ c ∈ W, hammingNorm (restrictWord T c) = hammingNorm c := by
    intro c hc
    have h := hammingNorm_eq_restrict_add T c
    have h0 : restrictWord Tᶜ c = 0 := by
      funext i
      have hi : (i : ι) ∈ S := by simpa [hT] using i.property
      exact (mem_van.1 (Submodule.mem_inf.1 hc).2) i hi
    rw [h0, hammingNorm_zero, add_zero] at h
    exact h.symm
  have hC'dim : finrank K C' = finrank K W := by
    have h := LinearMap.finrank_range_add_finrank_ker ((restrictWord (K := K) T).domRestrict W)
    have hker : LinearMap.ker ((restrictWord (K := K) T).domRestrict W) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      apply Subtype.ext
      have h1 := hwt x.val x.property
      rw [show restrictWord T x.val = 0 from hx, hammingNorm_zero] at h1
      exact hammingNorm_eq_zero.1 h1.symm
    rw [hker, finrank_bot, add_zero, LinearMap.range_domRestrict] at h
    exact h
  have hC'wt : ∀ x ∈ C', x ≠ 0 → Fintype.card T - 2 ≤ hammingNorm x := by
    rintro _ ⟨c, hc, rfl⟩ hx0
    have hc0 : c ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    rw [hwt c hc, Fintype.card_coe]
    have := hd c (Submodule.mem_inf.1 hc).1 hc0
    omega
  have hT3 : 3 ≤ Fintype.card T := by rw [Fintype.card_coe]; omega
  have hC'3 : finrank K C' = 3 := le_antisymm (finrank_le_three C' hT3 hC'wt) (by omega)
  have := card_le_of_mds_three C' hC'3 hC'wt hq
  rw [Fintype.card_coe] at this
  omega

/-- **The dual bound**: for `q` odd, an MDS code with `n - k ≥ 3` has `k ≤ q - 2`. -/
theorem IsMDS.finrank_le_of_odd {C : LinearCode K ι} (hC : IsMDS C)
    (hk : finrank K C + 3 ≤ Fintype.card ι) (hq : Odd (Fintype.card K)) :
    finrank K C + 2 ≤ Fintype.card K := by
  have hdual := hC.dual (by omega)
  have h1 := finrank_dual_add_finrank C
  have := card_le_of_mds_odd C.dual (by omega) (fun _ hx hx0 => hdual.le_hammingNorm hx hx0) hq
  omega

/-- **Bose's bound for MDS codes**: for `q` odd and `k ≥ 3`, `n ≤ q + k - 2`. -/
theorem IsMDS.card_le_of_odd {C : LinearCode K ι} (hC : IsMDS C) (hk : 3 ≤ finrank K C)
    (hq : Odd (Fintype.card K)) : Fintype.card ι + 2 ≤ Fintype.card K + finrank K C :=
  card_le_of_mds_odd C hk (fun _ hx hx0 => hC.le_hammingNorm hx hx0) hq

end LinearCode
