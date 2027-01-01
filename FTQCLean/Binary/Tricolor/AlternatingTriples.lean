/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Weights.GeneralizedHammingWeights

/-!
# The slice rank of a direct sum of binary determinants

A short proof using only dimensions of shortened linear codes.
Shorten the first and third spaces in forward site order and
the second in reverse. At each step the local projections have
total dimension at most six. This saves a factor of three over
selecting one ordered triple at each site.
-/

open Module Finset LinearCode

namespace F2.Alternating

abbrev Word := Fin 3 → F2

/-- The alternating volume on three bits. In characteristic two
all six permutations have the same sign. -/
def det (u v w : Word) : F2 :=
  (u 1 * v 2 + u 2 * v 1) * w 0 +
  (u 2 * v 0 + u 0 * v 2) * w 1 +
  (u 0 * v 1 + u 1 * v 0) * w 2

theorem det_swap (u v w : Word) : det u v w = det v u w := by unfold det; ring

theorem det_cycle (u v w : Word) : det u v w = det v w u := by unfold det; ring

@[simp] theorem det_zero_left (v w : Word) : det 0 v w = 0 := by simp [det]

@[simp] theorem det_zero_middle (u w : Word) : det u 0 w = 0 := by simp [det]

theorem det_sum (u v w : Word) :
    ∑ a, ∑ b, ∑ c, u a * v b * w c *
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 1 else 0) = det u v w := by
  simp [Fin.sum_univ_three, det]
  ring

private theorem parallel {u v : Word} (hu : u ≠ 0) (h : ∀ w, det u v w = 0) :
    v ∈ Submodule.span F2 {u} := by
  have he : ∀ i j, u i * v j = u j * v i := by
    have ha : u 1 * v 2 = u 2 * v 1 := by
      simpa [det, add_eq_zero_iff_eq_neg] using h ![1, 0, 0]
    have hb : u 2 * v 0 = u 0 * v 2 := by
      simpa [det, add_eq_zero_iff_eq_neg] using h ![0, 1, 0]
    have hc : u 0 * v 1 = u 1 * v 0 := by
      simpa [det, add_eq_zero_iff_eq_neg] using h ![0, 0, 1]
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | rfl | exact ha | exact ha.symm | exact hb | exact hb.symm | exact hc | exact hc.symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have ho := (F2.eq_zero_or_eq_one (u i)).resolve_left hi
  refine Submodule.mem_span_singleton.mpr ⟨v i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← he, ho, one_mul]

private theorem one_side (C D : LinearCode F2 (Fin 3)) (hc : 0 < finrank F2 C)
    (h : ∀ u ∈ C, ∀ v ∈ D, ∀ w, det u v w = 0) : finrank F2 D ≤ 1 := by
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.finrank_eq_zero.not.mp hc.ne')
  have hh : D ≤ Submodule.span F2 {u} := fun v hv => parallel hn (h u hu v hv)
  exact (Submodule.finrank_mono hh).trans_eq (finrank_span_singleton hn)

private theorem max_three (C : LinearCode F2 (Fin 3)) : finrank F2 C ≤ 3 := by
  simpa using (Submodule.finrank_le C)

private theorem both (C D : LinearCode F2 (Fin 3))
    (h : ∀ u ∈ C, ∀ v ∈ D, ∀ w, det u v w = 0) :
    finrank F2 C + finrank F2 D ≤ 3 := by
  rcases Nat.eq_zero_or_pos (finrank F2 C) with hc | hc
  · rw [hc, zero_add]; exact max_three D
  rcases Nat.eq_zero_or_pos (finrank F2 D) with hd | hd
  · rw [hd, add_zero]; exact max_three C
  have := one_side C D hc h
  have := one_side D C hd fun v hv u hu w => (det_swap _ _ _).trans (h _ hu _ hv w)
  omega

/-- The local alternating form has full slice rank. -/
theorem local_bound (C D E : LinearCode F2 (Fin 3))
    (h : ∀ u ∈ C, ∀ v ∈ D, ∀ w ∈ E, det u v w = 0) :
    finrank F2 C + finrank F2 D + finrank F2 E ≤ 6 := by
  have top (A : LinearCode F2 (Fin 3)) (ht : 3 ≤ finrank F2 A) : A = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa using le_antisymm (max_three A) ht
  by_cases he : 3 ≤ finrank F2 E
  · rw [top _ he] at h
    have := both C D fun u hu v hv w => h u hu v hv w trivial
    have := max_three E
    omega
  by_cases hc : 3 ≤ finrank F2 C
  · rw [top _ hc] at h
    have := both D E fun v hv w hw u =>
      (det_cycle u v w).symm.trans (h _ trivial _ hv _ hw)
    have := max_three C
    omega
  by_cases hd : 3 ≤ finrank F2 D
  · rw [top _ hd] at h
    have := both E C fun w hw u hu v =>
      (det_cycle w u v).trans (h _ hu _ trivial _ hw)
    have := max_three D
    omega
  omega

variable {I : Type*}

private def block (i : I) : ((I × Fin 3) → F2) →ₗ[F2] Word :=
  LinearMap.pi fun a => LinearMap.proj (i, a)

private def cut (C : LinearCode F2 (I × Fin 3)) (S : Finset I) :
    LinearCode F2 (I × Fin 3) :=
  C ⊓ supported (S ×ˢ univ)

private theorem cut_zero {C : LinearCode F2 (I × Fin 3)} {S : Finset I} {i : I}
    {v : I × Fin 3 → F2} (hv : v ∈ cut C S) (hi : i ∉ S) : block i v = 0 :=
  funext fun _ => mem_supported.mp hv.2 _ (fun h => hi (mem_product.mp h).1)

variable [Fintype I]

omit [Fintype I] in
private theorem cut_empty (C : LinearCode F2 (I × Fin 3)) : cut C ∅ = ⊥ := by
  unfold cut
  rw [empty_product, supported_empty, inf_bot_eq]

private theorem cut_univ (C : LinearCode F2 (I × Fin 3)) : cut C univ = C := by
  unfold cut
  rw [univ_product_univ, supported_univ, inf_top_eq]

omit [Fintype I] in
private theorem cut_rank [Finite I] [DecidableEq I] (C : LinearCode F2 (I × Fin 3))
    (S : Finset I) (i : I) (hi : i ∉ S) :
    finrank F2 ((cut C (insert i S)).map (block i)) + finrank F2 (cut C S) =
      finrank F2 (cut C (insert i S)) := by
  have he : cut C (insert i S) ⊓ LinearMap.ker (block i) = cut C S := by
    ext v
    constructor
    · intro hv
      refine ⟨hv.1.1, mem_supported.mpr ?_⟩
      rintro ⟨j, a⟩ hj
      by_cases he : j = i
      · subst j; exact congrFun (LinearMap.mem_ker.mp hv.2) a
      exact mem_supported.mp hv.1.2 _ (by simpa [he] using hj)
    intro hv
    exact ⟨⟨hv.1, supported_mono (product_subset_product (subset_insert _ _) le_rfl) hv.2⟩,
      LinearMap.mem_ker.mpr (cut_zero hv hi)⟩
  have h := LinearMap.finrank_range_add_finrank_ker ((block i).domRestrict (cut C (insert i S)))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype, he] at h
  exact h

/-- Direct sums of alternating triples have full slice rank.
Along a chain of subsets, take the dimension increments of the
first and third codes and the complementary decrements of the
second. These increments see a common site in isolation. -/
theorem global_bound (C D E : LinearCode F2 (I × Fin 3))
    (h : ∀ u ∈ C, ∀ v ∈ D, ∀ w ∈ E, ∑ i, det (fun a => u (i, a))
      (fun a => v (i, a)) (fun a => w (i, a)) = 0) :
    finrank F2 C + finrank F2 D + finrank F2 E ≤ 6 * Fintype.card I := by
  classical
  have hl (S : Finset I) :
      finrank F2 (cut C S) + finrank F2 D + finrank F2 (cut E S) ≤
        6 * #S + finrank F2 (cut D Sᶜ) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [compl_empty, cut_empty, cut_empty, cut_univ]
      simp
    | @insert i S hi ih =>
      have hs : i ∉ (insert i S)ᶜ := by simp
      have he : insert i (insert i S)ᶜ = Sᶜ := by
        ext j
        by_cases hj : j = i <;> simp [hj, hi]
      have hb := cut_rank D _ _ hs
      rw [he] at hb
      have hc := cut_rank C S i hi
      have hd := cut_rank E S i hi
      have hm := local_bound ((cut C (insert i S)).map (block i)) ((cut D Sᶜ).map (block i))
        ((cut E (insert i S)).map (block i)) (by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
          have hh : ∑ j, det (block j u) (block j v) (block j w) = 0 :=
            h u hu.1 v hv.1 w hw.1
          rw [sum_eq_single i] at hh
          · exact hh
          · intro j _ hj
            by_cases hj' : j ∈ S
            · rw [cut_zero hv (by simpa using hj' : j ∉ Sᶜ), det_zero_middle]
            rw [cut_zero hu (by simp [hj, hj'] : j ∉ insert i S), det_zero_left]
          simp)
      rw [card_insert_of_notMem hi]
      dsimp only [LinearCode, Word] at hc hb hd hm ih ⊢
      omega
  have hn := hl univ
  rw [cut_univ, cut_univ, compl_univ, cut_empty, card_univ] at hn
  simpa using hn

end F2.Alternating
