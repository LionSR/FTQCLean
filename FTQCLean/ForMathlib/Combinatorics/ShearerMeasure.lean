/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A finite form of Shearer's measure

On a finite graph of maximum degree D, prescribe the probability of
containing any given set to be the product of the site rates if the set
is independent, and zero otherwise. These are Shearer's moments. See
Temmel, *Shearer's measure and stochastic domination of product measures*,
(8a)–(11), arXiv:1105.1683. We construct the signed law by triangular
inversion, then prove positivity by deletion. The last vertex can cost
one more neighbor than a vertex with a neighbor outside the test set.
-/

open Finset

namespace ShearerMeasure

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Total weight of configurations containing S. -/
noncomputable def tail (w : Finset α → ℝ) (S : Finset α) : ℝ :=
  ∑ E : Finset α with S ⊆ E, w E

theorem tail_injective : Function.Injective (tail (α := α)) := by
  intro u v huv
  funext S
  refine Finset.strongDownwardInductionOn (n := Fintype.card α)
    (p := fun T => u T = v T) S ?_ (card_le_univ _)
  intro T ih _
  let U := univ.filter fun E : Finset α => T ⊆ E
  have ht : T ∈ U := by simp [U]
  have he : ∑ E ∈ U, u E = ∑ E ∈ U, v E := congrFun huv T
  have hrest : ∑ E ∈ U.erase T, u E = ∑ E ∈ U.erase T, v E := by
    refine sum_congr rfl fun E hE => ih (card_le_univ _) ?_
    obtain ⟨hne, he⟩ := mem_erase.1 hE
    exact ⟨(mem_filter.1 he).2, fun h => hne (Subset.antisymm h (mem_filter.1 he).2)⟩
  rw [← add_sum_erase U u ht, ← add_sum_erase U v ht, hrest] at he
  exact add_right_cancel he

theorem tail_surjective : Function.Surjective (tail (α := α)) := by
  let L : (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) :=
    { toFun := tail
      map_add' := by intros; ext; simp [tail, sum_add_distrib]
      map_smul' := by intros; ext; simp [tail, mul_sum] }
  exact (LinearMap.injective_iff_surjective (f := L)).mp tail_injective

/-- Weight of the event that S occurs and Z is avoided. -/
noncomputable def avoid (w : Finset α → ℝ) (S Z : Finset α) : ℝ :=
  ∑ E : Finset α, if S ⊆ E ∧ Disjoint Z E then w E else 0

theorem avoid_empty (w : Finset α → ℝ) (S : Finset α) : avoid w S ∅ = tail w S := by
  simp [avoid, tail, sum_filter]

theorem avoid_compl (w : Finset α → ℝ) (S : Finset α) : avoid w S Sᶜ = w S := by
  unfold avoid
  rw [sum_eq_single_of_mem S (mem_univ _)]
  · exact ite_eq_left ⟨Subset.rfl, disjoint_compl_left⟩
  intro E _ h
  refine ite_eq_right fun he => h (Subset.antisymm ?_ he.1)
  intro i hi
  by_contra hn
  exact disjoint_left.1 he.2 (mem_compl.2 hn) hi

theorem avoid_insert (w : Finset α → ℝ) (S Z : Finset α) (i : α) :
    avoid w S (insert i Z) = avoid w S Z - avoid w (insert i S) Z := by
  unfold avoid
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun E _ => ?_
  by_cases hi : i ∈ E <;> simp [disjoint_insert_left, insert_subset_iff, hi]

variable (N : α → Finset α) (p : α → ℝ)

/-- The moments in (8a), with p the occupancy probabilities. -/
noncomputable def moments (S : Finset α) : ℝ :=
  if ∀ i ∈ S, Disjoint S (N i) then ∏ i ∈ S, p i else 0

variable (hs : ∀ i j, i ∈ N j ↔ j ∈ N i) (hi : ∀ i, i ∉ N i)
  {w : Finset α → ℝ} (hm : tail w = moments N p)

include hs hi in
theorem moments_insert {i : α} {S : Finset α} (h : i ∉ S) :
    moments N p (insert i S) =
      if Disjoint S (N i) then p i * moments N p S else 0 := by
  have he : (∀ j ∈ insert i S, Disjoint (insert i S) (N j)) ↔
      Disjoint S (N i) ∧ ∀ j ∈ S, Disjoint S (N j) := by
    simp only [forall_mem_insert, disjoint_insert_left, hi, not_false_eq_true, true_and]
    refine ⟨fun h => ⟨h.1, fun j hj => (h.2 j hj).2⟩, fun h => ⟨h.1, fun j hj =>
      ⟨fun hij => disjoint_left.1 h.1 hj ((hs i j).1 hij), h.2 j hj⟩⟩⟩
  unfold moments
  simp only [he, prod_insert h]
  by_cases hd : Disjoint S (N i) <;> simp [hd]

include hs hi hm in
/-- Forcing i kills its neighbors and leaves all other moments unchanged. -/
theorem avoid_forced {i : α} {S Z : Finset α} (hiS : i ∉ S) (hiZ : i ∉ Z) :
    avoid w (insert i S) Z =
      if Disjoint S (N i) then p i * avoid w S (Z \ N i) else 0 := by
  induction Z using Finset.induction_on generalizing S with
  | empty =>
    simp only [empty_sdiff, avoid_empty, hm, moments_insert N p hs hi hiS]
  | @insert j Z _ ih =>
    obtain ⟨hij, hiZ⟩ := not_or.mp (mt mem_insert.mpr hiZ)
    rw [avoid_insert, insert_comm j i, ih hiS hiZ, ih (by simp [hij, hiS]) hiZ]
    simp only [disjoint_insert_left]
    by_cases hj : j ∈ N i
    · have hd : insert j Z \ N i = Z \ N i := by
        ext k
        by_cases hk : k = j <;> simp [hk, hj]
      simp [hj, hd]
    have hd : insert j Z \ N i = insert j (Z \ N i) := by
      ext k
      by_cases hk : k = j <;> simp [hk, hj]
    rw [hd, avoid_insert]
    by_cases h : Disjoint S (N i) <;> simp [h, hj, mul_sub]

/-- A local sufficient condition for positivity of the finite measure.
The second product omits a single neighbor known to be outside the
set whose avoidance probability is being estimated. -/
structure Criterion (x : α → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  lower : ∀ i, 0 ≤ x i
  upper : ∀ i, x i ≤ 1
  root : ∀ i, p i ≤ ∏ j ∈ N i, (1 - x j)
  boundary : ∀ i, ∀ j ∈ N i, p i ≤ x i * ∏ k ∈ (N i).erase j, (1 - x k)

omit [Fintype α] in
/-- For degree d+1 ≥ 2 take x = 1/(d+1) to reach the Shearer
degree threshold. For a matching take x = 1/2. -/
theorem Criterion.of_degree {d : ℕ} {x : ℝ} (hd : ∀ i, (N i).card ≤ d + 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hp : ∀ i, 0 ≤ p i)
    (hpx : ∀ i, p i ≤ x * (1 - x) ^ d) : Criterion N p (fun _ => x) := by
  have hq : 0 ≤ 1 - x := by linarith
  have hq' : 1 - x ≤ 1 := sub_le_self _ hx
  refine ⟨hp, fun _ => hx, fun _ => by linarith, ?_, ?_⟩
  · intro i
    rw [prod_const]
    refine (hpx i).trans (le_trans ?_ (pow_le_pow_of_le_one hq hq' (hd i)))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq _)
  intro i j hj
  rw [prod_const, card_erase_of_mem hj]
  exact (hpx i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq'
    (by have := hd i; omega)) hx)

variable {x : α → ℝ} (hc : Criterion N p x)

include hs hi hm hc in
private theorem avoid_ratio (S Z : Finset α) (hSZ : Disjoint S Z) :
    0 ≤ avoid w S Z ∧
    ∀ Y ⊆ Z, (∀ i ∈ Z \ Y, ∃ j ∈ N i, j ∉ Z) →
      (∏ k ∈ Z \ Y, (1 - x k)) * avoid w S Y ≤ avoid w S Z := by
  have hq (k) : 0 ≤ 1 - x k := sub_nonneg.2 (hc.upper k)
  have hsub {U V : Finset α} (h : U ⊆ V) :
      ∏ k ∈ V, (1 - x k) ≤ ∏ k ∈ U, (1 - x k) :=
    prod_le_prod_of_subset_of_le_one₀ h (fun k _ => hq k) (fun k _ _ => sub_le_self _ (hc.lower k))
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    have step {i : α} (hz : i ∈ Z) {a : ℝ} (ha : 0 ≤ a)
        (hpa : p i ≤ a * ∏ k ∈ Z.erase i ∩ N i, (1 - x k)) :
        (1 - a) * avoid w S (Z.erase i) ≤ avoid w S Z := by
      have he := erase_ssubset hz
      have hze := hSZ.mono_right he.1
      have hv := ih _ he hze
      have hk : Z.erase i \ N i ⊆ Z.erase i := sdiff_subset
      have hn := (ih _ (Finset.ssubset_of_subset_of_ssubset hk he) (hze.mono_right hk)).1
      have hrest := hv.2 _ hk (by
        intro j hj
        have hj' : j ∈ N i := by
          by_contra h
          exact (mem_sdiff.1 hj).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, h⟩)
        exact ⟨i, (hs j i).1 hj', notMem_erase _ _⟩)
      have heq : Z.erase i \ (Z.erase i \ N i) = Z.erase i ∩ N i := by
        ext j
        simp only [mem_inter, mem_sdiff]
        tauto
      rw [heq] at hrest
      have hforced : avoid w (insert i S) (Z.erase i) ≤ a * avoid w S (Z.erase i) := by
        rw [avoid_forced N p hs hi hm (disjoint_right.1 hSZ hz) (notMem_erase _ _)]
        split
        · exact (mul_le_mul_of_nonneg_right hpa hn).trans
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrest ha)
        exact mul_nonneg ha hv.1
      have hrec := avoid_insert w S (Z.erase i) i
      rw [insert_erase hz] at hrec
      linarith only [hforced, hrec]
    constructor
    · rcases Z.eq_empty_or_nonempty with h | ⟨i, hz⟩
      · rw [h, avoid_empty, hm, moments]
        split
        · exact prod_nonneg fun i _ => hc.nonneg i
        exact le_rfl
      have h := step hz zero_le_one (by
        rw [one_mul]
        exact (hc.root i).trans (hsub inter_subset_right))
      simpa using h
    intro Y hY hdeg
    by_cases he : Y = Z
    · simp [he]
    have hlt : Y ⊂ Z := ⟨hY, fun h => he (Subset.antisymm hY h)⟩
    obtain ⟨i, hz, hy⟩ := ssubset_iff_exists_subset_erase.1 hlt
    have hiY : i ∉ Y := fun h => notMem_erase i Z (hy h)
    obtain ⟨j, hj, hj'⟩ := hdeg i (mem_sdiff.2 ⟨hz, hiY⟩)
    have hle : Z.erase i ∩ N i ⊆ (N i).erase j := by
      intro k hk
      refine mem_erase.2 ⟨?_, (mem_inter.1 hk).2⟩
      rintro rfl
      exact hj' (erase_subset i Z (mem_inter.1 hk).1)
    have hpa := (hc.boundary i j hj).trans (mul_le_mul_of_nonneg_left (hsub hle) (hc.lower i))
    have hy' := (ih _ (erase_ssubset hz) (hSZ.mono_right (erase_subset i Z))).2 _ hy (by
      intro k hk
      obtain ⟨l, hl, hl'⟩ := hdeg k
        (mem_sdiff.2 ⟨erase_subset i Z (mem_sdiff.1 hk).1, (mem_sdiff.1 hk).2⟩)
      exact ⟨l, hl, fun h => hl' (erase_subset i Z h)⟩)
    have ht : Z \ Y = insert i (Z.erase i \ Y) := by
      ext k
      by_cases h : k = i <;> simp [h, hz, hiY]
    rw [ht, prod_insert (by simp), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy' (hq i)).trans (step hz (hc.lower i) hpa)

include hs hi hc in
/-- Existence of the finite Shearer law under a local product bound. -/
theorem exists_law : ∃ w : Finset α → ℝ, (∀ E, 0 ≤ w E) ∧ tail w = moments N p := by
  obtain ⟨w, hw⟩ := tail_surjective (moments N p)
  refine ⟨w, fun E => ?_, hw⟩
  rw [← avoid_compl w E]
  exact (avoid_ratio N p hs hi hw hc E Eᶜ disjoint_compl_right).1

end ShearerMeasure
