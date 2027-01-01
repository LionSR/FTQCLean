/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.Background

/-!
# Background noise under Lake's rule at infinite speed: probability

Every edge of a finite window `W` carries an error independently with probability `p`. The rule is
Lake's decoder at infinite message speed (`LakeInf.step`; Lake, arXiv:2506.03266, Definition 3.1
with `v = ∞`). This file shows that the error set is cleared within `2 Q^K` steps, except with
probability at most `|W| (13 Q p)^(2^(K+1))` (`LakeInf.Gacs.prob_not_cleared_le`, `Q ≥ 16`).

## The argument

* **Construction** (Gács-type): `R 0 = E`. A point of `R k` is good at level `k` if every point of
  `R k` within `6 Q^k` of it is within `Q^k - 1`. The points within `Q^k - 1` of good points form
  the islands of level `k`. `R (k+1)` is what remains. The islands satisfy the separations of
  `LakeInf.Islands` (`LakeInf.Gacs.islands`). So if `R (K+1) = ∅`, the multi-scale clearing
  theorem of `FTQCLean.FT.LocalDecoder.Lake.Background` applies (`LakeInf.Gacs.clear`).
* **Witnesses**: a point of `R (k+1)` is a point of `R k` with another point of `R k` at distance in
  `(Q^k - 1, 6 Q^k]` (`LakeInf.Gacs.witness`). Unfolding gives a set of `2^k` errors
  (`LakeInf.Gacs.tree_props`; the two halves are disjoint because `Q ≥ 16`). There are at most
  `(13 Q)^(2^k)` such sets per root (`LakeInf.Gacs.card_trees_le`, `LakeInf.Gacs.NN_le`).
* **Probability**: the probability is a finite sum over the subsets of `W` (`LakeInf.Gacs.prob`,
  with `prob_univ = 1`). A fixed set of `n` edges is all erroneous with probability `p^n`
  (`LakeInf.Gacs.prob_subset_le`). The union bound finishes the proof.

## Consequence

With `p ≤ 1 / (26 Q)`, the failure probability is at most `|W| 2^(-2^(K+1))`. Taking
`2^(K+1) ≥ 2 log₂ |W|` makes it at most `1/|W|`, with clearing time
`2 Q^K = O((log |W|)^(log₂ Q))` (exponent `4` for `Q = 16`). Every error moves by at most the
elapsed time (`LakeInf.exists_near_of_mem_iterate`).

## Scope

The window `W` carries the whole error set: there is no noise outside `W` and no pattern. Coupling
with the Gerrymandered pattern is the stability step, which is not done here.
-/

open Finset

namespace LakeInf

namespace Gacs

variable (Q : ℕ)

/-- The half-width of a level-`k` island. -/
def hh (k : ℕ) : ℤ := (Q : ℤ) ^ k - 1

/-- The isolation radius at level `k`. -/
def LL (k : ℕ) : ℤ := 6 * (Q : ℤ) ^ k

/-- A point `x` of `S` is good at level `k` if every point of `S` within `LL k` of `x` is within
`hh k` of `x`. -/
def Good (S : Finset ℤ) (k : ℕ) (x : ℤ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, |y - x| ≤ LL Q k → |y - x| ≤ hh Q k

open Classical in
/-- The errors not yet assigned to an island of level `< k`. -/
noncomputable def R (E : Finset ℤ) : ℕ → Finset ℤ
  | 0 => E
  | k + 1 => (R E k).filter fun y => ¬ ∃ x ∈ R E k, Good Q (R E k) k x ∧ |y - x| ≤ hh Q k

open Classical in
/-- The islands: index `(k, x)`, level `k`, the points of `R k` within `hh k` of a good point
`x`. -/
noncomputable def P (E : Finset ℤ) (i : ℕ × ℤ) : Finset ℤ :=
  if Good Q (R Q E i.1) i.1 i.2 then (R Q E i.1).filter fun y => |y - i.2| ≤ hh Q i.1 else ∅

variable {Q}

theorem R_succ_subset (E : Finset ℤ) (k : ℕ) : R Q E (k + 1) ⊆ R Q E k := by
  classical
  exact filter_subset _ _

theorem R_antitone (E : Finset ℤ) {k k' : ℕ} (h : k ≤ k') : R Q E k' ⊆ R Q E k := by
  induction k', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ k' _ ih => exact (R_succ_subset E k').trans ih

theorem hh_nonneg (hQ : 1 ≤ Q) (k : ℕ) : 0 ≤ hh Q k := by
  unfold hh
  have : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast hQ)
  omega

theorem islands (hQ : 1 ≤ Q) (E : Finset ℤ) :
    Islands Prod.fst (fun i : ℕ × ℤ => i.2 - hh Q i.1) (fun i => i.2 + hh Q i.1 + 1) (P Q E)
      (fun k => 2 * (Q : ℤ) ^ k) (fun k => 5 * (Q : ℤ) ^ k) where
  sub i y hy := by
    unfold P at hy
    split_ifs at hy with h
    · rw [mem_filter, abs_le] at hy
      rw [mem_Ico]
      omega
    · simp at hy
  le i := by have := hh_nonneg hQ i.1; omega
  width i := by simp only [hh]; omega
  iso i j hne hl e he := by
    obtain ⟨k, x⟩ := i
    obtain ⟨k', x'⟩ := j
    simp only at hl ⊢
    have hgood : Good Q (R Q E k) k x := by
      by_contra h
      unfold P at hne
      simp [h] at hne
    have heR : e ∈ R Q E k := by
      unfold P at he
      split_ifs at he
      · exact R_antitone E hl (mem_filter.1 he).1
      · simp at he
    by_cases hd : |e - x| ≤ LL Q k
    · left
      simp only [P, hgood, ↓reduceIte, mem_filter]
      exact ⟨heR, hgood.2 e heR hd⟩
    · right
      simp only [LL, not_le, lt_abs] at hd
      simp only [hh]
      omega

/-- If no error survives to level `K + 1`, every error belongs to an island of level `≤ K`. -/
theorem cover {E : Finset ℤ} {K : ℕ} (hK : R Q E (K + 1) = ∅) :
    ∀ e ∈ E, ∃ j, e ∈ P Q E j := by
  intro e he
  have : ∃ k, e ∉ R Q E (k + 1) := ⟨K, by rw [hK]; exact notMem_empty e⟩
  let k := Nat.find this
  have hk : e ∉ R Q E (k + 1) := Nat.find_spec this
  have heR : e ∈ R Q E k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; exact he
    · have := Nat.find_min this (show k - 1 < k by omega)
      push Not at this
      rwa [Nat.sub_add_cancel hpos] at this
  have : ∃ x ∈ R Q E k, Good Q (R Q E k) k x ∧ |e - x| ≤ hh Q k := by
    by_contra h
    exact hk (by simp only [R, mem_filter]; exact ⟨heR, h⟩)
  obtain ⟨x, -, hx, hex⟩ := this
  refine ⟨(k, x), ?_⟩
  simp only [P, hx, ↓reduceIte, mem_filter]
  exact ⟨heR, hex⟩

theorem levels {E : Finset ℤ} {K : ℕ} (hK : R Q E (K + 1) = ∅) :
    ∀ i, (P Q E i).Nonempty → i.1 ≤ K := by
  rintro ⟨k, x⟩ ⟨e, he⟩
  by_contra h
  push Not at h
  unfold P at he
  split_ifs at he
  · have := R_antitone E (show K + 1 ≤ k by omega) (mem_filter.1 he).1
    rw [hK] at this
    exact notMem_empty e this
  · simp at he

/-- **Deterministic clearing from the construction.** If no error of `E` survives to level
`K + 1`, then `E` is cleared after `2 Q^K` steps (`Q ≥ 4`). -/
theorem clear (hQ : 4 ≤ Q) {E : Finset ℤ} {K : ℕ} (hK : R Q E (K + 1) = ∅) {t : ℕ}
    (ht : 2 * Q ^ K ≤ t) : step^[t] E = ∅ :=
  iterate_eq_empty_of_islands' hQ (islands (by omega) E) (levels hK) (cover hK) ht

/-- **Witness.** A survivor at level `k + 1` was a survivor at level `k` with another survivor at
distance in `(hh k, LL k]`. -/
theorem witness (hQ : 1 ≤ Q) {E : Finset ℤ} {k : ℕ} {x : ℤ} (hx : x ∈ R Q E (k + 1)) :
    x ∈ R Q E k ∧ ∃ y ∈ R Q E k, hh Q k < |y - x| ∧ |y - x| ≤ LL Q k := by
  simp only [R, mem_filter] at hx
  refine ⟨hx.1, ?_⟩
  by_contra h
  push Not at h
  refine hx.2 ⟨x, hx.1, ⟨hx.1, fun y hy hyx => ?_⟩, by simp [hh_nonneg hQ]⟩
  by_contra h'
  exact absurd (h y hy (not_le.1 h')) (not_lt.2 hyx)

/-! ### Witness trees -/

variable (Q) in
/-- The possible partners of `x` at level `k`. -/
noncomputable def ring (k : ℕ) (x : ℤ) : Finset ℤ :=
  (Icc (x - LL Q k) (x + LL Q k)).filter fun y => hh Q k < |y - x|

variable (Q) in
/-- The witness sets of a survivor at level `k` rooted at `x`. -/
noncomputable def Trees : ℕ → ℤ → Finset (Finset ℤ)
  | 0, x => {{x}}
  | k + 1, x => (Trees k x).biUnion fun T =>
      (ring Q k x).biUnion fun y => (Trees k y).image fun T' => T ∪ T'

theorem exists_tree (hQ : 1 ≤ Q) {E : Finset ℤ} {k : ℕ} {x : ℤ} (hx : x ∈ R Q E k) :
    ∃ T ∈ Trees Q k x, T ⊆ E := by
  induction k generalizing x with
  | zero => exact ⟨{x}, by simp [Trees], by simpa [R] using hx⟩
  | succ k ih =>
    obtain ⟨hx1, y, hy, h1, h2⟩ := witness hQ hx
    obtain ⟨T, hT, hTE⟩ := ih hx1
    obtain ⟨T', hT', hTE'⟩ := ih hy
    refine ⟨T ∪ T', ?_, union_subset hTE hTE'⟩
    simp only [Trees, mem_biUnion, mem_image]
    refine ⟨T, hT, y, ?_, T', hT', rfl⟩
    simp only [ring, mem_filter, mem_Icc]
    rw [abs_le] at h2
    exact ⟨⟨by omega, by omega⟩, h1⟩

variable (Q) in
/-- The radius of a witness set at level `k`. -/
def SS : ℕ → ℤ
  | 0 => 0
  | k + 1 => SS k + LL Q k

theorem SS_le (hQ : 16 ≤ Q) (k : ℕ) : 2 * SS Q k ≤ hh Q k := by
  have hQ' : (16 : ℤ) ≤ Q := by exact_mod_cast hQ
  have key : ∀ k, ((Q : ℤ) - 1) * SS Q k ≤ 6 * ((Q : ℤ) ^ k - 1) := by
    intro k
    induction k with
    | zero => simp [SS]
    | succ k ih =>
      simp only [SS, LL, pow_succ]
      nlinarith
  have h0 : (0 : ℤ) ≤ SS Q k := by
    induction k with
    | zero => simp [SS]
    | succ k ih =>
      simp only [SS, LL]
      have : (0 : ℤ) ≤ (Q : ℤ) ^ k := by positivity
      omega
  have := key k
  have h1 : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by omega)
  simp only [hh]
  nlinarith

/-- A witness set lies within `SS k` of its root and has `2^k` points. -/
theorem tree_props (hQ : 16 ≤ Q) {k : ℕ} {x : ℤ} {T : Finset ℤ} (hT : T ∈ Trees Q k x) :
    (∀ t ∈ T, |t - x| ≤ SS Q k) ∧ T.card = 2 ^ k := by
  induction k generalizing x T with
  | zero =>
    simp only [Trees, mem_singleton] at hT
    subst hT
    simp [SS]
  | succ k ih =>
    simp only [Trees, mem_biUnion, mem_image] at hT
    obtain ⟨T₁, hT₁, y, hy, T₂, hT₂, rfl⟩ := hT
    obtain ⟨h1, c1⟩ := ih hT₁
    obtain ⟨h2, c2⟩ := ih hT₂
    simp only [ring, mem_filter, mem_Icc] at hy
    have hS := SS_le hQ k
    constructor
    · intro t ht
      simp only [SS]
      rcases mem_union.1 ht with ht | ht
      · have := h1 t ht
        have : (0 : ℤ) ≤ LL Q k := by simp only [LL]; positivity
        rw [abs_le] at *
        omega
      · have := h2 t ht
        rw [abs_le] at *
        omega
    · have hdisj : Disjoint T₁ T₂ := by
        rw [disjoint_left]
        intro t ht1 ht2
        have a1 := h1 t ht1
        have a2 := h2 t ht2
        have a3 := hy.2
        rw [abs_le] at a1 a2
        rw [lt_abs] at a3
        omega
      rw [card_union_of_disjoint hdisj, c1, c2, pow_succ]
      ring

variable (Q) in
/-- A bound on the number of witness sets. -/
def NN : ℕ → ℕ
  | 0 => 1
  | k + 1 => NN k * (13 * Q ^ k) * NN k

theorem card_ring_le (hQ : 1 ≤ Q) (k : ℕ) (x : ℤ) : (ring Q k x).card ≤ 13 * Q ^ k := by
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  have : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast hQ)
  have h : (x + LL Q k + 1 - (x - LL Q k)) = 12 * (Q : ℤ) ^ k + 1 := by simp only [LL]; ring
  rw [h]
  have h2 : (12 * (Q : ℤ) ^ k + 1).toNat = 12 * Q ^ k + 1 := by
    rw [show (12 * (Q : ℤ) ^ k + 1) = ((12 * Q ^ k + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [h2]
  have : 1 ≤ Q ^ k := Nat.one_le_pow _ _ (by omega)
  omega

theorem card_trees_le (hQ : 1 ≤ Q) (k : ℕ) (x : ℤ) : (Trees Q k x).card ≤ NN Q k := by
  induction k generalizing x with
  | zero => simp [Trees, NN]
  | succ k ih =>
    simp only [Trees, NN]
    refine (card_biUnion_le).trans ?_
    calc ∑ T ∈ Trees Q k x, ((ring Q k x).biUnion fun y =>
          (Trees Q k y).image fun T' => T ∪ T').card
        ≤ ∑ _T ∈ Trees Q k x, (13 * Q ^ k) * NN Q k := by
          refine sum_le_sum fun T _ => (card_biUnion_le).trans ?_
          calc ∑ y ∈ ring Q k x, ((Trees Q k y).image fun T' => T ∪ T').card
              ≤ ∑ _y ∈ ring Q k x, NN Q k :=
                sum_le_sum fun y _ => card_image_le.trans (ih y)
            _ = (ring Q k x).card * NN Q k := by rw [sum_const, smul_eq_mul]
            _ ≤ (13 * Q ^ k) * NN Q k := Nat.mul_le_mul_right _ (card_ring_le hQ k x)
      _ = (Trees Q k x).card * ((13 * Q ^ k) * NN Q k) := by rw [sum_const, smul_eq_mul]
      _ ≤ NN Q k * ((13 * Q ^ k) * NN Q k) := Nat.mul_le_mul_right _ (ih x)
      _ = NN Q k * (13 * Q ^ k) * NN Q k := by ring

theorem NN_bound (k : ℕ) : NN Q k * (13 * Q ^ (k + 1)) ≤ (13 * Q) ^ (2 ^ k) := by
  induction k with
  | zero => simp [NN]
  | succ k ih =>
    simp only [NN]
    calc NN Q k * (13 * Q ^ k) * NN Q k * (13 * Q ^ (k + 1 + 1))
        = (NN Q k * (13 * Q ^ (k + 1))) * (NN Q k * (13 * Q ^ (k + 1))) := by ring
      _ ≤ (13 * Q) ^ (2 ^ k) * (13 * Q) ^ (2 ^ k) := Nat.mul_le_mul ih ih
      _ = (13 * Q) ^ (2 ^ (k + 1)) := by rw [← pow_add, pow_succ, mul_two]

theorem NN_le (hQ : 1 ≤ Q) (k : ℕ) : NN Q k ≤ (13 * Q) ^ (2 ^ k) := by
  have := NN_bound (Q := Q) k
  have h : 1 ≤ 13 * Q ^ (k + 1) := by
    have : 1 ≤ Q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  calc NN Q k = NN Q k * 1 := (mul_one _).symm
    _ ≤ NN Q k * (13 * Q ^ (k + 1)) := Nat.mul_le_mul_left _ h
    _ ≤ _ := this

/-! ### Independent errors on a window -/

section Prob

variable (W : Finset ℤ) (p : ℝ)

/-- The probability of the error set `E ⊆ W` when every edge of `W` carries an error
independently with probability `p`. -/
def wt (E : Finset ℤ) : ℝ := p ^ E.card * (1 - p) ^ (W.card - E.card)

open Classical in
/-- The probability of an event. -/
noncomputable def prob (A : Finset ℤ → Prop) : ℝ := ∑ E ∈ W.powerset.filter A, wt W p E

variable {W p}

theorem prob_eq (A : Finset ℤ → Prop) [DecidablePred A] :
    prob W p A = ∑ E ∈ W.powerset.filter A, wt W p E := by
  unfold prob
  congr

theorem wt_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset ℤ) : 0 ≤ wt W p E := by
  unfold wt
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem prob_univ : prob W p (fun _ => True) = 1 := by
  rw [prob_eq, filter_true_of_mem (fun _ _ => trivial)]
  unfold wt
  rw [sum_pow_mul_eq_add_pow]
  simp

theorem prob_mono (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A B : Finset ℤ → Prop}
    (h : ∀ E ⊆ W, A E → B E) : prob W p A ≤ prob W p B := by
  classical
  unfold prob
  refine sum_le_sum_of_subset_of_nonneg (fun E hE => ?_) (fun E _ _ => wt_nonneg hp0 hp1 E)
  rw [mem_filter, mem_powerset] at hE ⊢
  exact ⟨hE.1, h E hE.1 hE.2⟩

/-- **Union bound.** -/
theorem prob_exists_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {α : Type*} (s : Finset α)
    (A : α → Finset ℤ → Prop) :
    prob W p (fun E => ∃ a ∈ s, A a E) ≤ ∑ a ∈ s, prob W p (A a) := by
  classical
  unfold prob
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun E _ => ?_
  split_ifs with h
  · obtain ⟨a, ha, hA⟩ := h
    calc wt W p E = if A a E then wt W p E else 0 := by
          rw [ite_eq_left_iff.2 (fun h => absurd hA h)]
      _ ≤ ∑ b ∈ s, if A b E then wt W p E else 0 :=
        single_le_sum (f := fun b => if A b E then wt W p E else 0)
          (fun b _ => by split_ifs <;> simp [wt_nonneg hp0 hp1]) ha
  · exact sum_nonneg fun b _ => by split_ifs <;> simp [wt_nonneg hp0 hp1]

/-- A given set of `n` edges carries errors with probability at most `p^n`. -/
theorem prob_subset_le (hp0 : 0 ≤ p) (T : Finset ℤ) :
    prob W p (T ⊆ ·) ≤ p ^ T.card := by
  by_cases hTW : T ⊆ W
  · have himg : W.powerset.filter (T ⊆ ·) = (W \ T).powerset.image (T ∪ ·) := by
      ext E
      simp only [mem_filter, mem_powerset, mem_image]
      constructor
      · rintro ⟨hEW, hTE⟩
        refine ⟨E \ T, sdiff_subset_sdiff hEW subset_rfl, ?_⟩
        exact union_sdiff_of_subset hTE
      · rintro ⟨F, hF, rfl⟩
        exact ⟨union_subset hTW (hF.trans sdiff_subset), subset_union_left⟩
    have hinj : Set.InjOn (T ∪ ·) ((W \ T).powerset : Set (Finset ℤ)) := by
      intro F hF F' hF' h
      simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hF hF'
      have h1 : Disjoint T F := disjoint_of_subset_right hF disjoint_sdiff
      have h2 : Disjoint T F' := disjoint_of_subset_right hF' disjoint_sdiff
      simp only at h
      rw [← union_sdiff_cancel_left h1, ← union_sdiff_cancel_left h2, h]
    rw [prob_eq, himg, sum_image hinj]
    have hcard : ∀ F ∈ (W \ T).powerset, wt W p (T ∪ F) =
        p ^ T.card * (p ^ F.card * (1 - p) ^ ((W \ T).card - F.card)) := by
      intro F hF
      rw [mem_powerset] at hF
      have h1 : Disjoint T F := disjoint_of_subset_right hF disjoint_sdiff
      have h2 := card_le_card hF
      have h3 : (W \ T).card = W.card - T.card := card_sdiff_of_subset hTW
      have h4 := card_le_card hTW
      unfold wt
      rw [card_union_of_disjoint h1, pow_add, h3]
      have : W.card - (T.card + F.card) = W.card - T.card - F.card := by omega
      rw [this]
      ring
    rw [sum_congr rfl hcard, ← mul_sum, sum_pow_mul_eq_add_pow]
    simp
  · have : W.powerset.filter (T ⊆ ·) = ∅ := by
      ext E
      simp only [mem_filter, mem_powerset, notMem_empty, iff_false, not_and]
      exact fun hEW hTE => hTW (hTE.trans hEW)
    rw [prob_eq, this, sum_empty]
    positivity

/-- **The probability that some error survives the construction to level `K + 1`.** -/
theorem prob_R_nonempty_le (hQ : 16 ≤ Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    prob W p (fun E => (R Q E (K + 1)).Nonempty) ≤ W.card * (13 * Q * p) ^ (2 ^ (K + 1)) := by
  have hQ1 : 1 ≤ Q := by omega
  calc prob W p (fun E => (R Q E (K + 1)).Nonempty)
      ≤ prob W p (fun E => ∃ x ∈ W, ∃ T ∈ Trees Q (K + 1) x, T ⊆ E) := by
        refine prob_mono hp0 hp1 fun E hEW ⟨x, hx⟩ => ?_
        have hxE : x ∈ E := R_antitone E (Nat.zero_le _) hx
        exact ⟨x, hEW hxE, exists_tree hQ1 hx⟩
    _ ≤ ∑ x ∈ W, prob W p (fun E => ∃ T ∈ Trees Q (K + 1) x, T ⊆ E) :=
        prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ x ∈ W, ∑ T ∈ Trees Q (K + 1) x, prob W p (T ⊆ ·) :=
        sum_le_sum fun x _ => prob_exists_le hp0 hp1 _ _
    _ ≤ ∑ x ∈ W, ∑ _T ∈ Trees Q (K + 1) x, p ^ (2 ^ (K + 1)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun T hT => ?_
        rw [← (tree_props hQ hT).2]
        exact prob_subset_le hp0 T
    _ ≤ ∑ _x ∈ W, ((13 * Q : ℕ) : ℝ) ^ (2 ^ (K + 1)) * p ^ (2 ^ (K + 1)) := by
        refine sum_le_sum fun x _ => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := (card_trees_le hQ1 (K + 1) x).trans (NN_le hQ1 (K + 1))
        exact_mod_cast this
    _ = W.card * (13 * Q * p) ^ (2 ^ (K + 1)) := by
        rw [sum_const, nsmul_eq_mul, mul_pow]
        push_cast
        ring

/-- **Background clearing for independent errors.** Let `Q ≥ 16`. If every edge of a window `W`
carries an error independently with probability `p`, then with probability at least
`1 - |W| (13 Q p)^(2^(K+1))` the error set is cleared by Lake's rule at infinite speed within
`2 Q^K` steps (and stays empty afterwards). Every error at every time lies within distance `t` of an
initial error (`exists_near_of_mem_iterate`), so it moves by at most `2 Q^K`. -/
theorem prob_not_cleared_le (hQ : 16 ≤ Q) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    prob W p (fun E => ¬ ∀ t, 2 * Q ^ K ≤ t → step^[t] E = ∅) ≤
      W.card * (13 * Q * p) ^ (2 ^ (K + 1)) := by
  refine (prob_mono hp0 hp1 fun E _ hE => ?_).trans (prob_R_nonempty_le hQ hp0 hp1 K)
  rw [← ne_empty_iff_nonempty]
  intro h
  exact hE fun t ht => clear (by omega) h ht

end Prob

end Gacs

end LakeInf
