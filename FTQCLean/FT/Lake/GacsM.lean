/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Lake.BackgroundProb

/-!
# The Gács-type construction with a general isolation constant

The construction of `FTQCLean.FT.Lake.BackgroundProb` (namespace `LakeInf.Gacs`), with isolation
radius `LL k = (μ + 1) Q^k` instead of `6 Q^k`. The islands have widths `2 Q^k` and isolation
`μ Q^k` (`LakeInf.GacsM.islands`). For `Q ≥ 2μ + 3`, a survivor at level `k` has a witness set of
`2^k` errors (`LakeInf.GacsM.tree_props`), with at most `((2μ + 3) Q)^(2^k)` witness sets per root
(`LakeInf.GacsM.card_trees_le`, `LakeInf.GacsM.NN_le`). This is what Lake's decoder at finite speed
needs: its phases require isolation larger by a factor of order `v`
(`FTQCLean.FT.Lake.FiniteVBackground`).
-/

open Finset

namespace LakeInf

-- The Gács-type construction of `FTQCLean.FT.Lake.BackgroundProb` with isolation `μ Q^k`.
namespace GacsM

variable (Q μ : ℕ)

/-- The isolation radius at level `k`. -/
def LL (k : ℕ) : ℤ := ((μ : ℤ) + 1) * (Q : ℤ) ^ k

/-- A point `x` of `S` is good at level `k` if every point of `S` within `LL k` of `x` is within
`Gacs.hh k` of `x`. -/
def Good (S : Finset ℤ) (k : ℕ) (x : ℤ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, |y - x| ≤ LL Q μ k → |y - x| ≤ Gacs.hh Q k

open Classical in
/-- The errors not yet assigned to an island of level `< k`. -/
noncomputable def R (E : Finset ℤ) : ℕ → Finset ℤ
  | 0 => E
  | k + 1 => (R E k).filter fun y => ¬ ∃ x ∈ R E k, Good Q μ (R E k) k x ∧ |y - x| ≤ Gacs.hh Q k

open Classical in
/-- The islands: index `(k, x)`, level `k`, the points of `R k` within `Gacs.hh k` of a good point
`x`. -/
noncomputable def P (E : Finset ℤ) (i : ℕ × ℤ) : Finset ℤ :=
  if Good Q μ (R Q μ E i.1) i.1 i.2 then (R Q μ E i.1).filter fun y => |y - i.2| ≤ Gacs.hh Q i.1
    else ∅

variable {Q μ}

theorem R_succ_subset (E : Finset ℤ) (k : ℕ) : R Q μ E (k + 1) ⊆ R Q μ E k := by
  classical
  exact filter_subset _ _

theorem R_antitone (E : Finset ℤ) {k k' : ℕ} (h : k ≤ k') : R Q μ E k' ⊆ R Q μ E k := by
  induction k', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ k' _ ih => exact (R_succ_subset E k').trans ih

theorem hh_nonneg (hQ : 1 ≤ Q) (k : ℕ) : 0 ≤ Gacs.hh Q k := by
  unfold Gacs.hh
  have : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast hQ)
  omega

theorem islands (hQ : 1 ≤ Q) (E : Finset ℤ) :
    Islands Prod.fst (fun i : ℕ × ℤ => i.2 - Gacs.hh Q i.1) (fun i => i.2 + Gacs.hh Q i.1 + 1) (P Q
      μ E)
      (fun k => 2 * (Q : ℤ) ^ k) (fun k => (μ : ℤ) * (Q : ℤ) ^ k) where
  sub i y hy := by
    unfold P at hy
    split_ifs at hy with h
    · rw [mem_filter, abs_le] at hy
      rw [mem_Ico]
      omega
    · simp at hy
  le i := by have := hh_nonneg hQ i.1; omega
  width i := by simp only [Gacs.hh]; omega
  iso i j hne hl e he := by
    obtain ⟨k, x⟩ := i
    obtain ⟨k', x'⟩ := j
    simp only at hl ⊢
    have hgood : Good Q μ (R Q μ E k) k x := by
      by_contra h
      unfold P at hne
      simp [h] at hne
    have heR : e ∈ R Q μ E k := by
      unfold P at he
      split_ifs at he
      · exact R_antitone E hl (mem_filter.1 he).1
      · simp at he
    by_cases hd : |e - x| ≤ LL Q μ k
    · left
      simp only [P, hgood, ↓reduceIte, mem_filter]
      exact ⟨heR, hgood.2 e heR hd⟩
    · right
      simp only [LL, not_le, lt_abs] at hd
      simp only [Gacs.hh]
      have e1 : ((μ : ℤ) + 1) * (Q : ℤ) ^ k = (μ : ℤ) * (Q : ℤ) ^ k + (Q : ℤ) ^ k := by ring
      omega

/-- If no error survives to level `K + 1`, every error belongs to an island of level `≤ K`. -/
theorem cover {E : Finset ℤ} {K : ℕ} (hK : R Q μ E (K + 1) = ∅) :
    ∀ e ∈ E, ∃ j, e ∈ P Q μ E j := by
  intro e he
  have : ∃ k, e ∉ R Q μ E (k + 1) := ⟨K, by rw [hK]; exact notMem_empty e⟩
  let k := Nat.find this
  have hk : e ∉ R Q μ E (k + 1) := Nat.find_spec this
  have heR : e ∈ R Q μ E k := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0]; exact he
    · have := Nat.find_min this (show k - 1 < k by omega)
      push Not at this
      rwa [Nat.sub_add_cancel hpos] at this
  have : ∃ x ∈ R Q μ E k, Good Q μ (R Q μ E k) k x ∧ |e - x| ≤ Gacs.hh Q k := by
    by_contra h
    exact hk (by simp only [R, mem_filter]; exact ⟨heR, h⟩)
  obtain ⟨x, -, hx, hex⟩ := this
  refine ⟨(k, x), ?_⟩
  simp only [P, hx, ↓reduceIte, mem_filter]
  exact ⟨heR, hex⟩

theorem levels {E : Finset ℤ} {K : ℕ} (hK : R Q μ E (K + 1) = ∅) :
    ∀ i, (P Q μ E i).Nonempty → i.1 ≤ K := by
  rintro ⟨k, x⟩ ⟨e, he⟩
  by_contra h
  push Not at h
  unfold P at he
  split_ifs at he
  · have := R_antitone E (show K + 1 ≤ k by omega) (mem_filter.1 he).1
    rw [hK] at this
    exact notMem_empty e this
  · simp at he

/-- **Witness.** A survivor at level `k + 1` was a survivor at level `k` with another survivor at
distance in `(Gacs.hh k, LL k]`. -/
theorem witness (hQ : 1 ≤ Q) {E : Finset ℤ} {k : ℕ} {x : ℤ} (hx : x ∈ R Q μ E (k + 1)) :
    x ∈ R Q μ E k ∧ ∃ y ∈ R Q μ E k, Gacs.hh Q k < |y - x| ∧ |y - x| ≤ LL Q μ k := by
  simp only [R, mem_filter] at hx
  refine ⟨hx.1, ?_⟩
  by_contra h
  push Not at h
  refine hx.2 ⟨x, hx.1, ⟨hx.1, fun y hy hyx => ?_⟩, by simp [hh_nonneg hQ]⟩
  by_contra h'
  exact absurd (h y hy (not_le.1 h')) (not_lt.2 hyx)

/-! ### Witness trees -/

variable (Q μ) in
/-- The possible partners of `x` at level `k`. -/
noncomputable def ring (k : ℕ) (x : ℤ) : Finset ℤ :=
  (Icc (x - LL Q μ k) (x + LL Q μ k)).filter fun y => Gacs.hh Q k < |y - x|

variable (Q μ) in
/-- The witness sets of a survivor at level `k` rooted at `x`. -/
noncomputable def Trees : ℕ → ℤ → Finset (Finset ℤ)
  | 0, x => {{x}}
  | k + 1, x => (Trees k x).biUnion fun T =>
      (ring Q μ k x).biUnion fun y => (Trees k y).image fun T' => T ∪ T'

theorem exists_tree (hQ : 1 ≤ Q) {E : Finset ℤ} {k : ℕ} {x : ℤ} (hx : x ∈ R Q μ E k) :
    ∃ T ∈ Trees Q μ k x, T ⊆ E := by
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

variable (Q μ) in
/-- The radius of a witness set at level `k`. -/
def SS : ℕ → ℤ
  | 0 => 0
  | k + 1 => SS k + LL Q μ k

theorem SS_nonneg (k : ℕ) : 0 ≤ SS Q μ k := by
  induction k with
  | zero => simp [SS]
  | succ k ih =>
    simp only [SS, LL]
    have : (0 : ℤ) ≤ ((μ : ℤ) + 1) * (Q : ℤ) ^ k := by positivity
    linarith

theorem SS_le (hQ : 2 * μ + 3 ≤ Q) (k : ℕ) : 2 * SS Q μ k ≤ Gacs.hh Q k := by
  have hQ' : (2 * μ + 3 : ℤ) ≤ Q := by exact_mod_cast hQ
  have key : ∀ k, ((Q : ℤ) - 1) * SS Q μ k ≤ ((μ : ℤ) + 1) * ((Q : ℤ) ^ k - 1) := by
    intro k
    induction k with
    | zero => simp [SS]
    | succ k ih =>
      simp only [SS, LL, pow_succ]
      have hq : (0 : ℤ) ≤ (Q : ℤ) ^ k := by positivity
      nlinarith
  have h0 := SS_nonneg (Q := Q) (μ := μ) k
  have := key k
  have h1 : (1 : ℤ) ≤ (Q : ℤ) ^ k := one_le_pow₀ (by omega)
  have h2 : 2 * ((μ : ℤ) + 1) * SS Q μ k ≤ ((Q : ℤ) - 1) * SS Q μ k :=
    mul_le_mul_of_nonneg_right (by omega) h0
  simp only [Gacs.hh]
  have hμ : (0 : ℤ) < (μ : ℤ) + 1 := by positivity
  nlinarith

/-- A witness set lies within `SS k` of its root and has `2^k` points. -/
theorem tree_props (hQ : 2 * μ + 3 ≤ Q) {k : ℕ} {x : ℤ} {T : Finset ℤ} (hT : T ∈ Trees Q μ k x) :
    (∀ t ∈ T, |t - x| ≤ SS Q μ k) ∧ T.card = 2 ^ k := by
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
        have : (0 : ℤ) ≤ LL Q μ k := by simp only [LL]; positivity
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

variable (Q μ) in
/-- A bound on the number of witness sets. -/
def NN : ℕ → ℕ
  | 0 => 1
  | k + 1 => NN k * ((2 * μ + 3) * Q ^ k) * NN k

theorem card_ring_le (hQ : 1 ≤ Q) (k : ℕ) (x : ℤ) :
    (ring Q μ k x).card ≤ (2 * μ + 3) * Q ^ k := by
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Icc]
  have h : (x + LL Q μ k + 1 - (x - LL Q μ k)) = (((2 * μ + 2) * Q ^ k + 1 : ℕ) : ℤ) := by
    simp only [LL]; push_cast; ring
  rw [h, Int.toNat_natCast]
  have : 1 ≤ Q ^ k := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem card_trees_le (hQ : 1 ≤ Q) (k : ℕ) (x : ℤ) : (Trees Q μ k x).card ≤ NN Q μ k := by
  induction k generalizing x with
  | zero => simp [Trees, NN]
  | succ k ih =>
    simp only [Trees, NN]
    refine (card_biUnion_le).trans ?_
    calc ∑ T ∈ Trees Q μ k x, ((ring Q μ k x).biUnion fun y =>
          (Trees Q μ k y).image fun T' => T ∪ T').card
        ≤ ∑ _T ∈ Trees Q μ k x, ((2 * μ + 3) * Q ^ k) * NN Q μ k := by
          refine sum_le_sum fun T _ => (card_biUnion_le).trans ?_
          calc ∑ y ∈ ring Q μ k x, ((Trees Q μ k y).image fun T' => T ∪ T').card
              ≤ ∑ _y ∈ ring Q μ k x, NN Q μ k :=
                sum_le_sum fun y _ => card_image_le.trans (ih y)
            _ = (ring Q μ k x).card * NN Q μ k := by rw [sum_const, smul_eq_mul]
            _ ≤ ((2 * μ + 3) * Q ^ k) * NN Q μ k := Nat.mul_le_mul_right _ (card_ring_le hQ k x)
      _ = (Trees Q μ k x).card * (((2 * μ + 3) * Q ^ k) * NN Q μ k) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ NN Q μ k * (((2 * μ + 3) * Q ^ k) * NN Q μ k) := Nat.mul_le_mul_right _ (ih x)
      _ = NN Q μ k * ((2 * μ + 3) * Q ^ k) * NN Q μ k := by ring

theorem NN_bound (k : ℕ) :
    NN Q μ k * ((2 * μ + 3) * Q ^ (k + 1)) ≤ ((2 * μ + 3) * Q) ^ (2 ^ k) := by
  induction k with
  | zero => simp [NN]
  | succ k ih =>
    simp only [NN]
    calc NN Q μ k * ((2 * μ + 3) * Q ^ k) * NN Q μ k * ((2 * μ + 3) * Q ^ (k + 1 + 1))
        = (NN Q μ k * ((2 * μ + 3) * Q ^ (k + 1))) *
            (NN Q μ k * ((2 * μ + 3) * Q ^ (k + 1))) := by ring
      _ ≤ ((2 * μ + 3) * Q) ^ (2 ^ k) * ((2 * μ + 3) * Q) ^ (2 ^ k) := Nat.mul_le_mul ih ih
      _ = ((2 * μ + 3) * Q) ^ (2 ^ (k + 1)) := by rw [← pow_add, pow_succ, mul_two]

theorem NN_le (hQ : 1 ≤ Q) (k : ℕ) : NN Q μ k ≤ ((2 * μ + 3) * Q) ^ (2 ^ k) := by
  have := NN_bound (Q := Q) (μ := μ) k
  have h : 1 ≤ (2 * μ + 3) * Q ^ (k + 1) := by
    have : 1 ≤ Q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc NN Q μ k = NN Q μ k * 1 := (mul_one _).symm
    _ ≤ NN Q μ k * ((2 * μ + 3) * Q ^ (k + 1)) := Nat.mul_le_mul_left _ h
    _ ≤ _ := this


end GacsM

end LakeInf
