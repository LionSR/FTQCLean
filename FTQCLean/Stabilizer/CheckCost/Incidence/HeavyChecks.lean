/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckSphere

/-!
# How many of the measured checks must be heavy?

The entropy loss on a Pauli sphere controls a moment of the full
row-weight distribution. In particular, the cost cannot be carried
by just a few long rows. The measurement list may be redundant.
-/

open Finset Real Symp QHBCrude QCode.Sphere

noncomputable section

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {g : κ → Symp ι F2} {A : Finset (Symp ι F2)} {ε C : ℝ} {t : ℕ}

/-- The moment bound before applying Jensen to the whole basis. -/
theorem partial_moment (ht : t ≤ Fintype.card ι) (ha : A ⊆ sphere ι t)
    (hi : Set.InjOn (readout g) A) (he : ε < 1)
    (hsize : (1 - ε) * w t (Fintype.card ι) ≤ (#A : ℝ)) (hr : 0 < Fintype.card κ)
    (hc : 0 < C) (hp : 0 < width (Fintype.card ι) t C) :
    ∑ j, outside (Fintype.card ι) t (weight (g j)) C ^ t ≤
      Fintype.card κ * budget (Fintype.card ι) t (Fintype.card κ) C ε := by
  let r : ℝ := Fintype.card κ
  let n := Fintype.card ι
  let u := ∑ j, |bias n (weight (g j)) t|
  have hr' : 0 < r := by unfold r; positivity
  have hh := partial_entropy ht ha hi he hsize (q := u / r) (mul_div_cancel₀ _ hr'.ne').le
  have hs : (max 0 (u / r - ε)) ^ 2 ≤ 2 * (log 2 - log ((1 - ε) * w t n) / r) := by
    change log ((1 - ε) * w t n) + r * (max 0 (u / r - ε)) ^ 2 / 2 ≤ r * log 2 at hh
    generalize max 0 (u / r - ε) = x at hh ⊢
    field_simp
    linarith only [hh]
  have hu := (le_max_right _ _).trans (le_sqrt_of_sq_le hs)
  rw [sub_le_iff_le_add, div_le_iff₀ hr'] at hu
  have hm := sum_le_sum (s := univ) fun j _ => outside_pow_le ht (weight_le_card (g j)) hc hp
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hm
  refine hm.trans ?_
  unfold budget
  unfold u r n at hu
  linarith only [hu]

end Symp.Checks

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {M : κ → Pauli ι}
  {ε C b u v : ℝ} {t : ℕ}

/-- The number of rows of weight at least `u`, counting multiplicity. -/
def heavy (M : κ → Pauli ι) (u : ℝ) : ℕ :=
  #(univ.filter fun j => u ≤ (M j).weight)

theorem heavy_anti (M : κ → Pauli ι) (huv : u ≤ v) : heavy M v ≤ heavy M u :=
  card_le_card fun _ hj => mem_filter.mpr ⟨mem_univ _, huv.trans (mem_filter.mp hj).2⟩

theorem heavy_cost (M : κ → Pauli ι) (u : ℝ) :
    heavy M u * u ≤ ((∑ j, (M j).weight : ℕ) : ℝ) := by
  rw [heavy, ← nsmul_eq_mul, ← sum_const, Nat.cast_sum]
  exact (sum_le_sum fun _ hj => (mem_filter.mp hj).2).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)

/-- Exponential tail for rows below the threshold. -/
private theorem short_row {n a : ℕ} (ht : 0 < t) (hw : 0 < width n t C) (hb : 0 ≤ b)
    (hu : 4 * u * (t + b) ≤ width n t C * b) (ha : (a : ℝ) ≤ u) :
    exp (-b) ≤ outside n t a C ^ t := by
  have ht' : (0 : ℝ) < t := by positivity
  have hl : (t : ℝ) / (t + b) ≤ outside n t a C := by
    refine le_max_of_le_right ?_
    rw [div_le_div_iff₀ (by positivity) hw]
    have hh := le_abs_self (3 * (n : ℝ) - 4 * a)
    unfold width at hu ⊢
    linarith only [hu, mul_le_mul_of_nonneg_right ha (show 0 ≤ t + b by positivity),
      mul_le_mul_of_nonneg_right hh (show 0 ≤ t + b by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl _)
  have he : exp (-(b / t)) ≤ (t : ℝ) / (t + b) := by
    rw [exp_neg, ← one_div]
    have hh := one_div_le_one_div_of_le (by positivity) (add_one_le_exp (b / t))
    refine hh.trans_eq ?_
    field_simp
    ring
  have hh := pow_le_pow_left₀ (exp_pos _).le he t
  rwa [← exp_natCast_mul, mul_neg, mul_div_cancel₀ _ ht'.ne'] at hh

/-- **Lower bound on the number of long checks.** The threshold
can be as large as `width · b / (4(t+b))`. Discarding redundant
rows lets us use the rank on the left for every generating list. -/
theorem ReadsLayer.heavy (h : S.ReadsLayer t ε) (hM : S.IsGeneratedBy M)
    (ht₀ : 0 < t) (ht : t ≤ S.numLogical) (he : ε < 1) (hr : 0 < S.rank)
    (hc : 0 < C) (hw : 0 < width S.numLogical t C) (hb : 0 ≤ b)
    (hu : 4 * u * (t + b) ≤ width S.numLogical t C * b) :
    S.rank * (1 - budget S.numLogical t S.rank C ε * exp b) ≤ StabCode.heavy M u := by
  obtain ⟨e, hB, -⟩ := hM.exists_basis_embedding
  obtain ⟨f, A, ha, hs, hi⟩ := h.injection hB.isGeneratedBy
  let g := fun j => comap f (M (e j)).toSymp
  have hm := Checks.partial_moment (g := g) (by simpa using ht) ha hi he
    (by simpa using hs) (by simpa) hc (by simpa using hw)
  simp only [Fintype.card_fin] at hm
  let P := fun j => u ≤ (M (e j)).weight
  let T := univ.filter fun j => ¬ P j
  have h₁ : (#T : ℝ) * exp (-b) ≤ S.rank * budget S.numLogical t S.rank C ε := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun j _ _ =>
      pow_nonneg (le_max_left _ _) _)).trans hm)
    refine sum_le_sum fun j hj => short_row ht₀ hw hb hu ?_
    have hv : (M (e j)).weight < u := lt_of_not_ge (mem_filter.mp hj).2
    exact (Nat.cast_le.mpr (weight_comap_le f (M (e j)).toSymp)).trans hv.le
  have h₂ : #(univ.filter P) ≤ StabCode.heavy M u :=
    card_le_card_of_injOn e (fun _ hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
      e.injective.injOn
  have h₃ : S.rank ≤ StabCode.heavy M u + #T := by
    have hp := card_filter_add_card_filter_not (s := univ) P
    rw [card_univ, Fintype.card_fin] at hp
    exact hp.ge.trans (Nat.add_le_add_right h₂ _)
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h₁
  rify at h₃
  linarith only [h₁, h₃]

end StabCode
