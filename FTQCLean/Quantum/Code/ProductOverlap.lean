/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Singleton
import FTQCLean.ForMathlib.Probability.HammingConcentration

/-!
# A sharp product-overlap constraint from correctable regions

Project a basis word onto a nontrivial quantum code and let `P` be the
squared norm of the projection. Any other codeword orthogonal to this
projection has zero amplitude on the original word. On a correctable
region the two codewords have identical normalized marginals, and their
cross marginal vanishes.

If `P ≥ 1/2`, the probability that the other codeword agrees with the
basis word on the region exceeds its probability of agreement on the
complement by at least `P`. This yields a sharp bound for a cover by
correctable regions without requiring them to be disjoint.
-/

open Module Finset Matrix
open Finset.LocalAvoidance

namespace QCode

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The probability of passing the code test on a computational basis input. -/
noncomputable def basisOverlap (Q : QCode n) (x : n) : ℝ := (Q.projMatrix x x).re

omit [DecidableEq n] in
private theorem self_form (v : n → ℂ) :
    star v ⬝ᵥ v = ((∑ y, Complex.normSq (v y) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self]

theorem projMatrix_apply_self (Q : QCode n) (x : n) :
    Q.projMatrix x x = (Q.basisOverlap x : ℂ) := by
  have hh := congrFun (congrFun Q.conjTranspose_projMatrix x) x
  change star (Q.projMatrix x x) = Q.projMatrix x x at hh
  apply Complex.ext
  · rfl
  · have he := congrArg Complex.im hh
    simp only [Complex.star_def, Complex.conj_im] at he
    rw [Complex.ofReal_im]
    linarith

theorem basisOverlap_eq_sum (Q : QCode n) (x : n) :
    Q.basisOverlap x = ∑ y, Complex.normSq (Q.projMatrix y x) := by
  apply Complex.ofReal_injective
  rw [← projMatrix_apply_self, ← self_form (fun y => Q.projMatrix y x)]
  change Q.projMatrix x x = (Q.projMatrixᴴ * Q.projMatrix) x x
  rw [Q.conjTranspose_projMatrix, Q.projMatrix_mul_self]

theorem basisOverlap_eq_norm_sq (Q : QCode n) (x : n) :
    Q.basisOverlap x = ‖WithLp.toLp 2 (Q.projMatrix.col x)‖ ^ 2 := by
  rw [basisOverlap_eq_sum, EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq _

private theorem orthogonal_row (u v : n → ℂ) (x : n)
    (ho : ∑ j, v j * star (u j) = 0) :
    Complex.normSq (u x) * Complex.normSq (v x) ≤
      (∑ j ∈ univ.erase x, Complex.normSq (u j)) *
        ∑ j ∈ univ.erase x, Complex.normSq (v j) := by
  let S := univ.erase x
  have hsum := sum_erase_add univ (fun j => v j * star (u j)) (mem_univ x)
  rw [ho, add_eq_zero_iff_eq_neg] at hsum
  have hle : ‖u x‖ * ‖v x‖ ≤ ∑ j ∈ S, ‖u j‖ * ‖v j‖ := by
    have hh := norm_sum_le S (fun j => v j * star (u j))
    simpa only [S, hsum, norm_neg, norm_mul, norm_star, mul_comm] using hh
  simp only [Complex.normSq_eq_norm_sq, ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hle 2).trans ?_
  exact sum_mul_sq_le_sq_mul_sq S (fun j => ‖u j‖) (fun j => ‖v j‖)

/-- A basis probability is between zero and one. -/
theorem basisOverlap_mem (Q : QCode n) (x : n) : Q.basisOverlap x ∈ Set.Icc (0 : ℝ) 1 := by
  have h : Complex.normSq (Q.projMatrix x x) ≤ ∑ y, Complex.normSq (Q.projMatrix y x) :=
    single_le_sum (f := fun y => Complex.normSq (Q.projMatrix y x))
      (fun y _ => Complex.normSq_nonneg _) (mem_univ x)
  rw [projMatrix_apply_self, Complex.normSq_ofReal, ← basisOverlap_eq_sum] at h
  constructor <;> nlinarith

/-- If the projection of a vector has zero amplitude at a word, the
vector's amplitude there is controlled by the rejection of that word. -/
theorem normSq_le_rejection_mul {Q : QCode n} {x : n} {w : n → ℂ}
    (h : (Q.projMatrix *ᵥ w) x = 0) :
    Complex.normSq (w x) ≤ (1 - Q.basisOverlap x) * ∑ y, Complex.normSq (w y) := by
  have hs := sum_erase_add univ (fun i => Complex.normSq (w i)) (mem_univ x)
  rcases (Q.basisOverlap_mem x).1.eq_or_lt with hp | hp
  · rw [← hp, sub_zero, one_mul]
    exact single_le_sum (f := fun i => Complex.normSq (w i))
      (fun i _ => Complex.normSq_nonneg _) (mem_univ x)
  have ho : ∑ j, w j * star (Q.projMatrix j x) = 0 := by
    simp_rw [← conjTranspose_apply, Q.conjTranspose_projMatrix, mul_comm (w _)]
    exact h
  have ht := orthogonal_row (fun j => Q.projMatrix j x) w x ho
  have hu := sum_erase_add univ (fun j => Complex.normSq (Q.projMatrix j x)) (mem_univ x)
  rw [← basisOverlap_eq_sum, projMatrix_apply_self, Complex.normSq_ofReal] at hu
  rw [projMatrix_apply_self, Complex.normSq_ofReal, eq_sub_of_add_eq hu,
    eq_sub_of_add_eq hs] at ht
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [DecidableEq n] [DecidableEq m] in
/-- At a chosen entry with mass `P²` in a matrix of norm squared `P`,
orthogonality of one row to all the rows of the second matrix bounds the
single-column mass of the latter. The row mass relation is the equality
of the two normalized row marginals. -/
private theorem column_bound (u v : m → n → ℂ) (x : m) (y : n) (P : ℝ)
    (hp : 0 < P) (hu : Complex.normSq (u x y) = P ^ 2) (hv : v x y = 0)
    (ho : ∀ i, ∑ j, v i j * star (u x j) = 0)
    (hr : (∑ j, Complex.normSq (u x j)) * (∑ i, ∑ j, Complex.normSq (v i j)) =
      P * ∑ j, Complex.normSq (v x j)) :
    let T := ∑ i, ∑ j, Complex.normSq (v i j)
    let B := ∑ j, Complex.normSq (v x j)
    P * T ≤ B ∧ P * (∑ i, Complex.normSq (v i y)) ≤ (1 - P) * (B - P * T) := by
  classical
  let A := ∑ j, Complex.normSq (u x j)
  let B (i : m) := ∑ j, Complex.normSq (v i j)
  let T := ∑ i, B i
  let c := ∑ j ∈ univ.erase y, Complex.normSq (u x j)
  have hc : 0 ≤ c := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have ha : c + P ^ 2 = A := by
    rw [← hu]
    exact sum_erase_add univ _ (mem_univ y)
  have ht : 0 ≤ T := sum_nonneg fun i _ => sum_nonneg fun j _ => Complex.normSq_nonneg _
  change A * T = P * B x at hr
  have hb : P * T ≤ B x := by
    apply (mul_le_mul_iff_right₀ hp).1
    linarith [mul_nonneg hc ht, congrArg (· * T) ha]
  have hs : (∑ i ∈ univ.erase x, B i) ≤ (1 - P) * T := by
    have he : (∑ i ∈ univ.erase x, B i) + B x = T := sum_erase_add _ _ (mem_univ x)
    linarith
  have hv' : ∑ i, Complex.normSq (v i y) = ∑ i ∈ univ.erase x, Complex.normSq (v i y) := by
    rw [← sum_erase_add univ _ (mem_univ x), hv]
    simp
  have hle : P ^ 2 * (∑ i, Complex.normSq (v i y)) ≤ c * ((1 - P) * T) := by
    rw [hv', Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hc)
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← hu]
    refine (orthogonal_row (u x) (v i) y (ho i)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => Complex.normSq_nonneg _) hc
  refine ⟨hb, ?_⟩
  change P * _ ≤ (1 - P) * (B x - P * T)
  apply (mul_le_mul_iff_right₀ hp).1
  have hct : c * T = P * (B x - P * T) := by linarith [congrArg (· * T) ha]
  linarith [congrArg ((1 - P) * ·) hct]

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {Q : QCode (ι → X)} {x : ι → X} {S : Finset ι}

private theorem agreement_cut (μ : (ι → X) → ℝ) (x : ι → X) (S : Finset ι) :
    let e := Register.cut (fun _ : ι => X) S
    agreementMass μ x S = (∑ j, μ (e.symm ((e x).1, j))) ∧
    agreementMass μ x Sᶜ = (∑ i, μ (e.symm (i, (e x).2))) := by
  intro e
  have h₁ (y : ι → X) : (∀ i ∈ S, x i = y i) ↔ (e x).1 = (e y).1 :=
    ⟨fun h => funext fun i => h i i.property, fun h i hi => congrFun h ⟨i, hi⟩⟩
  have h₂ (y : ι → X) : (∀ i ∈ Sᶜ, x i = y i) ↔ (e x).2 = (e y).2 := by
    simp only [mem_compl, e, Register.cut_snd_eq_iff]
  constructor
  · rw [agreementMass, sum_filter, ← e.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    simp [h₁]
  · rw [agreementMass, sum_filter, ← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [h₂, Equiv.apply_symm_apply, sum_ite_eq, mem_univ, ite_true]

/-- A codeword vanishing at the chosen input must often agree with it
on a correctable region. Any excess over the code overlap controls the
probability of agreement on the complement. -/
theorem Detects.basisOverlap_compl (h : Q.Detects (supportedOperators (fun _ => X) S))
    (hp : 0 < Q.basisOverlap x) {v : (ι → X) → ℂ} (hv : v ∈ Q) (hvx : v x = 0) :
    let μ := fun y => Complex.normSq (v y)
    let P := Q.basisOverlap x
    P * (∑ y, μ y) ≤ agreementMass μ x S ∧
      P * agreementMass μ x Sᶜ ≤ (1 - P) * (agreementMass μ x S - P * (∑ y, μ y)) := by
  intro μ P
  let u := Q.projMatrix.col x
  have hu : u ∈ Q := by
    rw [show u = _ from (mulVec_single_one Q.projMatrix x).symm]
    exact Q.projMatrix_mulVec_mem _
  have huv : star u ⬝ᵥ v = 0 := by
    rw [show u = _ from (mulVec_single_one Q.projMatrix x).symm,
      ← star_dotProduct_conjTranspose_mulVec, Q.conjTranspose_projMatrix,
      Q.projMatrix_mulVec_of_mem hv,
      Pi.star_single, star_one, single_dotProduct, hvx, mul_zero]
  let e := Register.cut (fun _ : ι => X) S
  let a := (e x).1
  let b := (e x).2
  obtain ⟨ρ, hρ⟩ := exists_reducedOn_vecMulVec_eq h
  have hr (z : (ι → X) → ℂ) (hz : z ∈ Q) :
      ∑ j, Complex.normSq (z (e.symm (a, j))) =
        (∑ y, Complex.normSq (z y)) * (ρ a a).re := by
    have hh := congrArg (fun M => (M a a).re) (hρ z hz z hz)
    simpa only [reducedOn_apply, vecMulVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, self_form, Matrix.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul] using hh
  rw [(agreement_cut μ x S).1, (agreement_cut μ x S).2, ← e.symm.sum_comp μ,
    Fintype.sum_prod_type]
  refine column_bound (fun i j => u (e.symm (i, j))) (fun i j => v (e.symm (i, j)))
    a b _ hp ?_ ?_ ?_ ?_
  · rw [show e.symm (a, b) = x from e.symm_apply_apply x]
    change Complex.normSq (Q.projMatrix x x) = _
    rw [projMatrix_apply_self, Complex.normSq_ofReal, sq]
  · rw [show e.symm (a, b) = x from e.symm_apply_apply x, hvx]
  · intro i
    have hh := congrFun (congrFun (hρ u hu v hv) i) a
    rw [huv, zero_smul] at hh
    exact hh
  · rw [hr u hu, hr v hv, ← Fintype.sum_prod_type', e.symm.sum_comp (fun y =>
      Complex.normSq (v y)), show (∑ y, Complex.normSq (u y)) = Q.basisOverlap x from
        (Q.basisOverlap_eq_sum x).symm]
    ring

variable {β : Type*} [Fintype β]

omit [Fintype X] in
private theorem agree_cover_count (A : β → Finset ι) (hA : ∀ i, ∃ j, i ∈ A j)
    {y : ι → X} (hy : x ≠ y) :
    #{j | ∀ i ∈ A j, x i = y i} + 2 ≤
      Fintype.card β + #{j | ∀ i ∈ (A j)ᶜ, x i = y i} := by
  let p := fun j => ∀ i ∈ A j, x i = y i
  let B := univ.filter fun j => ¬ p j
  have hb : #{j | ∀ i ∈ A j, x i = y i} + B.card = Fintype.card β := by
    exact (card_filter_add_card_filter_not p).trans card_univ
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨j, hj⟩ := hA i
  have hj' : j ∈ B := mem_filter.mpr ⟨mem_univ _, fun hc => hi (hc i hj)⟩
  by_cases h : 2 ≤ B.card
  · omega
  have hc : j ∈ univ.filter fun j => ∀ i ∈ (A j)ᶜ, x i = y i := by
    refine mem_filter.mpr ⟨mem_univ _, fun t ht => ?_⟩
    obtain ⟨k, hk⟩ := hA t
    by_contra hn
    have hk' : k ∈ B := mem_filter.mpr ⟨mem_univ _, fun H => hn (H t hk)⟩
    have he := card_le_one.mp (show B.card ≤ 1 by omega) j hj' k hk'
    exact mem_compl.mp ht (he.symm ▸ hk)
  have h₁ : 0 < B.card := card_pos.mpr ⟨j, hj'⟩
  have h₂ : 0 < #{j | ∀ i ∈ (A j)ᶜ, x i = y i} := card_pos.mpr ⟨j, hc⟩
  omega

omit [DecidableEq n] [Fintype n] in
/-- A code can avoid any list of fewer basis words than its dimension. -/
theorem exists_avoiding {γ : Type*} [Fintype γ] {R : QCode n}
    (z : γ → n) (hR : Fintype.card γ < finrank ℂ R) :
    ∃ v ∈ R, (∀ i, v (z i) = 0) ∧ v ≠ 0 := by
  let f : R →ₗ[ℂ] (γ → ℂ) := LinearMap.pi fun i => (LinearMap.proj (z i)).comp R.subtype
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [Module.finrank_pi] at hh
    omega
  obtain ⟨v, hv, hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v, v.property, fun i => congrFun (LinearMap.mem_ker.mp hv) i,
    fun he => hv' (Subtype.ext he)⟩

/-- A cost for disagreement on a region, with an additional charge if
all disagreements are confined to that region. -/
noncomputable def regionalCost (x y : ι → X) (S : Finset ι) (a b : ℝ) : ℝ :=
  a - (if ∀ i ∈ S, x i = y i then a else 0) + (if ∀ i ∈ Sᶜ, x i = y i then b else 0)

private theorem regionalCost_le (h : Q.Detects (supportedOperators (fun _ => X) S))
    (hp : 0 < Q.basisOverlap x) {v : (ι → X) → ℂ} (hv : v ∈ Q) (hvx : v x = 0)
    {a b : ℝ} (hb : 0 ≤ b) (hc : (1 - Q.basisOverlap x) * b ≤ Q.basisOverlap x * a) :
    let μ := fun y => Complex.normSq (v y)
    ∑ y, regionalCost x y S a b * μ y ≤ (1 - Q.basisOverlap x) * a * ∑ y, μ y := by
  intro μ
  obtain ⟨hl, hu⟩ := h.basisOverlap_compl hp hv hvx
  change Q.basisOverlap x * (∑ y, μ y) ≤ agreementMass μ x S at hl
  change Q.basisOverlap x * agreementMass μ x Sᶜ ≤
    (1 - Q.basisOverlap x) * (agreementMass μ x S - Q.basisOverlap x * (∑ y, μ y)) at hu
  have hs (S : Finset ι) (w : ℝ) :
      (∑ y, (if ∀ i ∈ S, x i = y i then w else 0) * μ y) = w * agreementMass μ x S := by
    simp only [agreementMass, sum_filter, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [regionalCost, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, hs, ← mul_sum]
  apply (mul_le_mul_iff_right₀ hp).1
  linarith [mul_le_mul_of_nonneg_right hu hb,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hl)]

/-- **Weighted product-overlap bound.** Suppose that outside a list
of fewer than `K` configurations, every word incurs cost at least `r`.
Each region must be correctable. Its cost is `a` for a disagreement on
it and an additional `b` for agreement everywhere else, with
`(1−P)b ≤ P a`. Then `r ≤ (1−P) ∑ a`. The exceptional list must
contain the chosen word. -/
theorem basisOverlap_weighted {γ : Type*} [Fintype γ] (z : γ → (ι → X))
    (hk : Fintype.card γ < finrank ℂ Q) (hx : x ∈ Set.range z)
    (A : β → Finset ι) (hd : ∀ j, Q.Detects (supportedOperators (fun _ => X) (A j)))
    (hp : 0 < Q.basisOverlap x) (a b : β → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, (1 - Q.basisOverlap x) * b i ≤ Q.basisOverlap x * a i)
    {r : ℝ} (hr : ∀ y ∉ Set.range z, r ≤ ∑ j, regionalCost x y (A j) (a j) (b j)) :
    r ≤ (1 - Q.basisOverlap x) * ∑ j, a j := by
  obtain ⟨v, hv, hvz, hv₀⟩ := exists_avoiding z hk
  have hz (y : ι → X) (hy : y ∈ Set.range z) : v y = 0 := by
    obtain ⟨i, rfl⟩ := hy
    exact hvz i
  let μ := fun y => Complex.normSq (v y)
  have hn : ∀ y, 0 ≤ μ y := fun _ => Complex.normSq_nonneg _
  have ht : 0 < ∑ y, μ y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₀
    exact sum_pos' (fun _ _ => hn _) ⟨i, mem_univ _, (hn i).lt_of_ne
      (fun he => hi (Complex.normSq_eq_zero.mp he.symm))⟩
  apply (mul_le_mul_iff_left₀ ht).1
  calc
    _ ≤ ∑ y, (∑ j, regionalCost x y (A j) (a j) (b j)) * μ y := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : y ∈ Set.range z
      · simp [μ, hz y hy]
      · exact mul_le_mul_of_nonneg_right (hr y hy) (hn y)
    _ ≤ _ := by
      simp only [sum_mul]
      rw [sum_comm, mul_sum univ a _, sum_mul]
      exact sum_le_sum fun i _ => regionalCost_le (hd i) hp hv (hz _ hx) (hb i) (hc i)

/-- On any nontrivial quantum code, the squared overlap of a basis word
with the whole code is at most `1 − 2/m` if there is a cover by `m ≥ 4`
correctable regions. More generally the same conclusion holds for any
number of regions as long as the overlap is at least one half. -/
theorem basisOverlap_cover (hk : 2 ≤ finrank ℂ Q) (A : β → Finset ι)
    (hA : ∀ i, ∃ j, i ∈ A j)
    (hd : ∀ j, Q.Detects (supportedOperators (fun _ => X) (A j)))
    (hp : 4 ≤ Fintype.card β ∨ 1 ≤ 2 * Q.basisOverlap x) :
    (Fintype.card β : ℝ) * Q.basisOverlap x + 2 ≤ Fintype.card β := by
  by_cases h : 1 ≤ 2 * Q.basisOverlap x
  · have hh := basisOverlap_weighted (Q := Q) (fun _ : Unit => x)
      (by rw [Fintype.card_unit]; exact hk)
      (show x ∈ Set.range (fun _ : Unit => x) from ⟨(), rfl⟩) A hd (by linarith)
      (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => by linarith)
      (r := 2) (by
        intro y hy
        have hc : (#{j | ∀ i ∈ A j, x i = y i} : ℝ) + 2 ≤
            (Fintype.card β : ℝ) + (#{j | ∀ i ∈ (A j)ᶜ, x i = y i} : ℝ) := by
          exact_mod_cast agree_cover_count A hA (show x ≠ y from fun h => hy ⟨(), h⟩)
        simp only [regionalCost, sum_add_distrib, sum_sub_distrib, sum_boole, sum_const,
          nsmul_eq_mul, mul_one, card_univ]
        linarith)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hh
    linarith
  · have hh : (4 : ℝ) ≤ Fintype.card β := by exact_mod_cast hp.resolve_right h
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg
      (α := ℝ) (Fintype.card β))]

/-- Distance two already implies a loss of at least `2/n` in product
overlap for a code of dimension at least two on `n ≥ 4` sites. -/
theorem DistGE.basisOverlap_le (hd : Q.DistGE 2) (hk : 2 ≤ finrank ℂ Q)
    (hn : 4 ≤ Fintype.card ι) (x : ι → X) :
    (Fintype.card ι : ℝ) * Q.basisOverlap x + 2 ≤ Fintype.card ι :=
  basisOverlap_cover hk (fun i => {i}) (fun i => ⟨i, mem_singleton_self i⟩)
    (fun i => hd {i} (by simp)) (.inl hn)

end QCode
