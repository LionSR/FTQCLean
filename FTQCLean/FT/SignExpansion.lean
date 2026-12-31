/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic
import FTQCLean.FT.PeriodEvents
import FTQCLean.FT.Sweep.GatePulses

/-!
# Unitary noise with random signs

A noise term `exp(-i s θ O)` with an involution `O` and a random sign `s = ±1` is
`cos θ - i s sin θ O`. For a circuit with many such terms, with the signs `ε p`, the operator is a
sum `∑ F, (∏ p ∈ F, ε p) K F` over the sets `F` of terms that act.

* `SignExpansion`: this expansion, where the operator `K F` has only errors at the locations of the
  terms in `F`, and has the weight `∏ p ∈ F, π p * ∏ p ∉ F, (1 - π p)`, `π = sin² θ`.
* `SignExpansion.mul`, `signExpansion_const`, `signExpansion_period`: circuits are made of ideal
  operations and periods with commuting terms.
* `average_sign`: **the average over independent uniform signs removes the interference of different
  sets `F`.** So the state is that of stochastic noise with independent events `p` of the
  probability `π p`.
-/

open Finset Matrix LocalFamilies BathAmplitudes BathFamilies PeriodAmplitudes PeriodHamiltonian
  PeriodEvents NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace SignExpansions

/-! ### Signs -/

section Sign

variable {Ev : Type} [DecidableEq Ev]

/-- The product of the signs of the terms in `F`. -/
def signs (F : Finset Ev) (ε : Ev → Bool) : ℂ := ∏ p ∈ F, F2.boolSign ℂ (ε p)

theorem sgn_mul_self (b : Bool) : F2.boolSign ℂ b * F2.boolSign ℂ b = 1 := by cases b <;>
  simp [F2.boolSign]

omit [DecidableEq Ev] in
theorem star_signs (F : Finset Ev) (ε : Ev → Bool) : star (signs F ε) = signs F ε := by
  unfold signs
  rw [star_prod]
  exact prod_congr rfl fun p _ => by cases ε p <;> simp [F2.boolSign]

/-- **Different products of signs are orthogonal.** -/
theorem sum_signs_mul [Fintype Ev] (F G : Finset Ev) :
    ∑ ε : Ev → Bool, signs F ε * signs G ε = if F = G then (2 : ℂ) ^ Fintype.card Ev else 0 := by
  have h1 : ∀ ε : Ev → Bool, signs F ε * signs G ε =
      ∏ p, (if p ∈ F then F2.boolSign ℂ (ε p) else 1) * if p ∈ G then F2.boolSign ℂ (ε p) else 1 :=
        fun ε => by
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]; rfl
  simp only [h1]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => (univ : Finset Bool))
    fun p b => (if p ∈ F then F2.boolSign ℂ b else 1) * if p ∈ G then F2.boolSign ℂ b else 1]
  split_ifs with h
  · subst h
    rw [← card_univ, ← prod_const]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p ∈ F <;> norm_num [hp, F2.boolSign]
  · obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ F ↔ p ∈ G) := by
      by_contra hno; push Not at hno; exact h (Finset.ext hno)
    refine prod_eq_zero (mem_univ p) ?_
    by_cases h1 : p ∈ F <;> by_cases h2 : p ∈ G <;> simp [h1, h2, F2.boolSign] at hp ⊢

/-- **The average over the signs.** -/
theorem average_sign [Fintype Ev] {N : Type} (y : Finset Ev → N → ℂ) :
    ((2 : ℂ) ^ Fintype.card Ev)⁻¹ • ∑ ε : Ev → Bool, vecMulVec (∑ F, signs F ε • y F)
      (star (∑ F, signs F ε • y F)) = ∑ F, vecMulVec (y F) (star (y F)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul', star_signs, sum_mul_sum]
  rw [sum_comm]
  have h1 : ∀ F, ∑ ε : Ev → Bool, ∑ G, signs F ε * y F i * (signs G ε * star (y G j)) =
      (2 : ℂ) ^ Fintype.card Ev * (y F i * star (y F j)) := by
    intro F
    rw [sum_comm]
    calc _ = ∑ G, (∑ ε : Ev → Bool, signs F ε * signs G ε) * (y F i * star (y G j)) :=
          sum_congr rfl fun G _ => by rw [sum_mul]; exact sum_congr rfl fun ε _ => by ring
      _ = _ := by simp only [sum_signs_mul, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  simp only [h1]
  rw [← mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The weight of the set `F` of terms among the terms `A`. -/
def weight (π : Ev → ℝ) (A F : Finset Ev) : ℝ := ∏ p ∈ A, if p ∈ F then π p else 1 - π p

theorem weight_univ [Fintype Ev] (π : Ev → ℝ) (F : Finset Ev) :
    weight π univ F = faultWeight π F := by
  unfold weight faultWeight
  rw [prod_ite]
  congr 1
  · exact prod_congr (by ext; simp) fun _ _ => rfl
  · exact prod_congr (by ext; simp) fun _ _ => rfl

end Sign

/-! ### The expansion -/

variable {S X E Ev : Type} [DecidableEq S] [Zero X] [DecidableEq X] [Fintype E] [DecidableEq E]
  [DecidableEq Ev] {n m l : Type} [Fintype n] [Fintype m] [Fintype l] {R R' : Type} [Fintype R]
  [Fintype R']

/-- **The expansion of a circuit in the sets of noise terms.** `B` are the locations, `A` the noise
terms, `π` their probabilities, and `supp p` the locations of the term `p`. -/
structure SignExpansion (supp : Ev → Finset S) (π : Ev → ℝ) (B : Finset S) (A : Finset Ev)
    (K : Finset Ev → R → Matrix (n × E) (m × E) ℂ)
    (W : (Ev → Bool) → R → Matrix (n × E) (m × E) ℂ) (f : R → (S → X → ℂ) → Matrix n m ℂ) :
    Prop where
  depends : ∀ r, DependsOn B (f r)
  inter : ∀ F, K (F ∩ A) = K F
  mem : ∀ F r, K F r ∈ faultSpan E (f r) (F.biUnion supp ∩ B)
  norm : ∀ F x, nsq (fun r => K F r *ᵥ x) = weight π A F * (star x ⬝ᵥ x).re
  total : ∀ ε r, W ε r = ∑ F ∈ A.powerset, signs F ε • K F r

variable {supp : Ev → Finset S} {π : Ev → ℝ}

omit [DecidableEq E] in
/-- **Composition.** -/
theorem SignExpansion.mul {B B' : Finset S} {A A' : Finset Ev} (hB : Disjoint B B')
    (hA : Disjoint A A') {K : Finset Ev → R → Matrix (n × E) (m × E) ℂ}
    {W : (Ev → Bool) → R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    {K' : Finset Ev → R' → Matrix (m × E) (l × E) ℂ}
    {W' : (Ev → Bool) → R' → Matrix (m × E) (l × E) ℂ} {g : R' → (S → X → ℂ) → Matrix m l ℂ}
    (h : SignExpansion supp π B A K W f) (h' : SignExpansion supp π B' A' K' W' g) :
    SignExpansion supp π (B ∪ B') (A ∪ A') (fun F (q : R × R') => K F q.1 * K' F q.2)
      (fun ε q => W ε q.1 * W' ε q.2) fun q v => f q.1 v * g q.2 v where
  depends q := (h.depends q.1).mul (h'.depends q.2)
  inter F := by
    funext q
    have e1 : F ∩ (A ∪ A') ∩ A = F ∩ A := by rw [inter_assoc, union_inter_cancel_left]
    have e2 : F ∩ (A ∪ A') ∩ A' = F ∩ A' := by rw [inter_assoc, union_inter_cancel_right]
    rw [← h.inter (F ∩ (A ∪ A')), ← h'.inter (F ∩ (A ∪ A')), e1, e2, h.inter, h'.inter]
  mem F q := by
    have hM : K F q.1 ∈ faultSpan E (f q.1) (F.biUnion supp ∩ (B ∪ B') ∩ B) := by
      rw [inter_assoc, union_inter_cancel_left]; exact h.mem F q.1
    have hN : K' F q.2 ∈ faultSpan E (g q.2) (F.biUnion supp ∩ (B ∪ B') ∩ B') := by
      rw [inter_assoc, union_inter_cancel_right]; exact h'.mem F q.2
    exact mul_mem_faultSpan hB (h.depends q.1) (h'.depends q.2) hM hN
  norm F x := by
    calc nsq (fun q : R × R' => (K F q.1 * K' F q.2) *ᵥ x) =
          ∑ r', nsq fun r => K F r *ᵥ (K' F r' *ᵥ x) := by
            simp only [nsq, Fintype.sum_prod_type, mulVec_mulVec]
            exact sum_comm
      _ = weight π A F * nsq fun r' => K' F r' *ᵥ x := by
            rw [sum_congr rfl fun r' _ => h.norm F _, ← mul_sum]; rfl
      _ = _ := by rw [h'.norm, ← mul_assoc, weight, weight, weight, prod_union hA]
  total ε q := by
    rw [h.total, h'.total, Matrix.sum_mul, sum_congr rfl fun F _ => Matrix.mul_sum _ _ _]
    have h1 := sum_powerset_disjoint hA (empty_subset (A ∪ A')) fun F F' =>
      (signs F ε • K F q.1) * (signs F' ε • K' F' q.2)
    simp only [empty_subset, filter_true, empty_inter] at h1
    rw [← h1]
    refine sum_congr rfl fun F hF => ?_
    have h2 : signs F ε = signs (F ∩ A) ε * signs (F ∩ A') ε := by
      rw [signs, signs, signs, ← prod_union (hA.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, inter_eq_left.2 (mem_powerset.1 hF)]
    rw [h.inter, h'.inter, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2]

omit [DecidableEq E] in
theorem SignExpansion.reindex {B : Finset S} {A : Finset Ev}
    {K : Finset Ev → R → Matrix (n × E) (m × E) ℂ}
    {W : (Ev → Bool) → R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    (h : SignExpansion supp π B A K W f) (e : R' ≃ R) :
    SignExpansion supp π B A (fun F r => K F (e r)) (fun ε r => W ε (e r)) fun r => f (e r) where
  depends r := h.depends _
  inter F := by funext r; rw [h.inter]
  mem F r := h.mem F _
  norm F x := (e.sum_comp fun r => (star (K F r *ᵥ x) ⬝ᵥ (K F r *ᵥ x)).re).trans (h.norm F x)
  total ε r := h.total ε _

/-- An ideal operation. -/
theorem signExpansion_const [DecidableEq m] (supp : Ev → Finset S) (π : Ev → ℝ)
    {C : R → Matrix n m ℂ} (h : ∑ r, (C r)ᴴ * C r = 1) :
    SignExpansion (X := X) supp π ∅ ∅ (fun _ r => C r ⊗ₖ (1 : Matrix E E ℂ))
      (fun _ r => C r ⊗ₖ (1 : Matrix E E ℂ)) fun r _ => C r where
  depends _ _ _ _ := rfl
  inter _ := rfl
  mem F r := mem_faultSpan (f := fun _ => C r) (ω := 0) (fun _ _ => rfl) 1
  norm F x := by
    rw [preserves_of_complete (E := E) h x, weight, prod_empty, one_mul]
  total ε r := by simp [signs]

/-! ### A period -/

/-- The evolution with an involution. -/
theorem stepExp_involution {A : Type*} [CStarAlgebra A] {O : A} (hO : O * O = 1) (θ : ℝ) :
    stepExp ((θ : ℂ) • O) 1 = ((Real.cos θ : ℝ) : ℂ) • (1 : A) -
      (((Real.sin θ : ℝ) : ℂ) * Complex.I) • O := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set p := (2 : ℂ)⁻¹ • (1 + O) with hp
  set r := (2 : ℂ)⁻¹ • (1 - O) with hr
  have hpp : p * p = p := by
    rw [hp, smul_mul_smul_comm, show (1 + O) * (1 + O) = (2 : ℂ) • (1 + O) by
      rw [two_smul, add_mul, mul_add, mul_add, hO, one_mul, one_mul, mul_one]; abel, smul_smul]
    norm_num
  have hrr : r * r = r := by
    rw [hr, smul_mul_smul_comm, show (1 - O) * (1 - O) = (2 : ℂ) • (1 - O) by
      rw [two_smul, sub_mul, mul_sub, mul_sub, hO, one_mul, one_mul, mul_one]; abel, smul_smul]
    norm_num
  have hpr : p * r = 0 := by
    rw [hp, hr, smul_mul_smul_comm, show (1 + O) * (1 - O) = 0 by
      rw [add_mul, mul_sub, mul_sub, hO, one_mul, one_mul, mul_one]; abel, smul_zero]
  have hrp : r * p = 0 := by
    rw [hp, hr, smul_mul_smul_comm, show (1 - O) * (1 + O) = 0 by
      rw [sub_mul, mul_add, mul_add, hO, one_mul, one_mul, mul_one]; abel, smul_zero]
  have hsplit : (-((1 : ℝ) : ℂ) * Complex.I) • ((θ : ℂ) • O) =
      (-(θ * Complex.I)) • p + (θ * Complex.I) • r := by
    rw [hp, hr, smul_smul, smul_smul, smul_smul]; push_cast; module
  have hcomm : Commute ((-(θ * Complex.I)) • p) ((θ * Complex.I) • r) :=
    ((show Commute p r from hpr.trans hrp.symm).smul_left _).smul_right _
  have e1 : Complex.exp (θ * Complex.I) = Complex.cos θ + Complex.sin θ * Complex.I :=
    Complex.exp_mul_I _
  have e2 : Complex.exp (-(θ * Complex.I)) = Complex.cos θ - Complex.sin θ * Complex.I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  rw [stepExp, hsplit, NormedSpace.exp_add_of_commute hcomm,
    LocalDecoder.Sweep.Circuit.exp_smul_of_idempotent hpp,
    LocalDecoder.Sweep.Circuit.exp_smul_of_idempotent hrr, e1, e2,
    mul_add, add_mul, add_mul, smul_mul_smul_comm, hpr, smul_zero, add_zero, one_mul, mul_one,
    one_mul, hp, hr]
  push_cast
  module

section Period

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Type} [DecidableEq Q]

/-- One factor: the term acts, or it does not. -/
noncomputable def signFactor (θ : Q → ℝ) (O : Q → Matrix (ι × E) (ι × E) ℂ) (F : Q → Prop)
    [DecidablePred F] (p : Q) : Matrix (ι × E) (ι × E) ℂ :=
  if F p then (-(((Real.sin (θ p) : ℝ) : ℂ) * Complex.I)) • O p
    else ((Real.cos (θ p) : ℝ) : ℂ) • 1

/-- The evolution of a period with commuting terms is a product, and has an expansion. -/
theorem stepExp_sum_eq [Nonempty ι] [Nonempty E] {j : Q → Ev} (hj : Function.Injective j)
    (θ : Q → ℝ) {O : Q → Matrix (ι × E) (ι × E) ℂ} (hO : ∀ p, O p * O p = 1) {ls : List Q}
    (hl : ls.Nodup) (hc : ∀ p ∈ ls, ∀ p' ∈ ls, Commute (O p) (O p')) (ε : Ev → Bool) :
    stepExp (∑ p ∈ ls.toFinset, (F2.boolSign ℂ (ε (j p)) * (θ p : ℂ)) • O p) 1 =
      ∑ F ∈ (ls.toFinset.image j).powerset,
        signs F ε • (ls.map (signFactor θ O fun p => j p ∈ F)).prod := by
  let _ : NormedAlgebra ℚ (Matrix (ι × E) (ι × E) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  induction ls with
  | nil => simp [stepExp, signs]
  | cons p ls ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h1' : p ∉ ls.toFinset := by simpa using h1
    have hjp : j p ∉ ls.toFinset.image j := by
      rw [mem_image]; rintro ⟨p', hp', e⟩; exact h1' (hj e ▸ hp')
    have hcomm : Commute ((F2.boolSign ℂ (ε (j p)) * (θ p : ℂ)) • O p)
        (∑ p ∈ ls.toFinset, (F2.boolSign ℂ (ε (j p)) * (θ p : ℂ)) • O p) :=
      Commute.sum_right _ _ _ fun p' hp' => ((hc p List.mem_cons_self p'
        (List.mem_cons_of_mem _ (List.mem_toFinset.1 hp'))).smul_left _).smul_right _
    have hfirst : stepExp ((F2.boolSign ℂ (ε (j p)) * (θ p : ℂ)) • O p) 1 =
        ((Real.cos (θ p) : ℝ) : ℂ) • 1 +
          F2.boolSign ℂ (ε (j p)) • ((-(((Real.sin (θ p) : ℝ) : ℂ) * Complex.I)) • O p) := by
      cases ε (j p)
      · have h := stepExp_involution (hO p) (θ p)
        simp only [F2.boolSign, Bool.false_eq_true, ite_false, one_mul, one_smul]
        rw [h]; module
      · have h := stepExp_involution (hO p) (-θ p)
        rw [Real.cos_neg, Real.sin_neg] at h
        simp only [F2.boolSign, ite_true]
        rw [show (-1 : ℂ) * (θ p : ℂ) = ((-θ p : ℝ) : ℂ) by push_cast; ring, h]
        push_cast; module
    have hrest : ∀ F ∈ (ls.toFinset.image j).powerset,
        (ls.map (signFactor θ O fun p' => j p' ∈ insert (j p) F)).prod =
          (ls.map (signFactor θ O fun p' => j p' ∈ F)).prod := fun F _ => by
      refine congrArg List.prod (List.map_congr_left fun p' hp' => ?_)
      have h3 : j p' ≠ j p := fun e => h1 (hj e ▸ hp')
      simp only [signFactor, mem_insert, h3, false_or]
    rw [List.toFinset_cons, sum_insert h1', stepExp, smul_add,
      NormedSpace.exp_add_of_commute ((hcomm.smul_left _).smul_right _)]
    change stepExp _ 1 * stepExp _ 1 = _
    rw [ih h2 fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
      hfirst, image_insert, sum_powerset_insert hjp, add_mul, mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun F hF => ?_
      have h3 : j p ∉ F := fun h => hjp (mem_powerset.1 hF h)
      rw [List.map_cons, List.prod_cons, signFactor, ite_eq_right h3, mul_smul_comm]
    · refine sum_congr rfl fun F hF => ?_
      have h3 : j p ∉ F := fun h => hjp (mem_powerset.1 hF h)
      rw [List.map_cons, List.prod_cons, hrest F hF, signFactor, ite_eq_left (mem_insert_self _ _),
        signs, signs, prod_insert h3, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- The norm of the products. -/
theorem nsq_prod_signFactor {j : Q → Ev} (hj : Function.Injective j) {θ : Q → ℝ}
    {O : Q → Matrix (ι × E) (ι × E) ℂ} (hO : ∀ p, O p * O p = 1) (hH : ∀ p, (O p).IsHermitian)
    {π : Ev → ℝ} {ls : List Q}
    (hπ : ∀ p ∈ ls, π (j p) = Real.sin (θ p) ^ 2) (hl : ls.Nodup) (F : Finset Ev) (x : ι × E → ℂ) :
    (star ((ls.map (signFactor θ O fun p => j p ∈ F)).prod *ᵥ x) ⬝ᵥ
      ((ls.map (signFactor θ O fun p => j p ∈ F)).prod *ᵥ x)).re =
        weight π (ls.toFinset.image j) F * (star x ⬝ᵥ x).re := by
  induction ls with
  | nil => simp [weight]
  | cons p ls ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have hjp : j p ∉ ls.toFinset.image j := by
      rw [mem_image]; rintro ⟨p', hp', e⟩; exact h1 (List.mem_toFinset.1 (hj e ▸ hp'))
    have hsm : ∀ (c : ℂ) (M : Matrix (ι × E) (ι × E) ℂ) (y : ι × E → ℂ), Mᴴ * M = 1 →
        (star ((c • M) *ᵥ y) ⬝ᵥ ((c • M) *ᵥ y)).re = Complex.normSq c * (star y ⬝ᵥ y).re := by
      intro c M y hM
      rw [smul_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_mulVec,
        ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec, smul_eq_mul, Complex.star_def,
        mul_comm (starRingEnd ℂ c), Complex.mul_conj, Complex.re_ofReal_mul]
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, List.toFinset_cons, image_insert, weight,
      prod_insert hjp, mul_assoc, ← weight,
      ← ih (fun p' hp' => hπ p' (List.mem_cons_of_mem _ hp')) h2, signFactor]
    split_ifs with hF
    · rw [hsm _ _ _ (by rw [hH, hO]), hπ p List.mem_cons_self]
      congr 1
      rw [Complex.normSq_neg, map_mul, Complex.normSq_I, Complex.normSq_ofReal]; ring
    · rw [hsm _ _ _ (by simp), hπ p List.mem_cons_self, Complex.normSq_ofReal]
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq (θ p)]

end Period

end SignExpansions
