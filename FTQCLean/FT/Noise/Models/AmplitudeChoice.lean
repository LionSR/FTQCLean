/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.AmplitudeMasks

/-!
# Exact restrictions by local substitution

At every marked position write the actual operation as its ideal part
plus a scalar times a contraction. When summing the paths with an exact
pattern on a set, install the designated operations on that set, leaving
all other operations actual. This argument needs separate linearity and
no commutation or independence. It also applies to instruments with a
joint record space. Compare Gottesman §15.2, Claim 15.8 for the weaker
hypothesis on sums over supersets.
-/

open Finset Matrix

namespace AmplitudeMasks

noncomputable section

/-- Install the physical operation, its ideal part or its normalized
remainder. -/
inductive Mode
  | actual
  | ideal
  | fault
  deriving DecidableEq

variable {E L R N : Type} [AddCommMonoid E] [Module ℂ E]

def Split (f : Mode → E) (η : ℝ) : Prop :=
  f .actual = f .ideal + (η : ℂ) • f .fault

/-- Vary one location with all other choices held fixed. -/
structure Varies (l : L) (a : Mode → L → Mode) : Prop where
  here (m : Mode) : a m l = m
  away (j : L) (hj : j ≠ l) (m : Mode) : a m j = a .actual j

/-- Separate linearity with respect to the chosen decomposition. -/
def Expands (P : (L → Mode) → E) (η : ℝ) : Prop :=
  ∀ l a, Varies l a → Split (fun m => P (a m)) η

variable [Fintype L] [DecidableEq L] [Fintype R] [Fintype N] {η : ℝ}

/-- Prescribe the faults in `T`, the ideal factors in `S \ T`,
and the actual implementation elsewhere. -/
def pattern (S T : Finset L) (l : L) : Mode :=
  if l ∈ T then .fault else if l ∈ S then .ideal else .actual

def term (P : (L → Mode) → E) (η : ℝ) (F : Finset L) : E :=
  (η : ℂ) ^ #F • P (pattern univ F)

variable {P : (L → Mode) → E}

omit [Fintype L] in
theorem Expands.resolve_one (hp : Expands P η) (S T : Finset L) (ht : T ⊆ S)
    (l : L) (hl : l ∉ S) :
    P (pattern S T) = P (pattern (insert l S) T) +
      (η : ℂ) • P (pattern (insert l S) (insert l T)) := by
  let a : Mode → L → Mode
    | .actual => pattern S T
    | .ideal => pattern (insert l S) T
    | .fault => pattern (insert l S) (insert l T)
  have h : Varies l a := by
    have hl' : l ∉ T := fun h => hl (ht h)
    constructor
    · intro m
      cases m <;> simp [a, pattern, hl, hl']
    · intro j hj m
      cases m <;> simp [a, pattern, hj]
  exact hp l a h

omit [Module ℂ E] in
private theorem partition (x : Finset L → E) (S T : Finset L) (ht : T ⊆ S)
    (l : L) (hl : l ∉ S) :
    (∑ F with F ∩ S = T, x F) = (∑ F with F ∩ insert l S = T, x F) +
      ∑ F with F ∩ insert l S = insert l T, x F := by
  have hlt : l ∉ T := fun h => hl (ht h)
  rw [← sum_filter_add_sum_filter_not _ (fun F => l ∈ F) x, add_comm]
  congr 1
  · apply sum_congr _ fun _ _ => rfl
    ext F
    by_cases h : l ∈ F
    · have hn : F ∩ insert l S ≠ T := fun he =>
        hlt (he ▸ mem_inter.mpr ⟨h,mem_insert_self _ _⟩)
      simp only [mem_filter, mem_univ, h, hn, not_true_eq_false, and_false]
    · simp [inter_insert_of_notMem h, h]
  · apply sum_congr _ fun _ _ => rfl
    ext F
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨he,h⟩
      rw [inter_insert_of_mem h, he]
    · intro he
      have h := (mem_inter.mp (he.symm ▸ mem_insert_self l T)).1
      rw [inter_insert_of_mem h] at he
      have hn : l ∉ F ∩ S := fun hh => hl (mem_inter.mp hh).2
      have he' := congrArg (fun H : Finset L => H.erase l) he
      exact ⟨by simpa only [erase_insert hn, erase_insert hlt] using he',h⟩

/-- The whole sum with an exact mask is a single mixed circuit. -/
theorem Expands.mask_eq (hp : Expands P η) (S T : Finset L) (ht : T ⊆ S) :
    (∑ F with F ∩ S = T, term P η F) = (η : ℂ) ^ #T • P (pattern S T) := by
  by_cases hs : S = univ
  · subst S
    simp [sum_filter, term]
  obtain ⟨l,hl⟩ := not_forall.mp (mt eq_univ_of_forall hs)
  have hn : l ∉ T := fun h => hl (ht h)
  rw [partition _ S T ht l hl,
    hp.mask_eq (insert l S) T (ht.trans (subset_insert _ _)),
    hp.mask_eq (insert l S) (insert l T) (insert_subset_insert l ht),
    hp.resolve_one S T ht l hl, card_insert_of_notMem hn, pow_succ, smul_add, smul_smul]
termination_by Fintype.card L - #S
decreasing_by
  all_goals
    have hlt := card_lt_card (ssubset_univ_iff.mpr hs)
    rw [card_univ] at hlt
    rw [card_insert_of_notMem hl]
    omega

theorem Expands.sum (hp : Expands P η) : ∑ F, term P η F = P (fun _ => .actual) := by
  have he : pattern (∅ : Finset L) ∅ = (fun _ => .actual) := by funext l; simp [pattern]
  simpa [he] using hp.mask_eq ∅ ∅ (empty_subset _)

theorem Expands.bounded {X : (L → Mode) → R → N → ℂ} (hx : Expands X η)
    (hm : ∀ a, (mass (X a)).re ≤ 1) : Bounded (term X η) η :=
  fun S T ht => ⟨_, hx.mask_eq S T ht, hm _⟩

theorem Split.map {B : Type} [AddCommMonoid B] [Module ℂ B]
    {f : Mode → E} (hf : Split f η) (g : E →ₗ[ℂ] B) : Split (fun m => g (f m)) η := by
  rw [Split] at hf ⊢
  rw [hf, map_add, map_smul]

theorem Split.apply {I : Type} {f : Mode → I → E} (hf : Split f η) (i : I) :
    Split (fun m => f m i) η := congrFun hf i

theorem split_pi {I : Type} {f : Mode → I → E} (h : ∀ i, Split (fun m => f m i) η) :
    Split f η := funext fun i => h i

section Products

variable {B : Type} [Semiring B] [Algebra ℂ B] {f : Mode → B}

theorem Split.left (hf : Split f η) (b : B) : Split (fun m => b * f m) η := by
  rw [Split] at hf ⊢
  rw [hf, mul_add, mul_smul_comm]

theorem Split.right (hf : Split f η) (b : B) : Split (fun m => f m * b) η := by
  rw [Split] at hf ⊢
  rw [hf, add_mul, smul_mul_assoc]

/-- An ordered list of operations parameterized by the local choices.
Matrix products act from the right. -/
def ordered (G : L → Mode → B) (s : List L) (x : L → Mode) : B :=
  (s.map (fun l => G l (x l))).prod

variable {l : L} {s : List L} {a : Mode → L → Mode} (G : L → Mode → B)

omit [Fintype L] [DecidableEq L] [Algebra ℂ B] in
theorem ordered_fixed (ha : Varies l a) (h : l ∉ s) (m : Mode) :
    ordered G s (a m) = ordered G s (a .actual) := by
  unfold ordered
  congr 1
  exact List.map_congr_left fun j hj => congrArg (G j)
    (ha.away _ (fun he => h (he ▸ hj)) m)

omit [Fintype L] [DecidableEq L] in
theorem ordered_split (hg : Split (G l) η) (ha : Varies l a) (hs : s.Nodup)
    (hl : l ∈ s) : Split (fun m => ordered G s (a m)) η := by
  induction s with
  | nil => simp at hl
  | cons i s ih =>
    rw [List.nodup_cons] at hs
    have he (m) : ordered G (i :: s) (a m) = G i (a m i) * ordered G s (a m) := rfl
    simp_rw [he]
    rcases List.mem_cons.mp hl with h|h
    · subst i
      simp_rw [ha.here, ordered_fixed G ha hs.1]
      exact hg.right _
    · have hn : i ≠ l := fun he => hs.1 (he.symm ▸ h)
      simp_rw [ha.away i hn]
      exact (ih hs.2 h).left _

end Products

section Operators

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable [DecidableEq N] {U V : Matrix N N ℂ}

/-- Split a unitary around an arbitrary contraction. In particular a
bath can act on its own at zero cost, even when far from the identity. -/
def relative (U V : Matrix N N ℂ) (η : ℝ) : Mode → Matrix N N ℂ
  | .actual => U
  | .ideal => V
  | .fault => (η : ℂ)⁻¹ • (U - V)

theorem relative_split (he : ‖U - V‖ ≤ η) : Split (relative U V η) η := by
  unfold Split
  simp only [relative]
  by_cases h : η = 0
  · rw [h] at he
    simp [h, sub_eq_zero.mp (norm_le_zero_iff.mp he)]
  rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h), one_smul, add_sub_cancel]

theorem relative_le (hu : Uᴴ * U = 1) (hv : Vᴴ * V ≤ 1) (he : ‖U - V‖ ≤ η) (m : Mode) :
    (relative U V η m)ᴴ * relative U V η m ≤ 1 := by
  cases m with
  | ideal => exact hv
  | actual => exact hu.le
  | fault =>
    set A := relative U V η .fault
    have hη : 0 ≤ η := (norm_nonneg _).trans he
    have ha : ‖A‖ ≤ 1 := by
      rw [show A = (η : ℂ)⁻¹ • (U - V) from rfl, norm_smul, norm_inv,
        Complex.norm_of_nonneg hη]
      by_cases h : η = 0
      · simp [h]
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (inv_mul_cancel₀ h)
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg _
      (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self _))).mp
    rw [← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self]
    exact (mul_le_of_le_one_right (norm_nonneg _) ha).trans ha

/-- A unitary error in the interaction frame of a gate. -/
def piece (U : Matrix N N ℂ) (η : ℝ) := relative U 1 η

theorem piece_split (he : ‖U - 1‖ ≤ η) : Split (piece U η) η :=
  relative_split he

theorem piece_le (hu : Uᴴ * U = 1) (he : ‖U - 1‖ ≤ η) (m : Mode) :
    (piece U η m)ᴴ * piece U η m ≤ 1 :=
  relative_le hu (by simp) he m

theorem gram_mul_le (hu : Uᴴ * U ≤ 1) (hv : Vᴴ * V ≤ 1) :
    (U * V)ᴴ * (U * V) ≤ 1 := by
  have h := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hu)).conjTranspose_mul_mul_same V
  rw [← nonneg_iff_posSemidef, Matrix.mul_sub, Matrix.sub_mul, sub_nonneg, Matrix.mul_one] at h
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using h.trans hv

variable (G : L → Mode → Matrix N N ℂ) (s : List L)

omit [Fintype L] [DecidableEq L] in
theorem ordered_le (hg : ∀ l m, (G l m)ᴴ * G l m ≤ 1) (x : L → Mode) :
    (ordered G s x)ᴴ * ordered G s x ≤ 1 := by
  induction s with
  | nil => simp [ordered]
  | cons i s ih => exact gram_mul_le (hg i _) ih

omit [Fintype L] [DecidableEq L] in
theorem ordered_full (hg : ∀ l, (G l .actual)ᴴ * G l .actual = 1) :
    let U := ordered G s (fun _ => .actual)
    Uᴴ * U = 1 := by
  induction s with
  | nil => simp [ordered]
  | cons i s ih =>
    change (G i .actual * _)ᴴ * (G i .actual * _) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (G i .actual)ᴴ,
      hg i, Matrix.one_mul]
    exact ih

end Operators

section Dilation

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]
  (U : L → Matrix I I ℂ) (s : List L) (v : I → ℂ) (read : (I → ℂ) →ₗ[ℂ] R → N → ℂ)

/-- Read the final dilation vector, with all orthogonal records kept.
The ideal gates between perturbations may be absorbed in the interaction
frame. No product structure is required on the joint space `I`. -/
def run (η : ℝ) (x : L → Mode) : R → N → ℂ :=
  read (ordered (fun i => piece (U i) η) s x *ᵥ v)

theorem dot_le {M : Matrix I I ℂ} (h : Mᴴ * M ≤ 1) (x : I → ℂ) :
    star (M *ᵥ x) ⬝ᵥ M *ᵥ x ≤ star x ⬝ᵥ x := by
  have hc := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).dotProduct_mulVec_nonneg x
  rwa [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg,
    ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at hc

omit [Fintype L] [DecidableEq L] [Fintype R] [Fintype N] in
theorem run_expands (hs : s.Nodup) (hl : ∀ l, l ∈ s) (he : ∀ l, ‖U l - 1‖ ≤ η) :
    Expands (run U s v read η) η := by
  intro l a ha
  have h := ordered_split (fun i => piece (U i) η) (piece_split (he l)) ha hs (hl l)
  unfold run
  apply Split.map _ read
  rw [Split] at h ⊢
  rw [h, add_mulVec, smul_mulVec]

/-- A joint bath of arbitrary finite dimension with a norm-bounded
unitary perturbation at each location gives exact local masks and a
normalized total output. -/
theorem dilation (hs : s.Nodup) (hl : ∀ l, l ∈ s) (hv : star v ⬝ᵥ v = 1)
    (hr : ∀ x, mass (read x) = star x ⬝ᵥ x)
    (hu : ∀ l, (U l)ᴴ * U l = 1) (he : ∀ l, ‖U l - 1‖ ≤ η) :
    let X := run U s v read η
    Bounded (term X η) η ∧ ∑ F, term X η F = X (fun _ => .actual) ∧
      mass (X (fun _ => .actual)) = 1 := by
  have h := run_expands U s v read hs hl he
  refine ⟨h.bounded ?_, h.sum, ?_⟩
  · intro a
    rw [run, hr]
    have hx := dot_le (ordered_le (fun i => piece (U i) η) s
      (fun i => piece_le (hu i) (he i)) a) v
    rw [hv] at hx
    exact (Complex.le_def.mp hx).1
  · have hx := ordered_full (fun i => piece (U i) η) s hu
    dsimp only at hx
    rw [run, hr, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hx, one_mulVec, hv]

end Dilation

end

end AmplitudeMasks
