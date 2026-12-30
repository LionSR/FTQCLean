/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact phase action and detection from finite quadrature

A word is the set of occupied sites. A column labels a site by an element
of a finite abelian group. The label of a word is the sum of its columns.

If every nontrivial character takes the value -1 at some
column outside a region, the region cannot distinguish any fiber from
the whole cube. We then treat compression for arbitrary amplitudes,
including the uniform amplitudes obtained by this criterion.
-/

open Finset
open scoped ComplexConjugate

namespace Reliability.Cubature

noncomputable section

variable {ι G : Type*} [AddCommGroup G]

/-- Sum of the marked columns. -/
def label (F : ι → G) (x : Finset ι) : G := ∑ i ∈ x, F i

/-- Two words agree off the region. -/
def outside (S x y : Finset ι) : Prop := ∀ j ∉ S, j ∈ x ↔ j ∈ y

/-- A function of the bits in the region. -/
def reads (S : Finset ι) (f : Finset ι → ℂ) : Prop :=
  ∀ x y, (∀ j ∈ S, j ∈ x ↔ j ∈ y) → f x = f y

/-- Physical application of the individual phases gives the character of the label. -/
theorem tensor (F : ι → G) (χ : AddChar G ℂ) (x : Finset ι) :
    ∏ i ∈ x, χ (F i) = χ (label F x) := by
  classical
  unfold label
  induction x using Finset.induction_on with
  | empty => simp
  | @insert a x ha ih =>
    rw [prod_insert ha, sum_insert ha, χ.map_add_eq_mul, ih]

section

variable [DecidableEq ι]

/-- Flip the bit at site i. -/
def flip (i : ι) (x : Finset ι) : Finset ι :=
  if i ∈ x then x.erase i else insert i x

theorem flip_twice (i : ι) (x : Finset ι) : flip i (flip i x) = x := by
  by_cases h : i ∈ x <;> simp [flip, h]

theorem flip_phase (F : ι → G) (χ : AddChar G ℂ) (z : G) {i : ι} (hi : χ (F i) = -1)
    (x : Finset ι) : χ (label F (flip i x) - z) = -χ (label F x - z) := by
  unfold flip label
  split
  next h =>
    conv_rhs => rw [← sum_erase_add x F h, add_sub_right_comm, χ.map_add_eq_mul, hi]
    simp
  next h =>
    rw [sum_insert h, add_sub_assoc, χ.map_add_eq_mul, hi, neg_one_mul]

end

variable [Fintype ι]

theorem cancellation (F : ι → G) (χ : AddChar G ℂ) (z : G) {S : Finset ι}
    {f : Finset ι → ℂ} (hf : reads S f) {i : ι} (hs : i ∉ S) (hi : χ (F i) = -1) :
    ∑ x, χ (label F x - z) * f x = 0 := by
  classical
  let e : Equiv.Perm (Finset ι) := ⟨flip i, flip i, flip_twice i, flip_twice i⟩
  let g (x : Finset ι) := χ (label F x - z) * f x
  have neg (x) : g (e x) = -g x := by
    have same : f (flip i x) = f x := by
      apply hf
      intro j hj
      have h : j ≠ i := fun h ↦ hs (h ▸ hj)
      unfold flip
      split <;> simp [h]
    change χ (label F (flip i x) - z) * f (flip i x) = -g x
    rw [same, flip_phase F χ z hi, neg_mul]
  have h : -(∑ x, g x) = ∑ x, g x := by
    rw [← sum_neg_distrib]
    exact Fintype.sum_equiv e _ g fun x ↦ (neg x).symm
  have hh : (2 : ℂ) * ∑ x, g x = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h
  exact (mul_eq_zero.mp hh).resolve_left two_ne_zero

variable [Fintype G] [DecidableEq G]

/-- For every nontrivial character one free input bit reverses its sign. -/
def hits (F : ι → G) (S : Finset ι) : Prop :=
  ∀ χ : AddChar G ℂ, χ ≠ 0 → ∃ i ∉ S, χ (F i) = -1

/-- Uniform local observations under a prescribed sum in the group. -/
theorem uniform {F : ι → G} {S : Finset ι} (h : hits F S) (z : G)
    {f : Finset ι → ℂ} (hf : reads S f) :
    (Fintype.card G : ℂ) * (∑ x, if label F x = z then f x else 0) = ∑ x, f x := by
  classical
  calc
    _ = ∑ x, ∑ χ : AddChar G ℂ, χ (label F x - z) * f x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← sum_mul, AddChar.sum_apply_eq_ite]
      simp only [sub_eq_zero]
      split <;> simp
    _ = ∑ x, (0 : AddChar G ℂ) (label F x - z) * f x := by
      rw [sum_comm]
      apply Fintype.sum_eq_single 0
      intro χ hχ
      obtain ⟨i, hs, hi⟩ := h χ hχ
      exact cancellation F χ z hf hs hi
    _ = _ := by simp

/-- Uniform amplitude on a fiber. -/
def flat (F : ι → G) (z : G) (x : Finset ι) : ℂ :=
  if label F x = z then (Real.sqrt ((Fintype.card G : ℝ) / Fintype.card (Finset ι)) : ℂ)
  else 0

/-- An amplitude which vanishes away from the specified fiber. -/
def supported (F : ι → G) (z : G) (a : Finset ι → ℂ) : Prop :=
  ∀ x, a x ≠ 0 → label F x = z

/-- The probability weights integrate every function of the selected bits exactly. -/
def exactOn (S : Finset ι) (a : Finset ι → ℂ) : Prop :=
  ∀ f, reads S f → ∑ x, conj (a x) * a x * f x =
    (∑ x, f x) / Fintype.card (Finset ι)

theorem flat_supported (F : ι → G) (z : G) : supported F z (flat F z) := by
  intro x hx
  by_contra h
  exact hx (ite_eq_right h)

theorem flat_exact {F : ι → G} {S : Finset ι} (h : hits F S) (z : G) :
    exactOn S (flat F z) := by
  intro f hf
  let c := Real.sqrt ((Fintype.card G : ℝ) / Fintype.card (Finset ι))
  have hc : conj (c : ℂ) * c =
      (Fintype.card G : ℂ) / Fintype.card (Finset ι) := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
    simp
  calc
    _ = ((Fintype.card G : ℂ) / Fintype.card (Finset ι)) *
        ∑ x, if label F x = z then f x else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold flat
      split
      · exact congrArg (· * f x) hc
      · simp
    _ = _ := by rw [div_mul_eq_mul_div, uniform h z hf]

omit [Fintype ι] [Fintype G] [DecidableEq G] in
/-- Every phase request has the prescribed eigenvalue on the encoded word. -/
theorem phase {F : ι → G} {z : G} {a : Finset ι → ℂ} (ha : supported F z a)
    (χ : AddChar G ℂ) (x : Finset ι) :
    (∏ i ∈ x, χ (F i)) * a x = χ z * a x := by
  by_cases hx : a x = 0
  · simp [hx]
  rw [tensor, ha x hx]

/-- A matrix which acts only on the indicated region has these two properties. -/
def actsOn (S : Finset ι) (K : Finset ι → Finset ι → ℂ) : Prop :=
  reads S (fun x ↦ K x x) ∧ ∀ x y, K x y ≠ 0 → outside S x y

/-- A matrix element after encoding. -/
def entry (a b : Finset ι → ℂ) (K : Finset ι → Finset ι → ℂ) : ℂ :=
  ∑ x, ∑ y, conj (a x) * b y * K x y

omit [Fintype G] in
/-- Local observables compress to their normalized trace, with arbitrary
amplitude phases. Separation is required only on the chosen supports. -/
theorem compression {S : Finset ι} {K : Finset ι → Finset ι → ℂ} (hK : actsOn S K)
    {F : ι → G} (A : G → Finset ι → ℂ) {z w : G}
    (hz : supported F z (A z)) (hw : supported F w (A w))
    (h : exactOn S (A z))
    (sep : ∀ x y, A z x ≠ 0 → A w y ≠ 0 → outside S x y → x = y) :
    entry (A z) (A w) K =
      if z = w then (∑ x, K x x) / Fintype.card (Finset ι) else 0 := by
  have off (x y) (hne : y ≠ x) : conj (A z x) * A w y * K x y = 0 := by
    by_cases h₁ : A z x = 0
    · simp [h₁]
    by_cases h₂ : A w y = 0
    · simp [h₂]
    have h₃ : K x y = 0 := by
      by_contra h₃
      exact hne (sep x y h₁ h₂ (hK.2 x y h₃)).symm
    rw [h₃, mul_zero]
  have diag : entry (A z) (A w) K = ∑ x, conj (A z x) * A w x * K x x :=
    sum_congr rfl fun x _ ↦ Fintype.sum_eq_single x (off x)
  rw [diag]
  split
  next hzw =>
    subst w
    exact h _ hK.1
  next hzw =>
    apply sum_eq_zero
    intro x _
    by_cases hx : A z x = 0
    · simp [hx]
    have hy : A w x = 0 := by
      by_contra hy
      exact hzw ((hz x hx).symm.trans (hw x hy))
    simp [hy]

/-- A region containing no short difference of the two fibers. -/
theorem flat_compression {S : Finset ι} {K : Finset ι → Finset ι → ℂ} (hK : actsOn S K)
    {F : ι → G} {z w : G} (h : hits F S)
    (sep : ∀ x y, label F x = z → label F y = w → outside S x y → x = y) :
    entry (flat F z) (flat F w) K =
      if z = w then (∑ x, K x x) / Fintype.card (Finset ι) else 0 :=
  compression hK (flat F) (flat_supported F z) (flat_supported F w) (flat_exact h z)
    fun x y hx hy ↦ sep x y (flat_supported F z x hx) (flat_supported F w y hy)


section Parity

variable [DecidableEq ι]

/-- Diagonal Pauli on a chosen set of sites. -/
def parity (S x : Finset ι) : ℂ := ∏ i ∈ S, if i ∈ x then -1 else 1

omit [Fintype ι] in
theorem parity_swap (S x : Finset ι) : parity S x = parity x S := by
  have swap (s t : Finset ι) : parity s t = ∏ _i ∈ s ∩ t, (-1 : ℂ) := by
    have eq : s.filter (· ∈ t) = s ∩ t := by ext; simp
    rw [parity, ← prod_filter, eq]
  rw [swap, inter_comm, ← swap]

omit [Fintype ι] in
theorem reads_parities (S T : Finset ι) : reads (S ∪ T) (fun x ↦ parity S x * parity T x) := by
  intro x y he
  have same (U : Finset ι) (hu : U ⊆ S ∪ T) : parity U x = parity U y := by
    apply prod_congr rfl
    intro i hi
    simp only [he i (hu hi)]
  exact congrArg₂ (· * ·) (same S subset_union_left) (same T subset_union_right)

theorem parity_average (S T : Finset ι) :
    (∑ x, parity S x * parity T x) / Fintype.card (Finset ι) = if S = T then 1 else 0 := by
  split
  next h =>
    subst T
    have ones (x : Finset ι) : parity S x * parity S x = 1 := by
      rw [parity, ← prod_mul_distrib]
      apply prod_eq_one
      intro i _
      split <;> simp
    simp [ones]
  next h =>
    have ex : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! hst
      exact h (Finset.ext hst)
    obtain ⟨i, hi⟩ := ex
    let f (j : ι) : ℂ := (if j ∈ S then -1 else 1) * (if j ∈ T then -1 else 1)
    have hzero : (1 : ℂ) + f i = 0 := by
      by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all [f]
    have eq (x : Finset ι) : parity S x * parity T x = ∏ j ∈ x, f j := by
      rw [parity_swap S, parity_swap T, parity, parity, ← prod_mul_distrib]
    simp_rw [eq]
    have zero : ∑ x : Finset ι, ∏ j ∈ x, f j = 0 := by
      rw [← powerset_univ, ← prod_one_add]
      exact prod_eq_zero (mem_univ i) hzero
    rw [zero, zero_div]

omit [DecidableEq G] in
/-- Packing inequality for arbitrary weights on all the fibers. Any two
sets in the family must have a union on which integration is exact. -/
theorem packing {σ : Type*} [Fintype σ] (U : σ → Finset ι) (hu : Function.Injective U)
    (F : ι → G) (A : G → Finset ι → ℂ) (hs : ∀ z, supported F z (A z))
    (ha : ∀ z i j, exactOn (U i ∪ U j) (A z)) :
    Fintype.card G * Fintype.card σ ≤ 2 ^ Fintype.card ι := by
  classical
  let L : Matrix (G × σ) (Finset ι) ℂ :=
    fun p x ↦ conj (A p.1 x) * parity (U p.2) x
  let R : Matrix (Finset ι) (G × σ) ℂ :=
    fun x p ↦ A p.1 x * parity (U p.2) x
  have eq : L * R = 1 := by
    ext ⟨z,i⟩ ⟨w,j⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ x, conj (A z x) * parity (U i) x * (A w x * parity (U j) x)) = _
    by_cases h : z = w
    · subst w
      simp_rw [mul_mul_mul_comm (conj (A z _)) (parity _ _) (A z _) (parity _ _)]
      rw [ha z i j _ (reads_parities _ _), parity_average]
      simp [hu.eq_iff]
    · simp only [Prod.mk.injEq, h, false_and, ite_false]
      apply sum_eq_zero
      intro x _
      by_cases he : A z x = 0
      · simp [he]
      have hw : A w x = 0 := by
        by_contra hn
        exact h ((hs z x he).symm.trans (hs w x hn))
      simp [hw]
  have bound := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rwa [eq, Matrix.rank_one, Fintype.card_prod, Fintype.card_finset] at bound

omit [DecidableEq G] [DecidableEq ι] in
/-- In particular, exact integration on pairs costs a factor of n+1 in
the length of the list of binary words. -/
theorem rao (F : ι → G) (A : G → Finset ι → ℂ) (hs : ∀ z, supported F z (A z))
    (ha : ∀ z S, S.card ≤ 2 → exactOn S (A z)) :
    Fintype.card G * (Fintype.card ι + 1) ≤ 2 ^ Fintype.card ι := by
  classical
  let U : Option ι → Finset ι
    | none => ∅
    | some i => {i}
  have inj : Function.Injective U := by
    intro i j
    cases i <;> cases j <;> simp [U]
  have small (i : Option ι) : #(U i) ≤ 1 := by cases i <;> simp [U]
  rw [← Fintype.card_option]
  apply packing U inj F A hs
  intro z i j
  apply ha
  exact (card_union_le _ _).trans (Nat.add_le_add (small i) (small j))


end Parity


/-- The uniform columns are orthonormal as soon as the character
test holds with no fixed bits. -/
theorem isometry {F : ι → G} (h : hits F ∅) (z w : G) :
    ∑ x, conj (flat F z x) * flat F w x = if z = w then 1 else 0 := by
  split
  next he =>
    subst w
    have hu := flat_exact h z (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    simpa using hu
  next he =>
    refine sum_eq_zero fun x _ ↦ ?_
    by_cases hx : label F x = z
    · have hne : label F x ≠ w := hx.symm ▸ he
      simp [flat, hne]
    simp [flat, hx]


omit [Fintype G] [Fintype ι] [DecidableEq G] in
/-- The signed column test at distance three. The predicate contains
the possible differences of logical labels. -/
theorem signed_two (F : ι → G) (P : G → Prop)
    (one : ∀ i, ¬P (F i)) (plus : ∀ i j, i ≠ j → ¬P (F i + F j))
    (minus : ∀ i j, i ≠ j → ¬P (F i - F j))
    {S x y : Finset ι} (hs : #S ≤ 2) (ho : outside S x y)
    (hxy : P (label F x - label F y)) (hyx : P (label F y - label F x)) : x = y := by
  classical
  have sub (a b : Finset ι) (h : outside S a b) : a \ b ⊆ S := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    by_contra hn
    exact hb ((h i hn).mp ha)
  have incl (a b : Finset ι) (h : outside S a b) (hd : P (label F a - label F b)) :
      a ⊆ b := by
    have hu : (a \ b) ∪ (b \ a) ⊆ S :=
      union_subset (sub a b h) (sub b a fun i hi ↦ (h i hi).symm)
    have dis : Disjoint (a \ b) (b \ a) := by
      exact disjoint_left.mpr fun _ hl hr ↦ (mem_sdiff.mp hl).2 (mem_sdiff.mp hr).1
    have bound := (card_le_card hu).trans hs
    rw [card_union_of_disjoint dis] at bound
    unfold label at hd
    rw [← sum_sdiff_sub_sum_sdiff] at hd
    by_contra hn
    have pos : 0 < #(a \ b) := card_pos.mpr
      (ne_empty_iff_nonempty.mp fun hem ↦ hn (sdiff_eq_empty_iff_subset.mp hem))
    rcases (show #(a \ b) = 1 ∨ #(a \ b) = 2 by omega) with ha | ha
    · obtain ⟨i, hi⟩ := card_eq_one.mp ha
      rcases (show #(b \ a) = 0 ∨ #(b \ a) = 1 by omega) with hb | hb
      · rw [hi, card_eq_zero.mp hb, sum_singleton, sum_empty, sub_zero] at hd
        exact one i hd
      obtain ⟨j, hj⟩ := card_eq_one.mp hb
      rw [hi, hj, sum_singleton, sum_singleton] at hd
      rw [hi, hj] at dis
      exact minus i j (by simpa using dis) hd
    obtain ⟨i, j, hij, he⟩ := card_eq_two.mp ha
    have hb : #(b \ a) = 0 := by omega
    rw [he, card_eq_zero.mp hb, sum_pair hij, sum_empty, sub_zero] at hd
    exact plus i j hij hd
  exact Subset.antisymm (incl x y ho hxy) (incl y x (fun i hi ↦ (ho i hi).symm) hyx)


end

end Reliability.Cubature
