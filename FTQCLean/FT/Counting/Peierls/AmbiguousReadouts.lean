/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.PermutationCuts
import FTQCLean.FT.Noise.Risk.BalancedMask
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum

/-!
# Local stochastic counts for ambiguous readouts

Choose a random time independently on every edge of a cycle. Data faults
occupy only a chosen subset of the edges. At each vertex the mask is applied
only between the two incident times. The following count controls joint
requests for data faults and readout flips at arbitrary specified slots,
including the dependence introduced by using the data times in the masks.
-/

open Finset

namespace BalancedMask

variable {I : Type*} [Fintype I] [DecidableEq I] {n m : ℕ} {q : ℝ}

abbrev Draw (I : Type*) (n : ℕ) := (I → Fin (2 * n)) × (I → Mask n)
abbrev Slot (I : Type*) (n : ℕ) := (I × Fin (2 * n)) ⊕ (I × Fin (2 * n))

def meetings (C : Finset I) (x : I → Fin (2 * n)) := C.image fun i => (i,x i)

def between (t u v : Fin (2 * n)) : Prop := decide (u ≤ t) ≠ decide (v ≤ t)

instance (t u v : Fin (2 * n)) : Decidable (between t u v) := by
  unfold between
  infer_instance

def flips (σ : Equiv.Perm I) (a : Draw I n) : Finset (I × Fin (2 * n)) :=
  univ.filter fun y => between y.2 (a.1 y.1) (a.1 (σ y.1)) ∧ y.2 ∈ (a.2 y.1).val

/-- Time slots for data and readout faults. -/
def faults (σ : Equiv.Perm I) (C : Finset I) (a : Draw I n) : Finset (Slot I n) :=
  (meetings C a.1).disjSum (flips σ a)

/-- The complementary mask gives the same number of realizations. -/
def opposite : Equiv.Perm (Draw I n) where
  toFun a := (a.1, fun i => flip (a.2 i))
  invFun a := (a.1, fun i => flip (a.2 i))
  left_inv a := by simp
  right_inv a := by simp

omit [Fintype I] in
@[simp] theorem mem_meetings {C : Finset I} {x : I → Fin (2 * n)} {i : I}
    {t : Fin (2 * n)} : (i,t) ∈ meetings C x ↔ i ∈ C ∧ x i = t := by
  simp [meetings]

omit [Fintype I] in
theorem size_meetings (C : Finset I) (x : I → Fin (2 * n)) :
    (meetings C x).card = C.card :=
  card_image_of_injective _ fun _ _ h => congrArg Prod.fst h

omit [Fintype I] in
private theorem pins {D : Finset (I × Fin (2 * n))} {C : Finset I}
    {x : I → Fin (2 * n)} (h : D ⊆ meetings C x) :
    (D.image Prod.fst).card = D.card ∧ ∀ y : I → Fin (2 * n),
      D ⊆ meetings C y → ∀ i ∈ D.image Prod.fst, y i = x i := by
  constructor
  · refine card_image_of_injOn ?_
    rintro ⟨i,t⟩ hi ⟨j,u⟩ hj (he : i = j)
    subst j
    exact Prod.ext rfl ((mem_meetings.mp (h hi)).2.symm.trans (mem_meetings.mp (h hj)).2)
  · intro y hy i hi
    obtain ⟨⟨i,t⟩,hit,rfl⟩ := mem_image.mp hi
    exact (mem_meetings.mp (hy hit)).2.trans (mem_meetings.mp (h hit)).2.symm

private def requests (R : Finset (I × Fin (2 * n))) (i : I) : Finset (Fin (2 * n)) :=
  (R.filter fun y => y.1 = i).image Prod.snd

omit [Fintype I] in
private theorem mem_requests (R : Finset (I × Fin (2 * n))) (i : I) (t : Fin (2 * n)) :
    t ∈ requests R i ↔ (i,t) ∈ R := by simp [requests]

private theorem requests_card (R : Finset (I × Fin (2 * n))) :
    ∑ i, (requests R i).card = R.card := by
  calc
    _ = ∑ i, ∑ _y ∈ R.filter (fun y => y.1 = i), 1 := by
      refine sum_congr rfl fun i _ => ?_
      rw [requests, card_image_of_injOn, sum_const, smul_eq_mul, mul_one]
      intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    _ = _ := by
      rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)]
      simp

private theorem count_le (σ : Equiv.Perm I) (hne : ∀ i, σ i ≠ i)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hm : (1 / 2 - q) * m ≤ 1 / 10)
    (hn : 4 * n * (1 / 2 - q) ≤ m) (C : Finset I) (D R : Finset (I × Fin (2 * n)))
    (x : I → Fin (2 * n)) (hx : D ⊆ meetings C x) :
    ((univ.filter fun a : Draw I n => D ⊆ meetings C a.1 ∧ R ⊆ flips σ a).card : ℝ) *
      (2 * (n : ℝ)) ^ D.card ≤
      Fintype.card (Draw I n) * (25 / 16 : ℝ) ^ D.card * q ^ R.card := by
  classical
  have hp := pins hx
  let A := univ.filter fun i => (requests R i).Nonempty
  have chooseOne : ∀ i, ∃ t, i ∈ A → (i,t) ∈ R := by
    intro i
    by_cases h : i ∈ A
    · obtain ⟨t,ht⟩ := (mem_filter.mp h).2
      exact ⟨t,fun _ => (mem_requests _ _ _).mp ht⟩
    · exact ⟨x i,fun e => (h e).elim⟩
  choose t ht using chooseOne
  let g (i : I) (u : Fin (2 * n)) := decide (u ≤ t i)
  let times := PermutationCuts.draws σ g (D.image Prod.fst) A x
  let masks := univ.filter fun a : I → Mask n => ∀ i, requests R i ⊆ (a i).val
  have sub : (univ.filter fun a : Draw I n => D ⊆ meetings C a.1 ∧ R ⊆ flips σ a) ⊆
      times ×ˢ masks := by
    rintro ⟨y,b⟩ hy
    obtain ⟨-,hd,hr⟩ := mem_filter.mp hy
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp.2 y hd,fun i hi =>
      (mem_filter.mp (hr (ht i hi))).2.1⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact fun i u hu => (mem_filter.mp (hr ((mem_requests _ _ _).mp hu))).2.2
  have c := PermutationCuts.draws_le σ hne g (D.image Prod.fst) A x
  rw [hp.1, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at c
  have b := cover_pi_le hq hq' hm hn (requests R)
  rw [requests_card] at b
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (by positivity : 0 ≤ (2 * (n : ℝ)) ^ D.card)).trans ?_
  rw [card_product, Nat.cast_mul, show Fintype.card (Draw I n) =
    Fintype.card (I → Fin (2 * n)) * Fintype.card (I → Mask n) from Fintype.card_prod _ _,
    Nat.cast_mul]
  calc
    _ ≤ (times.card : ℝ) * (Fintype.card (I → Mask n) * (5 / 4 : ℝ) ^ A.card * q ^ R.card) *
        (2 * n : ℝ) ^ D.card := by gcongr
    _ = (times.card * (2 * n : ℝ) ^ D.card * (5 / 4) ^ A.card) *
        (Fintype.card (I → Mask n) * q ^ R.card) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right c
        (by positivity : 0 ≤ Fintype.card (I → Mask n) * q ^ R.card)).trans ?_
      exact le_of_eq (by ring)

/-- A uniformly sampled history, given total mass `a^k`, obeys all the joint
local stochastic inequalities at data rate `p` and readout rate `q`. Giving
the remaining mass to the empty history preserves these inequalities. -/
theorem faults_le (σ : Equiv.Perm I) (hne : ∀ i, σ i ≠ i)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hm : (1 / 2 - q) * m ≤ 1 / 10)
    (hn : 4 * n * (1 / 2 - q) ≤ m) (hn' : 0 < n)
    {p a : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (ha' : a ≤ 1) (hap : 25 / 16 * a ≤ 2 * n * p)
    {C : Finset I} {k : ℕ} (hk : C.card ≤ k) (S : Finset (Slot I n)) :
    a ^ k * ((univ.filter fun x : Draw I n => S ⊆ faults σ C x).card : ℝ) ≤
      Fintype.card (Draw I n) * ∏ i ∈ S, Sum.elim (fun _ => p) (fun _ => q) i := by
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl, Sum.elim_inr, prod_const, faults, subset_disjSum]
  let G := univ.filter fun x : Draw I n =>
    S.toLeft ⊆ meetings C x.1 ∧ S.toRight ⊆ flips σ x
  change a ^ k * (G.card : ℝ) ≤ _
  rcases G.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he, card_empty, Nat.cast_zero, mul_zero]
    positivity
  have hd := (mem_filter.mp hx).2.1
  have d : S.toLeft.card ≤ k :=
    (card_le_card hd).trans ((size_meetings _ _).le.trans hk)
  have c := count_le σ hne hq hq' hm hn C S.toLeft S.toRight x.1 hd
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 * (n : ℝ)) ^ S.toLeft.card)
  calc
    _ ≤ a ^ S.toLeft.card * ((G.card : ℝ) * (2 * n : ℝ) ^ S.toLeft.card) := by
      rw [← mul_assoc]
      gcongr ?_ * _ * _
      exact pow_le_pow_of_le_one ha ha' d
    _ ≤ a ^ S.toLeft.card *
        (Fintype.card (Draw I n) * (25 / 16 : ℝ) ^ S.toLeft.card * q ^ S.toRight.card) :=
      mul_le_mul_of_nonneg_left c (by positivity)
    _ = Fintype.card (Draw I n) * (25 / 16 * a) ^ S.toLeft.card * q ^ S.toRight.card := by
      rw [mul_pow]
      ring
    _ ≤ Fintype.card (Draw I n) * (2 * n * p) ^ S.toLeft.card * q ^ S.toRight.card := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

theorem draws_pos (I : Type*) [Fintype I] [DecidableEq I] (hn : 0 < n) :
    0 < Fintype.card (Draw I n) := by
  rw [show Fintype.card (Draw I n) = Fintype.card (I → Fin (2 * n)) *
    Fintype.card (I → Mask n) from Fintype.card_prod _ _, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin]
  have := card_pos n
  positivity

end BalancedMask
