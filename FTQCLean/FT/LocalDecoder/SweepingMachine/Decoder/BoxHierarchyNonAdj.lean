/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.BoxHierarchy
import FTQCLean.FT.Hamiltonian.FaultPaths.SignedNoiseDeclared

/-!
# Faults without bad boxes are hierarchical, with non-adjacent children

`LocalDecoder.Sweep.rest_near` finds, near a point that remains after `20 k` levels, a bad box of
level `k` in the sense of `SignedNoise.IsBad`: two different bad children. The `19` bad boxes it
uses are far from each other, at distances of different scales. So the two bad children are not
even **adjacent**: no point of one is within `4 R^k` of a point of the other, where `R^k` is the
side of a box of level `k`. This is the form of `SignedNoise.Declared.Bad`, which is needed when the
noise has a random part whose values at adjacent boxes are correlated
(`docs/research/baths/quantum_dephasing_bath.md`, route B).

## Main definitions

* `LocalDecoder.Sweep.kidsOf`: the boxes of the level before inside a box.
* `LocalDecoder.Sweep.boxAdj k`: two boxes of level `k` are adjacent if they have points within
  distance `4 R^k`.

## Main statements

* `LocalDecoder.Sweep.rest_near_nonAdj`: **a point that remains after `20 k` levels is near a box of
  level `k` that is bad with non-adjacent children**, for any declared boxes.
* `LocalDecoder.Sweep.hierarchy_of_no_declaredBad`: without such boxes of level `K` the faults are
  hierarchical.
-/

open Finset SignedNoise SignedNoise.Declared

namespace LocalDecoder.Sweep

variable {L : ℕ}

/-- The boxes inside the box `b` of a grid with the ratio `r`. -/
def kidsOfR (r : ℕ) (b : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range r ×ˢ range r ×ˢ range r).image fun a =>
    (r * b.1 + a.1, r * b.2.1 + a.2.1, r * b.2.2 + a.2.2)

theorem mem_kidsOfR {r : ℕ} (h : 0 < r) {b c : ℕ × ℕ × ℕ} :
    c ∈ kidsOfR r b ↔ (c.1 / r, c.2.1 / r, c.2.2 / r) = b := by
  constructor
  · intro hc
    obtain ⟨b1, b2, b3⟩ := b
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
    simp only [mem_product, mem_range] at ha
    obtain ⟨h1, h2, h3⟩ := ha
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by assumption), zero_add]
  · rintro rfl
    obtain ⟨c1, c2, c3⟩ := c
    refine mem_image.2 ⟨(c1 % r, c2 % r, c3 % r), ?_, ?_⟩
    · simp only [mem_product, mem_range]
      exact ⟨Nat.mod_lt _ h, Nat.mod_lt _ h, Nat.mod_lt _ h⟩
    · simp only [Nat.div_add_mod]

/-- The boxes of the level before inside the box `b`. It is irreducible: unfolding it would
compute the range of `R = 128^20`. -/
@[irreducible] def kidsOf (b : ℕ × ℕ × ℕ) : Finset (ℕ × ℕ × ℕ) := kidsOfR boxRatio b

theorem mem_kidsOf {b c : ℕ × ℕ × ℕ} : c ∈ kidsOf b ↔ boxUp c = b := by
  unfold kidsOf
  exact mem_kidsOfR (r := boxRatio) (by positivity)

/-- **Adjacent boxes of level `k`**: they have points within distance `4 R^k`. -/
def boxAdj (k : ℕ) (c c' : ℕ × ℕ × ℕ) : Prop :=
  ∃ p p' : Pt₂ L, boxUp^[k] (boxOf p) = c ∧ boxUp^[k] (boxOf p') = c' ∧
    Nr₂ (4 * boxRatio ^ k) p p'

/-- Points in the same box of level `k` are near. -/
theorem nr₂_of_iterate_eq [NeZero L] (k : ℕ) {p q : Pt₂ L}
    (h : boxUp^[k] (boxOf p) = boxUp^[k] (boxOf q)) : Nr₂ (boxRatio ^ k) p q := by
  rw [boxUp_iterate, boxUp_iterate] at h
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  exact nr₂_of_box_eq (by positivity) e1 e2 e3

variable {Loc : Type*}

/-- **A point that remains after `20 k` levels is near a box of level `k` that is bad with
non-adjacent children**, whatever boxes are declared. -/
theorem rest_near_nonAdj [NeZero L] {E : Finset (Pt₂ L)} {Φ : Finset Loc} {pos : Loc → Pt₂ L}
    (hE : ∀ p ∈ E, ∃ l ∈ Φ, Nr₂ 128 p (pos l)) (D : ℕ → ℕ × ℕ × ℕ → Prop) (k : ℕ)
    (hL : boxRatio ^ k ≤ L) :
    ∀ u ∈ rest E (20 * k), ∃ q : Pt₂ L, Nr₂ (128 * boxRatio ^ k) u q ∧
      Bad (fun l => boxOf (pos l)) kidsOf (boxAdj (L := L)) D k (boxUp^[k] (boxOf q)) Φ := by
  induction k with
  | zero =>
    intro u hu
    obtain ⟨l, hl, h⟩ := hE u hu
    exact ⟨pos l, by simpa using h, Or.inr ⟨l, hl, rfl⟩⟩
  | succ k ih =>
    intro u hu
    set r := boxRatio ^ k with hr
    have hr1 : boxRatio ^ (k + 1) = 128 ^ 18 * 16384 * r := by
      rw [pow_succ, ← hr, mul_comm]
      congr 1
    have hr0 : 0 < r := by positivity
    have ih' := ih (le_trans (Nat.pow_le_pow_right (by positivity) (Nat.le_succ k)) hL)
    have hs : ∀ i, 128 ^ (20 * k + i) = 128 ^ i * r := fun i => by
      rw [hr, pow_add, ← pow_mul, mul_comm]
    -- in every level there is a remaining point at the scale of the level
    have hv : ∀ i : Fin 19, ∃ q : Pt₂ L, ∃ v : Pt₂ L, Nr₂ (4032 * (128 ^ (i : ℕ) * r)) u v ∧
        ¬ Nr₂ (64 * (128 ^ (i : ℕ) * r)) u v ∧ Nr₂ (128 * r) v q ∧
        Bad (fun l => boxOf (pos l)) kidsOf (boxAdj (L := L)) D k (boxUp^[k] (boxOf q)) Φ := by
      intro i
      have h1 : u ∈ rest E (20 * k + i + 1) := rest_anti E (by have := i.isLt; omega) hu
      obtain ⟨-, v, hv, h2, h3⟩ := mem_rest_succ.1 h1
      rw [hs] at h2 h3
      obtain ⟨q, h4, h5⟩ := ih' v (rest_anti E (Nat.le_add_right _ _) hv)
      exact ⟨q, v, h2, h3, h4, h5⟩
    choose q v h1 h2 h3 h4 using hv
    -- the bad boxes are not adjacent
    have hadj : ∀ i j : Fin 19, i < j →
        ¬ boxAdj (L := L) k (boxUp^[k] (boxOf (q i))) (boxUp^[k] (boxOf (q j))) := by
      intro i j hij ⟨p, p', e, e', hpp⟩
      have h5 : Nr₂ (6 * r) (q i) (q j) := by
        have a1 := (nr₂_of_iterate_eq k e.symm)
        have a2 := (nr₂_of_iterate_eq k e')
        refine ((a1.trans hpp).trans a2).mono ?_
        rw [← hr]; omega
      refine h2 j (((((h1 i).trans (h3 i)).trans h5).trans (h3 j).symm).mono ?_)
      have h6 : 128 ^ (i : ℕ) * r * 128 ≤ 128 ^ (j : ℕ) * r := by
        have : 128 ^ ((i : ℕ) + 1) ≤ 128 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) hij
        calc _ = 128 ^ ((i : ℕ) + 1) * r := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ this
      have h7 : r ≤ 128 ^ (i : ℕ) * r := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hne : ∀ i j : Fin 19, i < j → boxUp^[k] (boxOf (q i)) ≠ boxUp^[k] (boxOf (q j)) := by
      intro i j hij heq
      exact hadj i j hij ⟨q i, q i, rfl, heq, (nr₂_refl _ _)⟩
    -- they lie in few boxes of the next level
    have hnear : ∀ i, Nr₂ (4160 * (128 ^ 18 * r)) u (q i) := fun i => by
      refine ((h1 i).trans (h3 i)).mono ?_
      have h6 : 128 ^ (i : ℕ) * r ≤ 128 ^ 18 * r :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by have := i.isLt; omega))
      have h7 : r ≤ 128 ^ 18 * r := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    obtain ⟨B, hB, hB'⟩ := card_near_boxes_le (M := boxRatio ^ (k + 1))
      (ρ := 4160 * (128 ^ 18 * r)) (by
        rw [hr1]
        have : 0 < 128 ^ 18 * r := by positivity
        calc 2 * (4160 * (128 ^ 18 * r)) < 16384 * (128 ^ 18 * r) := by omega
          _ = _ := by ring) hL u
    obtain ⟨i, -, j, -, hij, h5⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := (univ : Finset (Fin 19))) (t := B)
      (f := fun i => boxUp^[k + 1] (boxOf (q i)))
      (by rw [card_univ, Fintype.card_fin]; omega) fun i _ => by
        change boxUp^[k + 1] (boxOf (q i)) ∈ _
        rw [boxUp_iterate]
        exact hB' _ (hnear i)
    refine ⟨q i, (hnear i).mono ?_, Or.inr ⟨boxUp^[k] (boxOf (q i)), ?_, boxUp^[k] (boxOf (q j)),
      ?_, ?_, ?_, h4 i, h4 j⟩⟩
    · rw [hr1]
      calc 4160 * (128 ^ 18 * r) ≤ 128 * 16384 * (128 ^ 18 * r) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    · rw [mem_kidsOf, ← Function.iterate_succ_apply' boxUp k]
    · rw [mem_kidsOf, ← Function.iterate_succ_apply' boxUp k]
      exact h5.symm
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hne i j h
      · exact (hne j i h).symm
    · rcases lt_or_gt_of_ne hij with h | h
      · exact hadj i j h
      · intro ha
        obtain ⟨p, p', e, e', hpp⟩ := ha
        exact hadj j i h ⟨p', p, e', e, hpp.symm⟩

/-- **Without bad boxes of level `K` with non-adjacent children, the faults are hierarchical.** -/
theorem hierarchy_of_no_declaredBad [NeZero L] {E : Finset (Pt₂ L)} {Φ : Finset Loc}
    {pos : Loc → Pt₂ L} (hE : ∀ p ∈ E, ∃ l ∈ Φ, Nr₂ 128 p (pos l)) (D : ℕ → ℕ × ℕ × ℕ → Prop)
    {K m : ℕ} (hL : boxRatio ^ K ≤ L) (hm : m + 1 = 20 * K)
    (h : ∀ b, ¬ Bad (fun l => boxOf (pos l)) kidsOf (boxAdj (L := L)) D K b Φ) :
    Hierarchy₂ (rest E) m := by
  refine hierarchy_rest (eq_empty_of_forall_notMem fun u hu => ?_)
  rw [hm] at hu
  obtain ⟨q, -, h1⟩ := rest_near_nonAdj hE D K hL u hu
  exact h _ h1

end LocalDecoder.Sweep
