/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UniformDecoder.Weights

/-!
# Lemma 15.7: the logical shift of one block of the \*-decoder

The ideal decoder of a Steane block (Gottesman, Section 14.4.2) turns the logical flip of the
block into one fixed real combination of the flips by the eight representatives, with the
weights of `QHam.starWt`, each with the sign of its pairing with the tracked frame of the
other kind. This file defines this operator for any set of configurations on which the words of
seven bits act by flips, with any frame estimate that the flips do not change
(`QHam.blockShift`), and proves what the \*-decoder of one level uses of it:

* it is an involution and preserves the inner product;
* it moves a configuration by a representative, so it flips the decoded bit of the block;
* two of them on different blocks commute, and each commutes with the functions that its
  flips do not change;
* on a vector fixed by the flips by the code stabilizers with their signs, adding any word `w`
  to the frame estimate multiplies it by the sign of the decoded bit of `w`
  (`QHam.blockShift_add_word`): the weighted sum of the lifts of a logical operator through a
  block with the error `w` is the decoded sign times the logical shift.

## Main definitions

* `QHam.IsFlipAction`: an action of the words of seven bits by flips.
* `QHam.blockShift`: the logical shift of a block.

## Main statements

* `QHam.blockShift_comp_self`, `QHam.blockShift_inner`, `QHam.blockShift_comm`.
* `QHam.blockShift_add_word`: the decoded form on one block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4.2 (the \*-decoder); Lemma 15.7 (p. 312), eq. (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

variable {X : Type}

/-- **An action of the words of seven bits by flips** on a set of configurations: the word `0`
does nothing and the flips compose by addition. -/
def IsFlipAction (fl : W7 → X → X) : Prop :=
  (∀ p, fl 0 p = p) ∧ ∀ u v p, fl (u + v) p = fl u (fl v p)

/-- The coefficient of the representative `o` in the logical shift at the frame estimate `b`:
its weight times the sign of its pairing with `b`. -/
noncomputable def shiftCoef (o : Option (Fin 7)) (b : W7) : ℂ :=
  ((starWt o * pairing (oddRep o) b : ℤ) : ℂ) / 4

/-- **The logical shift of a block** (Section 14.4.2): the combination, with the weights of
`QHam.starWt`, of the flips of the block by the eight representatives, each with the sign of
its pairing with the frame estimate `e` of the other kind. -/
noncomputable def blockShift [Fintype X] (fl : W7 → X → X) (e : X → W7) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun ξ p := ∑ o, shiftCoef o (e p) * ξ (fl (oddRep o) p)
  map_add' ξ ξ' := by
    funext p
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c ξ := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun o _ => mul_left_comm _ _ _

/-- The value of the logical shift of a block at a configuration. -/
theorem blockShift_apply [Fintype X] (fl : W7 → X → X) (e : X → W7) (ξ : X → ℂ) (p : X) :
    blockShift fl e ξ p = ∑ o, shiftCoef o (e p) * ξ (fl (oddRep o) p) :=
  rfl

/-- **A representative flips the decoded bit** of every word. -/
theorem dec_add_oddRep : ∀ (o : Option (Fin 7)) (v : W7), dec (v + oddRep o) = !dec v := by
  intro o
  refine forall_w7 ?_
  revert o
  set_option maxRecDepth 100000 in decide

/-- The flip by a word is an involution. -/
theorem IsFlipAction.flip_flip {fl : W7 → X → X} (h : IsFlipAction fl) (u : W7) (p : X) :
    fl u (fl u p) = p := by
  rw [← h.2, bvec_add_self, h.1]

/-- A flip of an action of the words of seven bits is an involution. -/
theorem IsFlipAction.involutive {fl : W7 → X → X} (h : IsFlipAction fl) (u : W7) :
    Function.Involutive (fl u) :=
  h.flip_flip u

/-! ### The sign of the pairing and the autocorrelation of the weights -/

/-- The sign of the pairing is multiplicative in the first word. -/
theorem pairing_add_left (u v b : W7) : pairing (u + v) b = pairing u b * pairing v b := by
  have h : (fun i => (u + v) i && b i) = (fun i => u i && b i) + fun i => v i && b i := by
    funext i
    simp only [Pi.add_apply]
    cases u i <;> cases v i <;> cases b i <;> rfl
  unfold pairing
  rw [h, par_add]
  generalize par (fun i => u i && b i) = x
  generalize par (fun i => v i && b i) = y
  cases x <;> cases y <;> rfl

/-- The pairing is symmetric. -/
theorem pairing_comm (u b : W7) : pairing u b = pairing b u := by
  unfold pairing
  rw [show (fun i => u i && b i) = fun i => b i && u i from funext fun i => Bool.and_comm _ _]

/-- The sign of the pairing is multiplicative in the second word. -/
theorem pairing_add_right (u b w : W7) : pairing u (b + w) = pairing u b * pairing u w := by
  rw [pairing_comm, pairing_add_left, pairing_comm b, pairing_comm w]

/-- The word `0` pairs with every word to the sign `1`. -/
theorem pairing_zero_left (b : W7) : pairing 0 b = 1 :=
  rfl

/-- The sum of two representatives is a Hamming codeword of even parity. -/
theorem oddRep_add_exact (o o' : Option (Fin 7)) : Exact (oddRep o + oddRep o') false := by
  obtain ⟨h1, h2⟩ := oddRep_exact o
  obtain ⟨h1', h2'⟩ := oddRep_exact o'
  exact ⟨by rw [syn_add, h1, h1', add_zero], by rw [par_add, h2, h2']; rfl⟩

/-- **The autocorrelation of the weights is a point mass at every word**: the weighted count of
the pairs of representatives with sum `d` is `16` for `d = 0` and `0` for every other word. -/
theorem sum_starWt_mul_ite_add (d : W7) :
    ∑ o, ∑ o', (if oddRep o + oddRep o' = d then starWt o * starWt o' else 0) =
      if d = 0 then 16 else 0 := by
  by_cases hd : Exact d false
  · rw [← starWt_autocorr d hd]
    refine sum_congr rfl fun o _ => sum_congr rfl fun o' _ => if_congr ?_ rfl rfl
    constructor
    · rintro rfl
      rw [← add_assoc, bvec_add_self, zero_add]
    · intro h
      rw [h, ← add_assoc, bvec_add_self, zero_add]
  · rw [ite_eq_right (by rintro rfl; exact hd (by decide))]
    refine sum_eq_zero fun o _ => sum_eq_zero fun o' _ => ite_eq_right fun h => hd ?_
    exact h ▸ oddRep_add_exact o o'

/-- **The autocorrelation of the weights against a function of the sum**: the weighted sum over
the pairs of representatives of a function of their sum is `16` times its value at `0`. -/
theorem sum_starWt_mul_starWt_mul (f : W7 → ℂ) :
    ∑ o, ∑ o', ((starWt o * starWt o' : ℤ) : ℂ) * f (oddRep o + oddRep o') = 16 * f 0 := by
  calc ∑ o, ∑ o', ((starWt o * starWt o' : ℤ) : ℂ) * f (oddRep o + oddRep o')
      = ∑ o, ∑ o', ∑ d, f d *
          ((if oddRep o + oddRep o' = d then starWt o * starWt o' else 0 : ℤ) : ℂ) := by
        refine sum_congr rfl fun o _ => sum_congr rfl fun o' _ => ?_
        simp only [apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, mul_ite, mul_zero, sum_ite_eq,
          mem_univ, ite_true]
        exact mul_comm _ _
    _ = ∑ o, ∑ d, ∑ o', f d *
          ((if oddRep o + oddRep o' = d then starWt o * starWt o' else 0 : ℤ) : ℂ) :=
        sum_congr rfl fun _ _ => sum_comm
    _ = ∑ d, f d * ((if d = 0 then 16 else 0 : ℤ) : ℂ) := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_starWt_mul_ite_add d]
        simp only [Int.cast_sum, mul_sum]
    _ = 16 * f 0 := by
        simp [mul_comm]

/-! ### The logical shift -/

/-- **The logical shift of a block is an involution**: the weights have the autocorrelation
of a point mass along the code stabilizers. -/
theorem blockShift_comp_self [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) :
    blockShift fl e ∘ₗ blockShift fl e = LinearMap.id := by
  refine LinearMap.ext fun ξ => funext fun p => ?_
  have key : ∑ o, ∑ o', ((starWt o * starWt o' : ℤ) : ℂ) *
      ((pairing (oddRep o + oddRep o') (e p) : ℂ) * ξ (fl (oddRep o + oddRep o') p) / 16) =
      ξ p := by
    rw [sum_starWt_mul_starWt_mul (fun u => (pairing u (e p) : ℂ) * ξ (fl u p) / 16),
      pairing_zero_left, hfl.1]
    simp only [Int.cast_one, one_mul]
    exact mul_div_cancel₀ _ (by norm_num)
  simp only [LinearMap.comp_apply, LinearMap.id_apply, blockShift_apply, he, mul_sum, ← hfl.2]
  refine Eq.trans (sum_congr rfl fun o _ => sum_congr rfl fun o' _ => ?_) key
  rw [add_comm (oddRep o'), pairing_add_left]
  simp only [shiftCoef]
  push_cast
  ring

/-- The coefficients of the logical shift are real. -/
theorem star_shiftCoef (o : Option (Fin 7)) (b : W7) : star (shiftCoef o b) = shiftCoef o b := by
  simp [shiftCoef]

/-- The logical shift of a block commutes with complex conjugation. -/
theorem star_blockShift [Fintype X] (fl : W7 → X → X) (e : X → W7) (ξ : X → ℂ) (p : X) :
    star (blockShift fl e ξ p) = blockShift fl e (star ξ) p := by
  simp only [blockShift_apply, star_sum, star_mul', star_shiftCoef, Pi.star_apply]

/-- **The logical shift of a block is symmetric** for the bilinear pairing of functions on the
configurations. -/
theorem sum_blockShift_mul [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) (α β : X → ℂ) :
    ∑ p, blockShift fl e α p * β p = ∑ p, α p * blockShift fl e β p := by
  calc ∑ p, blockShift fl e α p * β p
      = ∑ o, ∑ p, shiftCoef o (e p) * α (fl (oddRep o) p) * β p := by
        simp only [blockShift_apply, sum_mul]
        exact sum_comm
    _ = ∑ o, ∑ p, α p * (shiftCoef o (e p) * β (fl (oddRep o) p)) := by
        refine sum_congr rfl fun o _ => Fintype.sum_equiv
          ((hfl.involutive (oddRep o)).toPerm _) _ _ fun p => ?_
        simp only [Function.Involutive.coe_toPerm, he, hfl.flip_flip]
        ring
    _ = ∑ p, α p * blockShift fl e β p := by
        simp only [blockShift_apply, mul_sum]
        exact sum_comm

/-- **The logical shift of a block preserves the inner product.** -/
theorem blockShift_inner [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) (ξ ξ' : X → ℂ) :
    ∑ p, star (blockShift fl e ξ p) * blockShift fl e ξ' p = ∑ p, star (ξ p) * ξ' p := by
  simp only [star_blockShift, sum_blockShift_mul hfl he, ← LinearMap.comp_apply,
    blockShift_comp_self hfl he, LinearMap.id_apply, Pi.star_apply]

/-- **The logical shift of a block moves a configuration by a representative.** -/
theorem blockShift_single_ne_zero [Fintype X] [DecidableEq X] {fl : W7 → X → X} {e : X → W7}
    {p p' : X} (h : blockShift fl e (Pi.single p 1) p' ≠ 0) :
    ∃ o, fl (oddRep o) p' = p := by
  rw [blockShift_apply] at h
  obtain ⟨o, -, ho⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨o, by_contra fun hne => ho ?_⟩
  rw [Pi.single_eq_of_ne hne, mul_zero]

/-- **The logical shifts of two blocks commute** when the flips of the two blocks commute and
neither changes the frame estimate of the other. -/
theorem blockShift_comm [Fintype X] {fl fl' : W7 → X → X} {e e' : X → W7}
    (hc : ∀ u v p, fl u (fl' v p) = fl' v (fl u p)) (he : ∀ v p, e (fl' v p) = e p)
    (he' : ∀ u p, e' (fl u p) = e' p) :
    blockShift fl e ∘ₗ blockShift fl' e' = blockShift fl' e' ∘ₗ blockShift fl e := by
  refine LinearMap.ext fun ξ => funext fun p => ?_
  simp only [LinearMap.comp_apply, blockShift_apply, he, he', mul_sum, hc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- **The logical shift of a block commutes with the functions its flips do not change.** -/
theorem blockShift_mul [Fintype X] (fl : W7 → X → X) (e : X → W7) {φ : X → ℂ}
    (hφ : ∀ u p, φ (fl u p) = φ p) (ξ : X → ℂ) :
    blockShift fl e (fun p => φ p * ξ p) = fun p => φ p * blockShift fl e ξ p := by
  funext p
  simp only [blockShift_apply, mul_sum, hφ]
  exact sum_congr rfl fun o _ => mul_left_comm _ _ _

/-- **The decoded form on one block** (Lemma 15.7, eq. (15.67)): on a vector fixed by the flips
by the code stabilizers with the signs of their pairing with the frame estimate, the weighted
sum of the flips by the representatives with the frame estimate moved by any word `w` is the
logical shift of the block times the sign of the decoded bit of `w`. -/
theorem blockShift_add_word [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) {η : X → ℂ}
    (hη : ∀ d : W7, Exact d false → ∀ p, (pairing d (e p) : ℂ) * η (fl d p) = η p)
    (w : W7) (p : X) :
    ∑ o, shiftCoef o (e p + w) * η (fl (oddRep o) p) =
      (if dec w then -1 else 1) * blockShift fl e η p := by
  set g : ℂ := pairing (oddRep none) (e p) * η (fl (oddRep none) p) with hg_def
  have hg : ∀ o, (pairing (oddRep o) (e p) : ℂ) * η (fl (oddRep o) p) = g := by
    intro o
    have hd := hη _ (oddRep_add_exact o none) (fl (oddRep none) p)
    rw [he, ← hfl.2, add_assoc, bvec_add_self, add_zero] at hd
    rw [hg_def, ← hd, ← mul_assoc, ← Int.cast_mul, ← pairing_add_left, add_left_comm,
      bvec_add_self, add_zero]
  have hc : ∀ o b, shiftCoef o b * η (fl (oddRep o) p) =
      (starWt o : ℂ) / 4 * (pairing (oddRep o) b * η (fl (oddRep o) p)) := by
    intro o b
    simp only [shiftCoef]
    push_cast
    ring
  have hsum := congrArg (Int.cast : ℤ → ℂ) (sum_starWt_mul_pairing w)
  have hsum1 := congrArg (Int.cast : ℤ → ℂ) sum_starWt
  push_cast at hsum hsum1
  calc ∑ o, shiftCoef o (e p + w) * η (fl (oddRep o) p)
      = ∑ o, (starWt o : ℂ) * pairing (oddRep o) w * g / 4 := by
        refine sum_congr rfl fun o _ => ?_
        rw [hc, pairing_add_right, Int.cast_mul, mul_comm (pairing (oddRep o) (e p) : ℂ),
          mul_assoc, hg]
        ring
    _ = (if dec w then -1 else 1) * ((∑ o, (starWt o : ℂ)) * g / 4) := by
        rw [← sum_div, ← sum_mul, hsum, hsum1]
        split_ifs <;> ring
    _ = (if dec w then -1 else 1) * blockShift fl e η p := by
        rw [blockShift_apply, sum_mul, sum_div]
        congr 1
        refine sum_congr rfl fun o _ => ?_
        rw [hc, hg]
        ring

end QHam
