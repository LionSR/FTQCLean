/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Weights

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

-- SKEL unit=g15.ls_decoded size=M route=expand twice, group by the difference, starWt_autocorr
/-- **The logical shift of a block is an involution**: the weights have the autocorrelation
of a point mass along the code stabilizers. -/
theorem blockShift_comp_self [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) :
    blockShift fl e ∘ₗ blockShift fl e = LinearMap.id :=
  sorry

-- SKEL unit=g15.ls_decoded size=S route=symmetric (reindex by the flip) and blockShift_comp_self
/-- **The logical shift of a block preserves the inner product.** -/
theorem blockShift_inner [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) (ξ ξ' : X → ℂ) :
    ∑ p, star (blockShift fl e ξ p) * blockShift fl e ξ' p = ∑ p, star (ξ p) * ξ' p :=
  sorry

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

-- SKEL unit=g15.ls_decoded size=M route=w is a codeword plus one position; sum_starWt_through
/-- **The decoded form on one block** (Lemma 15.7, eq. (15.67)): on a vector fixed by the flips
by the code stabilizers with the signs of their pairing with the frame estimate, the weighted
sum of the flips by the representatives with the frame estimate moved by any word `w` is the
logical shift of the block times the sign of the decoded bit of `w`. -/
theorem blockShift_add_word [Fintype X] {fl : W7 → X → X} {e : X → W7} (hfl : IsFlipAction fl)
    (he : ∀ u p, e (fl u p) = e p) {η : X → ℂ}
    (hη : ∀ d : W7, Exact d false → ∀ p, (pairing d (e p) : ℂ) * η (fl d p) = η p)
    (w : W7) (p : X) :
    ∑ o, shiftCoef o (e p + w) * η (fl (oddRep o) p) =
      (if dec w then -1 else 1) * blockShift fl e η p :=
  sorry

end QHam
