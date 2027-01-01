/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.Clifford.LiftKit

/-!
# Lemma 15.7: the weights of the \*-decoder on the representatives of a logical operator

The ideal decoder of a Steane block (Gottesman, Section 14.4.2) turns a logical operator of the
block into one fixed real combination of its representatives. The representatives are the eight
Hamming codewords of odd parity: the seven lines of the Fano plane and the word of weight seven.
With the weight `1/4` on every line and `-3/4` on the word of weight seven,

* the combination of the diagonal operators `Z^u` is the diagonal operator of the decoded value,
  on every word and not only on the codewords (`QHam.sum_starWt_mul_pairing`);
* the combination is an isometry, because the weights have the autocorrelation of a point mass
  along the even codewords (`QHam.starWt_autocorr`);
* at a single faulty position the representatives through the position have total weight `0` and
  the ones avoiding it total weight `1` (`QHam.sum_starWt_through`, `QHam.sum_starWt_avoid`).

The weights are stored as integers, four times their value. The last statement of the file is
the cancellation used with them: a weighted sum of vectors that is constant on classes of total
weight `0` and equal to a fixed vector on the other classes, of total weight `1`.

## Main definitions

* `QHam.oddRep`: the eight representatives.
* `QHam.starWt`: four times their weights.

## Main statements

* `QHam.sum_starWt_mul_pairing`, `QHam.starWt_autocorr`, `QHam.sum_starWt_through`.
* `QHam.sum_smul_eq_of_classes`: the cancellation by classes.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 14.4.2 (the \*-decoder); Lemma 15.7 (p. 312), eq. (15.67).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

/-- **The representatives of a logical operator of a Steane block**: the seven lines of the Fano
plane and, for `none`, the word of weight seven. -/
def oddRep : Option (Fin 7) → W7
  | none => fun _ => true
  | some k => line k

/-- **Four times the weight of a representative in the \*-decoder**: `1` on a line and `-3` on
the word of weight seven. -/
def starWt : Option (Fin 7) → ℤ
  | none => -3
  | some _ => 1

/-- The sign `(-1)^(u · b)` of the diagonal operator `Z^u` at the word `b`. -/
def pairing (u b : W7) : ℤ :=
  if par (fun i => u i && b i) then -1 else 1

/-- A statement about the words of a block holds when it holds for every list of seven bits. -/
theorem forall_w7 {P : W7 → Prop}
    (h : ∀ a b c d e f g : Bool, P ![a, b, c, d, e, f, g]) : ∀ v, P v := fun v => by
  rw [eta7 v]
  exact h _ _ _ _ _ _ _

/-- The representatives are Hamming codewords of odd parity. -/
theorem oddRep_exact : ∀ o, Exact (oddRep o) true := by
  decide

theorem oddRep_injective : Function.Injective oddRep := by
  intro o o' h
  revert o o'
  decide

/-- Every Hamming codeword of odd parity is a representative. -/
theorem exists_oddRep : ∀ u : W7, Exact u true → ∃ o, oddRep o = u := by
  refine forall_w7 ?_
  set_option maxRecDepth 100000 in decide

/-- The weights sum to one. -/
theorem sum_starWt : ∑ o, starWt o = 4 := by
  decide

/-- **The weighted representatives decode**: the combination of the signs of the diagonal
operators `Z^u` over the representatives `u` is the sign of the decoded value, at every word. -/
theorem sum_starWt_mul_pairing : ∀ b : W7,
    ∑ o, starWt o * pairing (oddRep o) b = if dec b then -4 else 4 := by
  refine forall_w7 ?_
  set_option maxRecDepth 100000 in decide

/-- **The representatives through a position have total weight zero.** -/
theorem sum_starWt_through : ∀ i : Fin 7, ∑ o, (if oddRep o i then starWt o else 0) = 0 := by
  decide

/-- **The representatives avoiding a position have total weight one.** -/
theorem sum_starWt_avoid : ∀ i : Fin 7, ∑ o, (if oddRep o i then 0 else starWt o) = 4 := by
  decide

/-- **The autocorrelation of the weights along the even codewords is a point mass**: the
weighted count of the pairs of representatives with difference `d` is `1` for `d = 0` and `0`
for every other Hamming codeword of even parity. -/
theorem starWt_autocorr : ∀ d : W7, Exact d false →
    ∑ o, ∑ o', (if oddRep o' = oddRep o + d then starWt o * starWt o' else 0) =
      if d = 0 then 16 else 0 := by
  refine forall_w7 ?_
  set_option maxRecDepth 100000 in decide

/-- **Cancellation by classes**: a weighted sum of vectors `Ξ k` equals `ξ` when the indices
fall into classes such that the vectors of a good class are `ξ`, the vectors of every other
class are equal and its weights sum to zero, and the weights of the good classes sum to one. -/
theorem sum_smul_eq_of_classes {K C V : Type*} [Fintype K] [DecidableEq C] [AddCommGroup V]
    [Module ℂ V] (Γ : K → ℂ) (Ξ : K → V) (ξ : V) (c : K → C) (good : C → Prop)
    [DecidablePred good] (hgood : ∀ k, good (c k) → Ξ k = ξ)
    (hbad : ∀ k k', ¬ good (c k) → c k = c k' → Ξ k = Ξ k')
    (hzero : ∀ k₀, ¬ good (c k₀) → ∑ k with c k = c k₀, Γ k = 0)
    (hone : ∑ k with good (c k), Γ k = 1) : ∑ k, Γ k • Ξ k = ξ := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun k => good (c k))]
  have h1 : ∑ k with good (c k), Γ k • Ξ k = ξ := by
    rw [Finset.sum_congr rfl fun k hk => by rw [hgood k (mem_filter.mp hk).2], ← Finset.sum_smul,
      hone, one_smul]
  have h2 : ∑ k with ¬ good (c k), Γ k • Ξ k = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := univ.image c)
      (fun k _ => mem_image_of_mem c (mem_univ k))]
    refine Finset.sum_eq_zero fun γ hγ => ?_
    obtain ⟨k₀, -, rfl⟩ := mem_image.mp hγ
    by_cases hk₀ : good (c k₀)
    · refine Finset.sum_eq_zero fun k hk => ?_
      rw [mem_filter, mem_filter] at hk
      exact absurd (hk.2 ▸ hk₀) hk.1.2
    · rw [Finset.sum_congr rfl fun k hk => by
        rw [hbad k k₀ (mem_filter.mp (mem_filter.mp hk).1).2 (mem_filter.mp hk).2],
        ← Finset.sum_smul]
      have e : ∑ k ∈ filter (fun k => c k = c k₀) (filter (fun k => ¬ good (c k)) univ),
          Γ k = ∑ k with c k = c k₀, Γ k := by
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun h => h ▸ hk₀
      rw [e, hzero k₀ hk₀, zero_smul]
  rw [h1, h2, add_zero]

end QHam
