/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.OctagonCut

/-!
# The comb cut is detected by one square

`VerifiedCat.comb_cut` gives a run of the comb check of `M` with `R + 1` faults that leaves the
data `v` in a multiple of `E₀ v + E₁ v`, where `E₀` applies `U X U†` to the data qubits off the row
`0` and `E₁` to those on it. Here we show that this error is not harmful by itself: it is detected
by the `Z` check of a single face.

The square `(1, 0)` of the octagon code exists for every `k ≥ 1`. It has one qubit on the row `0`
(its bottom side) and three off it. Since `U` is diagonal, `U X U†` anticommutes with `Z`, so `E₀`
anticommutes with the `Z` check of this square (three factors) and so does `E₁` (one factor). On a
state `v` in the `+1` eigenspace of that check, for instance any state of the code, the state left
by the faulty run is therefore in the `−1` eigenspace (`VerifiedCat.comb_cut_detected`): its
projection onto the code is `0`, and the next ideal `Z` check of the square outputs `1` with
certainty.

This settles the open point of `VerifiedCat.comb_cut` negatively for every `k ≥ 1`, not only for
`k = 1`: the `R + 1` faults bound the fault distance of the check of `M` alone, and say nothing
about the fault distance of the whole round, in which the `Z` checks of the faces follow
(`VerifiedCat.planeRound`). What is not proved: a bound on the number of faults that also hide the
flipped `Z` check, so the fault distance of the round with constant `R` is still open.

## Main statements

* `VerifiedCat.zs_mul_prodOn`: `Z^A` commutes with a product of factors `W X^c W†`, `W` diagonal, up
  to the sign `(-1)^{Σ_{A ∩ C} c}`.
* `VerifiedCat.comb_cut_detected`.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

/-! ### Signs of `Z` against conjugated `X` -/

/-- `Z X^c = (-1)^c X^c Z` on one qubit. -/
theorem zMat_mul_xpow (c : F2) : Universality.pauliZ * xpow c = ((-1
    : ℂ) ^ c.val) • (xpow c * Universality.pauliZ) := by
  have h2 : (1 : F2) + 1 = 0 := rfl
  ext i j
  rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    simp [Universality.pauliZ, Matrix.diagonal_apply, xpow, Matrix.mul_apply, F2.sum_eq, h2,
        ZMod.val_one]

/-- `Z (W X^c W†) = (-1)^c (W X^c W†) Z` when `W` and `W†` commute with `Z`. -/
theorem zMat_conj (W : Matrix F2 F2 ℂ) (hW : W * Universality.pauliZ = Universality.pauliZ * W)
    (hW' : Wᴴ * Universality.pauliZ = Universality.pauliZ * Wᴴ) (c : F2) :
    Universality.pauliZ * (W * xpow c * Wᴴ) = ((-1 : ℂ) ^ c.val) •
        (W * xpow c * Wᴴ * Universality.pauliZ) := by
  calc Universality.pauliZ * (W * xpow c * Wᴴ) = W * (Universality.pauliZ * xpow c) * Wᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hW, Matrix.mul_assoc W]
    _ = W * (((-1 : ℂ) ^ c.val) • (xpow c * Universality.pauliZ)) * Wᴴ := by rw [zMat_mul_xpow]
    _ = _ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc, hW']

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **`Z^A` against a product of conjugated `X`.** If every `W q` and `W q†` commutes with `Z`,
then
`Z^A ∏_{q ∈ C} W_q X^{c q} W_q† = (-1)^{Σ_{q ∈ A ∩ C} c q} (∏_{q ∈ C} W_q X^{c q} W_q†) Z^A`. -/
theorem zs_mul_prodOn (A C : Finset ι) (W : ι → Matrix F2 F2 ℂ)
    (hW : ∀ q, W q * Universality.pauliZ = Universality.pauliZ * W q) (hW' : ∀ q,
      (W q)ᴴ * Universality.pauliZ = Universality.pauliZ * (W q)ᴴ)
    (c : ι → F2) :
    zs A * prodOn C (fun q => W q * xpow (c q) * (W q)ᴴ) =
      (∏ q ∈ A ∩ C, (-1 : ℂ) ^ (c q).val) •
        (prodOn C (fun q => W q * xpow (c q) * (W q)ᴴ) * zs A) := by
  have h : ∀ q, (if q ∈ A then Universality.pauliZ else 1) *
      (if q ∈ C then W q * xpow (c q) * (W q)ᴴ else 1) =
      (if q ∈ A ∩ C then (-1 : ℂ) ^ (c q).val else 1) •
        ((if q ∈ C then W q * xpow (c q) * (W q)ᴴ else 1) * (if q ∈ A then Universality.pauliZ else
          1)) := by
    intro q
    by_cases hA : q ∈ A <;> by_cases hC : q ∈ C <;>
      simp [hA, hC, zMat_conj _ (hW q) (hW' q)]
  have hp : ∏ q ∈ A ∩ C, (-1 : ℂ) ^ (c q).val =
      ∏ q, if q ∈ A ∩ C then (-1 : ℂ) ^ (c q).val else 1 := by
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [zs, prodOn, piKron_mul, piKron_mul, funext h, hp]
  ext x y
  rw [Matrix.smul_apply, piKron_apply, piKron_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

/-- The gates `T` and `T†` are diagonal: they and their adjoints commute with `Z`. -/
theorem patGate_zMat {κ : Type} [DecidableEq κ] (D : Finset κ) (q : κ) :
    patGate D q * Universality.pauliZ = Universality.pauliZ * patGate D q ∧
      (patGate D q)ᴴ * Universality.pauliZ = Universality.pauliZ * (patGate D q)ᴴ := by
  constructor <;> ext i j <;>
    rcases F2.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one j with rfl | rfl <;>
    by_cases hq : q ∈ D <;>
    simp [patGate, tGate, Universality.pauliZ, Matrix.diagonal_apply, Matrix.mul_apply,
        conjTranspose_apply, hq, mul_comm]

/-! ### The square `(1, 0)` -/

section Detect

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitOctagonCutDetect (k : ℕ) : DecidableEq (Qubit k) :=
  instDecidableEqSum

variable {k : ℕ}

/-- The square `(1, 0)`, next to the corner of the base; it exists for `k ≥ 1`. -/
def cornerCell (hk : 1 ≤ k) : Sq k := ⟨(1, 0), mem_sq.2 ⟨by omega, by omega⟩⟩

/-- The data qubits of the square `(1, 0)`, among the qubits of the circuit. -/
noncomputable def cornerSq (hk : 1 ≤ k) : Finset (Qubit k ⊕ Fin (octNB k)) :=
  (faceSupp (check k) (Sum.inl (cornerCell hk))).map Function.Embedding.inl

/-- A product over the data of the square `(1, 0)` is a product over its four sides. -/
theorem prod_cornerSq (hk : 1 ≤ k) (f : Qubit k ⊕ Fin (octNB k) → ℂ) :
    ∏ q ∈ cornerSq hk, f q =
      ∏ m : Bool, ∏ n : Bool, f (Sum.inl (Sum.inr (cornerCell hk, m, n))) := by
  rw [cornerSq, Finset.prod_map, faceSupp, Finset.prod_filter, Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp only [check, of_apply, sqRow, zero_ne_one, ↓reduceIte, Finset.prod_const_one, one_mul,
    Function.Embedding.inl_apply]
  rw [Finset.prod_eq_single (cornerCell hk)]
  · simp only [↓reduceIte, Fintype.prod_prod_type]
  · intro p _ hp
    simp [hp]
  · simp

/-- The cut indicator on the square `(1, 0)`: `0` on its bottom side, `1` on the others. -/
theorem cutInd_corner (hk : 1 ≤ k) (m n : Bool) :
    F2.indicator (cutSet k) (Sum.inl (Sum.inr (cornerCell hk, m, n))) =
      if m = false ∧ n = false then 0 else 1 := by
  simp only [F2.indicator, mem_cutSet]
  cases m <;> cases n <;> simp [octPos, cornerCell]

variable (D : Finset (Qubit k))

theorem combW_zMat (q : Qubit k ⊕ Fin (octNB k)) :
    Sum.elim (patGate D) (fun _ => 1) q * Universality.pauliZ = Universality.pauliZ * Sum.elim
      (patGate D) (fun _ => 1) q ∧
      (Sum.elim (patGate D) (fun _ => 1) q)ᴴ * Universality.pauliZ =
        Universality.pauliZ * (Sum.elim (patGate D) (fun _ => 1) q)ᴴ := by
  rcases q with q | e
  · exact patGate_zMat D q
  · simp

/-- **The comb cut is detected.** In the run of `VerifiedCat.comb_cut`, with `R + 1` faults, if the
data `v` are in the `+1` eigenspace of the `Z` check of the square `(1, 0)` (as every state of the
code is), then every slice of the final state is in its `−1` eigenspace. The next ideal measurement
of that check outputs `1` with certainty, and the projection onto the code is `0`. -/
theorem comb_cut_detected (hk : 1 ≤ k) (R : ℕ) :
    ∃ K, (combCheck k D R).Run (combCheck k D R).circuit (R + 1) K ∧
      ∃ a : ((Qubit k ⊕ Fin (octNB k)) ⊕ (Fin R × Fin (combTmpl k).P) → F2) → ℂ, a 0 ≠ 0 ∧
        (∀ v m, slice (K *ᵥ input v) m = a m •
          (prodOn (gSupp Finset.univ) (fun q => Sum.elim (patGate D) (fun _ => 1) q *
              xpow (F2.indicator (cutSet k) q) * (Sum.elim (patGate D) (fun _ => 1) q)ᴴ) *ᵥ v +
            prodOn (gSupp Finset.univ) (fun q => Sum.elim (patGate D) (fun _ => 1) q *
              xpow (1 + F2.indicator (cutSet k) q) * (Sum.elim (patGate D) (fun _ => 1) q)ᴴ) *ᵥ v))
                  ∧
        ∀ v, zs (cornerSq hk) *ᵥ v = v → ∀ m,
          zs (cornerSq hk) *ᵥ slice (K *ᵥ input v) m = -slice (K *ᵥ input v) m := by
  obtain ⟨K, hK, a, ha, hs⟩ := comb_cut hk D R
  refine ⟨K, hK, a, ha, hs, fun v hv m => ?_⟩
  have hsub : cornerSq hk ∩ gSupp (Finset.univ : Finset (Qubit k)) = cornerSq hk := by
    refine Finset.inter_eq_left.2 fun q hq => ?_
    obtain ⟨q', _, rfl⟩ := Finset.mem_map.1 hq
    exact Finset.mem_map.2 ⟨q', Finset.mem_univ _, rfl⟩
  have hW := fun q => (combW_zMat D q).1
  have hW' := fun q => (combW_zMat D q).2
  have h2 : (1 : F2) + 1 = 0 := rfl
  have e0 := zs_mul_prodOn (cornerSq hk) (gSupp Finset.univ) _ hW hW'
    (fun q => F2.indicator (cutSet k) q)
  have e1 := zs_mul_prodOn (cornerSq hk) (gSupp Finset.univ) _ hW hW'
    (fun q => 1 + F2.indicator (cutSet k) q)
  rw [hsub, prod_cornerSq] at e0 e1
  simp only [cutInd_corner, Fintype.prod_bool] at e0 e1
  norm_num [h2, ZMod.val_one, -F2.indicator_apply] at e0 e1
  rw [hs, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e0, e1,
    Matrix.neg_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv,
    ← neg_add, smul_neg]

end Detect

end VerifiedCat
