/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation

/-!
# Five face states with any set of wrong inputs on the five-qubit code

Gottesman's analysis of Protocol 13.5 (Section 13.5.3) projects five face states `|R±1⟩` onto
the five-qubit code. Five equal inputs are accepted with probability `1/6` (eq. (13.37)), a
single wrong input is always rejected (eq. (13.42)), and "if we put in 3 `|R+1⟩` states and
2 `|R-1⟩` states, the projection is non-zero again". This file computes the acceptance
probability for every set `K` of wrong inputs at once: with `k = |K|`,

`tr ((⨂ⱼ |R±⟩⟨R±|) Π₅) = (1 + (-1)^k (5 - 2k)/3) / 16`,

which is `1/6` for `k ∈ {0, 5}`, `1/12` for `k ∈ {2, 3}` and `0` for `k ∈ {1, 4}`. In particular
the projection vanishes exactly when one or four inputs are wrong.

## Main statements

* `FaceDistillation.sum_powersetCard_four_neg_one_pow`: the signed count of `4`-subsets.
* `FaceDistillation.trace_signedFace_mul_projector`: the acceptance probability for the inputs
  `|R-⟩` on `K` and `|R+⟩` elsewhere.
* `FaceDistillation.trace_signedFace_mul_projector_eq_zero_iff`: it vanishes iff `|K| = 1` or
  `|K| = 4`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.3 (eqs. (13.33)-(13.37), (13.42) and the sentence after it, pp. 243-244).
-/

open Finset Matrix MagicTwirl FiveQubit513

namespace FaceDistillation

/-- For a set `K` of five sites, `∑_{|T| = 4} (-1)^{|T ∩ K|} = (-1)^{|K|} (5 - 2 |K|)`. -/
theorem sum_powersetCard_four_neg_one_pow (K : Finset (Fin 5)) :
    ∑ T ∈ powersetCard 4 (univ : Finset (Fin 5)), (-1 : ℤ) ^ #(T ∩ K) =
      (-1) ^ #K * (5 - 2 * (#K : ℤ)) := by
  revert K
  decide

/-- The product over four sites of the face parameters of the inputs `|R-⟩` on `K` and `|R+⟩`
elsewhere. -/
private theorem prod_signedFace (K T : Finset (Fin 5)) (hT : #T = 4) :
    ∏ j ∈ T, (if j ∈ K then -invSqrt3 else invSqrt3) =
      (((-1 : ℤ) ^ #(T ∩ K) : ℤ) : ℂ) * invSqrt3 ^ 4 := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter]
  have h := card_filter_add_card_filter_not (s := T) (fun j => j ∈ K)
  rw [filter_mem_eq_inter] at h
  have h4 : #(T.filter fun j => j ∉ K) = 4 - #(T ∩ K) := by omega
  have hle : #(T ∩ K) ≤ 4 := by omega
  rw [h4, neg_pow]
  push_cast
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]

/-- **Five face states with wrong inputs on `K`** (Gottesman, Section 13.5.3): for the inputs
`|R-⟩` on the sites of `K` and `|R+⟩` elsewhere, the projection onto the five-qubit code is
accepted with probability `(1 + (-1)^|K| (5 - 2 |K|)/3) / 16`. This contains eq. (13.37)
(`K = ∅` or `K = univ`: `1/6`), eq. (13.42) (`|K| = 1`: `0`), and the remark after it
(`|K| = 2`: `1/12`, non-zero). -/
theorem trace_signedFace_mul_projector (K : Finset (Fin 5)) :
    (piKronecker (fun j => faceState (if j ∈ K then -invSqrt3 else invSqrt3)) *
      cyclic.projector).trace = (1 + (-1) ^ #K * (5 - 2 * (#K : ℂ)) / 3) / 16 := by
  rw [trace_piKronecker_faceState_mul_projector,
    sum_congr rfl fun T hT => prod_signedFace K T (mem_powersetCard.1 hT).2, ← sum_mul,
    ← Int.cast_sum, sum_powersetCard_four_neg_one_pow,
    show invSqrt3 ^ 4 = (invSqrt3 ^ 2) ^ 2 by ring, invSqrt3_sq]
  push_cast
  ring

/-- **The projection vanishes exactly for one or four wrong inputs** (Gottesman, eq. (13.42) and
the sentence after it): the five-qubit code rejects the inputs `|R-⟩` on `K`, `|R+⟩` elsewhere,
with certainty iff `|K| = 1` or `|K| = 4`. -/
theorem trace_signedFace_mul_projector_eq_zero_iff (K : Finset (Fin 5)) :
    (piKronecker (fun j => faceState (if j ∈ K then -invSqrt3 else invSqrt3)) *
      cyclic.projector).trace = 0 ↔ #K = 1 ∨ #K = 4 := by
  rw [trace_signedFace_mul_projector]
  have hk : #K ≤ 5 := by simpa using card_le_univ K
  generalize #K = k at hk ⊢
  interval_cases k <;> norm_num

end FaceDistillation
