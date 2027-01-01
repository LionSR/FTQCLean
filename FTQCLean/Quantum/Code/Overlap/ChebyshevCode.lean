/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.WeightOverlap
import FTQCLean.ForMathlib.Coding.ExtremalWeights

/-!
# Nearly optimal codes with a vacuum gap

For `m > 0`, one qubit is encoded with exact distance `m+1`. Only
the vacuum and words of weight greater than `b ≥ m` occur. The
nonvacuum weights are rounded Chebyshev extrema. Put `t = m²/(N-b-1)`.
Whenever `N-b-1 ≥ (m+1)m²`, the probability `P` of projecting the
all-zero input onto the code satisfies

`1-P ≤ m² (b+1) / (N (1-4t))` when `4t < 1`.

Conversely, the rejection probability of any code of distance
at least `m+1` with even one logical state supported on weights
above `b` is at least

`m² (b+1) / (N-b-1 + m² (b+1))`.

Taking `b = m` gives vanishing rejection for distance `o(N^(1/3))`.
No locality of the checks is claimed for the constructed codes.
-/

open Lagrange Matrix Module Polynomial.HammingFilter

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {m b : ℕ}

/-- A logical state far from `x` enforces an explicit penalty in
vacuum overlap. This inequality needs no code-rate hypothesis. -/
theorem DistGE.rejection_of_gap (hd : Q.DistGE (m + 1)) (x : ι → X)
    (hb : b + 1 < Fintype.card ι) {v : (ι → X) → ℂ} (hv : v ∈ Q) (hv' : v ≠ 0)
    (hx : ∀ y, v y ≠ 0 → b < hammingDist x y) :
    (m : ℝ) ^ 2 * (b + 1 : ℝ) ≤
      (Fintype.card ι - b - 1 + (m : ℝ) ^ 2 * (b + 1 : ℝ)) * (1 - Q.basisOverlap x) := by
  have hb' : (b : ℝ) + 1 < Fintype.card ι := by exact_mod_cast hb
  have h₀ : 0 ≤ Q.basisOverlap x := by
    rw [basisOverlap_eq_sum]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right (gain_bounds hb m).1 h₀
  have h₂ := mul_le_mul_of_nonneg_left (hd.gain_mul_basisOverlap_le x hb hv hv' hx)
    (show 0 ≤ (Fintype.card ι : ℝ) - b - 1 by linarith)
  linarith

end QCode

namespace Dicke

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N b m : ℕ}

/-- On the indicated physical grid, integer Chebyshev weights have
the full separation needed to encode at distance `m+1`. -/
theorem separated_weights (hm : 0 < m) (hg : m ≤ b)
    (hn : b + 1 + (m + 1) * m ^ 2 ≤ N) :
    Separated (weights N b m) N := by
  have hp : 0 < (m + 1) * m ^ 2 := by positivity
  have hb : b + 1 < N := by omega
  have hw : (m + 1) * m ^ 2 ≤ N - b - 1 := by omega
  refine ⟨fun i => ?_, weights_le hb, fun i j hij => ?_⟩
  · rw [Fintype.card_fin]
    exact (Nat.succ_le_succ hg).trans (le_weights hb i)
  · rw [Fintype.card_fin]
    rcases lt_or_gt_of_ne hij with h | h
    · exact .inl (weights_spacing hb hm hw h)
    · exact .inr (weights_spacing hb hm hw h)

/-- `N`-qubit, two-dimensional code using integer Chebyshev extrema.
The polynomial degree `m` determines its distance `m+1`. -/
noncomputable def chebyshevCode (ι : Type*) [Fintype ι] [DecidableEq ι] (b m : ℕ) :
    QCode (ι → F2) :=
  code ι (weights (Fintype.card ι) b m)

/-- The small gap between the algebraic converse and the construction
arises entirely from rounding and the algebraic bounds on the gain. -/
theorem chebyshevCode_bounds (hm : 0 < m) (hg : m ≤ b)
    (hn : b + 1 + (m + 1) * m ^ 2 ≤ Fintype.card ι) :
    let Q := chebyshevCode ι b m
    let N := Fintype.card ι
    let P := Q.basisOverlap 0
    finrank ℂ Q = 2 ∧ Q.distance = ((m + 1 : ℕ) : ℕ∞) ∧
    (∀ v ∈ Q, ∀ y, v y ≠ 0 → y = 0 ∨ b < hammingNorm y) ∧
    gain N b 0 m * P ≤ 1 ∧
    (1 - 4 * mesh N b m) * (1 - P) ≤ (gain N b 0 m - 1) * P ∧
    N * (1 - 4 * mesh N b m) * (1 - P) ≤ (m : ℝ) ^ 2 * (b + 1 : ℝ) := by
  intro Q N P
  have hw := separated_weights hm hg hn
  have hp : 0 < (m + 1) * m ^ 2 := by positivity
  have hb : b + 1 < N := by unfold N; omega
  have hd : Q.DistGE (m + 1) := by
    simpa only [Q, chebyshevCode, Fintype.card_fin] using hw.distGE
  have hk : finrank ℂ Q = 2 := hw.finrank_code
  have hs (v : (ι → F2) → ℂ) (hv : v ∈ Q) (y : ι → F2) (hy : v y ≠ 0) :
      y = 0 ∨ b < hammingNorm y := by
    rcases weight_mem hv hy with h | ⟨i, hi⟩
    · exact .inl h
    · rw [hi]
      exact .inr (le_weights hb i)
  obtain ⟨v, hv, hvx, hv'⟩ := QCode.exists_avoiding (fun _ : Unit => (0 : ι → F2))
    (by rw [hk, Fintype.card_unit]; decide : Fintype.card Unit < finrank ℂ Q)
  have hx (y : ι → F2) (hy : v y ≠ 0) : b < hammingDist 0 y := by
    rw [hammingDist_zero_left]
    exact (hs _ hv _ hy).resolve_left fun e => hy (e.symm ▸ hvx ())
  have hupper : gain N b 0 m * P ≤ 1 := hd.gain_mul_basisOverlap_le _ hb hv hv' hx
  have he : Q.distance = ((m + 1 : ℕ) : ℕ∞) := by
    simpa only [Q, chebyshevCode, Fintype.card_fin] using hw.distance
  let A := endpointMass (fun i => (weights N b m i : ℝ))
  have hA : 0 < A := zero_lt_one.trans_le
    (one_le_endpointMass (Nat.cast_injective.comp hw.injective))
  have hP : A * P = 1 := by
    change A * (code ι _).basisOverlap 0 = 1
    rw [hw.basisOverlap_zero]
    exact mul_inv_cancel₀ hA.ne'
  have hp' : 0 ≤ P := by
    unfold P
    rw [QCode.basisOverlap_eq_sum]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hmass : (1 - 4 * mesh N b m) * (A - 1) ≤ gain N b 0 m - 1 := by
    have hmul : m ^ 2 ≤ (m + 1) * m ^ 2 := by
      simpa using Nat.mul_le_mul_right (m ^ 2) (Nat.succ_pos m)
    exact weights_mass hb hm (by unfold N; omega)
  have hlow : (1 - 4 * mesh N b m) * (1 - P) ≤ (gain N b 0 m - 1) * P := by
    have heq := mul_le_mul_of_nonneg_right hmass hp'
    rwa [mul_assoc, sub_mul A 1, hP, one_mul] at heq
  refine ⟨hk, he, hs, hupper, hlow, ?_⟩
  rw [mul_assoc]
  calc
    _ ≤ N * ((gain N b 0 m - 1) * P) :=
      mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg _)
    _ ≤ (m : ℝ) ^ 2 * (b + 1 : ℝ) * (gain N b 0 m * P) := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (gain_bounds hb m).2 hp'
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hupper

end Dicke

namespace QCode

open Dicke

/-- **Cubic length suffices for high overlap with an unentangled
input at growing distance.** Both bounds give the leading loss
`d(d-1)²/N` when `d³/N → 0`. The code has exact distance `d` and
uses only Hamming weights zero and at least `d`. -/
theorem exists_chebyshevCode {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (hd : 2 ≤ d) (hn : d + d * (d - 1) ^ 2 ≤ Fintype.card ι) :
    ∃ Q : QCode (ι → F2), finrank ℂ Q = 2 ∧ Q.distance = d ∧
      (∀ v ∈ Q, ∀ y, v y ≠ 0 → y = 0 ∨ d ≤ hammingNorm y) ∧
      let N := (Fintype.card ι : ℝ)
      let R := (d : ℝ) * (d - 1 : ℝ) ^ 2
      (N - d - 4 * (d - 1 : ℝ) ^ 2) * (1 - Q.basisOverlap 0) ≤ R ∧
      R ≤ (N - d + R) * (1 - Q.basisOverlap 0) := by
  obtain _ | m := d
  · omega
  rw [Nat.succ_sub_one] at hn
  have hm : 0 < m := by omega
  let Q := chebyshevCode ι m m
  obtain ⟨hk, he, hs, hu, hl, _⟩ := chebyshevCode_bounds hm le_rfl hn
  have hp : 0 < (m + 1) * m ^ 2 := by positivity
  have hb : m + 1 < Fintype.card ι := by omega
  refine ⟨Q, hk, he, hs, ?_⟩
  let N := (Fintype.card ι : ℝ)
  let P := Q.basisOverlap 0
  let G := gain (Fintype.card ι) m 0 m
  let D := N - m - 1
  let R := (m : ℝ) ^ 2 * (m + 1 : ℝ)
  have hD : 0 < D := sub_pos.mpr (by
    have : (m : ℝ) + 1 < N := by unfold N; exact_mod_cast hb
    linarith)
  have hP : 0 ≤ P := by
    unfold P
    rw [basisOverlap_eq_sum]
    exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hG : 1 ≤ G := one_le_pow₀ (Real.one_le_cosh _)
  have h₁ : R ≤ D * (G - 1) := (gain_bounds hb m).1
  have h₂ : D * (G - 1) ≤ R * G := by
    refine le_trans ?_ (gain_bounds hb m).2
    exact mul_le_mul_of_nonneg_right (show D ≤ N by
      unfold D
      linarith [(Nat.cast_nonneg (α := ℝ) m)]) (sub_nonneg.mpr hG)
  change G * P ≤ 1 at hu
  change (1 - 4 * ((m : ℝ) ^ 2 / D)) * (1 - P) ≤ (G - 1) * P at hl
  have hl' : (D - 4 * (m : ℝ) ^ 2) * (1 - P) ≤ R := by
    rw [show D - 4 * (m : ℝ) ^ 2 = D * (1 - 4 * ((m : ℝ) ^ 2 / D)) by
      field_simp, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hl hD.le).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right h₂ hP).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by unfold R; positivity) hu
  have hu' : R ≤ (D + R) * (1 - P) := by
    linarith [mul_le_mul_of_nonneg_right h₁ hP, mul_le_mul_of_nonneg_left hu hD.le]
  simp only [Nat.cast_succ, add_sub_cancel_right, ← sub_sub, mul_comm ((m : ℝ) + 1)]
  exact ⟨hl', hu'⟩

end QCode
