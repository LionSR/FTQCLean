/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.BinaryPinch

/-!
# Tensorization with an affine lower bound on entropy production

A lower bound at one site can be given by a slope and a constant per site.
The same slope works on the whole register, with the constants added.
The representation of the channel and the monotonicity of the
gain are those of FTQCLean's DephasingStorage module.
-/

open Matrix DephasingStorage
open scoped ComplexOrder

namespace Reliability.Entropy

noncomputable section

/-- A scalar lower bound that holds for every finite spectator. -/
def Line (v a b : ℝ) : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (A : Matrix (Fin 2 × β) (Fin 2 × β) ℂ),
    A.PosSemidef → A.trace = 1 →
      a * (stateEntropy (tensorMapId (qdeph 0) A) - stateEntropy A) + b ≤
        stateEntropy (tensorMapId (qdeph v) A) - stateEntropy A

variable {γ : Type} [Fintype γ] [DecidableEq γ] {n : ℕ}

private abbrev Lead (γ : Type) (n : ℕ) := Fin 2 × (γ × Fin (2 ^ n))

private def tailMap (γ : Type) (n : ℕ) (v : ℝ) :=
  idTensorMapLM (δ := Fin 2) (idTensorMapLM (δ := γ) (dephN v n))

private theorem tail_pos {v : ℝ} (hv : -1 ≤ v) (hw : v ≤ 1) :
    IsKrausCPTP (tailMap γ n v) :=
  idTensorMapLM_isKrausCPTP (isKrausCPTP_idTensorMapLM_dephN hv hw n γ)

omit [Fintype γ] [DecidableEq γ] in
private theorem tail_apply (A : Matrix (Lead γ n) (Lead γ n) ℂ) (v : ℝ) :
    tailMap γ n v A = schur (fun i j ↦ wt v n i.2.2 j.2.2) A := by
  rw [tailMap, dephN, idTensorMapLM_schur, idTensorMapLM_schur]

omit [Fintype γ] [DecidableEq γ] in
private theorem erase_tail (A : Matrix (Lead γ n) (Lead γ n) ℂ) (v : ℝ) :
    tailMap γ n 0 (tailMap γ n v A) = tailMap γ n 0 A := by
  rw [tail_apply, tail_apply, tail_apply, schur_schur]
  exact schur_congr (fun _ _ ↦ wt_zero_mul v n _ _) _

private theorem tail_entropy {A : Matrix (Lead γ n) (Lead γ n) ℂ}
    (ha : A.PosSemidef) {v : ℝ} (hv : -1 ≤ v) (hw : v ≤ 1) :
    let e := Equiv.prodAssoc (Fin 2) γ (Fin (2 ^ n))
    stateEntropy (idTensorMap (dephN v n) (A.submatrix e e)) =
      stateEntropy (tailMap γ n v A) := by
  intro e
  have he : idTensorMap (dephN v n) (A.submatrix e e) =
      (tailMap γ n v A).submatrix e e := by
    rw [tail_apply, dephN, idTensorMap_schur, schur_submatrix]
    rfl
  rw [he, stateEntropy_submatrix_equiv e ((tail_pos hv hw).map_posSemidef ha).isHermitian]

private theorem split_entropy {A : Matrix (γ × Fin (2 ^ (n + 1))) (γ × Fin (2 ^ (n + 1))) ℂ}
    (ha : A.PosSemidef) {v : ℝ} (hv : -1 ≤ v) (hw : v ≤ 1) :
    stateEntropy (idTensorMap (dephN v (n + 1)) A) =
      stateEntropy (tensorMapId (qdeph v)
        (tailMap γ n v (A.submatrix (splitEquiv γ n) (splitEquiv γ n)))) := by
  have hh := (isKrausCPTP_idTensorMapLM_dephN hv hw (n + 1) γ).map_posSemidef ha
  change (idTensorMap (dephN v (n + 1)) A).PosSemidef at hh
  rw [← stateEntropy_submatrix_equiv (splitEquiv γ n) hh.isHermitian,
    dephN_succ_submatrix, tail_apply, qdeph, tensorMapId_schur, schur_schur]

/-- Add one site to an affine entropy gain bound on the other sites. -/
private theorem prepend {a b v : ℝ} (hv : 0 ≤ v) (hw : v ≤ 1)
    (hs : 0 ≤ a) (hl : Line v a b)
    {A : Matrix (Lead γ n) (Lead γ n) ℂ} (ha : A.PosSemidef) (ht : A.trace = 1)
    (ih : a * (stateEntropy (tailMap γ n 0 A) - stateEntropy A) + n * b ≤
      stateEntropy (tailMap γ n v A) - stateEntropy A) :
    a * (stateEntropy (tensorMapId (qdeph 0) (tailMap γ n 0 A)) - stateEntropy A) +
        ((n : ℝ) + 1) * b ≤ stateEntropy (tensorMapId (qdeph v) (tailMap γ n v A)) -
          stateEntropy A := by
  have htau := tail_pos (γ := γ) (n := n) (by linarith : -1 ≤ v) hw
  have hp := htau.map_posSemidef ha
  have ht' : (tailMap γ n v A).trace = 1 := by rw [htau.trace_map, ht]
  have h1 := hl _ _ hp ht'
  have h2 := gain_mono
    (isKrausCPTP_idTensorMapLM_dephN (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one n γ) hp ht'
  change stateEntropy (tensorMapId (qdeph 0) (tailMap γ n 0 (tailMap γ n v A))) -
    stateEntropy (tailMap γ n 0 (tailMap γ n v A)) ≤ _ at h2
  rw [erase_tail] at h2
  linarith only [ih, h1, mul_le_mul_of_nonneg_left h2 hs]

/-- An affine gain bound at one qubit extends to the product dephasing channel.
The intercept is paid once per qubit. -/
theorem tensorize {a b v : ℝ} (hv : 0 ≤ v) (hw : v ≤ 1)
    (hs : 0 ≤ a) (hl : Line v a b)
    {A : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) :
    a * (stateEntropy (idTensorMap (dephN 0 n) A) - stateEntropy A) + n * b ≤
      stateEntropy (idTensorMap (dephN v n) A) - stateEntropy A := by
  induction n generalizing γ with
  | zero =>
    have he (c : ℝ) : idTensorMap (dephN c 0) A = A := by
      rw [dephN, idTensorMap_schur]
      ext i j
      simp [wt]
    simp [he]
  | succ n ih =>
    let e := splitEquiv γ n
    let B := A.submatrix e e
    let f := Equiv.prodAssoc (Fin 2) γ (Fin (2 ^ n))
    have hb : B.PosSemidef := ha.submatrix e
    have hu : B.trace = 1 := by rw [show B = _ from rfl, trace_submatrix_equiv, ht]
    have h := ih (hb.submatrix f) (by rw [trace_submatrix_equiv, hu])
    have hv' : -1 ≤ v := by linarith
    have hz : (-1 : ℝ) ≤ 0 := by norm_num
    rw [tail_entropy hb hz zero_le_one, tail_entropy hb hv' hw,
      stateEntropy_submatrix_equiv f hb.isHermitian] at h
    rw [split_entropy ha hz zero_le_one, split_entropy ha hv' hw,
      ← stateEntropy_submatrix_equiv e ha.isHermitian, Nat.cast_succ]
    exact prepend hv hw hs hl hb hu h

/-- A support line for the cost in terms of the surviving coherent information.
The slope s is nonnegative, so complete pinching can replace the output marginal. -/
theorem cost_of_line {a b v : ℝ} (hv : 0 ≤ v) (hw : v ≤ 1) (hs : 0 ≤ a)
    (hl : Line v a b)
    {A : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) :
    a * coherentInfo (idTensorMap (dephN v n) A) + n * b ≤
      (1 - a) * (stateEntropy (idTensorMap (dephN v n) A) - stateEntropy A) := by
  have hh := isKrausCPTP_idTensorMapLM_dephN (by linarith : -1 ≤ v) hw n γ
  have hm := stateEntropy_partialTraceLeft_le_dephN_zero (hh.map_posSemidef ha)
    (by rw [hh.trace_map, ht])
  have he : idTensorMap (dephN 0 n) (idTensorMapLM (dephN v n) A) =
      idTensorMap (dephN 0 n) A := by
    rw [dephN, dephN, idTensorMapLM_schur, idTensorMap_schur, idTensorMap_schur, schur_schur]
    exact schur_congr (fun _ _ ↦ wt_zero_mul v n _ _) _
  rw [he, idTensorMapLM_apply] at hm
  rw [coherentInfo]
  linarith only [tensorize hv hw hs hl ha ht, mul_le_mul_of_nonneg_left hm hs]

/-- Sharp linear cost of dephasing at multiplier v. The formulation includes v = 0. -/
theorem quadratic_cost {v : ℝ} (hv : 0 ≤ v) (hw : v ≤ 1)
    {A : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) :
    (1 - v ^ 2) * coherentInfo (idTensorMap (dephN v n) A) ≤
      v ^ 2 * (stateEntropy (idTensorMap (dephN v n) A) - stateEntropy A) := by
  have hl : Line v (1 - v ^ 2) 0 := by
    intro β _ _ M hp _
    linarith only [one_site hp hv hw]
  simpa only [mul_zero, add_zero, sub_sub_cancel] using
    cost_of_line hv hw (by nlinarith) hl ha ht

/-- At nonzero visibility the loss coefficient per surviving nat is v⁻² - 1. -/
theorem charge {v : ℝ} (hv : 0 < v) (hw : v ≤ 1)
    {A : Matrix (γ × Fin (2 ^ n)) (γ × Fin (2 ^ n)) ℂ} (ha : A.PosSemidef) (ht : A.trace = 1) :
    ((v ^ 2)⁻¹ - 1) * coherentInfo (idTensorMap (dephN v n) A) ≤
      stateEntropy (idTensorMap (dephN v n) A) - stateEntropy A := by
  rw [show (v ^ 2)⁻¹ - 1 = (1 - v ^ 2) / v ^ 2 by field_simp, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < v ^ 2), mul_comm _ (v ^ 2)]
  exact quadratic_cost hv.le hw ha ht

end

end Reliability.Entropy
