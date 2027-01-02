/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Good
import FTQCLean.FT.ConstantOverhead.Protocol.CSS
import FTQCLean.FT.Counting.Peierls

/-!
# Unconditional quantum Tanner codes for constant-overhead fault tolerance

Combine the fixed-ratio construction with systematic product checks
and the two-sector circuit theorem. At every fixed target rate below
one the result requires no graph or local-code input. The degree, and
hence the circuit threshold, may depend on the target rate.
-/

open LinearCode Module ConstantOverhead ConstantOverheadCSS

namespace QuantumTanner.RatioFamily

variable {R : ℝ} (F : RatioFamily R)

noncomputable section

/-- Row weight of a systematic product check. -/
def weight : ℕ := (F.k + 1) * (F.Δ - F.k + 1)

/-- Maximum number of checks per qubit per sector. -/
def incidence : ℕ := 2 * F.k * (F.Δ - F.k)

/-- Exact number of rows per qubit in either sector. -/
def checkRatio : ℝ := F.incidence / (F.Δ : ℝ) ^ 2

theorem checkRatio_le : 2 * F.checkRatio ≤ 1 - R := by
  have hd : 0 < (F.Δ : ℝ) := by exact_mod_cast F.degree_pos
  rw [checkRatio, ← mul_div_assoc, div_le_iff₀ (by positivity), incidence]
  push_cast
  linarith only [F.budget]

include F in
theorem rate_lt : R < 1 := by
  have hi : 0 < F.incidence :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (lt_of_lt_of_le (by decide : 0 < 64) F.regime.ge))
      (lt_of_lt_of_le (by decide : 0 < 64) F.regime.compl.ge)
  have hd := F.degree_pos
  have hp : 0 < F.checkRatio := by unfold checkRatio; positivity
  linarith [F.checkRatio_le]

theorem rankX (m : ℕ) :
    finrank F2 (productCode (F.CA m) (F.CB m)) = F.k * (F.Δ - F.k) := by
  rw [finrank_productCode, F.dimA, F.dimB]

theorem rankZ (m : ℕ) :
    finrank F2 (productCode (F.CA m).dual (F.CB m).dual) = F.k * (F.Δ - F.k) := by
  rw [finrank_productCode, F.dimA_dual, F.dimB_dual, mul_comm]

theorem card_checks (m : ℕ) {P : LinearCode F2 (F.H.S m × F.H.S m)}
    (hp : finrank F2 P = F.k * (F.Δ - F.k)) :
    (Fintype.card ((Bool × F.H.G m) × Fin (finrank F2 P)) : ℝ) = F.checkRatio * F.n m := by
  have hd : (F.Δ : ℝ) ≠ 0 := by exact_mod_cast F.degree_pos.ne'
  rw [card_rows, hp, checkRatio, incidence, n]
  push_cast
  field_simp

abbrev xBasis (m : ℕ) :=
  (exists_short_product_basis (F.CA m) (F.CB m)).choose

abbrev zBasis (m : ℕ) :=
  (exists_short_product_basis (F.CA m).dual (F.CB m).dual).choose

theorem xWeight (m : ℕ) (i) :
    hammingNorm (F.xBasis m i : F.H.S m × F.H.S m → F2) ≤ F.weight := by
  have h := (exists_short_product_basis (F.CA m) (F.CB m)).choose_spec i
  apply h.trans_eq
  rw [Fintype.card_coe, F.H.degree, F.dimA, F.dimB, Nat.sub_sub_self F.regime.le_n,
    mul_comm, weight]

theorem zWeight (m : ℕ) (i) :
    hammingNorm (F.zBasis m i : F.H.S m × F.H.S m → F2) ≤ F.weight := by
  have h := (exists_short_product_basis (F.CA m).dual (F.CB m).dual).choose_spec i
  apply h.trans_eq
  rw [Fintype.card_coe, F.H.degree, F.dimA_dual, F.dimB_dual, Nat.sub_sub_self F.regime.le_n,
    weight]

abbrev xChecks (m : ℕ) :=
  chkMatWith (L00 (F.H.S m) (F.H.S m)) (L11 _ _) _ (F.xBasis m)

abbrev zChecks (m : ℕ) :=
  chkMatWith (L10 (F.H.S m) (F.H.S m)) (L01 _ _) _ (F.zBasis m)

theorem ofGenerator_xChecks (m : ℕ) :
    ofGenerator (F.xChecks m) = (F.qcode m).C_X := ofGenerator_chkMatWith _ _ _ _

theorem ofGenerator_zChecks (m : ℕ) :
    ofGenerator (F.zChecks m) = (F.qcode m).C_Z := ofGenerator_chkMatWith _ _ _ _

/-- **A good CSS LDPC family at the prescribed rate.** Each sector
has `2 k (Δ-k) |G|` rows, each of weight at most `(k+1)(Δ-k+1)`. -/
def css : CSSLDPCFamily where
  Q m := Sq (F.H.S m) (F.H.S m)
  Cp m := (Bool × F.H.G m) × Fin (finrank F2 (productCode (F.CA m) (F.CB m)))
  Cb m := (Bool × F.H.G m) × Fin (finrank F2 (productCode (F.CA m).dual (F.CB m).dual))
  Op m := Fin (finrank F2 (F.qcode m).C_Z.dual)
  Ob m := Fin (finrank F2 (F.qcode m).C_X.dual)
  Pp m := (F.qcode m).zDistProblem (F.xChecks m)
  Pb m := (F.qcode m).xDistProblem (F.zChecks m)
  n := F.n
  k := F.logical
  d := F.d
  r := F.weight
  c := F.incidence
  hrowp m j := by
    rw [CSSCode.zDistProblem_H]
    exact hammingNorm_row_chkMatWith_le _ _ _ _ isChart_00 isChart_11 (F.xWeight m) j
  hcolp m q := by
    rw [CSSCode.zDistProblem_H]
    refine (hammingNorm_col_chkMatWith_le _ _ _ _ q).trans_eq ?_
    rw [F.rankX, incidence, mul_assoc]
  hrowb m j := by
    rw [CSSCode.xDistProblem_H]
    exact hammingNorm_row_chkMatWith_le _ _ _ _ isChart_10 isChart_01 (F.zWeight m) j
  hcolb m q := by
    rw [CSSCode.xDistProblem_H]
    refine (hammingNorm_col_chkMatWith_le _ _ _ _ q).trans_eq ?_
    rw [F.rankZ, incidence, mul_assoc]
  C_c := F.checkRatio
  hC_c := by unfold checkRatio; positivity
  card_Q m := (F.card_qubits m).le
  card_Cp m := (F.card_checks m (F.rankX m)).le
  card_Cb m := (F.card_checks m (F.rankZ m)).le
  distp m := ((F.qcode m).distGE_zDistProblem_iff (F.ofGenerator_xChecks m) _).2
    (CSSCode.distGE_toStabCode_iff.mp (F.distGE m)).2
  distb m := ((F.qcode m).distGE_xDistProblem_iff (F.ofGenerator_zChecks m) _).2
    (CSSCode.distGE_toStabCode_iff.mp (F.distGE m)).1
  hd_pos := F.d_pos
  R := R
  hR_pos := F.rate_pos
  hk_pos := F.logical_pos
  hk_le_n := F.logical_le
  rate_ge := F.rate
  d_growth := tendsto_div_log_of_rpow_le F.relative_pos one_pos F.n_tendsto
    (fun m => by rw [Real.rpow_one]; exact F.linear m)
  k_tendsto := F.logical_tendsto
  γ := 512
  hγ_ge := by norm_num
  jump_le m := by exact_mod_cast F.n_jump m

/-- The two-sector effective rate for the spacetime decoder. -/
def effective (S : ℕ) (p : ℝ) :=
  spRate (secK F.weight F.incidence S) (2 * secM F.weight F.incidence) p

/-- **No expander assumption.** For every target code rate in `(0,1)`
there is a quantum Tanner family with a positive two-sector circuit
threshold. For every slack `η>0` and every fixed polynomial depth bound
the spatial overhead is at most `(1+η)κ/R` at sufficiently large widths.
This is the quantitative failure bound in Gottesman's architecture. -/
theorem constant_overhead (hR : 0 < R) (hR' : R < 1) :
    ∃ F : RatioFamily R, 0 < F.relative ∧ (∀ m, (F.qcode m).toStabCode.DistGE (F.d m)) ∧
      ∀ S : ℕ, 0 < F.css.cssThreshold S ∧
      ∀ (T κ : ℕ) (η p A β ε : ℝ), 0 < η → 0 ≤ p → p < F.css.cssThreshold S →
        0 ≤ A → 0 ≤ β → 0 < ε →
        ∃ W₀ : ℕ, 1 ≤ W₀ ∧ ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
          ∃ m, F.logical m ≤ W ∧
            (F.css.spacetimeFamily T).totalFail m W D (F.effective S p) ≤ ε ∧
            ((F.css.spacetimeFamily T).physQubits κ m W : ℝ) / W ≤ (1 + η) * (κ / R) := by
  obtain ⟨F⟩ := exists_family hR hR'
  refine ⟨F, F.relative_pos, F.distGE, fun S => ⟨F.css.cssThreshold_pos S, ?_⟩⟩
  intro T κ η p A β ε hη hp0 hp hA hβ hε
  have h := (F.css.spRate_lt_of_lt_cssThreshold hp0 hp).1
  exact gottesman_asymptotic_overhead_threshold (F.css.spacetimeFamily T)
    hη (spRate_nonneg _ _ hp0) h hA hβ hε

end

end QuantumTanner.RatioFamily
