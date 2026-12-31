/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedStabilizer

/-!
# Explicit CSS codes from packed check matrices

A CSS code given by explicit check matrices is `CSSCode.ofCheck` of two packed matrices
(`FTQCLean.Cert.PMat`). One Boolean, `PackedCSS.check`, bundles the certificates of
`FTQCLean.Cert.CSSBridge.certify_css_params` (orthogonality, ranks, a logical frame, the
enumeration of the binary vectors of weight less than `d_X` and `d_Z`, and logical operators of
weight `d_X` and `d_Z`); its soundness theorem `PackedCSS.params` gives the number of logical
qubits and the two distances. An explicit CSS code is then two matrices, a certificate, and one
`decide +kernel`.

The same enumeration with the logical rows replaced by the identity proves that the classical
codes `C_X` and `C_Z` have no nonzero word of weight less than `d`, which makes the code pure,
hence not degenerate (`PackedCSS.not_isDegenerate`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 5.1 (CSS codes, their parameters and distances), and Section 3.3 (degenerate
codes).

## Main definitions

* `PackedCSS.code`: the CSS code of two packed check matrices.
* `PackedCSS.Cert`, `PackedCSS.check`: the certificate and its checker.
* `PackedCSS.checkPure`: the certificate of purity.

## Main statements

* `PackedCSS.params`: number of logical qubits, `X`- and `Z`-distances, and distance.
* `PackedCSS.params_of_distGE`: the same, with the distance lower bounds certified separately.
* `PackedCSS.not_isDegenerate`: purity implies nondegeneracy.
* `PackedCSS.isDegenerate_of_rowX`, `PackedCSS.isDegenerate_of_rowZ`: a check of weight less than
  the distance makes the code degenerate.
-/

open Finset Matrix Module FTQCLean.Cert

namespace PackedCSS

variable {mX mZ n : ℕ}

/-- The CSS code with packed check matrices `HX` (rows generating `C_X`) and `HZ` (rows
generating `C_Z`), whose rows are orthogonal. -/
def code (HX : PMat mX n) (HZ : PMat mZ n) (h : checkCSS HX HZ = true) : CSSCode (Fin n) :=
  CSSCode.ofCheck HX.toMatrix HZ.toMatrix (checkCSS_sound h)

/-- The bridge from the packed matrices to themselves. -/
def bridge (HX : PMat mX n) (HZ : PMat mZ n) : CSSBridge HX.toMatrix HZ.toMatrix mX mZ n where
  HX := HX
  HZ := HZ
  eX := Equiv.refl _
  eZ := Equiv.refl _
  eQ := Equiv.refl _
  HX_eq _ _ := rfl
  HZ_eq _ _ := rfl

/-- The certificate of the parameters of an explicit CSS code with `k` logical qubits. -/
structure Cert (n k rX rZ : ℕ) where
  /-- Logical `X` operators. -/
  LX : PMat k n
  /-- Logical `Z` operators, paired with `LX`. -/
  LZ : PMat k n
  /-- Independent rows of `HX`. -/
  selX : List ℕ
  /-- Rows dual to the selected rows of `HX`. -/
  RX : PMat rX n
  /-- Independent rows of `HZ`. -/
  selZ : List ℕ
  /-- Rows dual to the selected rows of `HZ`. -/
  RZ : PMat rZ n
  /-- A logical `X` operator of weight `d_X`. -/
  vX : ℕ
  /-- A logical `Z` operator of weight `d_Z`. -/
  vZ : ℕ

/-- **The checker** of an `[[n, k]]` CSS code with distances `d_X`, `d_Z`. -/
def check {k rX rZ : ℕ} (HX : PMat mX n) (HZ : PMat mZ n) (dX dZ : ℕ) (c : Cert n k rX rZ) :
    Bool :=
  rX + rZ + k == n && checkCSSLogicalFrame HX HZ c.LX c.LZ c.selX c.RX c.selZ c.RZ &&
    checkDistLower HZ c.LZ dX && checkUpperBound HZ c.LZ c.vX dX &&
    checkDistLower HX c.LX dZ && checkUpperBound HX c.LX c.vZ dZ

/-- **Soundness of the checker.** -/
theorem params {k rX rZ : ℕ} {HX : PMat mX n} {HZ : PMat mZ n} {dX dZ : ℕ}
    {c : Cert n k rX rZ} (hc : check HX HZ dX dZ c = true) (h : checkCSS HX HZ = true) :
    (code HX HZ h).toStabCode.numLogical = k ∧ (code HX HZ h).xDistance = dX ∧
      (code HX HZ h).zDistance = dZ ∧ (code HX HZ h).toStabCode.distance = min (dX : ℕ∞) dZ := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hdim, hF⟩, hLX⟩, hUX⟩, hLZ⟩, hUZ⟩ := hc
  obtain ⟨-, -, hk, hx, hz, hd⟩ :=
    (bridge HX HZ).certify_css_params (checkCSS_sound h) hdim hF hLX hUX hLZ hUZ
  exact ⟨hk, hx, hz, hd⟩

/-- **Soundness with distances certified separately.** The same conclusion as `params`, when the
two distance lower bounds are given as `DistGE` statements, for instance from the enumeration
of a kernel basis (`FTQCLean.Cert.checkDistLowerFromKernel_sound`) instead of the enumeration
of low-weight vectors. -/
theorem params_of_distGE {k rX rZ : ℕ} {HX : PMat mX n} {HZ : PMat mZ n}
    (h : checkCSS HX HZ = true) {LX LZ : PMat k n} {selX : List ℕ} {RX : PMat rX n}
    {selZ : List ℕ} {RZ : PMat rZ n} {dX dZ vX vZ : ℕ} (hdim : rX + rZ + k = n)
    (hF : checkCSSLogicalFrame HX HZ LX LZ selX RX selZ RZ = true)
    (hLoX : (PMat.toDistProblem HZ LZ).DistGE dX) (hHiX : checkUpperBound HZ LZ vX dX = true)
    (hLoZ : (PMat.toDistProblem HX LX).DistGE dZ) (hHiZ : checkUpperBound HX LX vZ dZ = true) :
    (code HX HZ h).toStabCode.numLogical = k ∧ (code HX HZ h).xDistance = dX ∧
      (code HX HZ h).zDistance = dZ ∧ (code HX HZ h).toStabCode.distance = min (dX : ℕ∞) dZ := by
  obtain ⟨hCSS, -, -, hk, hXlog, hZlog, hXd, hZd⟩ := checkCSSLogicalFrame_sound hdim hF
  have e : code HX HZ h = CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS := rfl
  rw [e]
  have hxLe : (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).xDistance ≤ dX := by
    obtain ⟨g, hg, hwt⟩ := checkUpperBound_sound hHiX
    have hinf := iInf_le
      (fun y : {y : Fin n → F2 // y ∈ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_Z.dual ∧
        y ∉ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_X} => (hammingNorm y.val : ℕ∞))
      ⟨g, (hXlog g).1 hg⟩
    exact hinf.trans (Nat.cast_le.2 hwt)
  have hzLe : (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).zDistance ≤ dZ := by
    obtain ⟨g, hg, hwt⟩ := checkUpperBound_sound hHiZ
    have hinf := iInf_le
      (fun y : {y : Fin n → F2 // y ∈ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_X.dual ∧
        y ∉ (CSSCode.ofCheck HX.toMatrix HZ.toMatrix hCSS).C_Z} => (hammingNorm y.val : ℕ∞))
      ⟨g, (hZlog g).1 hg⟩
    exact hinf.trans (Nat.cast_le.2 hwt)
  have hx := le_antisymm hxLe (CSSCode.le_xDistance_iff.2 ((hXd dX).1 hLoX))
  have hz := le_antisymm hzLe (CSSCode.le_zDistance_iff.2 ((hZd dZ).1 hLoZ))
  refine ⟨hk, hx, hz, ?_⟩
  rw [CSSCode.distance_toStabCode, hx, hz]

/-- The identity matrix of size `n`, packed. -/
def ident (n : ℕ) : PMat n n := ⟨(List.range n).map fun j => 2 ^ j, by simp⟩

theorem toMatrix_ident : (ident n).toMatrix = 1 := by
  ext i j
  simp only [PMat.toMatrix_apply, PMat.row, ident, Matrix.one_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, F2.ofNatBit_two_pow]
  simp [Fin.val_inj]

/-- No nonzero vector of weight less than `d` lies in the kernel of `H`. -/
def checkPure (H : PMat mX n) (d : ℕ) : Bool :=
  checkDistLower H (ident n) d

/-- The weight bound of a `DistGE` statement whose observables are all coordinates. -/
theorem le_hammingNorm_of_distGE {H : PMat mX n} {d : ℕ}
    (h : (PMat.toDistProblem H (ident n)).DistGE d) {x : Fin n → F2}
    (hx : H.toMatrix *ᵥ x = 0) (hx0 : x ≠ 0) : d ≤ hammingNorm x := by
  refine h x ⟨hx, ?_⟩
  change (ident n).toMatrix *ᵥ x ≠ 0
  rw [toMatrix_ident, Matrix.one_mulVec]
  exact hx0

theorem checkPure_sound {H : PMat mX n} {d : ℕ} (h : checkPure H d = true) {x : Fin n → F2}
    (hx : H.toMatrix *ᵥ x = 0) (hx0 : x ≠ 0) : d ≤ hammingNorm x :=
  le_hammingNorm_of_distGE (checkDistLower_sound h) hx hx0

/-- A word of the code generated by `H` is annihilated by every `P` with `H * Pᵀ = 0`. -/
theorem mulVec_eq_zero_of_mem {mP : ℕ} {H : PMat mX n} {P : PMat mP n}
    (h : checkCSS H P = true) {x : Fin n → F2} (hx : x ∈ LinearCode.ofGenerator H.toMatrix) :
    P.toMatrix *ᵥ x = 0 := by
  obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hx
  have h0 : P.toMatrix * H.toMatrixᵀ = 0 := by
    rw [← Matrix.transpose_transpose (P.toMatrix * H.toMatrixᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, checkCSS_sound h, Matrix.transpose_zero]
  rw [Matrix.mulVec_vecMul, h0, Matrix.zero_mulVec]

/-- **Purity.** If every nonzero word of `C_X` and of `C_Z` has weight at least `d`, as stated
for check matrices `PX`, `PZ` of codes containing them, then no nonidentity stabilizer element
has weight less than `d`; when `d` is the distance the code is not degenerate. -/
theorem not_isDegenerate_of_distGE {mPX mPZ : ℕ} {HX : PMat mX n} {HZ : PMat mZ n}
    (h : checkCSS HX HZ = true) {PX : PMat mPX n} {PZ : PMat mPZ n} {d : ℕ}
    (hPX : checkCSS HX PX = true) (hpX : (PMat.toDistProblem PX (ident n)).DistGE d)
    (hPZ : checkCSS HZ PZ = true) (hpZ : (PMat.toDistProblem PZ (ident n)).DistGE d)
    (hd : (code HX HZ h).toStabCode.distance = d) :
    ¬ (code HX HZ h).toStabCode.IsDegenerate := by
  rintro ⟨P, hP, hP1, hlt⟩
  rw [hd] at hlt
  have hlt' : P.weight < d := by exact_mod_cast hlt
  obtain ⟨hx, hz, hph⟩ := CSSCode.mem_toStabCode.1 hP
  by_cases hx0 : P.x = 0
  · have hz0 : P.z ≠ 0 := fun h0 => hP1 (GenPauli.ext hx0 h0 hph)
    have := le_hammingNorm_of_distGE hpZ (mulVec_eq_zero_of_mem hPZ hz) hz0
    have hle : hammingNorm P.z ≤ P.weight := by
      rw [GenPauli.weight_def, Symp.weight, Symp.support, hammingNorm]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Or.inr hi
    omega
  · have := le_hammingNorm_of_distGE hpX (mulVec_eq_zero_of_mem hPX hx) hx0
    have hle : hammingNorm P.x ≤ P.weight := by
      rw [GenPauli.weight_def, Symp.weight, Symp.support, hammingNorm]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Or.inl hi
    omega

/-- **Purity**, with the weight bounds certified by `checkPure`. -/
theorem not_isDegenerate {mPX mPZ : ℕ} {HX : PMat mX n} {HZ : PMat mZ n}
    (h : checkCSS HX HZ = true) {PX : PMat mPX n} {PZ : PMat mPZ n} {d : ℕ}
    (hPX : checkCSS HX PX = true) (hpX : checkPure PX d = true)
    (hPZ : checkCSS HZ PZ = true) (hpZ : checkPure PZ d = true)
    (hd : (code HX HZ h).toStabCode.distance = d) :
    ¬ (code HX HZ h).toStabCode.IsDegenerate :=
  not_isDegenerate_of_distGE h hPX (checkDistLower_sound hpX) hPZ (checkDistLower_sound hpZ) hd

private theorem weight_ofX (x : Fin n → F2) :
    (Pauli.ofX x : Pauli (Fin n)).weight = hammingNorm x := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

private theorem weight_ofZ (z : Fin n → F2) :
    (Pauli.ofZ z : Pauli (Fin n)).weight = hammingNorm z := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

private theorem hammingNorm_row {m : ℕ} (H : PMat m n) (i : Fin m) :
    hammingNorm (H.toMatrix.row i) = popcountNat n (H.row i) :=
  (popcountNat_eq_hammingNorm n _).symm

private theorem ne_one_of_weight_pos {P : Pauli (Fin n)} (h : 0 < P.weight) : P ≠ 1 := by
  rintro rfl
  simp at h

/-- **Degeneracy from an `X` check.** A row of `HX` of weight less than the distance `d` is a
nonidentity stabilizer element of weight less than `d`, so the code is degenerate. -/
theorem isDegenerate_of_rowX {HX : PMat mX n} {HZ : PMat mZ n} (h : checkCSS HX HZ = true)
    {d : ℕ} (i : Fin mX)
    (hw : (decide (0 < popcountNat n (HX.row i)) && decide (popcountNat n (HX.row i) < d)) = true)
    (hd : (code HX HZ h).toStabCode.distance = d) : (code HX HZ h).toStabCode.IsDegenerate := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  refine ⟨Pauli.ofX (HX.toMatrix.row i), CSSCode.ofX_mem_toStabCode
    (LinearCode.row_mem_ofGenerator _ i), ne_one_of_weight_pos ?_, ?_⟩
  · rw [weight_ofX, hammingNorm_row]
    exact hw.1
  · rw [hd, weight_ofX, hammingNorm_row]
    exact_mod_cast hw.2

/-- **Degeneracy from a `Z` check.** A row of `HZ` of weight less than the distance `d` is a
nonidentity stabilizer element of weight less than `d`, so the code is degenerate. -/
theorem isDegenerate_of_rowZ {HX : PMat mX n} {HZ : PMat mZ n} (h : checkCSS HX HZ = true)
    {d : ℕ} (i : Fin mZ)
    (hw : (decide (0 < popcountNat n (HZ.row i)) && decide (popcountNat n (HZ.row i) < d)) = true)
    (hd : (code HX HZ h).toStabCode.distance = d) : (code HX HZ h).toStabCode.IsDegenerate := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
  refine ⟨Pauli.ofZ (HZ.toMatrix.row i), CSSCode.ofZ_mem_toStabCode
    (LinearCode.row_mem_ofGenerator _ i), ne_one_of_weight_pos ?_, ?_⟩
  · rw [weight_ofZ, hammingNorm_row]
    exact hw.1
  · rw [hd, weight_ofZ, hammingNorm_row]
    exact_mod_cast hw.2

end PackedCSS
