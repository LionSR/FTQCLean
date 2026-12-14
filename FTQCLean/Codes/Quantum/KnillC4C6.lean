/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small

/-!
# Knill's codes `C4` and `C6` and their concatenation

The two error-detecting codes of Knill's `C4/C6` architecture (Gottesman, Section 16.1, titled
only in the 2026 draft; Knill, Nature 434, 39 (2005)), each encoding a *pair* of qubits, labelled
`L` and `S`:

1. **`C4`** (`[[4, 2, 2]]`): check operators `XXXX`, `ZZZZ` (this is `Code422`), with Knill's
   encoded operators `X_L = XXII`, `Z_L = ZIZI`, `X_S = IXIX`, `Z_S = IIZZ`
   (`KnillC4.logicalFrame`); they agree with `Code422.logicalFrame` up to stabilizers
   (`KnillC4.logicalX_add_mem_hat`, `KnillC4.logicalZ_add_mem_hat`). Every nonzero Pauli of
   weight `1` is detected (`KnillC4.eq_zero_of_mem_dual_of_weight_lt`).
2. **`C6`** (`[[6, 2, 2]]`), a code on three qubit pairs: check operators `XIIXXX`, `XXXIIX`,
   `ZIIZZZ`, `ZZZIIZ` and encoded operators `X_L = IXXIII`, `Z_L = IIZZIZ`, `X_S = XIXXII`,
   `Z_S = IIIZZI`. The qubits are indexed by `Fin 3 × Fin 2` (pair, member), so that Knill's
   qubits `1, …, 6` are `(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)`. It is self-dual and
   doubly even, has distance `2` (`KnillC6.distance_code`), and it detects *every* error acting
   on one pair (`KnillC6.eq_zero_of_mem_dual_of_supported_pair`); hence it corrects any error at
   a known pair (`KnillC6.eq_of_supported_pair_of_add_mem_dual`: two errors on the same pair with
   the same syndrome are equal), which is the rule of Knill's level-`2` decoding ("error-detecting
   codes can always correct an error at a known location").
3. **The level-2 code `C4/C6`** (`KnillC4C6`), on `Fin 3 × Fin 4` (`12 = 4 × 3` qubits): every
   pair of `C6` is encoded in a block of `C4`. The encodings `KnillC4C6.encX`, `KnillC4C6.encZ`
   replace the `X` (resp. `Z`) component of member `L`/`S` of pair `p` by the encoded operator
   `X_L`/`X_S` (resp. `Z_L`/`Z_S`) of `C4` on block `p`; they intertwine the dot products
   (`KnillC4C6.dotProduct_encX_encZ`). The checks are the `C4` checks of the three blocks and the
   encoded `C6` checks. It is a `[[12, 2, 4]]` code (`KnillC4C6.numLogical_code`,
   `KnillC4C6.distance_code`) with the encoded `C6` operators as logical frame
   (`KnillC4C6.logicalFrame`), it is nondegenerate up to weight `3`: every nonzero Pauli of
   weight at most `3` is detected (`KnillC4C6.eq_zero_of_mem_dual_of_weight_lt`), and it is the
   concatenation of `C6` with `C4` in the sense that `encX` maps the `C6` normalizer exactly onto
   the encoded normalizer (`KnillC4C6.encX_mem_dual_C_Z_iff`, `KnillC4C6.encZ_mem_dual_C_X_iff`)
   and `C6` stabilizers to stabilizers (`KnillC4C6.encX_mem_C_X`, `KnillC4C6.encZ_mem_C_Z`).
   A normalizer element supported on one block is a stabilizer, so an error on a block flagged
   by its `C4` syndrome is corrected from the level-2 syndrome
   (`KnillC4C6.add_mem_hat_of_block_of_add_mem_dual`, Knill's level-2 rule).

The general concatenation `StabCode.concat` of `FTQCLean.Stabilizer.Concatenation` needs an inner
code with one logical qubit; `C4` encodes two, which is why the level-2 code is built here by its
check matrices.

Sources: E. Knill, *Quantum computing with realistically noisy devices*, Nature 434, 39 (2005),
arXiv:quant-ph/0410199 (the paragraph introducing the `C4/C6` architecture, p. 3, and Fig. 1);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Section 16.1
(titled only), Sections 5.1 and 9.1.

## Main definitions

* `KnillC4.logicalFrame`; `KnillC6.css`, `KnillC6.code`, `KnillC6.logicalFrame`;
  `KnillC4C6.encX`, `KnillC4C6.encZ`, `KnillC4C6.HX`, `KnillC4C6.HZ`, `KnillC4C6.css`,
  `KnillC4C6.code`, `KnillC4C6.logicalFrame`.

## Main statements

* `KnillC6.rank_code`, `KnillC6.numLogical_code`, `KnillC6.distance_code`,
  `KnillC6.isSelfDual`, `KnillC6.isDoublyEven`.
* `KnillC6.eq_zero_of_mem_dual_of_supported_pair`, `KnillC6.eq_of_supported_pair_of_add_mem_dual`.
* `KnillC4C6.card_index`, `KnillC4C6.rank_code`, `KnillC4C6.numLogical_code`,
  `KnillC4C6.xDistance_eq`, `KnillC4C6.zDistance_eq`, `KnillC4C6.distance_code`.
* `KnillC4C6.mem_hat_of_mem_dual_of_block`, `KnillC4C6.add_mem_hat_of_block_of_add_mem_dual`:
  the level-2 code corrects any error on a known (flagged) block, Knill's level-2 rule.
* `KnillC4.eq_zero_of_mem_dual_of_weight_lt`, `KnillC4C6.eq_zero_of_mem_dual_of_weight_lt`.
-/

open Finset Matrix Module

/-! ### Auxiliary lemmas -/

namespace KnillCodes

variable {ι : Type*} [Fintype ι]

theorem hammingNorm_x_le_weight (v : Symp ι F2) : hammingNorm (Symp.x v) ≤ Symp.weight v := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact Symp.mem_support.2 (Or.inl hi.2)

theorem hammingNorm_z_le_weight (v : Symp ι F2) : hammingNorm (Symp.z v) ≤ Symp.weight v := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact Symp.mem_support.2 (Or.inr hi.2)

theorem weight_ofX (x : ι → F2) : (Pauli.ofX x : Pauli ι).weight = hammingNorm x := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

/-- **Nondegenerate detection for CSS codes.** If every nonzero vector of `C_Z^⊥` and of `C_X^⊥`
has weight at least `d`, then every nonzero element of the normalizer has weight at least `d`:
every nonzero Pauli error of weight less than `d` has a nontrivial syndrome. -/
theorem eq_zero_of_mem_dual_hat {C : CSSCode ι} {d : ℕ}
    (hx : ∀ x ∈ C.C_Z.dual, hammingNorm x < d → x = 0)
    (hz : ∀ z ∈ C.C_X.dual, hammingNorm z < d → z = 0) {v : Symp ι F2}
    (hv : v ∈ Symp.dual C.toStabCode.hat) (hw : Symp.weight v < d) : v = 0 := by
  obtain ⟨hvx, hvz⟩ := CSSCode.mem_dual_hat_toStabCode.1 hv
  exact Symp.eq_zero_iff.2 ⟨hx _ hvx ((hammingNorm_x_le_weight v).trans_lt hw),
    hz _ hvz ((hammingNorm_z_le_weight v).trans_lt hw)⟩

end KnillCodes

/-! ### `C4` with Knill's encoded operators -/

namespace KnillC4

/-- `X_L = XXII`. -/
def xL : Fin 4 → F2 := ![1, 1, 0, 0]

/-- `X_S = IXIX`. -/
def xS : Fin 4 → F2 := ![0, 1, 0, 1]

/-- `Z_L = ZIZI`. -/
def zL : Fin 4 → F2 := ![1, 0, 1, 0]

/-- `Z_S = IIZZ`. -/
def zS : Fin 4 → F2 := ![0, 0, 1, 1]

/-- The `X` vectors of the encoded operators of the pair `(L, S)`. -/
def logicalXVec : Fin 2 → Fin 4 → F2 := ![xL, xS]

/-- The `Z` vectors of the encoded operators of the pair `(L, S)`. -/
def logicalZVec : Fin 2 → Fin 4 → F2 := ![zL, zS]

theorem mem_dual_iff {x : Fin 4 → F2} :
    x ∈ Code422.classicalCode.dual ↔ Code422.checkMatrix *ᵥ x = 0 := by
  rw [Code422.classicalCode, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

theorem logicalXVec_mem_dual (a : Fin 2) : logicalXVec a ∈ Code422.classicalCode.dual := by
  rw [mem_dual_iff]
  revert a
  decide

theorem logicalZVec_mem_dual (a : Fin 2) : logicalZVec a ∈ Code422.classicalCode.dual := by
  rw [mem_dual_iff]
  revert a
  decide

/-- Knill's encoded `X` operators of `C4`. -/
def logicalX (a : Fin 2) : Pauli (Fin 4) := Pauli.ofX (logicalXVec a)

/-- Knill's encoded `Z` operators of `C4`. -/
def logicalZ (a : Fin 2) : Pauli (Fin 4) := Pauli.ofZ (logicalZVec a)

/-- **Knill's logical frame of `C4`** (`X_L = XXII`, `Z_L = ZIZI`, `X_S = IXIX`, `Z_S = IIZZ`). -/
def logicalFrame : Code422.code.LogicalFrame (Fin 2) where
  xbar := logicalX
  zbar := logicalZ
  isHermitian_xbar := by decide
  isHermitian_zbar := by decide
  xbar_mem a := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (logicalXVec_mem_dual a)
  zbar_mem a := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (logicalZVec_mem_dual a)
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, Code422.numLogical_code]

/-- Knill's encoded `X` operators agree with those of `Code422.logicalFrame` up to stabilizers. -/
theorem logicalX_add_mem_hat (a : Fin 2) :
    (logicalX a).toSymp + (Code422.logicalX a).toSymp ∈ Code422.code.hat := by
  refine CSSCode.mem_hat_toStabCode.2 ⟨?_, ?_⟩ <;>
  · change _ ∈ Code422.classicalCode
    rw [Code422.classicalCode, LinearCode.mem_ofGenerator]
    fin_cases a <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

/-- Knill's encoded `Z` operators agree with those of `Code422.logicalFrame` up to stabilizers. -/
theorem logicalZ_add_mem_hat (a : Fin 2) :
    (logicalZ a).toSymp + (Code422.logicalZ a).toSymp ∈ Code422.code.hat := by
  refine CSSCode.mem_hat_toStabCode.2 ⟨?_, ?_⟩ <;>
  · change _ ∈ Code422.classicalCode
    rw [Code422.classicalCode, LinearCode.mem_ofGenerator]
    fin_cases a <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩

theorem eq_zero_of_mem_classicalCode_dual {x : Fin 4 → F2}
    (hx : x ∈ Code422.classicalCode.dual) (hw : hammingNorm x < 2) : x = 0 := by
  rw [mem_dual_iff] at hx
  exact (by decide : ∀ y : Fin 4 → F2, Code422.checkMatrix *ᵥ y = 0 → hammingNorm y < 2 → y = 0)
    x hx hw

/-- **`C4` detects every single-qubit error**: a nonzero element of the normalizer has weight at
least `2` (`C4` is nondegenerate). -/
theorem eq_zero_of_mem_dual_of_weight_lt {v : Symp (Fin 4) F2}
    (hv : v ∈ Symp.dual Code422.code.hat) (hw : Symp.weight v < 2) : v = 0 :=
  KnillCodes.eq_zero_of_mem_dual_hat (C := Code422.css)
    (fun _ hx hw => eq_zero_of_mem_classicalCode_dual hx hw)
    (fun _ hz hw => eq_zero_of_mem_classicalCode_dual hz hw) hv hw

end KnillC4

/-! ### `C6`, a code on three qubit pairs -/

namespace KnillC6

/-- The check rows `XIIXXX` and `XXXIIX` (and `ZIIZZZ`, `ZZZIIZ`) on the qubits `Fin 3 × Fin 2`
(pair, member). -/
def checkMatrix : Matrix (Fin 2) (Fin 3 × Fin 2) F2 := fun r q =>
  (![![![1, 0], ![0, 1], ![1, 1]], ![![1, 1], ![1, 0], ![0, 1]]] : Fin 2 → Fin 3 → Fin 2 → F2)
    r q.1 q.2

/-- A right inverse of `checkMatrix`, certifying its rank `2`. -/
def checkRightInverse : Matrix (Fin 3 × Fin 2) (Fin 2) F2 := fun q r =>
  (![![![0, 0], ![0, 1]], ![![0, 0], ![1, 0]], ![![0, 0], ![0, 0]]] :
    Fin 3 → Fin 2 → Fin 2 → F2) q.1 q.2 r

theorem checkMatrix_mul_checkRightInverse : checkMatrix * checkRightInverse = 1 := by
  decide

/-- The classical code spanned by `100111` and `111001`. -/
def classicalCode : LinearCode F2 (Fin 3 × Fin 2) :=
  LinearCode.ofGenerator checkMatrix

theorem finrank_classicalCode : Module.finrank F2 classicalCode = 2 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one checkMatrix_mul_checkRightInverse).trans
    (Fintype.card_fin 2)

theorem four_dvd_hammingNorm_of_mem {x : Fin 3 × Fin 2 → F2} (hx : x ∈ classicalCode) :
    4 ∣ hammingNorm x := by
  rw [classicalCode, LinearCode.mem_ofGenerator] at hx
  obtain ⟨c, rfl⟩ := hx
  revert c
  decide

theorem isWeaklySelfDual_classicalCode : classicalCode.IsWeaklySelfDual :=
  CSSCode.isWeaklySelfDual_of_four_dvd_hammingNorm fun _ hx => four_dvd_hammingNorm_of_mem hx

/-- **Knill's code `C6`**: the self-dual CSS code with `C_X = C_Z = span {100111, 111001}`. -/
def css : CSSCode (Fin 3 × Fin 2) :=
  CSSCode.ofWeaklySelfDual classicalCode isWeaklySelfDual_classicalCode

/-- The stabilizer of `C6`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_6_2_2> -/
def code : StabCode (Fin 3 × Fin 2) :=
  css.toStabCode

theorem card_index : Fintype.card (Fin 3 × Fin 2) = 6 := rfl

theorem isSelfDual : css.IsSelfDual :=
  CSSCode.isSelfDual_ofWeaklySelfDual classicalCode isWeaklySelfDual_classicalCode

theorem isDoublyEven : css.IsDoublyEven :=
  fun _ hx => four_dvd_hammingNorm_of_mem hx

/-- `C6` has stabilizer rank `4`. -/
theorem rank_code : code.rank = 4 := by
  rw [code, css.rank_toStabCode, css, CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofWeaklySelfDual_C_Z,
    finrank_classicalCode]

/-- `C6` encodes a qubit pair. -/
theorem numLogical_code : code.numLogical = 2 := by
  have h := CSSCode.numLogical_ofWeaklySelfDual_add classicalCode isWeaklySelfDual_classicalCode
  rw [finrank_classicalCode, card_index] at h
  change code.numLogical + 2 * 2 = 6 at h
  omega

theorem mem_dual_iff {x : Fin 3 × Fin 2 → F2} :
    x ∈ classicalCode.dual ↔ checkMatrix *ᵥ x = 0 := by
  rw [classicalCode, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- The `X` vectors of `X_L = IXXIII` and `X_S = XIXXII`. -/
def logicalXVec : Fin 2 → Fin 3 × Fin 2 → F2 := fun a q =>
  (![![![0, 1], ![1, 0], ![0, 0]], ![![1, 0], ![1, 1], ![0, 0]]] : Fin 2 → Fin 3 → Fin 2 → F2)
    a q.1 q.2

/-- The `Z` vectors of `Z_L = IIZZIZ` and `Z_S = IIIZZI`. -/
def logicalZVec : Fin 2 → Fin 3 × Fin 2 → F2 := fun a q =>
  (![![![0, 0], ![1, 1], ![0, 1]], ![![0, 0], ![0, 1], ![1, 0]]] : Fin 2 → Fin 3 → Fin 2 → F2)
    a q.1 q.2

theorem logicalXVec_mem_dual (a : Fin 2) : logicalXVec a ∈ classicalCode.dual := by
  rw [mem_dual_iff]
  revert a
  decide

theorem logicalZVec_mem_dual (a : Fin 2) : logicalZVec a ∈ classicalCode.dual := by
  rw [mem_dual_iff]
  revert a
  decide

/-- Knill's encoded `X` operators of `C6`. -/
def logicalX (a : Fin 2) : Pauli (Fin 3 × Fin 2) := Pauli.ofX (logicalXVec a)

/-- Knill's encoded `Z` operators of `C6`. -/
def logicalZ (a : Fin 2) : Pauli (Fin 3 × Fin 2) := Pauli.ofZ (logicalZVec a)

/-- **Knill's logical frame of `C6`** (`X_L = IXXIII`, `Z_L = IIZZIZ`, `X_S = XIXXII`,
`Z_S = IIIZZI`). -/
def logicalFrame : code.LogicalFrame (Fin 2) where
  xbar := logicalX
  zbar := logicalZ
  isHermitian_xbar := by decide
  isHermitian_zbar := by decide
  xbar_mem a := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (logicalXVec_mem_dual a)
  zbar_mem a := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (logicalZVec_mem_dual a)
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

theorem eq_zero_of_mem_classicalCode_dual {x : Fin 3 × Fin 2 → F2}
    (hx : x ∈ classicalCode.dual) (hw : hammingNorm x < 2) : x = 0 := by
  rw [mem_dual_iff] at hx
  exact (by decide : ∀ y : Fin 3 × Fin 2 → F2, checkMatrix *ᵥ y = 0 → hammingNorm y < 2 → y = 0)
    x hx hw

theorem logicalXVec_notMem : logicalXVec 0 ∉ classicalCode := by
  intro h
  rw [classicalCode, LinearCode.mem_ofGenerator] at h
  obtain ⟨c, hc⟩ := h
  revert c
  decide

/-- The `X`-distance of `C6` is `2` (`X_L = IXXIII` has weight `2`). -/
theorem xDistance_eq : css.xDistance = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le (fun x : {x : Fin 3 × Fin 2 → F2 // x ∈ css.C_Z.dual ∧ x ∉ css.C_X} =>
      (hammingNorm x.val : ℕ∞)) ⟨logicalXVec 0, logicalXVec_mem_dual 0, logicalXVec_notMem⟩
    have h2 : hammingNorm (logicalXVec 0) = 2 := by decide
    simpa [CSSCode.xDistance, h2] using hle
  · refine (CSSCode.le_xDistance_iff (d := 2)).2 fun x hx hw => ?_
    rw [eq_zero_of_mem_classicalCode_dual hx hw]
    exact css.C_X.zero_mem

theorem zDistance_eq : css.zDistance = 2 := by
  rw [← isSelfDual.xDistance_eq_zDistance, xDistance_eq]

/-- **`C6` is a `[[6, 2, 2]]` code.** -/
theorem distance_code : code.distance = 2 := by
  rw [code, isSelfDual.distance_toStabCode, xDistance_eq]

/-- **`C6` detects every error acting on one pair**: an element of `C6^⊥` supported on the pair
`p` is zero. -/
theorem eq_zero_of_mem_classicalCode_dual_of_pair {x : Fin 3 × Fin 2 → F2} (p : Fin 3)
    (hx : x ∈ classicalCode.dual) (hp : ∀ q : Fin 3 × Fin 2, q.1 ≠ p → x q = 0) : x = 0 := by
  rw [mem_dual_iff] at hx
  revert x
  revert p
  decide

/-- **`C6` detects every error acting on one pair** (symplectic form): an element of the
normalizer supported on the pair `p` is zero. -/
theorem eq_zero_of_mem_dual_of_supported_pair {v : Symp (Fin 3 × Fin 2) F2} (p : Fin 3)
    (hv : v ∈ Symp.dual code.hat) (hp : ∀ q ∈ Symp.support v, q.1 = p) : v = 0 := by
  obtain ⟨hvx, hvz⟩ := CSSCode.mem_dual_hat_toStabCode.1 hv
  have hoff : ∀ q : Fin 3 × Fin 2, q.1 ≠ p → Symp.x v q = 0 ∧ Symp.z v q = 0 := fun q hq =>
    Symp.notMem_support.1 fun hm => hq (hp q hm)
  exact Symp.eq_zero_iff.2
    ⟨eq_zero_of_mem_classicalCode_dual_of_pair p hvx fun q hq => (hoff q hq).1,
     eq_zero_of_mem_classicalCode_dual_of_pair p hvz fun q hq => (hoff q hq).2⟩

/-- **`C6` corrects any error at a known pair** (Knill's level-2 rule): two errors supported on
the same pair `p` with the same syndrome (their sum lies in the normalizer) are equal. -/
theorem eq_of_supported_pair_of_add_mem_dual {v w : Symp (Fin 3 × Fin 2) F2} (p : Fin 3)
    (hv : ∀ q ∈ Symp.support v, q.1 = p) (hw : ∀ q ∈ Symp.support w, q.1 = p)
    (hvw : v + w ∈ Symp.dual code.hat) : v = w := by
  have h0 := eq_zero_of_mem_dual_of_supported_pair p hvw fun q hq => by
    rcases Finset.mem_union.1 (Symp.support_add_subset v w hq) with h | h
    · exact hv q h
    · exact hw q h
  rw [← sub_eq_zero]
  convert h0 using 1
  funext j
  exact CharTwo.sub_eq_add (v j) (w j)

end KnillC6

/-! ### The level-2 code: `C6` concatenated with `C4` -/

namespace KnillC4C6

/-- The `X` part of the `C4` encoding of the pairs: member `L` (resp. `S`) of pair `p` becomes
`X_L = XXII` (resp. `X_S = IXIX`) on block `p`. -/
def encX (y : Fin 3 × Fin 2 → F2) : Fin 3 × Fin 4 → F2 := fun q =>
  y (q.1, 0) * KnillC4.xL q.2 + y (q.1, 1) * KnillC4.xS q.2

/-- The `Z` part of the `C4` encoding of the pairs: member `L` (resp. `S`) of pair `p` becomes
`Z_L = ZIZI` (resp. `Z_S = IIZZ`) on block `p`. -/
def encZ (y : Fin 3 × Fin 2 → F2) : Fin 3 × Fin 4 → F2 := fun q =>
  y (q.1, 0) * KnillC4.zL q.2 + y (q.1, 1) * KnillC4.zS q.2

theorem encX_add (y y' : Fin 3 × Fin 2 → F2) : encX (y + y') = encX y + encX y' := by
  funext q
  simp only [encX, Pi.add_apply]
  ring

theorem encZ_add (y y' : Fin 3 × Fin 2 → F2) : encZ (y + y') = encZ y + encZ y' := by
  funext q
  simp only [encZ, Pi.add_apply]
  ring

/-- **The encodings intertwine the dot products**: `X_a · Z_b = δ_ab` in `C4`, so the encoded
`X` and `Z` parts pair exactly as the unencoded ones. -/
theorem dotProduct_encX_encZ (y z : Fin 3 × Fin 2 → F2) : encX y ⬝ᵥ encZ z = y ⬝ᵥ z := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
    Fin.sum_univ_three, encX, encZ, KnillC4.xL, KnillC4.xS, KnillC4.zL, KnillC4.zS]

/-- The `C4` check of block `p`. -/
def blockRow (p : Fin 3) : Fin 3 × Fin 4 → F2 := fun q => if q.1 = p then 1 else 0

/-- The `X` checks: the `C4` checks `XXXX` of the three blocks and the encoded `C6` checks. -/
def HX : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 × Fin 4) F2 :=
  Matrix.of fun r => Sum.elim blockRow (fun k => encX (KnillC6.checkMatrix k)) r

/-- The `Z` checks: the `C4` checks `ZZZZ` of the three blocks and the encoded `C6` checks. -/
def HZ : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 × Fin 4) F2 :=
  Matrix.of fun r => Sum.elim blockRow (fun k => encZ (KnillC6.checkMatrix k)) r

theorem HX_mul_transpose_HZ : HX * HZᵀ = 0 := by
  decide

/-- A right inverse of `HX`, certifying its rank `5`. -/
def rightInvX : Matrix (Fin 3 × Fin 4) (Fin 3 ⊕ Fin 2) F2 := fun q r =>
  (![![![0, 1, 0, 0, 1], ![0, 1, 1, 1, 1], ![1, 0, 1, 1, 0], 0], ![![0, 1, 0, 0, 0], 0, 0, 0],
    ![![0, 0, 1, 0, 0], 0, 0, 0]] : Fin 3 → Fin 4 → Fin 5 → F2) q.1 q.2
    (Sum.elim (fun p => Fin.castAdd 2 p) (fun k => Fin.natAdd 3 k) r)

/-- A right inverse of `HZ`, certifying its rank `5`. -/
def rightInvZ : Matrix (Fin 3 × Fin 4) (Fin 3 ⊕ Fin 2) F2 := fun q r =>
  (![![![0, 1, 0, 0, 1], ![1, 0, 1, 1, 0], ![0, 1, 1, 1, 1], 0], ![![0, 1, 0, 0, 0], 0, 0, 0],
    ![![0, 0, 1, 0, 0], 0, 0, 0]] : Fin 3 → Fin 4 → Fin 5 → F2) q.1 q.2
    (Sum.elim (fun p => Fin.castAdd 2 p) (fun k => Fin.natAdd 3 k) r)

theorem HX_mul_rightInvX : HX * rightInvX = 1 := by
  decide

theorem HZ_mul_rightInvZ : HZ * rightInvZ = 1 := by
  decide

/-- **The level-2 code of Knill's `C4/C6` architecture** as a CSS code on `Fin 3 × Fin 4`. -/
def css : CSSCode (Fin 3 × Fin 4) :=
  CSSCode.ofCheck HX HZ HX_mul_transpose_HZ

/-- The stabilizer of the level-2 code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_concatenated> -/
def code : StabCode (Fin 3 × Fin 4) :=
  css.toStabCode

/-- A level-2 pair uses `4 × 3 = 12` physical qubits. -/
theorem card_index : Fintype.card (Fin 3 × Fin 4) = 12 := rfl

theorem finrank_C_X : Module.finrank F2 css.C_X = 5 :=
  LinearCode.finrank_ofGenerator_of_mul_eq_one HX_mul_rightInvX

theorem finrank_C_Z : Module.finrank F2 css.C_Z = 5 :=
  LinearCode.finrank_ofGenerator_of_mul_eq_one HZ_mul_rightInvZ

/-- The level-2 code has stabilizer rank `10`. -/
theorem rank_code : code.rank = 10 := by
  rw [code, css.rank_toStabCode, finrank_C_X, finrank_C_Z]

/-- The level-2 code encodes a qubit pair. -/
theorem numLogical_code : code.numLogical = 2 := by
  have h := css.numLogical_toStabCode_add
  rw [finrank_C_X, finrank_C_Z, card_index] at h
  change code.numLogical + 5 + 5 = 12 at h
  omega

theorem mem_dual_C_Z_iff {x : Fin 3 × Fin 4 → F2} : x ∈ css.C_Z.dual ↔ HZ *ᵥ x = 0 := by
  rw [css, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

theorem mem_dual_C_X_iff {x : Fin 3 × Fin 4 → F2} : x ∈ css.C_X.dual ↔ HX *ᵥ x = 0 := by
  rw [css, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]

/-- A word on the three blocks, given block by block. -/
def ofBlocks (a b c : Fin 4 → F2) : Fin 3 × Fin 4 → F2 := fun q => ![a, b, c] q.1 q.2

theorem ofBlocks_eq (x : Fin 3 × Fin 4 → F2) :
    ofBlocks (fun j => x (0, j)) (fun j => x (1, j)) (fun j => x (2, j)) = x := by
  funext q
  obtain ⟨p, j⟩ := q
  fin_cases p <;> rfl

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 10000 in
theorem ofBlocks_HZ : ∀ a b c : Fin 4 → F2, HZ *ᵥ ofBlocks a b c = 0 →
    hammingNorm (ofBlocks a b c) < 4 → ofBlocks a b c = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 10000 in
theorem ofBlocks_HX : ∀ a b c : Fin 4 → F2, HX *ᵥ ofBlocks a b c = 0 →
    hammingNorm (ofBlocks a b c) < 4 → ofBlocks a b c = 0 := by
  decide +kernel

/-- **Every nonzero `X`-type element of the normalizer has weight at least `4`.** -/
theorem eq_zero_of_mem_dual_C_Z {x : Fin 3 × Fin 4 → F2} (hx : x ∈ css.C_Z.dual)
    (hw : hammingNorm x < 4) : x = 0 := by
  rw [mem_dual_C_Z_iff, ← ofBlocks_eq x] at hx
  rw [← ofBlocks_eq x] at hw ⊢
  exact ofBlocks_HZ _ _ _ hx hw

/-- **Every nonzero `Z`-type element of the normalizer has weight at least `4`.** -/
theorem eq_zero_of_mem_dual_C_X {x : Fin 3 × Fin 4 → F2} (hx : x ∈ css.C_X.dual)
    (hw : hammingNorm x < 4) : x = 0 := by
  rw [mem_dual_C_X_iff, ← ofBlocks_eq x] at hx
  rw [← ofBlocks_eq x] at hw ⊢
  exact ofBlocks_HX _ _ _ hx hw

/-- **The level-2 code detects every error of weight at most `3`**: a nonzero element of the
normalizer has weight at least `4` (the code is nondegenerate up to weight `3`). -/
theorem eq_zero_of_mem_dual_of_weight_lt {v : Symp (Fin 3 × Fin 4) F2}
    (hv : v ∈ Symp.dual code.hat) (hw : Symp.weight v < 4) : v = 0 :=
  KnillCodes.eq_zero_of_mem_dual_hat (C := css) (fun _ hx hw => eq_zero_of_mem_dual_C_Z hx hw)
    (fun _ hz hw => eq_zero_of_mem_dual_C_X hz hw) hv hw

/-- The encoded `X` vectors of the `C6` encoded operators `X_L`, `X_S`. -/
def logicalXVec (a : Fin 2) : Fin 3 × Fin 4 → F2 := encX (KnillC6.logicalXVec a)

/-- The encoded `Z` vectors of the `C6` encoded operators `Z_L`, `Z_S`. -/
def logicalZVec (a : Fin 2) : Fin 3 × Fin 4 → F2 := encZ (KnillC6.logicalZVec a)

theorem logicalXVec_mem_dual (a : Fin 2) : logicalXVec a ∈ css.C_Z.dual := by
  rw [mem_dual_C_Z_iff]
  revert a
  decide

theorem logicalZVec_mem_dual (a : Fin 2) : logicalZVec a ∈ css.C_X.dual := by
  rw [mem_dual_C_X_iff]
  revert a
  decide

/-- The encoded `X` operators of the level-2 code (the `C6` operators encoded in `C4`). -/
def logicalX (a : Fin 2) : Pauli (Fin 3 × Fin 4) := Pauli.ofX (logicalXVec a)

/-- The encoded `Z` operators of the level-2 code (the `C6` operators encoded in `C4`). -/
def logicalZ (a : Fin 2) : Pauli (Fin 3 × Fin 4) := Pauli.ofZ (logicalZVec a)

/-- **The logical frame of the level-2 code**: Knill's `C6` frame encoded in `C4`. -/
def logicalFrame : code.LogicalFrame (Fin 2) where
  xbar := logicalX
  zbar := logicalZ
  isHermitian_xbar := by decide
  isHermitian_zbar := by decide
  xbar_mem a := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 (logicalXVec_mem_dual a)
  zbar_mem a := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 (logicalZVec_mem_dual a)
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

theorem logicalXVec_notMem (a : Fin 2) : logicalXVec a ∉ css.C_X := by
  intro h
  have h1 : logicalXVec a ⬝ᵥ logicalZVec a = 0 :=
    LinearCode.mem_dual.1 (logicalZVec_mem_dual a) _ h
  clear h
  revert h1
  revert a
  decide

theorem weight_logicalXVec (a : Fin 2) : hammingNorm (logicalXVec a) = 4 := by
  revert a
  decide

/-- The `X`-distance of the level-2 code is `4`. -/
theorem xDistance_eq : css.xDistance = 4 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le (fun x : {x : Fin 3 × Fin 4 → F2 // x ∈ css.C_Z.dual ∧ x ∉ css.C_X} =>
      (hammingNorm x.val : ℕ∞)) ⟨logicalXVec 0, logicalXVec_mem_dual 0, logicalXVec_notMem 0⟩
    simpa [CSSCode.xDistance, weight_logicalXVec] using hle
  · refine (CSSCode.le_xDistance_iff (d := 4)).2 fun x hx hw => ?_
    rw [eq_zero_of_mem_dual_C_Z hx hw]
    exact css.C_X.zero_mem

theorem logicalZVec_notMem (a : Fin 2) : logicalZVec a ∉ css.C_Z := by
  intro h
  have h1 : logicalZVec a ⬝ᵥ logicalXVec a = 0 :=
    LinearCode.mem_dual.1 (logicalXVec_mem_dual a) _ h
  clear h
  revert h1
  revert a
  decide

theorem weight_logicalZVec (a : Fin 2) : hammingNorm (logicalZVec a) = 4 := by
  revert a
  decide

/-- The `Z`-distance of the level-2 code is `4`. -/
theorem zDistance_eq : css.zDistance = 4 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le (fun z : {z : Fin 3 × Fin 4 → F2 // z ∈ css.C_X.dual ∧ z ∉ css.C_Z} =>
      (hammingNorm z.val : ℕ∞)) ⟨logicalZVec 0, logicalZVec_mem_dual 0, logicalZVec_notMem 0⟩
    simpa [CSSCode.zDistance, weight_logicalZVec] using hle
  · refine (CSSCode.le_zDistance_iff (d := 4)).2 fun z hz hw => ?_
    rw [eq_zero_of_mem_dual_C_X hz hw]
    exact css.C_Z.zero_mem

/-- **The level-2 code of the `C4/C6` architecture is a `[[12, 2, 4]]` code**: concatenating two
distance-`2` codes doubles the distance twice (`2 · 2 = 4`). -/
theorem distance_code : code.distance = 4 := by
  rw [code, CSSCode.distance_toStabCode, xDistance_eq, zDistance_eq, min_self]

/-- **Concatenation, normalizer**: an encoded `X`-type word commutes with the level-2 checks
exactly when the unencoded word commutes with the `C6` checks. -/
theorem encX_mem_dual_C_Z_iff {y : Fin 3 × Fin 2 → F2} :
    encX y ∈ css.C_Z.dual ↔ y ∈ KnillC6.css.C_Z.dual := by
  rw [mem_dual_C_Z_iff, KnillC6.css, CSSCode.ofWeaklySelfDual_C_Z, KnillC6.mem_dual_iff]
  revert y
  decide

/-- **Concatenation, normalizer**: an encoded `Z`-type word commutes with the level-2 checks
exactly when the unencoded word commutes with the `C6` checks. -/
theorem encZ_mem_dual_C_X_iff {y : Fin 3 × Fin 2 → F2} :
    encZ y ∈ css.C_X.dual ↔ y ∈ KnillC6.css.C_X.dual := by
  rw [mem_dual_C_X_iff, KnillC6.css, CSSCode.ofWeaklySelfDual_C_X, KnillC6.mem_dual_iff]
  revert y
  decide

/-- **Concatenation, stabilizer**: the encoding of an `X` stabilizer of `C6` is an `X`
stabilizer of the level-2 code. -/
theorem encX_mem_C_X {y : Fin 3 × Fin 2 → F2} (hy : y ∈ KnillC6.css.C_X) : encX y ∈ css.C_X := by
  rw [KnillC6.css, CSSCode.ofWeaklySelfDual_C_X, KnillC6.classicalCode,
    LinearCode.mem_ofGenerator] at hy
  obtain ⟨c, rfl⟩ := hy
  rw [css, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
  refine ⟨Sum.elim 0 c, ?_⟩
  revert c
  decide

/-- **Concatenation, stabilizer**: the encoding of a `Z` stabilizer of `C6` is a `Z`
stabilizer of the level-2 code. -/
theorem encZ_mem_C_Z {y : Fin 3 × Fin 2 → F2} (hy : y ∈ KnillC6.css.C_Z) : encZ y ∈ css.C_Z := by
  rw [KnillC6.css, CSSCode.ofWeaklySelfDual_C_Z, KnillC6.classicalCode,
    LinearCode.mem_ofGenerator] at hy
  obtain ⟨c, rfl⟩ := hy
  rw [css, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  refine ⟨Sum.elim 0 c, ?_⟩
  revert c
  decide


/-! #### Knill's level-2 rule: correcting an error on a flagged block -/

/-- A word supported on block `p`, given by its restriction to the block. -/
def ofBlock (p : Fin 3) (v : Fin 4 → F2) : Fin 3 × Fin 4 → F2 := fun q =>
  if q.1 = p then v q.2 else 0

theorem ofBlock_eq {p : Fin 3} {x : Fin 3 × Fin 4 → F2} (hx : ∀ q, q.1 ≠ p → x q = 0) :
    ofBlock p (fun j => x (p, j)) = x := by
  funext q
  obtain ⟨p', j⟩ := q
  unfold ofBlock
  split_ifs with h
  · simp only at h
    rw [h]
  · exact (hx _ h).symm

theorem ofBlock_one (p : Fin 3) : ofBlock p 1 = HX.row (Sum.inl p) := by
  funext q
  simp [ofBlock, HX, blockRow, Matrix.row]

theorem ofBlock_one' (p : Fin 3) : ofBlock p 1 = HZ.row (Sum.inl p) := by
  funext q
  simp [ofBlock, HZ, blockRow, Matrix.row]

theorem ofBlock_HZ : ∀ (p : Fin 3) (v : Fin 4 → F2), HZ *ᵥ ofBlock p v = 0 → v = 0 ∨ v = 1 := by
  decide

theorem ofBlock_HX : ∀ (p : Fin 3) (v : Fin 4 → F2), HX *ᵥ ofBlock p v = 0 → v = 0 ∨ v = 1 := by
  decide

/-- An `X`-type element of the normalizer supported on one block is a stabilizer (`0` or the
`C4` check `XXXX` of the block). -/
theorem mem_C_X_of_mem_dual_of_block {x : Fin 3 × Fin 4 → F2} (p : Fin 3)
    (hx : x ∈ css.C_Z.dual) (hp : ∀ q, q.1 ≠ p → x q = 0) : x ∈ css.C_X := by
  rw [mem_dual_C_Z_iff, ← ofBlock_eq hp] at hx
  rw [← ofBlock_eq hp]
  rcases ofBlock_HZ p _ hx with h | h
  · rw [h, show ofBlock p 0 = 0 from funext fun q => by simp [ofBlock]]
    exact css.C_X.zero_mem
  · rw [h, ofBlock_one]
    exact LinearCode.row_mem_ofGenerator HX _

/-- A `Z`-type element of the normalizer supported on one block is a stabilizer (`0` or the
`C4` check `ZZZZ` of the block). -/
theorem mem_C_Z_of_mem_dual_of_block {x : Fin 3 × Fin 4 → F2} (p : Fin 3)
    (hx : x ∈ css.C_X.dual) (hp : ∀ q, q.1 ≠ p → x q = 0) : x ∈ css.C_Z := by
  rw [mem_dual_C_X_iff, ← ofBlock_eq hp] at hx
  rw [← ofBlock_eq hp]
  rcases ofBlock_HX p _ hx with h | h
  · rw [h, show ofBlock p 0 = 0 from funext fun q => by simp [ofBlock]]
    exact css.C_Z.zero_mem
  · rw [h, ofBlock_one']
    exact LinearCode.row_mem_ofGenerator HZ _

/-- **The level-2 code detects every error on one block up to stabilizers**: an element of the
normalizer supported on the block `p` is a stabilizer. -/
theorem mem_hat_of_mem_dual_of_block {v : Symp (Fin 3 × Fin 4) F2} (p : Fin 3)
    (hv : v ∈ Symp.dual code.hat) (hp : ∀ q ∈ Symp.support v, q.1 = p) : v ∈ code.hat := by
  obtain ⟨hvx, hvz⟩ := CSSCode.mem_dual_hat_toStabCode.1 hv
  have hoff : ∀ q : Fin 3 × Fin 4, q.1 ≠ p → Symp.x v q = 0 ∧ Symp.z v q = 0 := fun q hq =>
    Symp.notMem_support.1 fun hm => hq (hp q hm)
  exact CSSCode.mem_hat_toStabCode.2
    ⟨mem_C_X_of_mem_dual_of_block p hvx fun q hq => (hoff q hq).1,
     mem_C_Z_of_mem_dual_of_block p hvz fun q hq => (hoff q hq).2⟩

/-- **Knill's level-2 rule** ("if exactly one of the level 1 pairs has an error, use the `C6`
syndrome to correct it"): two errors supported on the same flagged block `p` with the same
level-2 syndrome (their sum lies in the normalizer) differ by a stabilizer, so the syndrome
determines the correction of an error at a known block. -/
theorem add_mem_hat_of_block_of_add_mem_dual {v w : Symp (Fin 3 × Fin 4) F2} (p : Fin 3)
    (hv : ∀ q ∈ Symp.support v, q.1 = p) (hw : ∀ q ∈ Symp.support w, q.1 = p)
    (hvw : v + w ∈ Symp.dual code.hat) : v + w ∈ code.hat :=
  mem_hat_of_mem_dual_of_block p hvw fun q hq => by
    rcases Finset.mem_union.1 (Symp.support_add_subset v w hq) with h | h
    · exact hv q h
    · exact hw q h

end KnillC4C6
