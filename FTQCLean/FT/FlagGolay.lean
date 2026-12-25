/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCSSSched
import FTQCLean.Stabilizer.Trellis

/-!
# Flag error correction of the `[[23, 1, 7]]` quantum Golay code

The quantum Golay code is the self-dual CSS code of the even-weight subcode of the binary Golay
code. It is measured here with eleven checks of weight eight, the cyclic shifts of `(1 + x) g(x)`.
A trellis (`Trellis.Check`) shows that its distance is `7`. With four flags on every check
(`PauliFrame.fourFlagEight`) the block-restart protocol of `FTQCLean.FT.FlagShorEC` corrects three
faults, for every order of the gates (`PauliFrame.GolayFlag.flagShorEC_isFTEC`), by the general
theorem for CSS codes with checks of weight at most `2 t + 3`.

## Main statements

* `PauliFrame.GolayFlag.numLogical`: the code encodes one logical qubit.
* `PauliFrame.GolayFlag.distance_eq`: the distance is `7`.
* `PauliFrame.GolayFlag.flagShorEC_isFTEC`: flag fault-tolerant error correction for three faults.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace GolayFlag

open Matrix CSSFlag

/-! ### The code -/

/-- The supports of the eleven checks: the cyclic shifts of `(1 + x) g(x)`. -/
def supp : Fin 11 → Finset (Fin 23) := ![
    ({0, 1, 2, 3, 4, 7, 10, 12} : Finset (Fin 23)),
    {1, 2, 3, 4, 5, 8, 11, 13},
    {2, 3, 4, 5, 6, 9, 12, 14},
    {3, 4, 5, 6, 7, 10, 13, 15},
    {4, 5, 6, 7, 8, 11, 14, 16},
    {5, 6, 7, 8, 9, 12, 15, 17},
    {6, 7, 8, 9, 10, 13, 16, 18},
    {7, 8, 9, 10, 11, 14, 17, 19},
    {8, 9, 10, 11, 12, 15, 18, 20},
    {9, 10, 11, 12, 13, 16, 19, 21},
    {10, 11, 12, 13, 14, 17, 20, 22}
  ]

/-- The check matrix: the eleven codewords of weight eight. -/
def checkMatrix : Matrix (Fin 11) (Fin 23) F2 := Matrix.of fun r i => if i ∈ supp r then 1 else 0

theorem checkMatrix_mul_transpose : checkMatrix * checkMatrixᵀ = 0 := by
  decide +kernel

/-- The quantum Golay code: the self-dual CSS code with both check matrices `checkMatrix`. -/
def css : CSSCode (Fin 23) := CSSCode.ofCheck checkMatrix checkMatrix checkMatrix_mul_transpose

/-- A right inverse of `checkMatrix`, certifying full rank `11`. -/
def rightInverse : Matrix (Fin 23) (Fin 11) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => ![1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] f
    | 1 => ![0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1] f
    | 2 => ![0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0] f
    | 3 => ![0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1] f
    | 4 => ![0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1] f
    | 5 => ![0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1] f
    | 6 => ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0] f
    | 7 => ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0] f
    | 8 => ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] f
    | 9 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] f
    | 10 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] f
    | _ => 0

theorem checkMatrix_mul_rightInverse : checkMatrix * rightInverse = 1 := by
  decide +kernel

theorem finrank_C_X : Module.finrank F2 css.C_X = 11 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 11)

/-- The quantum Golay code encodes exactly `1` logical qubit. -/
theorem numLogical : css.toStabCode.numLogical = 1 := by
  have h := css.numLogical_toStabCode_add
  rw [show css.C_Z = css.C_X from rfl, finrank_C_X, Fintype.card_fin] at h
  omega

/-- The all-ones vector is orthogonal to every check: the checks have even weight. -/
theorem one_mem_dual : (1 : Fin 23 → F2) ∈ css.C_X.dual := by
  rw [show css.C_X = LinearCode.ofGenerator checkMatrix from rfl, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  decide

theorem even_hammingNorm {x : Fin 23 → F2} (hx : x ∈ css.C_X) : 2 ∣ hammingNorm x := by
  have hdot : x ⬝ᵥ (1 : Fin 23 → F2) = 0 := LinearCode.mem_dual.1 one_mem_dual x hx
  have hsum : ∑ v : Fin 23, x v = 0 := by simpa [dotProduct] using hdot
  rw [sum_zmod_two_eq_hammingNorm] at hsum
  exact (ZMod.natCast_eq_zero_iff _ _).1 hsum

/-- The logical operators: `C_Z.dual = C_X ⊔ span {1}`. -/
theorem C_Z_dual_eq_sup_one :
    css.C_Z.dual = css.C_X ⊔ Submodule.span F2 {(1 : Fin 23 → F2)} := by
  have h1mem : (1 : Fin 23 → F2) ∈ css.C_Z.dual := one_mem_dual
  have h1not : (1 : Fin 23 → F2) ∉ css.C_X := by
    intro hmem
    have heven := even_hammingNorm hmem
    have hw : hammingNorm (1 : Fin 23 → F2) = 23 := by decide
    rw [hw] at heven
    omega
  have h1ne : (1 : Fin 23 → F2) ≠ 0 := fun h0 => h1not (h0 ▸ css.C_X.zero_mem)
  have hle : css.C_X ⊔ Submodule.span F2 {(1 : Fin 23 → F2)} ≤ css.C_Z.dual :=
    sup_le css.orth ((Submodule.span_singleton_le_iff_mem _ _).2 h1mem)
  have hinf : css.C_X ⊓ Submodule.span F2 {(1 : Fin 23 → F2)} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 h1not
  have hadd1 := css.numLogical_toStabCode_add
  have hadd2 := LinearCode.finrank_dual_add_finrank css.C_Z
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq css.C_X
    (Submodule.span F2 {(1 : Fin 23 → F2)})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton h1ne] at hsup
  have hk := numLogical
  have hfr : Module.finrank F2 ↥(css.C_X ⊔ Submodule.span F2 {(1 : Fin 23 → F2)}) =
      Module.finrank F2 css.C_Z.dual := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfr).symm

/-! ### The distance -/

/-- The checks as bit masks. -/
def masks : List ℕ :=
  [5279, 10558, 21116, 42232, 84464, 168928, 337856, 675712, 1351424, 2702848, 5405696]

theorem testBit_masks : ∀ (f : Fin 11) (i : Fin 23),
    (masks.getD f 0).testBit i = decide (i ∈ supp f) := by
  decide +kernel

/-- **No logical operator has weight less than `7`**, from a trellis with `2 ^ 12` states. -/
theorem xDistGE : css.XDistGE 7 := by
  intro u hu hw
  by_contra hX
  rw [C_Z_dual_eq_sup_one, Submodule.mem_sup] at hu
  obtain ⟨c, hc, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  obtain rfl | rfl := F2.eq_zero_or_eq_one a
  · exact hX (by simpa using hc)
  refine absurd (Trellis.lt_hammingNorm_of_check (n := 23) (b := 12) (e := 3) (k := 6) (p := 11)
    (R := 2 ^ 23 - 1) (H := masks) (L := Trellis.steps 23 11 (2 ^ 23 - 1) masks.zipIdx)
    (by decide +kernel) (fun m hm => ?_) ?_) (by omega : ¬ 6 < hammingNorm (c + (1 : F2) • 1))
  · obtain ⟨f, hf, rfl⟩ := List.getElem_of_mem hm
    have hdual : c + (1 : F2) • 1 ∈ css.C_Z.dual :=
      C_Z_dual_eq_sup_one ▸ Submodule.mem_sup.2 ⟨c, hc, _, hz, rfl⟩
    rw [show css.C_Z = LinearCode.ofGenerator checkMatrix from rfl, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck] at hdual
    have h := congrFun hdual ⟨f, hf⟩
    simp only [Matrix.mulVec, dotProduct, checkMatrix, Matrix.of_apply, ite_mul, one_mul,
      zero_mul] at h
    simp only [← List.getD_eq_getElem _ 0 hf, testBit_masks ⟨f, hf⟩, decide_eq_true_eq]
    exact h
  · have h0 : ∑ i, c i = 0 := by simpa [dotProduct] using LinearCode.mem_dual.1 one_mem_dual c hc
    simp only [Nat.testBit_two_pow_sub_one, Fin.is_lt, decide_true, ite_true, one_smul,
      Pi.add_apply, Pi.one_apply, sum_add_distrib, h0, zero_add]
    decide

/-- A logical operator of weight 7. -/
def lightWord : Fin 23 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]

theorem lightWord_mem_dual : lightWord ∈ css.C_Z.dual := by
  rw [show css.C_Z = LinearCode.ofGenerator checkMatrix from rfl, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ css.C_X := by
  intro hmem
  have heven := even_hammingNorm hmem
  have hw : hammingNorm lightWord = 7 := by decide
  rw [hw] at heven
  omega

/-- **The `X`-distance is 7.** -/
theorem xDistance_eq : css.xDistance = 7 :=
  xDistGE.xDistance_eq (d := 7) lightWord_mem_dual lightWord_notMem_C_X (by decide)

/-- **The distance is 7.** -/
theorem distance_eq : css.toStabCode.distance = 7 := by
  rw [(show css.IsSelfDual from rfl).distance_toStabCode, xDistance_eq]

/-! ### Flag error correction -/

/-- **Flag fault-tolerant error correction of the quantum Golay code for three faults.** The
twenty-two checks are measured with four flags each; the block-restart protocol with blocks of
sixteen rounds and at most four blocks satisfies ECRP and ECCP for three faults. -/
theorem flagShorEC_isFTEC (e : Order checkMatrix checkMatrix) :
    (flagShorEC (gadget (Function.update sched 8 ⟨4, 8, fourFlagEight⟩) e) 22
      (fun j => (circ e j).pauli) (errors (Function.update sched 8 ⟨4, 8, fourFlagEight⟩) e) 3 16
      4).IsFTEC css.toStabCode.hat 3 := by
  have h8 : ∀ r, hammingNorm (checkMatrix.row r) ≤ 7 ∨ hammingNorm (checkMatrix.row r) = 8 := by
    decide
  rw [show 22 = Fintype.card (Fin 11) + Fintype.card (Fin 11) by simp]
  refine flagShorEC_isFTEC_update e checkMatrix_mul_transpose fourFlagEight_core (by norm_num) h8 h8
    ?_ ?_
  · exact (show css.xDistance = 7 from xDistance_eq).ge
  · exact ((show css.IsSelfDual from rfl).xDistance_eq_zDistance ▸ xDistance_eq).ge

end GolayFlag

end PauliFrame
