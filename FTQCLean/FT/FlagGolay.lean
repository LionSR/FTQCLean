/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCodeCertificateThree
import FTQCLean.Stabilizer.SyndromeSearch
import FTQCLean.FT.FlagScheduleCheck

/-!
# The `[[23, 1, 7]]` Golay code and its codes of error parts for three faults

The quantum Golay code is the self-dual CSS code of the binary Golay code `[23, 12, 7]`: its
`X`-type and `Z`-type checks are the codewords of the even-weight subcode `[23, 11, 8]`, here the
eleven cyclic shifts `x ^ i (1 + x) g(x)`, `i < 11`, of weight eight, where
`g(x) = 1 + x ^ 2 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 10 + x ^ 11` generates the Golay code
(`GolayFlag.checkMatrix`). Every check is measured with four flags (`PauliFrame.fourFlagEight`);
with the block-restart protocol of `FTQCLean.FT.FlagShorEC` this gives fault-tolerant error
correction (ECRP and ECCP) for three faults (`GolayFlag.flagShorEC_isFTEC` in
`FTQCLean.FT.FlagGolayCircuits`), without hypotheses. This file holds the code and the finite
conditions on its codes.

Distinguishability uses the certificate `CodeConditionsThreeW` of
`FTQCLean.FT.FlagCodeCertificateThree`, as for the `[[31, 1, 7]]` color code
(`FTQCLean.FT.FlagColorCode31`): the code of a part is its syndrome (eleven bits) and its parity
(`GolayFlag.code`), and a part with trivial syndrome lies in the stabilizer unless its code is
`2 ^ 11` (`GolayFlag.mem_of_code_ne`). The lists of codes are kept as search trees.

## Main statements

* `PauliFrame.GolayFlag.numLogical`: the code encodes one logical qubit.
* `PauliFrame.GolayFlag.mem_of_code_ne`: the logical criterion.
* `PauliFrame.GolayFlag.codeConditions`: the finite conditions for three faults; their first
  part says that no logical operator has weight at most six.

Source: the quantum Golay code as in A. M. Steane, *Enlargement of Calderbank-Shor-Steane quantum
codes*, IEEE Trans. Inf. Theory 45, 2492 (1999); flag circuits after C. Chamberland,
M. E. Beverland, *Flag fault-tolerant error correction with arbitrary distance codes*,
Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

namespace GolayFlag

open Matrix FlagSchedule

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

/-! ### Products of matrices on bits -/

/-- `List.all` by the recursor, which the kernel evaluates faster. -/
private def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

private theorem of_allR {α : Type} {l : List α} {p : α → Bool} (h : allR l p = true) :
    ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (p a && allR l p) = true at h
    rw [Bool.and_eq_true] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    exacts [h.1, ih h.2 x hx]

/-- The number of set bits of `x` below `w`, by the recursor. -/
private def popR (x w : ℕ) : ℕ := Nat.rec 0 (fun k r => r + Nat.land 1 (Nat.shiftRight x k)) w

private theorem sum_testBit (x w : ℕ) :
    ∑ k : Fin w, (if x.testBit k then (1 : F2) else 0) = (popR x w : F2) := by
  induction w with
  | zero => simp [popR]
  | succ w ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    change _ = ((popR x w + (1 &&& x >>> w) : ℕ) : F2)
    rw [Nat.one_and_eq_mod_two, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ w) with h | h <;> simp [h]

/-- A product of matrices over `F2` from the bits of the rows of the first factor and of the
columns of the second, checked entry by entry. -/
private theorem mul_eq_of_bits {l m n : ℕ} {M : Matrix (Fin l) (Fin n) F2}
    {N : Matrix (Fin n) (Fin m) F2} {T : Matrix (Fin l) (Fin m) F2} (R C : List ℕ)
    (hM : allR (List.finRange l) (fun i => allR (List.finRange n) fun k =>
      decide (M i k = if (R.getD i 0).testBit k then 1 else 0)) = true)
    (hN : allR (List.finRange m) (fun j => allR (List.finRange n) fun k =>
      decide (N k j = if (C.getD j 0).testBit k then 1 else 0)) = true)
    (hT : allR (List.finRange l) (fun i => allR (List.finRange m) fun j =>
      decide (((popR (R.getD i 0 &&& C.getD j 0) n : ℕ) : F2) = T i j)) = true) :
    M * N = T := by
  ext i j
  have hT := of_decide_eq_true
    (of_allR (of_allR hT i (List.mem_finRange i)) j (List.mem_finRange j))
  rw [Matrix.mul_apply, ← hT, ← sum_testBit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [of_decide_eq_true (of_allR (of_allR hM i (List.mem_finRange i)) k (List.mem_finRange k)),
    of_decide_eq_true (of_allR (of_allR hN j (List.mem_finRange j)) k (List.mem_finRange k)),
    Nat.testBit_and]
  cases (R.getD i 0).testBit k <;> cases (C.getD j 0).testBit k <;> simp

/-- The check matrix: the eleven codewords of weight eight. -/
def checkMatrix : Matrix (Fin 11) (Fin 23) F2 := Matrix.of fun r i => if i ∈ supp r then 1 else 0

theorem checkMatrix_mul_transpose : checkMatrix * checkMatrixᵀ = 0 :=
  mul_eq_of_bits
    [5279, 10558, 21116, 42232, 84464, 168928, 337856, 675712, 1351424, 2702848,
    5405696]
    [5279, 10558, 21116, 42232, 84464, 168928, 337856, 675712, 1351424, 2702848,
    5405696]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

theorem checkMatrix_mul_rightInverse : checkMatrix * rightInverse = 1 :=
  mul_eq_of_bits
    [5279, 10558, 21116, 42232, 84464, 168928, 337856, 675712, 1351424, 2702848,
    5405696]
    [1, 3, 6, 12, 24, 49, 99, 199, 398, 797, 1594]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

/-! ### The code of a part: syndrome and parity -/

/-- The eleven checks and the all-ones row. -/
def rowK : Matrix (Fin 12) (Fin 23) F2 :=
  Matrix.of fun r i => if h : r.val < 11 then checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a part: its syndrome (eleven bits) and its parity (bit `11`), in binary. -/
def code (u : Fin 23 → F2) : ℕ := (SyndromePacking.bitmask 12).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 23 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 12).add_enc]
  rfl

theorem code_zero : code 0 = 0 := by
  have h := code_add 0 0
  rwa [add_zero, Nat.xor_self] at h

theorem rowK_mulVec_eq_zero {c : Fin 23 → F2} (hc : c ∈ css.C_X) : rowK *ᵥ c = 0 := by
  have hdual : c ∈ css.C_Z.dual := css.orth hc
  rw [show css.C_Z = LinearCode.ofGenerator checkMatrix from rfl, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at hdual
  have hone := one_mem_dual
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 11
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 2048 := by decide +kernel

/-- **The logical criterion**: a part with trivial syndrome lies in the stabilizer unless its
code is `2 ^ 11` (trivial syndrome, odd parity). -/
theorem mem_of_code_ne (u : Fin 23 → F2) (hu : u ∈ css.C_Z.dual) (hc : code u ≠ 2048) :
    u ∈ css.C_X := by
  rw [C_Z_dual_eq_sup_one, Submodule.mem_sup] at hu
  obtain ⟨c, hcX, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simpa using hcX
  · exfalso
    apply hc
    have h0 : code c = 0 := by
      rw [code, rowK_mulVec_eq_zero hcX]
      decide
    rw [one_smul, code_add, h0, code_one]
    rfl

theorem mem_x_of_code_ne (u : Fin 23 → F2)
    (hu : Symp.mk u 0 ∈ Symp.dual css.toStabCode.hat) (hc : code u ≠ 2048) :
    Symp.mk u 0 ∈ css.toStabCode.hat := by
  rw [CSSCode.mem_dual_hat_toStabCode, Symp.x_mk] at hu
  rw [CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  exact ⟨mem_of_code_ne u hu.1 hc, Submodule.zero_mem _⟩

theorem mem_z_of_code_ne (u : Fin 23 → F2)
    (hu : Symp.mk 0 u ∈ Symp.dual css.toStabCode.hat) (hc : code u ≠ 2048) :
    Symp.mk 0 u ∈ css.toStabCode.hat := by
  rw [CSSCode.mem_dual_hat_toStabCode, Symp.z_mk] at hu
  rw [CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hu' : u ∈ css.C_X.dual := hu.2
  exact mem_of_code_ne u hu' hc

/-! ### Codes of single qubits and of patterns -/

/-- The codes of the single qubits. -/
def colCode : Fin 23 → ℕ := ![2049, 2051, 2055, 2063, 2079, 2110, 2172, 2297, 2546, 3044, 4041,
  3986, 3877, 3658, 3220, 2344, 2640, 3232, 2368, 2688, 3328, 2560, 3072]

theorem code_single : ∀ i : Fin 23, code (Pi.single i 1) = colCode i := by
  intro i
  rw [code, Matrix.mulVec_single_one]
  revert i
  decide +kernel

/-- The code of the pattern with the binary digits of `n` on the qubits `pos`. -/
def patCode {w : ℕ} (pos : Fin w → Fin 23) (n : ℕ) : ℕ :=
  xorOver n (gt fun k => colCode (pos k)) w

theorem gt_code_single {w : ℕ} (pos : Fin w → Fin 23) :
    (gt fun k => code (Pi.single (pos k) 1)) = gt fun k => colCode (pos k) := by
  simp only [code_single]

theorem code_x_push {w : ℕ} (pos : Fin w → Fin 23) (v : Symp (Fin w) F2) :
    code (Symp.x (push pos v)) = patCode pos (encW (Symp.x v)) := by
  rw [x_push_eq_sum, code_sum_eq_xorOver code_add, gt_code_single, patCode]

theorem code_z_push {w : ℕ} (pos : Fin w → Fin 23) (v : Symp (Fin w) F2) :
    code (Symp.z (push pos v)) = patCode pos (encW (Symp.z v)) := by
  rw [z_push_eq_sum, code_sum_eq_xorOver code_add, gt_code_single, patCode]

/-! ### The lists of codes -/

set_option linter.longDeclaration false in
/-- The codes of the patterns on one check. -/
def faceTree : NatTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node
    (.node .leaf 0 .leaf) 2 .leaf) 4 (.node .leaf 5 .leaf)) 6 (.node (.node .leaf 8 .leaf) 10 (.node
    .leaf 11 .leaf))) 12 (.node (.node (.node .leaf 13 .leaf) 14 (.node .leaf 16 .leaf)) 18 (.node
    (.node .leaf 20 .leaf) 22 (.node .leaf 23 .leaf)))) 24 (.node (.node (.node (.node (.node .leaf
    26 .leaf) 27 .leaf) 28 (.node .leaf 29 .leaf)) 30 (.node (.node .leaf 33 .leaf) 35 (.node .leaf
    37 .leaf))) 41 (.node (.node (.node .leaf 45 .leaf) 47 (.node .leaf 49 .leaf)) 51 (.node (.node
    .leaf 52 .leaf) 53 (.node .leaf 54 .leaf))))) 55 (.node (.node (.node (.node (.node (.node .leaf
    57 .leaf) 58 .leaf) 60 (.node .leaf 61 .leaf)) 64 (.node (.node .leaf 66 .leaf) 74 (.node .leaf
    76 .leaf))) 80 (.node (.node (.node .leaf 82 .leaf) 90 (.node .leaf 91 .leaf)) 94 (.node (.node
    .leaf 95 .leaf) 99 (.node .leaf 103 .leaf)))) 104 (.node (.node (.node (.node .leaf 107 .leaf)
    108 (.node .leaf 109 .leaf)) 111 (.node (.node .leaf 115 .leaf) 116 (.node .leaf 120 .leaf)))
    123 (.node (.node (.node .leaf 128 .leaf) 129 (.node .leaf 131 .leaf)) 132 (.node (.node .leaf
    133 .leaf) 136 (.node .leaf 139 .leaf)))))) 148 (.node (.node (.node (.node (.node (.node (.node
    .leaf 149 .leaf) 152 .leaf) 160 (.node .leaf 164 .leaf)) 178 (.node (.node .leaf 180 .leaf) 183
    (.node .leaf 188 .leaf))) 191 (.node (.node (.node .leaf 199 .leaf) 207 (.node .leaf 208 .leaf))
    215 (.node (.node .leaf 216 .leaf) 218 (.node .leaf 219 .leaf)))) 223 (.node (.node (.node
    (.node (.node .leaf 224 .leaf) 226 .leaf) 228 (.node .leaf 230 .leaf)) 231 (.node (.node .leaf
    232 .leaf) 233 (.node .leaf 234 .leaf))) 236 (.node (.node (.node .leaf 238 .leaf) 240 (.node
    .leaf 242 .leaf)) 244 (.node (.node .leaf 246 .leaf) 248 (.node .leaf 250 .leaf))))) 251 (.node
    (.node (.node (.node (.node (.node .leaf 252 .leaf) 254 .leaf) 256 (.node .leaf 259 .leaf)) 262
    (.node (.node .leaf 264 .leaf) 267 (.node .leaf 272 .leaf))) 278 (.node (.node (.node .leaf 279
    .leaf) 291 (.node .leaf 292 .leaf)) 295 (.node (.node .leaf 298 .leaf) 305 (.node .leaf 308
    .leaf)))) 311 (.node (.node (.node (.node .leaf 316 .leaf) 319 (.node .leaf 324 .leaf)) 329
    (.node (.node .leaf 331 .leaf) 332 (.node .leaf 336 .leaf))) 339 (.node (.node (.node .leaf 340
    .leaf) 344 (.node .leaf 347 .leaf)) 356 (.node (.node .leaf 357 .leaf) 360 (.node .leaf 367
    .leaf))))))) 373 (.node (.node (.node (.node (.node (.node (.node (.node .leaf 376 .leaf) 383
    .leaf) 387 (.node .leaf 392 .leaf)) 398 (.node (.node .leaf 403 .leaf) 404 (.node .leaf 416
    .leaf))) 418 (.node (.node (.node .leaf 431 .leaf) 434 (.node .leaf 436 .leaf)) 439 (.node
    (.node .leaf 441 .leaf) 447 (.node .leaf 448 .leaf)))) 449 (.node (.node (.node (.node (.node
    .leaf 452 .leaf) 456 .leaf) 460 (.node .leaf 463 .leaf)) 464 (.node (.node .leaf 465 .leaf) 467
    (.node .leaf 468 .leaf))) 472 (.node (.node (.node .leaf 476 .leaf) 480 (.node .leaf 481 .leaf))
    484 (.node (.node .leaf 485 .leaf) 489 (.node .leaf 492 .leaf))))) 493 (.node (.node (.node
    (.node (.node (.node .leaf 495 .leaf) 496 .leaf) 497 (.node .leaf 501 .leaf)) 505 (.node (.node
    .leaf 507 .leaf) 509 (.node .leaf 518 .leaf))) 523 (.node (.node (.node .leaf 525 .leaf) 529
    (.node .leaf 531 .leaf)) 534 (.node (.node .leaf 539 .leaf) 544 (.node .leaf 545 .leaf)))) 546
    (.node (.node (.node (.node .leaf 549 .leaf) 556 (.node .leaf 562 .leaf)) 569 (.node (.node
    .leaf 584 .leaf) 585 (.node .leaf 586 .leaf))) 589 (.node (.node (.node .leaf 591 .leaf) 596
    (.node .leaf 598 .leaf)) 605 (.node (.node .leaf 610 .leaf) 617 (.node .leaf 622 .leaf)))))) 633
    (.node (.node (.node (.node (.node (.node (.node .leaf 635 .leaf) 638 .leaf) 645 (.node .leaf
    648 .leaf)) 654 (.node (.node .leaf 658 .leaf) 659 (.node .leaf 663 .leaf))) 670 (.node (.node
    (.node .leaf 673 .leaf) 676 (.node .leaf 678 .leaf)) 681 (.node (.node .leaf 689 .leaf) 713
    (.node .leaf 714 .leaf)))) 716 (.node (.node (.node (.node (.node .leaf 721 .leaf) 734 .leaf)
    746 (.node .leaf 747 .leaf)) 762 (.node (.node .leaf 765 .leaf) 767 (.node .leaf 768 .leaf)))
    774 (.node (.node (.node .leaf 784 .leaf) 785 (.node .leaf 797 .leaf)) 805 (.node (.node .leaf
    807 .leaf) 809 (.node .leaf 810 .leaf))))) 818 (.node (.node (.node (.node (.node (.node .leaf
    834 .leaf) 836 .leaf) 838 (.node .leaf 842 .leaf)) 861 (.node (.node .leaf 863 .leaf) 869 (.node
    .leaf 873 .leaf))) 882 (.node (.node (.node .leaf 894 .leaf) 896 (.node .leaf 899 .leaf)) 901
    (.node (.node .leaf 904 .leaf) 912 (.node .leaf 914 .leaf)))) 917 (.node (.node (.node (.node
    .leaf 920 .leaf) 929 (.node .leaf 930 .leaf)) 934 (.node (.node .leaf 937 .leaf) 943 (.node
    .leaf 945 .leaf))) 953 (.node (.node (.node .leaf 961 .leaf) 962 (.node .leaf 967 .leaf)) 969
    (.node (.node .leaf 970 .leaf) 978 (.node .leaf 986 .leaf)))))))) 990 (.node (.node (.node
    (.node (.node (.node (.node (.node (.node .leaf 992 .leaf) 995 .leaf) 1002 (.node .leaf 1003
    .leaf)) 1011 (.node (.node .leaf 1019 .leaf) 1021 (.node .leaf 1026 .leaf))) 1030 (.node (.node
    (.node .leaf 1038 .leaf) 1041 (.node .leaf 1047 .leaf)) 1049 (.node (.node .leaf 1050 .leaf)
    1051 (.node .leaf 1054 .leaf)))) 1056 (.node (.node (.node (.node (.node .leaf 1062 .leaf) 1064
    .leaf) 1069 (.node .leaf 1071 .leaf)) 1078 (.node (.node .leaf 1088 .leaf) 1089 (.node .leaf
    1090 .leaf))) 1092 (.node (.node (.node .leaf 1093 .leaf) 1098 (.node .leaf 1100 .leaf)) 1113
    (.node (.node .leaf 1133 .leaf) 1139 (.node .leaf 1142 .leaf))))) 1149 (.node (.node (.node
    (.node (.node (.node .leaf 1155 .leaf) 1163 .leaf) 1169 (.node .leaf 1170 .leaf)) 1171 (.node
    (.node .leaf 1178 .leaf) 1179 (.node .leaf 1182 .leaf))) 1183 (.node (.node (.node .leaf 1186
    .leaf) 1189 (.node .leaf 1190 .leaf)) 1192 (.node (.node .leaf 1193 .leaf) 1194 (.node .leaf
    1196 .leaf)))) 1197 (.node (.node (.node (.node .leaf 1202 .leaf) 1210 (.node .leaf 1217 .leaf))
    1220 (.node (.node .leaf 1225 .leaf) 1226 (.node .leaf 1233 .leaf))) 1241 (.node (.node (.node
    .leaf 1244 .leaf) 1248 (.node .leaf 1256 .leaf)) 1264 (.node (.node .leaf 1266 .leaf) 1270
    (.node .leaf 1271 .leaf)))))) 1272 (.node (.node (.node (.node (.node (.node (.node .leaf 1277
    .leaf) 1285 .leaf) 1289 (.node .leaf 1293 .leaf)) 1296 (.node (.node .leaf 1297 .leaf) 1298
    (.node .leaf 1305 .leaf))) 1308 (.node (.node (.node .leaf 1316 .leaf) 1317 (.node .leaf 1318
    .leaf)) 1323 (.node (.node .leaf 1326 .leaf) 1341 (.node .leaf 1346 .leaf)))) 1351 (.node (.node
    (.node (.node (.node .leaf 1353 .leaf) 1359 .leaf) 1362 (.node .leaf 1382 .leaf)) 1397 (.node
    (.node .leaf 1405 .leaf) 1406 (.node .leaf 1408 .leaf))) 1416 (.node (.node (.node .leaf 1426
    .leaf) 1428 (.node .leaf 1429 .leaf)) 1433 (.node (.node .leaf 1441 .leaf) 1443 (.node .leaf
    1445 .leaf))))) 1454 (.node (.node (.node (.node (.node (.node .leaf 1474 .leaf) 1481 .leaf)
    1482 (.node .leaf 1495 .leaf)) 1507 (.node (.node .leaf 1525 .leaf) 1534 (.node .leaf 1537
    .leaf))) 1539 (.node (.node (.node .leaf 1543 .leaf) 1544 (.node .leaf 1548 .leaf)) 1549 (.node
    (.node .leaf 1551 .leaf) 1552 (.node .leaf 1556 .leaf)))) 1559 (.node (.node (.node (.node .leaf
    1568 .leaf) 1570 (.node .leaf 1574 .leaf)) 1590 (.node (.node .leaf 1595 .leaf) 1598 (.node
    .leaf 1601 .leaf))) 1605 (.node (.node (.node .leaf 1609 .leaf) 1613 (.node .leaf 1615 .leaf))
    1617 (.node (.node .leaf 1618 .leaf) 1619 (.node .leaf 1620 .leaf))))))) 1621 (.node (.node
    (.node (.node (.node (.node (.node (.node .leaf 1622 .leaf) 1625 .leaf) 1629 (.node .leaf 1632
    .leaf)) 1636 (.node (.node .leaf 1637 .leaf) 1640 (.node .leaf 1644 .leaf))) 1648 (.node (.node
    (.node .leaf 1652 .leaf) 1656 (.node .leaf 1659 .leaf)) 1660 (.node (.node .leaf 1666 .leaf)
    1668 (.node .leaf 1670 .leaf)))) 1672 (.node (.node (.node (.node (.node .leaf 1673 .leaf) 1676
    .leaf) 1682 (.node .leaf 1685 .leaf)) 1699 (.node (.node .leaf 1703 .leaf) 1715 (.node .leaf
    1722 .leaf))) 1726 (.node (.node (.node .leaf 1727 .leaf) 1728 (.node .leaf 1732 .leaf)) 1738
    (.node (.node .leaf 1744 .leaf) 1746 (.node .leaf 1751 .leaf))))) 1761 (.node (.node (.node
    (.node (.node (.node .leaf 1764 .leaf) 1765 .leaf) 1777 (.node .leaf 1793 .leaf)) 1795 (.node
    (.node .leaf 1796 .leaf) 1798 (.node .leaf 1799 .leaf))) 1800 (.node (.node (.node .leaf 1802
    .leaf) 1803 (.node .leaf 1809 .leaf)) 1811 (.node (.node .leaf 1819 .leaf) 1823 (.node .leaf
    1824 .leaf)))) 1826 (.node (.node (.node (.node .leaf 1828 .leaf) 1830 (.node .leaf 1832 .leaf))
    1833 (.node (.node .leaf 1834 .leaf) 1835 (.node .leaf 1836 .leaf))) 1838 (.node (.node (.node
    .leaf 1840 .leaf) 1842 (.node .leaf 1844 .leaf)) 1846 (.node (.node .leaf 1848 .leaf) 1850
    (.node .leaf 1852 .leaf)))))) 1853 (.node (.node (.node (.node (.node (.node (.node .leaf 1854
    .leaf) 1857 .leaf) 1859 (.node .leaf 1860 .leaf)) 1865 (.node (.node .leaf 1866 .leaf) 1873
    (.node .leaf 1875 .leaf))) 1881 (.node (.node (.node .leaf 1887 .leaf) 1888 (.node .leaf 1890
    .leaf)) 1896 (.node (.node .leaf 1899 .leaf) 1904 (.node .leaf 1906 .leaf)))) 1912 (.node (.node
    (.node (.node (.node .leaf 1921 .leaf) 1922 .leaf) 1923 (.node .leaf 1924 .leaf)) 1925 (.node
    (.node .leaf 1929 .leaf) 1933 (.node .leaf 1935 .leaf))) 1937 (.node (.node (.node .leaf 1940
    .leaf) 1941 (.node .leaf 1945 .leaf)) 1949 (.node (.node .leaf 1950 .leaf) 1952 (.node .leaf
    1956 .leaf))))) 1957 (.node (.node (.node (.node (.node (.node .leaf 1960 .leaf) 1964 .leaf)
    1968 (.node .leaf 1972 .leaf)) 1973 (.node (.node .leaf 1976 .leaf) 1980 (.node .leaf 1984
    .leaf))) 1985 (.node (.node (.node .leaf 1986 .leaf) 1988 (.node .leaf 1990 .leaf)) 1992 (.node
    (.node .leaf 1994 .leaf) 1996 (.node .leaf 1998 .leaf)))) 1999 (.node (.node (.node (.node .leaf
    2000 .leaf) 2002 (.node .leaf 2004 .leaf)) 2006 (.node (.node .leaf 2008 .leaf) 2010 (.node
    .leaf 2012 .leaf))) 2014 (.node (.node (.node .leaf 2023 .leaf) 2030 (.node .leaf 2039 .leaf))
    2049 (.node (.node .leaf 2051 .leaf) 2053 (.node .leaf 2055 .leaf))))))))) 2057 (.node (.node
    (.node (.node (.node (.node (.node (.node (.node (.node .leaf 2059 .leaf) 2061 .leaf) 2063
    (.node .leaf 2065 .leaf)) 2067 (.node (.node .leaf 2069 .leaf) 2071 (.node .leaf 2073 .leaf)))
    2075 (.node (.node (.node .leaf 2077 .leaf) 2079 (.node .leaf 2082 .leaf)) 2083 (.node (.node
    .leaf 2086 .leaf) 2090 (.node .leaf 2094 .leaf)))) 2098 (.node (.node (.node (.node (.node .leaf
    2102 .leaf) 2106 .leaf) 2110 (.node .leaf 2117 .leaf)) 2118 (.node (.node .leaf 2123 .leaf) 2125
    (.node .leaf 2133 .leaf))) 2141 (.node (.node (.node .leaf 2145 .leaf) 2148 (.node .leaf 2156
    .leaf)) 2161 (.node (.node .leaf 2164 .leaf) 2172 (.node .leaf 2186 .leaf))))) 2189 (.node
    (.node (.node (.node (.node (.node .leaf 2198 .leaf) 2202 .leaf) 2210 (.node .leaf 2214 .leaf))
    2219 (.node (.node .leaf 2233 .leaf) 2235 (.node .leaf 2243 .leaf))) 2248 (.node (.node (.node
    .leaf 2253 .leaf) 2254 (.node .leaf 2262 .leaf)) 2264 (.node (.node .leaf 2273 .leaf) 2274
    (.node .leaf 2275 .leaf)))) 2276 (.node (.node (.node (.node .leaf 2277 .leaf) 2279 (.node .leaf
    2281 .leaf)) 2283 (.node (.node .leaf 2285 .leaf) 2287 (.node .leaf 2289 .leaf))) 2291 (.node
    (.node (.node .leaf 2292 .leaf) 2293 (.node .leaf 2295 .leaf)) 2297 (.node (.node .leaf 2299
    .leaf) 2301 (.node .leaf 2303 .leaf)))))) 2313 (.node (.node (.node (.node (.node (.node (.node
    .leaf 2324 .leaf) 2329 .leaf) 2331 (.node .leaf 2334 .leaf)) 2344 (.node (.node .leaf 2349
    .leaf) 2357 (.node .leaf 2360 .leaf))) 2368 (.node (.node (.node .leaf 2373 .leaf) 2379 (.node
    .leaf 2381 .leaf)) 2390 (.node (.node .leaf 2395 .leaf) 2410 (.node .leaf 2419 .leaf)))) 2422
    (.node (.node (.node (.node (.node .leaf 2423 .leaf) 2426 .leaf) 2438 (.node .leaf 2444 .leaf))
    2449 (.node (.node .leaf 2458 .leaf) 2460 (.node .leaf 2461 .leaf))) 2463 (.node (.node (.node
    .leaf 2473 .leaf) 2476 (.node .leaf 2477 .leaf)) 2480 (.node (.node .leaf 2482 .leaf) 2493
    (.node .leaf 2497 .leaf))))) 2499 (.node (.node (.node (.node (.node (.node .leaf 2500 .leaf)
    2501 .leaf) 2502 (.node .leaf 2503 .leaf)) 2504 (.node (.node .leaf 2507 .leaf) 2510 (.node
    .leaf 2511 .leaf))) 2515 (.node (.node (.node .leaf 2519 .leaf) 2523 (.node .leaf 2525 .leaf))
    2526 (.node (.node .leaf 2527 .leaf) 2530 (.node .leaf 2534 .leaf)))) 2537 (.node (.node (.node
    (.node .leaf 2538 .leaf) 2542 (.node .leaf 2543 .leaf)) 2546 (.node (.node .leaf 2550 .leaf)
    2551 (.node .leaf 2554 .leaf))) 2558 (.node (.node (.node .leaf 2559 .leaf) 2560 (.node .leaf
    2571 .leaf)) 2578 (.node (.node .leaf 2600 .leaf) 2611 (.node .leaf 2613 .leaf))))))) 2615
    (.node (.node (.node (.node (.node (.node (.node (.node .leaf 2620 .leaf) 2640 .leaf) 2651
    (.node .leaf 2653 .leaf)) 2663 (.node (.node .leaf 2666 .leaf) 2668 (.node .leaf 2673 .leaf)))
    2679 (.node (.node (.node .leaf 2688 .leaf) 2699 (.node .leaf 2711 .leaf)) 2715 (.node (.node
    .leaf 2733 .leaf) 2735 (.node .leaf 2736 .leaf)))) 2740 (.node (.node (.node (.node (.node .leaf
    2742 .leaf) 2743 .leaf) 2748 (.node .leaf 2752 .leaf)) 2768 (.node (.node .leaf 2773 .leaf) 2776
    (.node .leaf 2779 .leaf))) 2786 (.node (.node (.node .leaf 2791 .leaf) 2796 (.node .leaf 2799
    .leaf)) 2802 (.node (.node .leaf 2804 .leaf) 2819 (.node .leaf 2824 .leaf))))) 2829 (.node
    (.node (.node (.node (.node (.node .leaf 2841 .leaf) 2851 .leaf) 2868 (.node .leaf 2872 .leaf))
    2875 (.node (.node .leaf 2878 .leaf) 2879 (.node .leaf 2899 .leaf))) 2902 (.node (.node (.node
    .leaf 2904 .leaf) 2907 (.node .leaf 2912 .leaf)) 2913 (.node (.node .leaf 2916 .leaf) 2917
    (.node .leaf 2924 .leaf)))) 2927 (.node (.node (.node (.node .leaf 2938 .leaf) 2940 (.node .leaf
    2947 .leaf)) 2951 (.node (.node .leaf 2952 .leaf) 2953 (.node .leaf 2955 .leaf))) 2956 (.node
    (.node (.node .leaf 2959 .leaf) 2960 (.node .leaf 2967 .leaf)) 2972 (.node (.node .leaf 2975
    .leaf) 2980 (.node .leaf 2982 .leaf)))))) 2990 (.node (.node (.node (.node (.node (.node (.node
    .leaf 2996 .leaf) 2998 .leaf) 3002 (.node .leaf 3003 .leaf)) 3005 (.node (.node .leaf 3006
    .leaf) 3007 (.node .leaf 3013 .leaf))) 3019 (.node (.node (.node .leaf 3021 .leaf) 3024 (.node
    .leaf 3026 .leaf)) 3027 (.node (.node .leaf 3029 .leaf) 3031 (.node .leaf 3032 .leaf)))) 3037
    (.node (.node (.node (.node (.node .leaf 3038 .leaf) 3041 .leaf) 3044 (.node .leaf 3049 .leaf))
    3052 (.node (.node .leaf 3055 .leaf) 3060 (.node .leaf 3065 .leaf))) 3068 (.node (.node (.node
    .leaf 3071 .leaf) 3072 (.node .leaf 3089 .leaf)) 3095 (.node (.node .leaf 3107 .leaf) 3109
    (.node .leaf 3120 .leaf))))) 3124 (.node (.node (.node (.node (.node (.node .leaf 3128 .leaf)
    3148 .leaf) 3153 (.node .leaf 3155 .leaf)) 3163 (.node (.node .leaf 3164 .leaf) 3174 (.node
    .leaf 3175 .leaf))) 3179 (.node (.node (.node .leaf 3183 .leaf) 3186 (.node .leaf 3192 .leaf))
    3194 (.node (.node .leaf 3203 .leaf) 3204 (.node .leaf 3212 .leaf)))) 3215 (.node (.node (.node
    (.node .leaf 3220 .leaf) 3228 (.node .leaf 3232 .leaf)) 3237 (.node (.node .leaf 3245 .leaf)
    3253 (.node .leaf 3255 .leaf))) 3259 (.node (.node (.node .leaf 3261 .leaf) 3270 (.node .leaf
    3278 .leaf)) 3279 (.node (.node .leaf 3284 .leaf) 3286 (.node .leaf 3288 .leaf)))))))) 3289
    (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 3294 .leaf) 3296 .leaf)
    3298 (.node .leaf 3299 .leaf)) 3303 (.node (.node .leaf 3308 .leaf) 3310 (.node .leaf 3311
    .leaf))) 3319 (.node (.node (.node .leaf 3323 .leaf) 3327 (.node .leaf 3328 .leaf)) 3333 (.node
    (.node .leaf 3351 .leaf) 3354 (.node .leaf 3363 .leaf)))) 3374 (.node (.node (.node (.node
    (.node .leaf 3379 .leaf) 3380 .leaf) 3382 (.node .leaf 3387 .leaf)) 3404 (.node (.node .leaf
    3415 .leaf) 3416 (.node .leaf 3418 .leaf))) 3419 (.node (.node (.node .leaf 3422 .leaf) 3424
    (.node .leaf 3432 .leaf)) 3436 (.node (.node .leaf 3437 .leaf) 3439 (.node .leaf 3441 .leaf)))))
    3448 (.node (.node (.node (.node (.node (.node .leaf 3449 .leaf) 3457 .leaf) 3459 (.node .leaf
    3460 .leaf)) 3476 (.node (.node .leaf 3487 .leaf) 3488 (.node .leaf 3499 .leaf))) 3504 (.node
    (.node (.node .leaf 3506 .leaf) 3510 (.node .leaf 3511 .leaf)) 3518 (.node (.node .leaf 3524
    .leaf) 3535 (.node .leaf 3538 .leaf)))) 3544 (.node (.node (.node (.node .leaf 3546 .leaf) 3549
    (.node .leaf 3551 .leaf)) 3557 (.node (.node .leaf 3560 .leaf) 3561 (.node .leaf 3563 .leaf)))
    3564 (.node (.node (.node .leaf 3568 .leaf) 3572 (.node .leaf 3579 .leaf)) 3580 (.node (.node
    .leaf 3590 .leaf) 3592 (.node .leaf 3601 .leaf)))))) 3608 (.node (.node (.node (.node (.node
    (.node (.node .leaf 3610 .leaf) 3612 .leaf) 3621 (.node .leaf 3622 .leaf)) 3625 (.node (.node
    .leaf 3629 .leaf) 3630 (.node .leaf 3634 .leaf))) 3635 (.node (.node (.node .leaf 3641 .leaf)
    3645 (.node .leaf 3649 .leaf)) 3650 (.node (.node .leaf 3654 .leaf) 3655 (.node .leaf 3658
    .leaf)))) 3662 (.node (.node (.node (.node (.node .leaf 3666 .leaf) 3670 .leaf) 3674 (.node
    .leaf 3677 .leaf)) 3678 (.node (.node .leaf 3683 .leaf) 3687 (.node .leaf 3689 .leaf))) 3691
    (.node (.node (.node .leaf 3692 .leaf) 3695 (.node .leaf 3696 .leaf)) 3697 (.node (.node .leaf
    3699 .leaf) 3702 (.node .leaf 3703 .leaf))))) 3707 (.node (.node (.node (.node (.node (.node
    .leaf 3709 .leaf) 3710 .leaf) 3711 (.node .leaf 3714 .leaf)) 3717 (.node (.node .leaf 3725
    .leaf) 3729 (.node .leaf 3730 .leaf))) 3737 (.node (.node (.node .leaf 3738 .leaf) 3741 (.node
    .leaf 3750 .leaf)) 3755 (.node (.node .leaf 3756 .leaf) 3757 (.node .leaf 3761 .leaf)))) 3766
    (.node (.node (.node (.node .leaf 3768 .leaf) 3772 (.node .leaf 3777 .leaf)) 3778 (.node (.node
    .leaf 3785 .leaf) 3786 (.node .leaf 3791 .leaf))) 3801 (.node (.node (.node .leaf 3803 .leaf)
    3806 (.node .leaf 3807 .leaf)) 3817 (.node (.node .leaf 3818 .leaf) 3821 (.node .leaf 3822
    .leaf))))))) 3828 (.node (.node (.node (.node (.node (.node (.node (.node .leaf 3829 .leaf) 3830
    .leaf) 3832 (.node .leaf 3834 .leaf)) 3837 (.node (.node .leaf 3838 .leaf) 3844 (.node .leaf
    3846 .leaf))) 3852 (.node (.node (.node .leaf 3854 .leaf) 3857 (.node .leaf 3858 .leaf)) 3859
    (.node (.node .leaf 3860 .leaf) 3862 (.node .leaf 3863 .leaf)))) 3865 (.node (.node (.node
    (.node (.node .leaf 3868 .leaf) 3870 .leaf) 3872 (.node .leaf 3873 .leaf)) 3875 (.node (.node
    .leaf 3877 .leaf) 3879 (.node .leaf 3881 .leaf))) 3883 (.node (.node (.node .leaf 3885 .leaf)
    3886 (.node .leaf 3887 .leaf)) 3889 (.node (.node .leaf 3890 .leaf) 3891 (.node .leaf 3893
    .leaf))))) 3894 (.node (.node (.node (.node (.node (.node .leaf 3895 .leaf) 3896 .leaf) 3897
    (.node .leaf 3899 .leaf)) 3901 (.node (.node .leaf 3903 .leaf) 3905 (.node .leaf 3906 .leaf)))
    3910 (.node (.node (.node .leaf 3912 .leaf) 3913 (.node .leaf 3914 .leaf)) 3916 (.node (.node
    .leaf 3917 .leaf) 3918 (.node .leaf 3925 .leaf)))) 3926 (.node (.node (.node (.node .leaf 3932
    .leaf) 3933 (.node .leaf 3934 .leaf)) 3943 (.node (.node .leaf 3945 .leaf) 3949 (.node .leaf
    3951 .leaf))) 3956 (.node (.node (.node .leaf 3957 .leaf) 3958 (.node .leaf 3959 .leaf)) 3962
    (.node (.node .leaf 3963 .leaf) 3965 (.node .leaf 3966 .leaf)))))) 3967 (.node (.node (.node
    (.node (.node (.node (.node .leaf 3970 .leaf) 3973 .leaf) 3974 (.node .leaf 3977 .leaf)) 3978
    (.node (.node .leaf 3979 .leaf) 3982 (.node .leaf 3986 .leaf))) 3990 (.node (.node (.node .leaf
    3991 .leaf) 3993 (.node .leaf 3994 .leaf)) 3995 (.node (.node .leaf 3998 .leaf) 4000 (.node
    .leaf 4001 .leaf)))) 4003 (.node (.node (.node (.node (.node .leaf 4004 .leaf) 4005 .leaf) 4006
    (.node .leaf 4007 .leaf)) 4010 (.node (.node .leaf 4011 .leaf) 4014 (.node .leaf 4015 .leaf)))
    4017 (.node (.node (.node .leaf 4019 .leaf) 4023 (.node .leaf 4026 .leaf)) 4027 (.node (.node
    .leaf 4029 .leaf) 4031 (.node .leaf 4033 .leaf))))) 4034 (.node (.node (.node (.node (.node
    (.node .leaf 4035 .leaf) 4036 .leaf) 4037 (.node .leaf 4039 .leaf)) 4041 (.node (.node .leaf
    4043 .leaf) 4044 (.node .leaf 4045 .leaf))) 4047 (.node (.node (.node .leaf 4048 .leaf) 4049
    (.node .leaf 4050 .leaf)) 4051 (.node (.node .leaf 4053 .leaf) 4055 (.node .leaf 4057 .leaf))))
    4059 (.node (.node (.node (.node .leaf 4061 .leaf) 4062 (.node .leaf 4063 .leaf)) 4066 (.node
    (.node .leaf 4070 .leaf) 4072 (.node .leaf 4074 .leaf))) 4081 (.node (.node (.node .leaf 4083
    .leaf) 4085 (.node .leaf 4088 .leaf)) 4090 (.node (.node .leaf 4093 .leaf) 4094 (.node .leaf
    4095 .leaf))))))))))

/-- The codes of the patterns on one check, as a list. -/
def faceCodes : List ℕ := faceTree.toList

/-- The codes of the sums of two flagged patterns of one fault of the same event. -/
def oneTree : NatTree :=
  (.node (.node (.node (.node (.node (.node .leaf 0 .leaf) 16 .leaf) 33
    (.node (.node .leaf 66 .leaf) 91 .leaf)) 128 (.node (.node (.node .leaf 133 .leaf) 183 .leaf)
    236 (.node (.node .leaf 256 .leaf) 267 .leaf))) 367 (.node (.node (.node (.node .leaf 472 .leaf)
    534 .leaf) 734 (.node (.node .leaf 784 .leaf) 945 .leaf)) 1069 (.node (.node (.node .leaf 1088
    .leaf) 1416 .leaf) 1568 (.node (.node .leaf 1732 .leaf) 1890 .leaf)))) 2049 (.node (.node (.node
    (.node (.node .leaf 2051 .leaf) 2055 .leaf) 2063 (.node (.node .leaf 2079 .leaf) 2110 .leaf))
    2172 (.node (.node (.node .leaf 2297 .leaf) 2344 .leaf) 2368 (.node (.node .leaf 2546 .leaf)
    2560 .leaf))) 2640 (.node (.node (.node (.node .leaf 2688 .leaf) 3044 .leaf) 3072 (.node (.node
    .leaf 3220 .leaf) 3232 .leaf)) 3328 (.node (.node (.node .leaf 3658 .leaf) 3877 .leaf) 3986
    (.node .leaf 4041 .leaf)))))

/-- The codes of the sums of two flagged patterns of one fault of the same event, as a list. -/
def oneCodes : List ℕ := oneTree.toList

/-- The codes of the sums of a flagged pattern of one fault and one of at most two faults of the
same event. -/
def twoTree : NatTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 0
    .leaf) 2 .leaf) 4 (.node (.node .leaf 6 .leaf) 8 .leaf)) 12 (.node (.node (.node .leaf 14 .leaf)
    16 .leaf) 24 (.node .leaf 28 .leaf))) 30 (.node (.node (.node (.node .leaf 33 .leaf) 49 .leaf)
    52 (.node .leaf 57 .leaf)) 61 (.node (.node (.node .leaf 66 .leaf) 80 .leaf) 91 (.node .leaf 99
    .leaf)))) 104 (.node (.node (.node (.node (.node .leaf 115 .leaf) 123 .leaf) 128 (.node (.node
    .leaf 133 .leaf) 148 .leaf)) 160 (.node (.node (.node .leaf 178 .leaf) 183 .leaf) 199 (.node
    .leaf 208 .leaf))) 218 (.node (.node (.node (.node .leaf 230 .leaf) 236 .leaf) 246 (.node .leaf
    248 .leaf)) 250 (.node (.node (.node .leaf 254 .leaf) 256 .leaf) 267 (.node .leaf 278 .leaf)))))
    295 (.node (.node (.node (.node (.node (.node .leaf 311 .leaf) 316 .leaf) 340 (.node (.node
    .leaf 356 .leaf) 367 .leaf)) 387 (.node (.node (.node .leaf 398 .leaf) 404 .leaf) 416 (.node
    .leaf 436 .leaf))) 441 (.node (.node (.node (.node .leaf 460 .leaf) 465 .leaf) 472 (.node .leaf
    484 .leaf)) 493 (.node (.node (.node .leaf 497 .leaf) 501 .leaf) 509 (.node .leaf 534 .leaf))))
    549 (.node (.node (.node (.node (.node .leaf 556 .leaf) 586 .leaf) 591 (.node .leaf 622 .leaf))
    633 (.node (.node (.node .leaf 658 .leaf) 676 .leaf) 681 (.node .leaf 713 .leaf))) 716 (.node
    (.node (.node (.node .leaf 734 .leaf) 746 .leaf) 774 (.node .leaf 784 .leaf)) 797 (.node (.node
    (.node .leaf 805 .leaf) 818 .leaf) 842 (.node .leaf 861 .leaf)))))) 873 (.node (.node (.node
    (.node (.node (.node (.node .leaf 882 .leaf) 901 .leaf) 914 (.node (.node .leaf 920 .leaf) 930
    .leaf)) 945 (.node (.node (.node .leaf 969 .leaf) 986 .leaf) 995 (.node .leaf 1003 .leaf))) 1019
    (.node (.node (.node (.node .leaf 1050 .leaf) 1064 .leaf) 1069 (.node .leaf 1088 .leaf)) 1098
    (.node (.node (.node .leaf 1113 .leaf) 1133 .leaf) 1142 (.node .leaf 1163 .leaf)))) 1171 (.node
    (.node (.node (.node (.node .leaf 1179 .leaf) 1182 .leaf) 1194 (.node .leaf 1217 .leaf)) 1226
    (.node (.node (.node .leaf 1244 .leaf) 1256 .leaf) 1266 (.node .leaf 1298 .leaf))) 1317 (.node
    (.node (.node (.node .leaf 1353 .leaf) 1362 .leaf) 1382 (.node .leaf 1397 .leaf)) 1416 (.node
    (.node (.node .leaf 1426 .leaf) 1433 .leaf) 1445 (.node .leaf 1454 .leaf))))) 1474 (.node (.node
    (.node (.node (.node (.node .leaf 1481 .leaf) 1549 .leaf) 1556 (.node (.node .leaf 1568 .leaf)
    1590 .leaf)) 1595 (.node (.node (.node .leaf 1605 .leaf) 1609 .leaf) 1613 (.node .leaf 1621
    .leaf))) 1632 (.node (.node (.node (.node .leaf 1637 .leaf) 1652 .leaf) 1673 (.node .leaf 1715
    .leaf)) 1722 (.node (.node (.node .leaf 1732 .leaf) 1746 .leaf) 1751 (.node .leaf 1761 .leaf))))
    1764 (.node (.node (.node (.node (.node .leaf 1802 .leaf) 1819 .leaf) 1826 (.node .leaf 1828
    .leaf)) 1830 (.node (.node (.node .leaf 1834 .leaf) 1840 .leaf) 1850 (.node .leaf 1860 .leaf)))
    1881 (.node (.node (.node (.node .leaf 1890 .leaf) 1899 .leaf) 1904 (.node .leaf 1933 .leaf))
    1937 (.node (.node (.node .leaf 1941 .leaf) 1949 .leaf) 1964 (.node .leaf 1973 .leaf))))))) 1976
    (.node (.node (.node (.node (.node (.node (.node (.node .leaf 1990 .leaf) 1992 .leaf) 1994
    (.node (.node .leaf 1998 .leaf) 2006 .leaf)) 2012 (.node (.node (.node .leaf 2030 .leaf) 2039
    .leaf) 2049 (.node .leaf 2051 .leaf))) 2055 (.node (.node (.node (.node .leaf 2063 .leaf) 2065
    .leaf) 2067 (.node .leaf 2069 .leaf)) 2071 (.node (.node (.node .leaf 2079 .leaf) 2082 .leaf)
    2086 (.node .leaf 2090 .leaf)))) 2094 (.node (.node (.node (.node (.node .leaf 2110 .leaf) 2117
    .leaf) 2125 (.node .leaf 2133 .leaf)) 2141 (.node (.node (.node .leaf 2172 .leaf) 2186 .leaf)
    2202 (.node .leaf 2210 .leaf))) 2219 (.node (.node (.node (.node .leaf 2235 .leaf) 2275 .leaf)
    2281 (.node .leaf 2283 .leaf)) 2285 (.node (.node (.node .leaf 2287 .leaf) 2291 .leaf) 2292
    (.node .leaf 2297 .leaf))))) 2324 (.node (.node (.node (.node (.node (.node .leaf 2344 .leaf)
    2357 .leaf) 2368 (.node (.node .leaf 2373 .leaf) 2390 .leaf)) 2423 (.node (.node (.node .leaf
    2463 .leaf) 2473 .leaf) 2477 (.node .leaf 2482 .leaf))) 2503 (.node (.node (.node (.node .leaf
    2515 .leaf) 2519 .leaf) 2523 (.node .leaf 2527 .leaf)) 2534 (.node (.node (.node .leaf 2537
    .leaf) 2546 .leaf) 2551 (.node .leaf 2560 .leaf)))) 2600 (.node (.node (.node (.node (.node
    .leaf 2640 .leaf) 2663 .leaf) 2666 (.node .leaf 2688 .leaf)) 2699 (.node (.node (.node .leaf
    2733 .leaf) 2740 .leaf) 2768 (.node .leaf 2779 .leaf))) 2786 (.node (.node (.node (.node .leaf
    2799 .leaf) 2878 .leaf) 2879 (.node .leaf 2899 .leaf)) 2907 (.node (.node (.node .leaf 2916
    .leaf) 2917 .leaf) 2924 (.node .leaf 2927 .leaf)))))) 2953 (.node (.node (.node (.node (.node
    (.node (.node .leaf 2959 .leaf) 2982 .leaf) 2990 (.node (.node .leaf 2998 .leaf) 3006 .leaf))
    3007 (.node (.node (.node .leaf 3021 .leaf) 3026 .leaf) 3044 (.node .leaf 3049 .leaf))) 3055
    (.node (.node (.node (.node .leaf 3072 .leaf) 3153 .leaf) 3194 (.node .leaf 3220 .leaf)) 3232
    (.node (.node (.node .leaf 3279 .leaf) 3284 .leaf) 3286 (.node .leaf 3289 .leaf)))) 3323 (.node
    (.node (.node (.node (.node .leaf 3328 .leaf) 3351 .leaf) 3379 (.node .leaf 3404 .leaf)) 3418
    (.node (.node (.node .leaf 3432 .leaf) 3437 .leaf) 3441 (.node .leaf 3476 .leaf))) 3487 (.node
    (.node (.node (.node .leaf 3488 .leaf) 3506 .leaf) 3510 (.node .leaf 3511 .leaf)) 3524 (.node
    (.node (.node .leaf 3551 .leaf) 3572 .leaf) 3579 (.node .leaf 3621 .leaf))))) 3645 (.node (.node
    (.node (.node (.node (.node .leaf 3658 .leaf) 3691 .leaf) 3692 (.node (.node .leaf 3709 .leaf)
    3710 .leaf)) 3730 (.node (.node (.node .leaf 3737 .leaf) 3750 .leaf) 3766 (.node .leaf 3768
    .leaf))) 3785 (.node (.node (.node (.node .leaf 3786 .leaf) 3791 .leaf) 3801 (.node .leaf 3803
    .leaf)) 3806 (.node (.node (.node .leaf 3834 .leaf) 3837 .leaf) 3858 (.node .leaf 3870 .leaf))))
    3877 (.node (.node (.node (.node (.node .leaf 3893 .leaf) 3894 .leaf) 3913 (.node .leaf 3914
    .leaf)) 3916 (.node (.node (.node .leaf 3932 .leaf) 3943 .leaf) 3949 (.node .leaf 3965 .leaf)))
    3966 (.node (.node (.node (.node .leaf 3986 .leaf) 3995 .leaf) 4004 (.node .leaf 4005 .leaf))
    4019 (.node (.node (.node .leaf 4041 .leaf) 4050 .leaf) 4057 (.node .leaf 4062 .leaf))))))))

/-- The codes of the sums of a flagged pattern of one fault and one of at most two faults of the
same event, as a list. -/
def twoCodes : List ℕ := twoTree.toList

/-- The codes of the parts of weight at most one. -/
def yOneTree : NatTree :=
  (.node (.node (.node (.node (.node .leaf 0 .leaf) 2049 (.node .leaf 2051
    .leaf)) 2055 (.node (.node .leaf 2063 .leaf) 2079 .leaf)) 2110 (.node (.node (.node .leaf 2172
    .leaf) 2297 .leaf) 2344 (.node (.node .leaf 2368 .leaf) 2546 .leaf))) 2560 (.node (.node (.node
    (.node .leaf 2640 .leaf) 2688 .leaf) 3044 (.node (.node .leaf 3072 .leaf) 3220 .leaf)) 3232
    (.node (.node (.node .leaf 3328 .leaf) 3658 .leaf) 3877 (.node (.node .leaf 3986 .leaf) 4041
    .leaf))))

/-- The codes of the parts of weight at most one, as a list. -/
def yOne : List ℕ := yOneTree.toList

/-- The codes of the parts of weight at most two. -/
def yTwoTree : NatTree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 0
    .leaf) 2 .leaf) 4 (.node .leaf 6 .leaf)) 8 (.node (.node .leaf 12 .leaf) 14 (.node .leaf 16
    .leaf))) 24 (.node (.node (.node (.node .leaf 28 .leaf) 30 .leaf) 33 (.node .leaf 49 .leaf)) 52
    (.node (.node .leaf 57 .leaf) 61 (.node .leaf 63 .leaf)))) 66 (.node (.node (.node (.node (.node
    .leaf 80 .leaf) 91 .leaf) 99 (.node .leaf 104 .leaf)) 115 (.node (.node .leaf 123 .leaf) 125
    (.node .leaf 127 .leaf))) 128 (.node (.node (.node .leaf 133 .leaf) 148 (.node .leaf 160 .leaf))
    178 (.node (.node .leaf 183 .leaf) 199 (.node .leaf 208 .leaf))))) 218 (.node (.node (.node
    (.node (.node (.node .leaf 230 .leaf) 236 .leaf) 246 (.node .leaf 248 .leaf)) 250 (.node (.node
    .leaf 254 .leaf) 256 (.node .leaf 267 .leaf))) 278 (.node (.node (.node (.node .leaf 295 .leaf)
    297 .leaf) 299 (.node .leaf 303 .leaf)) 311 (.node (.node .leaf 316 .leaf) 321 (.node .leaf 323
    .leaf)))) 327 (.node (.node (.node (.node (.node .leaf 335 .leaf) 340 .leaf) 351 (.node .leaf
    356 .leaf)) 367 (.node (.node .leaf 382 .leaf) 387 (.node .leaf 398 .leaf))) 404 (.node (.node
    (.node .leaf 416 .leaf) 436 (.node .leaf 441 .leaf)) 460 (.node (.node .leaf 465 .leaf) 472
    (.node .leaf 484 .leaf)))))) 493 (.node (.node (.node (.node (.node (.node (.node .leaf 497
    .leaf) 499 .leaf) 501 (.node .leaf 509 .leaf)) 513 (.node (.node .leaf 515 .leaf) 519 (.node
    .leaf 527 .leaf))) 534 (.node (.node (.node (.node .leaf 543 .leaf) 549 .leaf) 556 (.node .leaf
    574 .leaf)) 586 (.node (.node .leaf 591 .leaf) 593 (.node .leaf 595 .leaf)))) 599 (.node (.node
    (.node (.node (.node .leaf 607 .leaf) 622 .leaf) 633 (.node .leaf 636 .leaf)) 641 (.node (.node
    .leaf 643 .leaf) 647 (.node .leaf 655 .leaf))) 658 (.node (.node (.node .leaf 671 .leaf) 676
    (.node .leaf 681 .leaf)) 702 (.node (.node .leaf 713 .leaf) 716 (.node .leaf 734 .leaf))))) 746
    (.node (.node (.node (.node (.node (.node .leaf 761 .leaf) 764 .leaf) 774 (.node .leaf 784
    .leaf)) 797 (.node (.node .leaf 805 .leaf) 808 (.node .leaf 818 .leaf))) 832 (.node (.node
    (.node .leaf 842 .leaf) 861 (.node .leaf 873 .leaf)) 882 (.node (.node .leaf 888 .leaf) 901
    (.node .leaf 914 .leaf)))) 920 (.node (.node (.node (.node (.node .leaf 930 .leaf) 936 .leaf)
    945 (.node .leaf 960 .leaf)) 969 (.node (.node .leaf 986 .leaf) 995 (.node .leaf 997 .leaf)))
    999 (.node (.node (.node .leaf 1003 .leaf) 1010 (.node .leaf 1019 .leaf)) 1025 (.node (.node
    .leaf 1027 .leaf) 1031 (.node .leaf 1039 .leaf))))))) 1050 (.node (.node (.node (.node (.node
    (.node (.node (.node .leaf 1055 .leaf) 1064 .leaf) 1069 (.node .leaf 1086 .leaf)) 1088 (.node
    (.node .leaf 1098 .leaf) 1113 (.node .leaf 1133 .leaf))) 1142 (.node (.node (.node (.node .leaf
    1148 .leaf) 1163 .leaf) 1171 (.node .leaf 1173 .leaf)) 1175 (.node (.node .leaf 1179 .leaf) 1182
    (.node .leaf 1185 .leaf)))) 1187 (.node (.node (.node (.node (.node .leaf 1191 .leaf) 1194
    .leaf) 1199 (.node .leaf 1215 .leaf)) 1217 (.node (.node .leaf 1226 .leaf) 1244 (.node .leaf
    1256 .leaf))) 1266 (.node (.node (.node .leaf 1273 .leaf) 1281 (.node .leaf 1283 .leaf)) 1287
    (.node (.node .leaf 1295 .leaf) 1298 (.node .leaf 1311 .leaf))))) 1317 (.node (.node (.node
    (.node (.node (.node .leaf 1320 .leaf) 1342 .leaf) 1344 (.node .leaf 1353 .leaf)) 1362 (.node
    (.node .leaf 1382 .leaf) 1397 (.node .leaf 1404 .leaf))) 1416 (.node (.node (.node (.node .leaf
    1426 .leaf) 1433 .leaf) 1445 (.node .leaf 1454 .leaf)) 1468 (.node (.node .leaf 1474 .leaf) 1481
    (.node .leaf 1492 .leaf)))) 1504 (.node (.node (.node (.node (.node .leaf 1522 .leaf) 1529
    .leaf) 1536 (.node .leaf 1549 .leaf)) 1556 (.node (.node .leaf 1568 .leaf) 1590 (.node .leaf
    1595 .leaf))) 1605 (.node (.node (.node .leaf 1609 .leaf) 1611 (.node .leaf 1613 .leaf)) 1616
    (.node (.node .leaf 1621 .leaf) 1632 (.node .leaf 1637 .leaf)))))) 1652 (.node (.node (.node
    (.node (.node (.node (.node .leaf 1664 .leaf) 1673 .leaf) 1684 (.node .leaf 1696 .leaf)) 1715
    (.node (.node .leaf 1722 .leaf) 1732 (.node .leaf 1746 .leaf))) 1751 (.node (.node (.node (.node
    .leaf 1761 .leaf) 1764 .leaf) 1776 (.node .leaf 1792 .leaf)) 1802 (.node (.node .leaf 1819
    .leaf) 1826 (.node .leaf 1828 .leaf)))) 1830 (.node (.node (.node (.node (.node .leaf 1834
    .leaf) 1840 .leaf) 1850 (.node .leaf 1860 .leaf)) 1872 (.node (.node .leaf 1881 .leaf) 1890
    (.node .leaf 1899 .leaf))) 1904 (.node (.node (.node .leaf 1920 .leaf) 1933 (.node .leaf 1937
    .leaf)) 1939 (.node (.node .leaf 1941 .leaf) 1949 (.node .leaf 1964 .leaf))))) 1973 (.node
    (.node (.node (.node (.node (.node .leaf 1976 .leaf) 1990 .leaf) 1992 (.node .leaf 1994 .leaf))
    1998 (.node (.node .leaf 2006 .leaf) 2012 (.node .leaf 2020 .leaf))) 2030 (.node (.node (.node
    .leaf 2039 .leaf) 2049 (.node .leaf 2051 .leaf)) 2055 (.node (.node .leaf 2063 .leaf) 2079
    (.node .leaf 2110 .leaf)))) 2172 (.node (.node (.node (.node (.node .leaf 2297 .leaf) 2344
    .leaf) 2368 (.node .leaf 2546 .leaf)) 2560 (.node (.node .leaf 2640 .leaf) 2688 (.node .leaf
    3044 .leaf))) 3072 (.node (.node (.node .leaf 3220 .leaf) 3232 (.node .leaf 3328 .leaf)) 3658
    (.node (.node .leaf 3877 .leaf) 3986 (.node .leaf 4041 .leaf))))))))

/-- The codes of the parts of weight at most two, as a list. -/
def yTwo : List ℕ := yTwoTree.toList

theorem colCode_mem_yOneTree : ∀ i : Fin 23, yOneTree.mem (colCode i) = true := by decide +kernel

theorem colCode_mem_tree : ∀ i : Fin 23, yTwoTree.mem (colCode i) = true := by decide +kernel

/-- The codes of the single qubits, as a list. -/
private def colList : List ℕ :=
  [2049, 2051, 2055, 2063, 2079, 2110, 2172, 2297, 2546, 3044, 4041,
  3986, 3877, 3658, 3220, 2344, 2640, 3232, 2368, 2688, 3328, 2560, 3072]

theorem colCode_pair_mem_tree :
    ∀ i j : Fin 23, yTwoTree.mem (colCode i ^^^ colCode j) = true := by
  have hc : ∀ i : Fin 23, colList.getD i 0 = colCode i := by decide +kernel
  have h : allR (List.range 23) (fun i => allR (List.range 23) fun j =>
      yTwoTree.memR (colList.getD i 0 ^^^ colList.getD j 0)) = true := by
    decide +kernel
  intro i j
  rw [← hc, ← hc, ← NatTree.memR_eq]
  exact of_allR (of_allR h i (List.mem_range.2 i.isLt)) j (List.mem_range.2 j.isLt)

theorem code_mem_yOneTree {u : Fin 23 → F2} (hu : hammingNorm u ≤ 1) :
    yOneTree.mem (code u) = true := by
  rcases eq_of_hammingNorm_le_one hu with rfl | ⟨i, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_yOneTree i

theorem code_mem_tree {u : Fin 23 → F2} (hu : hammingNorm u ≤ 2) :
    yTwoTree.mem (code u) = true := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · rw [code_single]; exact colCode_mem_tree i
  · rw [code_add, code_single, code_single]; exact colCode_pair_mem_tree i j

theorem code_mem_yOne {u : Fin 23 → F2} (hu : hammingNorm u ≤ 1) : code u ∈ yOne :=
  NatTree.mem_toList (code_mem_yOneTree hu)

theorem code_mem_yTwo {u : Fin 23 → F2} (hu : hammingNorm u ≤ 2) : code u ∈ yTwo :=
  NatTree.mem_toList (code_mem_tree hu)

/-! ### Membership tests on bits -/

/-- A list of numbers as the set bits of one number, for fast membership tests. -/
private def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l

private theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    change (2 ^ a ||| bitsOf l).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons,
      decide_eq_true_iff, eq_comm]

/-- The bit `x` of `C` is not set, written with operations the kernel evaluates directly. -/
private def bitOff (C x : ℕ) : Bool := Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0

private theorem bitOff_eq (C x : ℕ) : bitOff C x = !C.testBit x := by
  change Nat.beq (Nat.land 1 (Nat.shiftRight C x)) 0 = !(Nat.land 1 (Nat.shiftRight C x) != 0)
  cases Nat.land 1 (Nat.shiftRight C x) <;> rfl

/-- No code `a ^^^ b ^^^ T`, for `a ∈ A` and `b ∈ B`, is a set bit of `C`. -/
private def bitCheck (T : ℕ) (A B : List ℕ) (C : ℕ) : Bool :=
  allR A fun a => allR B fun b => bitOff C (Nat.xor (Nat.xor a b) T)

private theorem notMem_of_bitCheck {T : ℕ} {A B C : List ℕ}
    (h : bitCheck T A B (bitsOf C) = true) : ∀ a ∈ A, ∀ b ∈ B, a ^^^ b ^^^ T ∉ C := by
  intro a ha b hb hc
  have := of_allR (of_allR h a ha) b hb
  change bitOff _ (a ^^^ b ^^^ T) = true at this
  rw [bitOff_eq, (testBit_bitsOf C _).2 hc] at this
  exact absurd this (by decide)

private theorem ne_of_bitCheck {T : ℕ} {A B : List ℕ} (h : bitCheck T A [0] (bitsOf B) = true) :
    ∀ a ∈ A, ∀ b ∈ B, a ^^^ b ≠ T := by
  intro a ha b hb hab
  refine notMem_of_bitCheck h a ha 0 (List.mem_singleton_self 0) ?_
  rw [Nat.xor_zero, ← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

private theorem mem_false_of_notMem {t : NatTree} {L : List ℕ} (hL : t.toList = L) {x : ℕ}
    (h : x ∉ L) : t.mem x = false := by
  cases hx : t.mem x
  · rfl
  · exact absurd (NatTree.mem_of_toList_eq hL hx) h

private theorem mem_false_of_bitCheck {t : NatTree} {T : ℕ} {A B L : List ℕ}
    (hL : t.toList = L) (h : bitCheck T A B (bitsOf L) = true) :
    ∀ a ∈ A, ∀ b ∈ B, t.mem (a ^^^ b ^^^ T) = false :=
  fun a ha b hb => mem_false_of_notMem hL (notMem_of_bitCheck h a ha b hb)

private theorem crossCheck_of_bitCheck {t : NatTree} {T : ℕ} {A B L : List ℕ}
    (hL : t.toList = L) (h : bitCheck T A B (bitsOf L) = true) : crossCheck t T A B = true := by
  simp only [crossCheck, List.all_eq_true, Bool.not_eq_true', NatTree.memR_eq]
  exact mem_false_of_bitCheck hL h

/-! ### Translation of a set of numbers by an exclusive or -/

private theorem two_pow_mul_add_xor {j q r : ℕ} (hr : r < 2 ^ j) :
    (2 ^ j * q + r) ^^^ 2 ^ j = 2 ^ j * (q ^^^ 1) + r := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr,
    Nat.testBit_two_pow]
  split_ifs with h
  · rw [show decide (j = i) = false by simp; omega, Bool.xor_false]
  · rw [Nat.testBit_xor, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    congr 1
    simp only [decide_eq_decide]
    omega

private theorem xor_one_eq (q : ℕ) : q ^^^ 1 = if q % 2 = 0 then q + 1 else q - 1 := by
  have h : q ^^^ 1 = 2 * (q / 2) + (q % 2 ^^^ 1) := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : q % 2 < 2 ^ 1 := Nat.mod_lt _ (by norm_num)
    have h2 : q % 2 ^^^ 1 < 2 ^ 1 := Nat.xor_lt_two_pow h1 (by norm_num)
    conv_lhs => rw [← Nat.div_add_mod q 2]
    rw [Nat.testBit_xor, show 2 * (q / 2) = 2 ^ 1 * (q / 2) by norm_num,
      Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2, Nat.testBit_xor,
      show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    split_ifs with hi
    · rfl
    · rw [show decide (0 = i) = false by simp; omega, Bool.xor_false]
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0 <;> rw [h, h0] <;> simp <;> omega

/-- Flipping bit `j` adds `2 ^ j` when the bit is clear and subtracts it when it is set. -/
private theorem xor_two_pow_eq (y j : ℕ) :
    y ^^^ 2 ^ j = if y.testBit j then y - 2 ^ j else y + 2 ^ j := by
  have hy := Nat.div_add_mod y (2 ^ j)
  have hr := Nat.mod_lt y (Nat.two_pow_pos j)
  conv_lhs => rw [← hy]
  rw [two_pow_mul_add_xor hr, xor_one_eq, Nat.testBit_eq_decide_div_mod_eq]
  obtain ⟨q, hq⟩ : ∃ q, y / 2 ^ j = q := ⟨_, rfl⟩
  rw [hq] at hy ⊢
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0
  · simp only [h0, ↓reduceIte, Nat.zero_ne_one, decide_false, Bool.false_eq_true]
    rw [mul_add, mul_one]
    omega
  · simp only [h0, one_ne_zero, ↓reduceIte, decide_true]
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rw [mul_add, mul_one] at hy
    omega

/-- The positions below `2 ^ (j + 1 + d)` whose bit `j` is clear, as a mask. -/
private def lowMask (j d : ℕ) : ℕ :=
  Nat.rec (2 ^ 2 ^ j - 1) (fun e r => r ||| r <<< 2 ^ (j + 1 + e)) d

private theorem testBit_lowMask (j d q : ℕ) :
    (lowMask j d).testBit q = (decide (q < 2 ^ (j + 1 + d)) && !q.testBit j) := by
  induction d generalizing q with
  | zero =>
    change (2 ^ 2 ^ j - 1).testBit q = _
    rw [Nat.testBit_two_pow_sub_one]
    have h2 : 2 ^ (j + 1 + 0) = 2 * 2 ^ j := by rw [add_zero, pow_succ, mul_comm]
    rw [h2]
    by_cases h1 : q < 2 ^ j
    · rw [Nat.testBit_lt_two_pow h1, decide_eq_true h1, decide_eq_true (by omega)]
      rfl
    · by_cases h3 : q < 2 * 2 ^ j
      · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega)
          (by rw [pow_succ, mul_comm]; exact h3)]
        simp [h1]
      · simp [h1, h3]
  | succ d ih =>
    change (lowMask j d ||| lowMask j d <<< 2 ^ (j + 1 + d)).testBit q = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
    have h2 : 2 ^ (j + 1 + (d + 1)) = 2 * 2 ^ (j + 1 + d) := by
      rw [← add_assoc, pow_succ, mul_comm]
    rw [h2]
    set s := 2 ^ (j + 1 + d)
    by_cases hq : q < s
    · rw [decide_eq_true hq, decide_eq_false (show ¬ q ≥ s by omega),
        decide_eq_true (show q < 2 * s by omega)]
      simp
    · have hb : (q - s).testBit j = q.testBit j := by
        have := Nat.testBit_two_pow_add_gt (show j < j + 1 + d by omega) (q - s)
        rwa [Nat.add_sub_cancel' (by omega), eq_comm] at this
      rw [decide_eq_false hq, decide_eq_true (show q ≥ s by omega), hb]
      by_cases h3 : q < 2 * s
      · rw [decide_eq_true (show q - s < s by omega), decide_eq_true h3]
        simp
      · rw [decide_eq_false (show ¬ q - s < s by omega), decide_eq_false h3]
        simp

/-- Exchange of the blocks of size `2 ^ j`: the bit at `y` moves to `y ^^^ 2 ^ j`. -/
private def swapBit (j d X : ℕ) : ℕ :=
  ((X &&& lowMask j d) <<< 2 ^ j) ||| ((X >>> 2 ^ j) &&& lowMask j d)

private theorem testBit_swapBit {j d X y : ℕ} (hy : y < 2 ^ (j + 1 + d))
    (h : X.testBit y = true) : (swapBit j d X).testBit (y ^^^ 2 ^ j) = true := by
  simp only [swapBit, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, testBit_lowMask]
  rw [xor_two_pow_eq]
  cases hj : y.testBit j
  · rw [ite_eq_right (by simp), Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left _ _), h,
      decide_eq_true hy, hj]
    rfl
  · have hle : 2 ^ j ≤ y := Nat.ge_two_pow_of_testBit hj
    have hb : (y - 2 ^ j).testBit j = false := by
      have := congrArg (Nat.testBit · j) (xor_two_pow_eq y j)
      simp only [hj, ↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true,
        Bool.not_true] at this
      exact this.symm
    rw [ite_eq_left rfl, Nat.add_sub_cancel' hle, h, hb,
      decide_eq_true (lt_of_le_of_lt (Nat.sub_le y _) hy)]
    simp

private theorem mod_two_pow_succ_eq (c k : ℕ) :
    c % 2 ^ (k + 1) = if c.testBit k then c % 2 ^ k ^^^ 2 ^ k else c % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow]
  split_ifs with hk
  · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, show i < k + 1 by omega, show k ≠ i by omega]
    · simp [hk]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega, show k ≠ i by omega]
  · rw [Nat.testBit_mod_two_pow]
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h, show i < k + 1 by omega]
    · simp [hk]
    · simp [show ¬ i < k + 1 by omega, show ¬ i < k by omega]

/-- The bits of `X` translated by the exclusive or with the bits of `c` below `k`; the blocks
are cut below `2 ^ W`. -/
private def xlate (W c X k : ℕ) : ℕ :=
  Nat.rec X (fun j r => cond (c.testBit j) (swapBit j (W - j - 1) r) r) k

private theorem testBit_xlate {W c X y : ℕ} (hy : y < 2 ^ W) (h : X.testBit y = true) :
    ∀ k ≤ W, (xlate W c X k).testBit (y ^^^ c % 2 ^ k) = true := by
  intro k
  induction k with
  | zero => intro _; rw [pow_zero, Nat.mod_one, Nat.xor_zero]; exact h
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    change (cond (c.testBit k) (swapBit k (W - k - 1) (xlate W c X k)) (xlate W c X k)).testBit
      _ = true
    rw [mod_two_pow_succ_eq]
    cases hc : c.testBit k
    · exact ih
    · have hlt : y ^^^ c % 2 ^ k < 2 ^ (k + 1 + (W - k - 1)) := by
        rw [show k + 1 + (W - k - 1) = W by omega]
        exact Nat.xor_lt_two_pow hy (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have := testBit_swapBit hlt ih
      rwa [Nat.xor_assoc] at this

/-- No `a ^^^ d ^^^ T`, for `a ∈ A` and `d ∈ D`, is in `B`: the bits of `A` translated by
`d ^^^ T` meet no bit of `B`. The numbers of `A` and the `d ^^^ T` lie below `2 ^ W`. -/
private def xorCheck (W T : ℕ) (A D B : List ℕ) : Bool :=
  (allR A fun a => Nat.blt a (2 ^ W)) && (allR D fun d => Nat.blt (d ^^^ T) (2 ^ W)) &&
    allR D fun d => Nat.beq (Nat.land (xlate W (d ^^^ T) (bitsOf A) W) (bitsOf B)) 0

private theorem notMem_of_xorCheck {W T : ℕ} {A D B : List ℕ}
    (h : xorCheck W T A D B = true) : ∀ a ∈ A, ∀ d ∈ D, a ^^^ d ^^^ T ∉ B := by
  simp only [xorCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hA, hD⟩, h⟩ := h
  intro a ha d hd hB
  have ha' := Nat.blt_eq.mp (of_allR hA a ha)
  have hd' := Nat.blt_eq.mp (of_allR hD d hd)
  have h1 := testBit_xlate (c := d ^^^ T) ha' ((testBit_bitsOf A a).2 ha) W le_rfl
  rw [Nat.mod_eq_of_lt hd', ← Nat.xor_assoc] at h1
  have h2 := Nat.eq_of_beq_eq_true (of_allR h d hd)
  have h3 := congrArg (Nat.testBit · (a ^^^ d ^^^ T)) h2
  change Nat.testBit (_ &&& _) _ = Nat.testBit 0 _ at h3
  rw [Nat.testBit_and, h1, (testBit_bitsOf B _).2 hB, Nat.zero_testBit] at h3
  exact absurd h3 (by decide)

private theorem mem_false_of_xorCheck {t : NatTree} {W T : ℕ} {A D L : List ℕ}
    (hL : t.toList = L) (h : xorCheck W T A D L = true) :
    ∀ a ∈ A, ∀ d ∈ D, t.mem (a ^^^ d ^^^ T) = false :=
  fun a ha d hd => mem_false_of_notMem hL (notMem_of_xorCheck h a ha d hd)

private theorem mem_false_of_xorCheck_swap {t : NatTree} {W T : ℕ} {A D L : List ℕ}
    (hL : t.toList = L) (h : xorCheck W T A D L = true) :
    ∀ d ∈ D, ∀ a ∈ A, t.mem (d ^^^ a ^^^ T) = false := fun d hd a ha => by
  rw [Nat.xor_comm d a]
  exact mem_false_of_xorCheck hL h a ha d hd

/-! ### The finite conditions -/

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 23 → ℕ :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 2049), (0, 2051), (0, 2055), (0, 2063), (0, 2079), (0, 2110), (0, 2172), (0, 2297),
    (0, 2546), (0, 3044), (0, 4041), (0, 3986), (0, 3877), (1, 3658), (2, 3220), (4, 2344),
    (8, 2640), (16, 3232), (32, 2368), (64, 2688), (128, 3328), (256, 2560), (512, 3072)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

-- The kernel runs the search over the parts of weight at most six.
theorem search_6 : SyndromeSearch.search searchList 0 6 [2048] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  decide +kernel

/-- **No part of weight at most six has the code of the logical operator**, by the search
`SyndromeSearch.search`. -/
theorem nil_lowW : LowW code 6 2048 := fun u hu h =>
  SyndromeSearch.code_notMem_of_search code_add searchList_eq searchList_valid search_6 u hu
    (List.mem_singleton.2 h)

theorem one_one_cross : crossCheck yTwoTree 2048 yTwo oneCodes = true := by
  simp only [crossCheck, List.all_eq_true, Bool.not_eq_true', NatTree.memR_eq]
  exact mem_false_of_xorCheck (W := 12) (L := yTwo) rfl (by decide +kernel)

theorem one_one_check :
    ∀ d ∈ oneCodes, ∀ a ∈ yTwo, yTwoTree.mem (a ^^^ (d ^^^ 2048)) = false :=
  fun d hd a ha => by
    rw [← Nat.xor_assoc]
    exact mem_false_of_crossCheck one_one_cross a ha d hd

theorem one_two_cross : crossCheck yTwoTree 2048 yOne twoCodes = true := by
  simp only [crossCheck, List.all_eq_true, Bool.not_eq_true', NatTree.memR_eq]
  exact mem_false_of_xorCheck_swap (W := 12) (L := yTwo) rfl (by decide +kernel)

theorem one_two_check :
    ∀ d ∈ twoCodes, ∀ a ∈ yOne, yTwoTree.mem (a ^^^ (d ^^^ 2048)) = false :=
  fun d hd a ha => by
    rw [← Nat.xor_assoc]
    exact mem_false_of_crossCheck one_two_cross a ha d hd

theorem one_cross : crossCheck yTwoTree 2048 [0] faceCodes = true :=
  crossCheck_of_bitCheck rfl (by decide +kernel)

theorem one_check : ∀ d ∈ faceCodes, yTwoTree.mem (d ^^^ 2048) = false := fun d hd => by
  simpa using mem_false_of_crossCheck one_cross 0 (List.mem_singleton_self 0) d hd

theorem two_one_one_check :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, yTwoTree.mem (a ^^^ b ^^^ 2048) = false :=
  mem_false_of_bitCheck (L := yTwo) rfl (by decide +kernel)

theorem two_one_two_check :
    ∀ a ∈ oneCodes, ∀ b ∈ twoCodes, yOneTree.mem (a ^^^ b ^^^ 2048) = false :=
  mem_false_of_xorCheck_swap (W := 12) (L := yOne) rfl (by decide +kernel)

theorem two_one_check : ∀ a ∈ oneCodes, ∀ b ∈ faceCodes, a ^^^ b ≠ 2048 :=
  ne_of_bitCheck (by decide +kernel)

theorem two_two_check : ∀ a ∈ twoCodes, ∀ b ∈ twoCodes, a ^^^ b ≠ 2048 :=
  ne_of_bitCheck (by decide +kernel)

theorem three_tree :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, oneTree.mem (a ^^^ b ^^^ 2048) = false :=
  mem_false_of_bitCheck (L := oneCodes) rfl (by decide +kernel)

theorem oneTree_complete : ∀ c ∈ oneCodes, oneTree.mem c = true := by decide +kernel

theorem three_check :
    ∀ a ∈ oneCodes, ∀ b ∈ oneCodes, ∀ c ∈ oneCodes, a ^^^ b ^^^ c ≠ 2048 := by
  intro a ha b hb c hc h
  have := oneTree_complete c hc
  rw [eq_xor_of_xor_eq h, three_tree a ha b hb] at this
  exact Bool.false_ne_true this

theorem codeConditions : CodeConditionsThreeW code 2048 faceCodes oneCodes twoCodes where
  nil := nil_lowW
  one_one d hd := lowW_four code_add (fun _ => code_mem_yTwo) (fun _ => code_mem_tree)
    (one_one_check d hd)
  one_two d hd := lowW_three code_add (fun _ => code_mem_yOne) (fun _ => code_mem_tree)
    (one_two_check d hd)
  one d hd := lowW_two (fun _ => code_mem_tree) (one_check d hd)
  two_one_one a ha b hb := lowW_two (fun _ => code_mem_tree) (two_one_one_check a ha b hb)
  two_one_two a ha b hb u hu heq := by
    have := code_mem_yOneTree hu
    rw [heq, two_one_two_check a ha b hb] at this
    exact Bool.false_ne_true this
  two_one := two_one_check
  two_two := two_two_check
  three := three_check

end GolayFlag

end PauliFrame
