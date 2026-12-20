/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSplitStep
import FTQCLean.FT.SurfaceDeformationWitness
import FTQCLean.FT.CodeDeformation

/-!
# Growing a CSS code by noisy rounds of a larger code, with `X` and `Z` faults

§17.3.4 grows a small surface-code patch by merging it with fresh patches: the merged patch is
the grown code. This file gives the Hilbert-space model of one such growth step for arbitrary
CSS codes with one logical qubit, with phenomenological `X` and `Z` noise and spacetime
decoders, as a gadget whose law has **no residual frame**, and the cluster witness of its
failure. `FTQCLean.FT.SurfaceGrowthMerge` instantiates it with rectangular surface-code patches.

## Model

* `CodeGrowth.zMeas`, `ZFrame.xMeas`, `CodeGrowth.M`: the projective measurements of the `Z`
  checks, of the `X` checks, and of both; `W a b = X^a Z^b`. `M_mul_W`: a Pauli moves through a
  measurement by shifting its outcomes by its syndromes; `M_mul_M`: measurements of the same
  checks multiply as projectors.
* `CodeGrowth.Code`: a CSS code with checks `HX`, `HZ` and logical operators `X^{xL}`,
  `Z^{zL}`, with one logical qubit (`Code.ofCheck` from `numLogical = 1`); `Code.proj` its code
  projector, `Code.space` its code space, `Code.ket0 = proj |0…0⟩`, `Code.magic α β =
  α |0̄⟩ + β X̄ |0̄⟩`. `Code.eq_smul_ket0`: every code vector with `Z̄ = +1` is a multiple of
  `ket0`.
* `CodeGrowth.Growth`: a growth step: the grown code, the input subspace `Sin` (the small code
  with the new qubits prepared), the **old** checks (acting trivially on `Sin`, known first value
  `0`) and the **gauge operators** `gX`, `gZ` that fix the random first outcomes of the new
  checks (acting trivially on `Sin`, commuting with the logical operator of the other type).
* `Growth.kraus`: `T + 1` noisy rounds (data errors `X^x Z^z` of the fault histories `fX`, `fZ`,
  then the measurement of all checks of the grown code with reports = outcomes + flips), the
  errors after the last round, a perfect readout of all checks, and the correction
  `X^{cX} Z^{cZ}` computed from the record by two spacetime decoders, each followed by the gauge
  operator of the random first values (`corr`). The decoding problem of each error type is
  `CodeGrowth.prob`, i.e. `LatticeSurgery.DeformDem.problem` without a cut: only the old checks
  have a first-round detector.

## Main results

* `Growth.M_mulVec_Sin`: measuring the checks of the grown code on `Sin` gives zero unless the
  old checks report `0`, and otherwise the gauge operators applied to the projection onto the
  grown code.
* `Growth.rounds_eq`: the noisy rounds are a scalar times the accumulated errors after the ideal
  first measurement, the scalar vanishing unless every report is that of the fault histories.
* `corr_resid`: if the decoder does not fail, the residual of the correction, the frame and the
  gauge has zero syndrome and does not flip the observable.
* **`Growth.kraus_law`**: if neither decoder fails, the Kraus operator of every run acts on `Sin`
  as a scalar multiple of the projection onto the grown code. `Growth.step`: the step as a
  `Gadget` (a gadget between two different code spaces; `Gadget.comp`, `Gadget.ofIdeal`).
* `Growth.proj_ne_zero`, **`Growth.proj_magic`**: the ideal growth is faithful, and carries the
  encoded magic state of the small code (through the preparation map `E` of the new qubits) to a
  nonzero multiple of the encoded magic state of the grown code.
* `prep`, `shift_prep`, `zph_prep`, `prep_ne_zero`: the preparation of the new qubits in `|0⟩` or
  `|+⟩` and how `X` and `Z` operators pass through it.
* `prob_distGE`, `prob_degree_le`, **`witnessed_fails`**: the decoding problem has distance `d`
  whenever the old checks protect the observable to distance `d` (for every number of rounds),
  degree `≤ 20` for checks of weight `≤ 4` on qubits in `≤ 2` checks, and a cluster-halving
  decoder fails with weight `clusterBound |Fault| 20 d p`.

## Restrictions

Phenomenological noise: data errors before each round and before the perfect readout, flips of
reports; check measurements are ideal projective measurements; each gadget ends with a perfect
readout of all checks (the convention of `FrameDem`), which is why the distance does not depend
on the number of rounds. The preparation of the new qubits is noiseless (a faulty preparation is
a perfect one followed by a data error of the first round). `X` and `Z` faults are decoded
independently.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging"), §17.3.4 ("Magic State Injection", Protocol 17.7), §17.2.3.
-/

open Finset Matrix
open Toric.Extraction (bitSign sign_add)
open LatticeSurgery.Seam.Persistent (shift)
open ZFrame (zph xMeas)

namespace CodeGrowth

/-! ### Check projectors -/

section Projectors

variable {P : Type} [Fintype P] [DecidableEq P] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The projective measurement of commuting `Z` checks** `H` with outcome `r`: the projector
onto the computational basis states of syndrome `r`. -/
noncomputable def zMeas (H : Matrix κ P F2) (r : κ → F2) : Matrix (P → F2) (P → F2) ℂ :=
  diagonal fun x => if H *ᵥ x = r then 1 else 0

theorem shift_apply' (u x y : P → F2) : shift u x y = if x = y + u then 1 else 0 :=
  CodeDeformation.toMatrix_ofX_apply u x y

omit [Fintype P] [DecidableEq P] [Fintype κ] [DecidableEq κ] in
theorem vadd_eq_iff {α : Type*} (u v w : α → F2) : u + v = w ↔ u = w + v := by
  constructor
  · rintro rfl
    rw [add_assoc, F2.vec_add_self, add_zero]
  · rintro rfl
    rw [add_assoc, F2.vec_add_self, add_zero]

omit [DecidableEq P] in
theorem sum_zMeas (H : Matrix κ P F2) : ∑ r, zMeas H r = 1 := by
  ext x y
  simp only [zMeas, Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · simp
  · simp

omit [DecidableEq κ] in
theorem zMeas_mul_zMeas (H : Matrix κ P F2) (r r' : κ → F2) :
    zMeas H r * zMeas H r' = if r = r' then zMeas H r else 0 := by
  rw [zMeas, zMeas, diagonal_mul_diagonal]
  split_ifs with h
  · subst h
    congr 1
    funext x
    split_ifs <;> simp
  · ext x y
    simp only [diagonal_apply, Matrix.zero_apply]
    split_ifs with h1 h2 h3 <;> simp_all

omit [DecidableEq κ] in
/-- An `X` error moves the outcome of a `Z`-check measurement by its syndrome. -/
theorem zMeas_mul_shift (H : Matrix κ P F2) (r : κ → F2) (u : P → F2) :
    zMeas H r * shift u = shift u * zMeas H (r + H *ᵥ u) := by
  ext x y
  simp only [zMeas, Matrix.mul_apply, diagonal_apply, shift_apply', mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  by_cases hxy : x = y + u
  · subst hxy
    have : H *ᵥ (y + u) = r ↔ H *ᵥ y = r + H *ᵥ u := by
      rw [Matrix.mulVec_add, vadd_eq_iff]
    simp only [this]
    split_ifs <;> simp
  · simp [hxy]

omit [DecidableEq κ] in
theorem zMeas_mul_zph (H : Matrix κ P F2) (r : κ → F2) (v : P → F2) :
    zMeas H r * zph v = zph v * zMeas H r := by
  rw [zMeas, ZFrame.zph_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  ring

omit [DecidableEq κ] in
/-- A product of `Z` checks acts on a `Z`-check measurement branch as the sign of its outcome. -/
theorem zph_row_mul_zMeas (H : Matrix κ P F2) (r g : κ → F2) :
    zph (Hᵀ *ᵥ g) * zMeas H r = bitSign (r ⬝ᵥ g) • zMeas H r := by
  rw [zMeas, ZFrame.zph_eq, diagonal_mul_diagonal, ← diagonal_smul]
  congr 1
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [mul_one, mul_one, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h]
  · simp

theorem shift_mul_shift (a b : P → F2) : shift a * shift b = shift (a + b) := by
  rw [← map_mul, ← GenPauli.ofX_add]

theorem xMeas_mul_shift (H : Matrix κ P F2) (r : κ → F2) (u : P → F2) :
    xMeas H r * shift u = shift u * xMeas H r := by
  simp only [xMeas, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
    shift_mul_shift, add_comm u]

/-- Translating the products of checks in the character sum of an `X`-check measurement. -/
theorem sum_shift_translate (H : Matrix κ P F2) (r g : κ → F2) :
    ∑ h : κ → F2, bitSign (r ⬝ᵥ h) • shift (Hᵀ *ᵥ (g + h)) =
      bitSign (r ⬝ᵥ g) • ∑ h : κ → F2, bitSign (r ⬝ᵥ h) • shift (Hᵀ *ᵥ h) := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => by
    simp only [Equiv.coe_addLeft, smul_smul, dotProduct_add, sign_add]
    rw [← mul_assoc, ZFrame.sign_sq, one_mul]

/-- A product of `X` checks acts on an `X`-check measurement branch as the sign of its outcome. -/
theorem shift_row_mul_xMeas (H : Matrix κ P F2) (r g : κ → F2) :
    shift (Hᵀ *ᵥ g) * xMeas H r = bitSign (r ⬝ᵥ g) • xMeas H r := by
  simp only [xMeas, Matrix.mul_smul, Finset.mul_sum, shift_mul_shift, ← Matrix.mulVec_add,
    sum_shift_translate, smul_comm (bitSign (r ⬝ᵥ g))]

theorem xMeas_mul (H : Matrix κ P F2) (r : κ → F2) (M : Matrix (P → F2) (P → F2) ℂ) :
    xMeas H r * M = ((2 : ℂ)⁻¹ ^ Fintype.card κ) •
      ∑ g : κ → F2, bitSign (r ⬝ᵥ g) • (shift (Hᵀ *ᵥ g) * M) := by
  simp only [xMeas, Finset.sum_mul, smul_mul_assoc]

theorem xMeas_mul_xMeas (H : Matrix κ P F2) (r r' : κ → F2) :
    xMeas H r * xMeas H r' = if r = r' then xMeas H r else 0 := by
  rw [xMeas_mul]
  simp only [shift_row_mul_xMeas, smul_smul, ← Finset.sum_smul, ← sign_add, ← add_dotProduct,
    ZFrame.sum_bitSign_dot]
  by_cases h : r = r'
  · subst h
    rw [ite_eq_left (F2.vec_add_self r), ite_eq_left rfl, ← mul_pow, inv_mul_cancel₀ two_ne_zero,
      one_pow, one_smul]
  · rw [ite_eq_right (fun h' => h (by
      rw [← sub_eq_zero, sub_eq_add_neg, ZModModule.neg_eq_self, h'])), ite_eq_right h]
    simp

theorem xMeas_mul_zph (H : Matrix κ P F2) (r : κ → F2) (v : P → F2) :
    xMeas H r * zph v = zph v * xMeas H (r + H *ᵥ v) := by
  simp only [xMeas, Finset.sum_mul, Finset.mul_sum, ZFrame.shift_mul_zph, smul_mul_assoc,
    mul_smul_comm, smul_smul, add_dotProduct, sign_add]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

end Projectors

/-! ### `X^a Z^b` and joint check measurements -/

section Joint

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ]

/-- The Pauli operator `X^a Z^b`. -/
noncomputable def W (a b : P → F2) : Matrix (P → F2) (P → F2) ℂ := shift a * zph b

theorem zph_mul_shift (b a : P → F2) : zph b * shift a = bitSign (b ⬝ᵥ a) • (shift a * zph b) := by
  rw [ZFrame.shift_mul_zph, smul_smul, ZFrame.sign_sq, one_smul]

theorem W_mul_W (a b a' b' : P → F2) :
    W a b * W a' b' = bitSign (b ⬝ᵥ a') • W (a + a') (b + b') := by
  rw [W, W, W, mul_assoc, ← mul_assoc (zph b), zph_mul_shift, smul_mul_assoc, Matrix.mul_smul]
  refine congrArg _ ?_
  rw [← mul_assoc, ← mul_assoc, shift_mul_shift, mul_assoc, ← ZFrame.zph_add]

@[simp] theorem W_zero : W (0 : P → F2) 0 = 1 := by
  rw [W, ZFrame.shift_zero', ZFrame.zph_zero, one_mul]

omit [Fintype P] [DecidableEq P] in
theorem row_eq (H : Matrix QX P F2) (c : QX) : Hᵀ *ᵥ Pi.single c 1 = H c := by
  funext q
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `Z` and `X` checks of a CSS code are measured jointly: the two measurements commute. -/
theorem zMeas_mul_xMeas {HX : Matrix QX P F2} {HZ : Matrix QZ P F2} (h : HX * HZᵀ = 0)
    (r : QZ → F2) (r' : QX → F2) : zMeas HZ r * xMeas HX r' = xMeas HX r' * zMeas HZ r := by
  have hc : ∀ g, HZ *ᵥ (HXᵀ *ᵥ g) = 0 := fun g => by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_transpose HZ, ← Matrix.transpose_mul, h,
      Matrix.transpose_zero, Matrix.zero_mulVec]
  rw [xMeas_mul]
  simp only [xMeas, Finset.mul_sum, mul_smul_comm, zMeas_mul_shift, hc, add_zero]

/-- The joint measurement of the `Z` checks `HZ` (outcome `r`) and the `X` checks `HX`
(outcome `r'`). -/
noncomputable def M (HZ : Matrix QZ P F2) (HX : Matrix QX P F2) (r : QZ → F2) (r' : QX → F2) :
    Matrix (P → F2) (P → F2) ℂ :=
  zMeas HZ r * xMeas HX r'

/-- **Paulis move through a joint measurement by shifting its outcomes by their syndromes.** -/
theorem M_mul_W (HZ : Matrix QZ P F2) (HX : Matrix QX P F2) (r : QZ → F2) (r' : QX → F2)
    (a b : P → F2) : M HZ HX r r' * W a b = W a b * M HZ HX (r + HZ *ᵥ a) (r' + HX *ᵥ b) := by
  rw [M, M, W, mul_assoc, ← mul_assoc (xMeas HX r'), xMeas_mul_shift, mul_assoc,
    xMeas_mul_zph, ← mul_assoc, ← mul_assoc, zMeas_mul_shift, mul_assoc, mul_assoc,
    ← mul_assoc (zMeas HZ _), zMeas_mul_zph]
  simp only [mul_assoc]

theorem M_mul_M {HX : Matrix QX P F2} {HZ : Matrix QZ P F2} (h : HX * HZᵀ = 0) (r s : QZ → F2)
    (r' s' : QX → F2) :
    M HZ HX r r' * M HZ HX s s' = if r = s ∧ r' = s' then M HZ HX r r' else 0 := by
  rw [M, M, mul_assoc, ← mul_assoc (xMeas HX r'), ← zMeas_mul_xMeas h, mul_assoc,
    xMeas_mul_xMeas, ← mul_assoc, zMeas_mul_zMeas]
  by_cases h1 : r = s <;> by_cases h2 : r' = s' <;> simp [h1, h2]

variable [DecidableEq QZ] in
theorem sum_M (HZ : Matrix QZ P F2) (HX : Matrix QX P F2) :
    ∑ r, ∑ r', M HZ HX r r' = 1 := by
  simp only [M, ← Finset.mul_sum, ← Finset.sum_mul, sum_zMeas, ZFrame.sum_xMeas, one_mul]

end Joint

/-! ### CSS codes with one logical qubit -/

/-- **A CSS code with one logical qubit**, given by its check matrices and a pair of logical
operators `X^{xL}`, `Z^{zL}`: the checks commute, the logical operators commute with the checks
and anticommute with each other, and (one logical qubit) every `X`-type operator without `Z`
syndrome that commutes with `Z^{zL}` is a product of `X` checks, and dually. -/
structure Code (P QX QZ : Type) [Fintype P] [Fintype QX] [Fintype QZ] where
  /-- The `X` checks. -/
  HX : Matrix QX P F2
  /-- The `Z` checks. -/
  HZ : Matrix QZ P F2
  /-- The logical `X̄`. -/
  xL : P → F2
  /-- The logical `Z̄`. -/
  zL : P → F2
  orth : HX * HZᵀ = 0
  hxL : HZ *ᵥ xL = 0
  hzL : HX *ᵥ zL = 0
  cross : xL ⬝ᵥ zL = 1
  stabX : ∀ v, HZ *ᵥ v = 0 → zL ⬝ᵥ v = 0 → ∃ g, HXᵀ *ᵥ g = v
  stabZ : ∀ v, HX *ᵥ v = 0 → xL ⬝ᵥ v = 0 → ∃ g, HZᵀ *ᵥ g = v

/-- **One logical qubit leaves no room for a second `X`-type logical class** (the dual of
`CSSCode.mem_C_Z_of_numLogical_one`). -/
theorem _root_.CSSCode.mem_C_X_of_numLogical_one {ι : Type*} [Fintype ι] (C : CSSCode ι)
    (hk : C.toStabCode.numLogical = 1) {xb zb : ι → F2} (hxb : xb ∈ C.C_Z.dual)
    (hzb : zb ∈ C.C_X.dual) (hcross : xb ⬝ᵥ zb = 1) {x : ι → F2} (hx : x ∈ C.C_Z.dual)
    (h0 : zb ⬝ᵥ x = 0) : x ∈ C.C_X := by
  let C' : CSSCode ι := ⟨C.C_Z, C.C_X, C.C_Z_le_C_X_dual⟩
  have hk' : C'.toStabCode.numLogical = 1 := by
    have h1 := C.numLogical_toStabCode_add
    have h2 := C'.numLogical_toStabCode_add
    change C'.toStabCode.numLogical + Module.finrank F2 C.C_Z + Module.finrank F2 C.C_X = _ at h2
    omega
  exact C'.mem_C_Z_of_numLogical_one hk' hzb hxb (by rw [dotProduct_comm, hcross]) hx h0

/-- **A one-qubit CSS code from check matrices**: the stabilizer conditions `stabX`, `stabZ`
follow from `numLogical = 1`. -/
def Code.ofCheck {P QX QZ : Type} [Fintype P] [Fintype QX] [Fintype QZ] (HX : Matrix QX P F2)
    (HZ : Matrix QZ P F2) (xL zL : P → F2) (orth : HX * HZᵀ = 0) (hxL : HZ *ᵥ xL = 0)
    (hzL : HX *ᵥ zL = 0) (cross : xL ⬝ᵥ zL = 1)
    (hk : (CSSCode.ofCheck HX HZ orth).toStabCode.numLogical = 1) : Code P QX QZ where
  HX := HX
  HZ := HZ
  xL := xL
  zL := zL
  orth := orth
  hxL := hxL
  hzL := hzL
  cross := cross
  stabX v hv h0 := by
    have hm := (CSSCode.ofCheck HX HZ orth).mem_C_X_of_numLogical_one hk (xb := xL) (zb := zL)
      (by rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]; exact hxL)
      (by rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]; exact hzL)
      cross (x := v)
      (by rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]; exact hv)
      h0
    rw [CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator] at hm
    obtain ⟨g, hg⟩ := hm
    exact ⟨g, by rw [Matrix.mulVec_transpose, hg]⟩
  stabZ v hv h0 := by
    have hm := (CSSCode.ofCheck HX HZ orth).mem_C_Z_of_numLogical_one hk (xb := xL) (zb := zL)
      (by rw [CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]; exact hxL)
      (by rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]; exact hzL)
      cross (z := v)
      (by rw [CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]; exact hv)
      h0
    rw [CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator] at hm
    obtain ⟨g, hg⟩ := hm
    exact ⟨g, by rw [Matrix.mulVec_transpose, hg]⟩

namespace Code

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ] (C : Code P QX QZ)

/-- The projector onto the code space. -/
noncomputable def proj : Matrix (P → F2) (P → F2) ℂ := M C.HZ C.HX 0 0

theorem proj_mul_proj : C.proj * C.proj = C.proj := by
  rw [proj, M_mul_M C.orth]
  simp

/-- The code space. -/
def space : Submodule ℂ ((P → F2) → ℂ) where
  carrier := {ψ | C.proj *ᵥ ψ = ψ}
  add_mem' {a b} ha hb := by
    change C.proj *ᵥ (a + b) = a + b
    rw [Matrix.mulVec_add, ha, hb]
  zero_mem' := Matrix.mulVec_zero _
  smul_mem' c a ha := by
    change C.proj *ᵥ (c • a) = c • a
    rw [Matrix.mulVec_smul, ha]

theorem mem_space {ψ : (P → F2) → ℂ} : ψ ∈ C.space ↔ C.proj *ᵥ ψ = ψ := Iff.rfl

theorem proj_mem (ψ : (P → F2) → ℂ) : C.proj *ᵥ ψ ∈ C.space := by
  rw [mem_space, Matrix.mulVec_mulVec, proj_mul_proj]

theorem shift_stab_mul_proj (g : QX → F2) : shift (C.HXᵀ *ᵥ g) * C.proj = C.proj := by
  have hc : C.HZ *ᵥ (C.HXᵀ *ᵥ g) = 0 := by
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_transpose C.HZ, ← Matrix.transpose_mul, C.orth,
      Matrix.transpose_zero, Matrix.zero_mulVec]
  have h1 : zMeas C.HZ 0 * shift (C.HXᵀ *ᵥ g) = shift (C.HXᵀ *ᵥ g) * zMeas C.HZ 0 := by
    rw [zMeas_mul_shift, hc, add_zero]
  rw [proj, M, ← mul_assoc, ← h1, mul_assoc, shift_row_mul_xMeas, zero_dotProduct]
  simp [bitSign]

theorem zph_stab_mul_proj (g : QZ → F2) : zph (C.HZᵀ *ᵥ g) * C.proj = C.proj := by
  rw [proj, M, ← mul_assoc, zph_row_mul_zMeas, zero_dotProduct]
  simp [bitSign]

theorem W_stab_mul_proj (gx : QX → F2) (gz : QZ → F2) :
    W (C.HXᵀ *ᵥ gx) (C.HZᵀ *ᵥ gz) * C.proj = C.proj := by
  rw [W, mul_assoc, zph_stab_mul_proj, shift_stab_mul_proj]

theorem shift_row_mulVec {φ : (P → F2) → ℂ} (hφ : φ ∈ C.space) (c : QX) :
    shift (C.HX c) *ᵥ φ = φ := by
  rw [mem_space] at hφ
  rw [← row_eq C.HX c, ← hφ, Matrix.mulVec_mulVec, shift_stab_mul_proj]

theorem zph_row_mulVec {φ : (P → F2) → ℂ} (hφ : φ ∈ C.space) (c : QZ) :
    zph (C.HZ c) *ᵥ φ = φ := by
  classical
  rw [mem_space] at hφ
  rw [← row_eq C.HZ c, ← hφ, Matrix.mulVec_mulVec, zph_stab_mul_proj]

theorem proj_mul_shift_xL : C.proj * shift C.xL = shift C.xL * C.proj := by
  have h := M_mul_W C.HZ C.HX 0 0 C.xL 0
  rw [W, ZFrame.zph_zero, mul_one, C.hxL, Matrix.mulVec_zero, add_zero, add_zero] at h
  exact h

theorem proj_mul_zph_zL : C.proj * zph C.zL = zph C.zL * C.proj := by
  have h := M_mul_W C.HZ C.HX 0 0 0 C.zL
  rw [W, ZFrame.shift_zero', one_mul, C.hzL, Matrix.mulVec_zero, add_zero, add_zero] at h
  exact h

theorem shift_mulVec_apply (u : P → F2) (φ : (P → F2) → ℂ) (x : P → F2) :
    (shift u *ᵥ φ) x = φ (x + u) := by
  simp only [Matrix.mulVec, dotProduct, shift_apply', ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (x + u)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro y _ hy
    exact ite_eq_right fun h => hy (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · simp

theorem zph_mulVec_apply (v : P → F2) (φ : (P → F2) → ℂ) (x : P → F2) :
    (zph v *ᵥ φ) x = bitSign (v ⬝ᵥ x) * φ x := by
  rw [ZFrame.zph_eq, Matrix.mulVec_diagonal]

theorem zMeas_mul_proj : zMeas C.HZ 0 * C.proj = C.proj := by
  rw [proj, M, ← mul_assoc, zMeas_mul_zMeas, ite_eq_left rfl]

/-- The encoded `|0̄⟩`: the code projector applied to `|0…0⟩`. -/
noncomputable def ket0 : (P → F2) → ℂ := C.proj *ᵥ Pi.single 0 1

/-- The encoded magic state `α |0̄⟩ + β |1̄⟩`, with `|1̄⟩ = X̄ |0̄⟩`. -/
noncomputable def magic (α β : ℂ) : (P → F2) → ℂ := α • C.ket0 + β • (shift C.xL *ᵥ C.ket0)

theorem ket0_mem : C.ket0 ∈ C.space := C.proj_mem _

theorem zph_zL_ket0 : zph C.zL *ᵥ C.ket0 = C.ket0 := by
  have h0 : zph C.zL *ᵥ (Pi.single 0 1 : (P → F2) → ℂ) = Pi.single 0 1 := by
    funext x
    rw [zph_mulVec_apply]
    by_cases hx : x = 0
    · subst hx
      simp [bitSign]
    · simp [hx]
  rw [ket0, Matrix.mulVec_mulVec, ← proj_mul_zph_zL, ← Matrix.mulVec_mulVec, h0]

theorem shift_xL_mem {ψ : (P → F2) → ℂ} (hψ : ψ ∈ C.space) : shift C.xL *ᵥ ψ ∈ C.space := by
  rw [mem_space] at hψ ⊢
  rw [Matrix.mulVec_mulVec, proj_mul_shift_xL, ← Matrix.mulVec_mulVec, hψ]

theorem magic_mem (α β : ℂ) : C.magic α β ∈ C.space :=
  C.space.add_mem (C.space.smul_mem _ C.ket0_mem) (C.space.smul_mem _ (C.shift_xL_mem C.ket0_mem))

/-- **A code vector with `Z̄ = +1` is determined by one amplitude.** It is supported on the
products of `X` checks (one logical qubit: `stabX`) and constant there. -/
theorem apply_eq_of_mem {φ : (P → F2) → ℂ} (hφ : φ ∈ C.space) (hz : zph C.zL *ᵥ φ = φ)
    (x : P → F2) : φ x = if C.HZ *ᵥ x = 0 ∧ C.zL ⬝ᵥ x = 0 then φ 0 else 0 := by
  have hZ : zMeas C.HZ 0 *ᵥ φ = φ := by
    rw [mem_space] at hφ
    rw [← hφ, Matrix.mulVec_mulVec, zMeas_mul_proj]
  split_ifs with h
  · obtain ⟨g, hg⟩ := C.stabX x h.1 h.2
    have hs : (shift (C.HXᵀ *ᵥ g) * C.proj) *ᵥ φ = C.proj *ᵥ φ := by
      rw [C.shift_stab_mul_proj]
    rw [mem_space] at hφ
    rw [← Matrix.mulVec_mulVec, hφ] at hs
    have := congrFun hs 0
    rw [shift_mulVec_apply, zero_add, hg] at this
    exact this
  · by_cases h1 : C.HZ *ᵥ x = 0
    · have h2 : C.zL ⬝ᵥ x = 1 := by
        rcases F2.eq_zero_or_eq_one (C.zL ⬝ᵥ x) with h2 | h2
        · exact absurd ⟨h1, h2⟩ h
        · exact h2
      have := congrFun hz x
      rw [zph_mulVec_apply, h2] at this
      have hb : bitSign 1 = -1 := by simp [bitSign, show (1 : F2).val = 1 from rfl]
      rw [hb] at this
      linear_combination (-1 / 2 : ℂ) * this
    · rw [← hZ]
      simp [zMeas, Matrix.mulVec_diagonal, h1]

theorem ket0_zero_ne : C.ket0 0 ≠ 0 := by
  rw [ket0, proj, M, ← Matrix.mulVec_mulVec]
  simp only [zMeas, Matrix.mulVec_diagonal, Matrix.mulVec_zero, ↓reduceIte, one_mul]
  rw [xMeas, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec,
    Finset.sum_apply]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero two_ne_zero)) ?_
  have e : ∀ g : QX → F2, ((bitSign ((0 : QX → F2) ⬝ᵥ g) • shift (C.HXᵀ *ᵥ g)) *ᵥ
      (Pi.single 0 1 : (P → F2) → ℂ)) 0 = if C.HXᵀ *ᵥ g = 0 then 1 else 0 := by
    intro g
    rw [Matrix.smul_mulVec, Pi.smul_apply, shift_mulVec_apply, zero_dotProduct, zero_add]
    simp [bitSign, Pi.single_apply]
  simp only [e]
  rw [Finset.sum_boole]
  exact_mod_cast (Finset.card_pos.mpr ⟨0, by simp⟩).ne'

theorem ket0_ne : C.ket0 ≠ 0 := fun h => C.ket0_zero_ne (by rw [h]; rfl)

/-- **Uniqueness of `|0̄⟩`**: a code vector with `Z̄ = +1` is a multiple of `ket0`. -/
theorem eq_smul_ket0 {φ : (P → F2) → ℂ} (hφ : φ ∈ C.space) (hz : zph C.zL *ᵥ φ = φ) :
    φ = (φ 0 / C.ket0 0) • C.ket0 := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, C.apply_eq_of_mem hφ hz x,
    C.apply_eq_of_mem C.ket0_mem C.zph_zL_ket0 x]
  split_ifs
  · field_simp [C.ket0_zero_ne]
  · simp

end Code

/-! ### The decoding problem of a growth step and its residual -/

section Decoding

variable {P : Type} [Fintype P] {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The one-row observable matrix of a logical operator. -/
def rowMat (lo : P → F2) : Matrix Unit P F2 := fun _ q => lo q

omit [Fintype Q] [DecidableEq Q] in
theorem rowMat_mulVec (lo v : P → F2) : rowMat lo *ᵥ v = fun _ => lo ⬝ᵥ v := rfl

/-- **The decoding problem of one error type of a growth step**: `T + 1` noisy rounds of the
checks `B` of the grown code and a perfect readout, the checks with `old c` (deterministic on the
input) having a first-round detector and the others (random first value) none, with observable
the logical operator `lo` of the other type. This is `LatticeSurgery.DeformDem.problem` without
a cut. -/
abbrev prob (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2) (T : ℕ) :=
  LatticeSurgery.DeformDem.problem B B (fun c => old c = true) (rowMat lo) T

/-- The record seen by the decoder: the reports of the noisy rounds, then the perfect readout. -/
def rec {T : ℕ} (o : Fin (T + 1) → Q → F2) (w : Q → F2) : Fin (T + 2) → Q → F2 :=
  fun i => if h : i.val < T + 1 then o ⟨i.val, h⟩ else w

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem detect_u {T : ℕ} (B : Matrix Q P F2) (old : Q → Prop) [DecidablePred old]
    (r : Fin (T + 2) → Q → F2) (u : P → F2) (κ : Q → F2) [Fintype P] :
    LatticeSurgery.DeformDem.detect B B old r u κ =
      LatticeSurgery.DeformDem.detect B B old r 0 κ := by
  funext k
  simp only [LatticeSurgery.DeformDem.detect, CharTwo.add_self_eq_zero, zero_mul,
    Finset.sum_const_zero, add_zero]

/-- The frame correction of a growth step for one error type, computed from the record: the
frame of the decoder's estimate, followed by the gauge operator `gg` that fixes the random first
values of the new checks. -/
noncomputable def corr {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2)
    (gg : (Q → F2) → P → F2) (dec : Decoder (prob B old lo T)) (o : Fin (T + 1) → Q → F2)
    (w : Q → F2) : P → F2 :=
  let fh := dec.decode (LatticeSurgery.DeformDem.detect B B (fun c => old c = true) (rec o w) 0 0)
  FrameDem.final fh + gg (w + B *ᵥ FrameDem.final fh)

/-- The failure of the decoder of one error type on the fault history `f`. -/
def Fails {T : ℕ} {B : Matrix Q P F2} {old : Q → Bool} {lo : P → F2}
    (dec : Decoder (prob B old lo T)) (f : FrameDem.Fault P Q T → F2) : Prop :=
  (prob B old lo T).L *ᵥ (f + dec.decode ((prob B old lo T).H *ᵥ f)) ≠ 0

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem acc_succ {T : ℕ} (f : FrameDem.Fault P Q T → F2) (j : Fin T) :
    FrameDem.acc f j.succ.castSucc = FrameDem.data f j.succ.castSucc +
      FrameDem.acc f j.castSucc.castSucc := by
  rw [FrameDem.acc_pred f j.succ.castSucc (by simp)]
  congr 2

omit [Fintype P] [Fintype Q] [DecidableEq Q] in
theorem acc_final {T : ℕ} (f : FrameDem.Fault P Q T → F2) :
    FrameDem.data f (Fin.last (T + 1)) + FrameDem.acc f (Fin.last T).castSucc =
      FrameDem.final f := by
  rw [← FrameDem.acc_last, FrameDem.acc_pred f (Fin.last (T + 1)) (by simp)]
  congr 2

/-- A history with no detection event has zero final syndrome on the old checks. -/
theorem final_old_zero {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2)
    (δ : FrameDem.Fault P Q T → F2) (h : (prob B old lo T).H *ᵥ δ = 0) (c : Q)
    (hc : old c = true) : (B *ᵥ FrameDem.final δ) c = 0 := by
  rw [FrameDem.syndrome_final]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 := congrFun h (i, c)
  change (LatticeSurgery.DeformDem.detMat B B (fun c => old c = true) T *ᵥ δ) (i, c) = 0 at h1
  rw [LatticeSurgery.DeformDem.detMat_mulVec] at h1
  by_cases hi : i.val = 0
  · simpa [hi, hc] using h1
  · simpa [hi] using h1

/-- **The residual of a growth step decoder.** On a run whose reports are those of the fault
history `f` with random first values `s` (vanishing on the old checks), and whose decoder does
not fail, the correction `corr` plus the frame `final f` plus the gauge `gg s` of the random first
values has zero syndrome and does not flip `lo`. -/
theorem corr_resid {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2)
    (gg : (Q → F2) → P → F2) (hgg : ∀ s, (∀ c, old c = true → s c = 0) → B *ᵥ gg s = s)
    (hlo : ∀ s, lo ⬝ᵥ gg s = 0) (dec : Decoder (prob B old lo T)) (hdec : dec.IsConsistent)
    (f : FrameDem.Fault P Q T → F2) (hf : ¬ Fails dec f) (o : Fin (T + 1) → Q → F2)
    (w s : Q → F2) (hs : ∀ c, old c = true → s c = 0)
    (ho : ∀ j, o j + FrameDem.flip f j + B *ᵥ FrameDem.acc f j.castSucc = s)
    (hw : w + B *ᵥ FrameDem.final f = s) :
    B *ᵥ (corr B old lo gg dec o w + FrameDem.final f + gg s) = 0 ∧
      lo ⬝ᵥ (corr B old lo gg dec o w + FrameDem.final f + gg s) = 0 := by
  classical
  have hrec : rec o w = fun i => s + FrameDem.record B f i := by
    funext i
    unfold rec FrameDem.record
    split_ifs with hi
    · have h := ho ⟨i.val, hi⟩
      have hc : (⟨i.val, hi⟩ : Fin (T + 1)).castSucc = i := Fin.ext rfl
      rw [hc, add_assoc, vadd_eq_iff] at h
      rw [h, FrameDem.flipE, dite_eq_left hi, add_comm (FrameDem.flip f _)]
    · have hl : i = Fin.last (T + 1) := Fin.ext (by simp; omega)
      subst hl
      rw [vadd_eq_iff] at hw
      rw [hw, FrameDem.acc_last, FrameDem.flipE, dite_eq_right (by simp), add_zero]
  have hdet : LatticeSurgery.DeformDem.detect B B (fun c => old c = true) (rec o w) 0 0 =
      (prob B old lo T).H *ᵥ f := by
    rw [hrec, ← detect_u B _ _ (0 + FrameDem.data f 0) 0]
    exact LatticeSurgery.DeformDem.detect_tape f s 0 0 fun c hc => by simp [hs c hc]
  have hcorr : corr B old lo gg dec o w = FrameDem.final (dec.decode ((prob B old lo T).H *ᵥ f)) +
      gg (w + B *ᵥ FrameDem.final (dec.decode ((prob B old lo T).H *ᵥ f))) := by
    simp only [corr, hdet]
  set fh := dec.decode ((prob B old lo T).H *ᵥ f) with hfh
  have hδ : (prob B old lo T).H *ᵥ (f + fh) = 0 := by
    rw [Matrix.mulVec_add, hdec f, F2.vec_add_self]
  have hL : lo ⬝ᵥ FrameDem.final (f + fh) = 0 := by
    have h := not_not.mp hf
    change FrameDem.obsMat (rowMat lo) T *ᵥ (f + fh) = 0 at h
    rw [FrameDem.obsMat_mulVec, rowMat_mulVec] at h
    exact congrFun h ()
  have hw' : w = s + B *ᵥ FrameDem.final f := (vadd_eq_iff _ _ _).mp hw
  have ht : ∀ c, old c = true → (w + B *ᵥ FrameDem.final fh) c = 0 := by
    intro c hc
    have h1 := final_old_zero B old lo _ hδ c hc
    rw [FrameDem.final_add, Matrix.mulVec_add] at h1
    rw [hw', Pi.add_apply, Pi.add_apply, hs c hc, zero_add]
    simpa using h1
  rw [hcorr]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hgg _ ht, hgg s hs, hw']
    funext c
    simp only [Pi.add_apply, Pi.zero_apply]
    ring_nf
    simp [show (2 : F2) = 0 from rfl]
  · rw [dotProduct_add, dotProduct_add, dotProduct_add, hlo, hlo, add_zero, add_zero, add_comm,
      ← dotProduct_add, ← FrameDem.final_add, hL]

end Decoding

/-! ### Gadgets between registers -/

/-- **A gadget from the code space `S` of the register `V` to the code space `S'` of `V'`**: on
run `ω` it applies `op ω`; unless it fails it acts on `S` as a scalar multiple of the fixed ideal
operation `ideal`, which maps `S` into `S'`. -/
structure Gadget (Ω : Type*) (V V' : Type*) [Fintype V] (S : Submodule ℂ (V → ℂ))
    (S' : Submodule ℂ (V' → ℂ)) where
  /-- The operator applied on run `ω`. -/
  op : Ω → Matrix V' V ℂ
  /-- The ideal operation. -/
  ideal : Matrix V' V ℂ
  /-- The failure event. -/
  fails : Ω → Prop
  law : ∀ ω, ¬ fails ω → ∃ κ : ℂ, ∀ ψ ∈ S, op ω *ᵥ ψ = κ • (ideal *ᵥ ψ)
  maps : ∀ ψ ∈ S, ideal *ᵥ ψ ∈ S'

namespace Gadget

variable {Ω V V' V'' : Type*} [Fintype V] [Fintype V'] {S : Submodule ℂ (V → ℂ)}
  {S' : Submodule ℂ (V' → ℂ)} {S'' : Submodule ℂ (V'' → ℂ)}

/-- Two gadgets in sequence (the first one first). -/
def comp (g : Gadget Ω V V' S S') (h : Gadget Ω V' V'' S' S'') : Gadget Ω V V'' S S'' where
  op ω := h.op ω * g.op ω
  ideal := h.ideal * g.ideal
  fails ω := g.fails ω ∨ h.fails ω
  law ω hf := by
    rw [not_or] at hf
    obtain ⟨κ₁, h₁⟩ := g.law ω hf.1
    obtain ⟨κ₂, h₂⟩ := h.law ω hf.2
    refine ⟨κ₁ * κ₂, fun ψ hψ => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁ ψ hψ, Matrix.mulVec_smul,
      h₂ _ (g.maps ψ hψ), smul_smul, mul_comm]
  maps ψ hψ := by
    rw [← Matrix.mulVec_mulVec]
    exact h.maps _ (g.maps ψ hψ)

/-- A noiseless operation (e.g. the preparation of fresh qubits) as a gadget that never
fails. -/
def ofIdeal (E : Matrix V' V ℂ) (hE : ∀ ψ ∈ S, E *ᵥ ψ ∈ S') : Gadget Ω V V' S S' where
  op _ := E
  ideal := E
  fails _ := False
  law _ _ := ⟨1, fun ψ _ => by rw [one_smul]⟩
  maps := hE

end Gadget

/-! ### A growth step -/

/-- **The data of a growth step.** A grown CSS code with one logical qubit (`Code`), the
subspace `Sin` of its register on which the step starts (the small code with the new qubits
prepared), and:

* the **old** checks (`oldX`, `oldZ`), which act trivially on `Sin` (their first value is
  known, `0`); the other checks are new and their first value is random;
* **gauge operators**: for every outcome `s` of the `X` checks that vanishes on the old ones, a
  `Z`-type operator `gX s` with syndrome `s` that acts trivially on `Sin` and commutes with
  `X̄`; dually `gZ` for the `Z` checks. They fix the random first values of the new checks. -/
structure Growth (P QX QZ : Type) [Fintype P] [DecidableEq P] [Fintype QX] [Fintype QZ]
    extends Code P QX QZ where
  /-- The input subspace of the register. -/
  Sin : Submodule ℂ ((P → F2) → ℂ)
  /-- The old `X` checks. -/
  oldX : QX → Bool
  /-- The old `Z` checks. -/
  oldZ : QZ → Bool
  fixX : ∀ c, oldX c = true → ∀ ψ ∈ Sin, shift (HX c) *ᵥ ψ = ψ
  fixZ : ∀ c, oldZ c = true → ∀ ψ ∈ Sin, zph (HZ c) *ᵥ ψ = ψ
  /-- The `Z`-type gauge operators of the `X` checks. -/
  gX : (QX → F2) → P → F2
  gX_syn : ∀ s, (∀ c, oldX c = true → s c = 0) → HX *ᵥ gX s = s
  gX_fix : ∀ s, ∀ ψ ∈ Sin, zph (gX s) *ᵥ ψ = ψ
  gX_xL : ∀ s, xL ⬝ᵥ gX s = 0
  /-- The `X`-type gauge operators of the `Z` checks. -/
  gZ : (QZ → F2) → P → F2
  gZ_syn : ∀ s, (∀ c, oldZ c = true → s c = 0) → HZ *ᵥ gZ s = s
  gZ_fix : ∀ s, ∀ ψ ∈ Sin, shift (gZ s) *ᵥ ψ = ψ
  gZ_zL : ∀ s, zL ⬝ᵥ gZ s = 0

namespace Growth

variable {P : Type} [Fintype P] [DecidableEq P] {QX QZ : Type} [Fintype QX] [DecidableEq QX]
  [Fintype QZ] [DecidableEq QZ] (G : Growth P QX QZ)

omit [Fintype P] [DecidableEq P] in
theorem neg_eq_self_zero {v : (P → F2) → ℂ} (h : v = (-1 : ℂ) • v) : v = 0 := by
  funext x
  have := congrFun h x
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simp only [Pi.zero_apply]
  linear_combination (1 / 2 : ℂ) * this

theorem bitSign_one : bitSign 1 = -1 := by simp [bitSign, show (1 : F2).val = 1 from rfl]

omit [DecidableEq QZ] in
/-- **The first round on the input.** Measuring all checks of the grown code on a state of
`Sin` gives `0` unless the outcomes of the old checks are trivial, and otherwise the gauge
operators of the outcomes applied to the projection onto the grown code. -/
theorem M_mulVec_Sin {ψ : (P → F2) → ℂ} (hψ : ψ ∈ G.Sin) (sZ : QZ → F2) (sX : QX → F2) :
    M G.HZ G.HX sZ sX *ᵥ ψ = if (∀ c, G.oldZ c = true → sZ c = 0) ∧
      (∀ c, G.oldX c = true → sX c = 0) then W (G.gZ sZ) (G.gX sX) *ᵥ (G.proj *ᵥ ψ) else 0 := by
  classical
  split_ifs with h
  · have hW : W (G.gZ sZ) (G.gX sX) *ᵥ ψ = ψ := by
      rw [W, ← Matrix.mulVec_mulVec, G.gX_fix _ _ hψ, G.gZ_fix _ _ hψ]
    conv_lhs => rw [← hW]
    rw [Matrix.mulVec_mulVec, M_mul_W, G.gZ_syn _ h.1, G.gX_syn _ h.2, F2.vec_add_self,
      F2.vec_add_self, ← Matrix.mulVec_mulVec]
    rfl
  · rcases not_and_or.mp h with h | h
    · push Not at h
      obtain ⟨c, hc, hs⟩ := h
      have hz : zMeas G.HZ sZ *ᵥ ψ = 0 := by
        have h1 := G.fixZ c hc ψ hψ
        rw [← row_eq G.HZ c] at h1
        refine neg_eq_self_zero ?_
        conv_lhs => rw [← h1]
        rw [Matrix.mulVec_mulVec, zMeas_mul_zph, zph_row_mul_zMeas, dotProduct_single,
          mul_one, F2.eq_one_of_ne_zero hs, bitSign_one, Matrix.smul_mulVec]
      rw [M, zMeas_mul_xMeas G.orth, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    · push Not at h
      obtain ⟨c, hc, hs⟩ := h
      have hx : xMeas G.HX sX *ᵥ ψ = 0 := by
        have h1 := G.fixX c hc ψ hψ
        rw [← row_eq G.HX c] at h1
        refine neg_eq_self_zero ?_
        conv_lhs => rw [← h1]
        rw [Matrix.mulVec_mulVec, xMeas_mul_shift, shift_row_mul_xMeas, dotProduct_single,
          mul_one, F2.eq_one_of_ne_zero hs, bitSign_one, Matrix.smul_mulVec]
      rw [M, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

variable {T : ℕ}

/-- **Round `i` of the growth step**: the data errors `X^{x} Z^{z}` of the fault histories
`fX` (`X` errors, flips of the `Z`-check reports) and `fZ` before the round, then the joint
measurement of all checks of the grown code, whose outcomes are reported as `oZ i`, `oX i` (the
true outcomes are the reports plus the flips). -/
noncomputable def round (fX : FrameDem.Fault P QZ T → F2) (fZ : FrameDem.Fault P QX T → F2)
    (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2) (i : Fin (T + 1)) :
    Matrix (P → F2) (P → F2) ℂ :=
  M G.HZ G.HX (oZ i + FrameDem.flip fX i) (oX i + FrameDem.flip fZ i) *
    W (FrameDem.data fX i.castSucc) (FrameDem.data fZ i.castSucc)

/-- The noisy rounds `0, …, i`. -/
noncomputable def rounds (fX : FrameDem.Fault P QZ T → F2) (fZ : FrameDem.Fault P QX T → F2)
    (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2) :
    Fin (T + 1) → Matrix (P → F2) (P → F2) ℂ :=
  fun i => Fin.induction (motive := fun _ => Matrix (P → F2) (P → F2) ℂ)
    (G.round fX fZ oZ oX 0) (fun j R => G.round fX fZ oZ oX j.succ * R) i

/-- The ideal first outcomes of the `Z` checks of a run (random on the new checks). -/
def sZ0 (fX : FrameDem.Fault P QZ T → F2) (oZ : Fin (T + 1) → QZ → F2) : QZ → F2 :=
  oZ 0 + FrameDem.flip fX 0 + G.HZ *ᵥ FrameDem.data fX 0

/-- The ideal first outcomes of the `X` checks of a run. -/
def sX0 (fZ : FrameDem.Fault P QX T → F2) (oX : Fin (T + 1) → QX → F2) : QX → F2 :=
  oX 0 + FrameDem.flip fZ 0 + G.HX *ᵥ FrameDem.data fZ 0

/-- The reports of rounds `≤ i` are those of the fault histories. -/
def Cons (fX : FrameDem.Fault P QZ T → F2) (fZ : FrameDem.Fault P QX T → F2)
    (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2) (i : Fin (T + 1)) : Prop :=
  ∀ j ≤ i, oZ j + FrameDem.flip fX j + G.HZ *ᵥ FrameDem.acc fX j.castSucc = G.sZ0 fX oZ ∧
    oX j + FrameDem.flip fZ j + G.HX *ᵥ FrameDem.acc fZ j.castSucc = G.sX0 fZ oX

omit [DecidableEq QZ] in
/-- **The noisy rounds**: a scalar times the accumulated errors after the ideal first round, the
scalar vanishing unless every report is that of the fault histories. -/
theorem rounds_eq (fX : FrameDem.Fault P QZ T → F2) (fZ : FrameDem.Fault P QX T → F2)
    (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2) (i : Fin (T + 1)) :
    ∃ c : ℂ, G.rounds fX fZ oZ oX i = c • (W (FrameDem.acc fX i.castSucc)
      (FrameDem.acc fZ i.castSucc) * M G.HZ G.HX (G.sZ0 fX oZ) (G.sX0 fZ oX)) ∧
      (c ≠ 0 → G.Cons fX fZ oZ oX i) := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨1, ?_, fun _ j hj => ?_⟩
    · simp only [rounds, Fin.induction_zero, round, one_smul, Fin.castSucc_zero,
        FrameDem.acc_zero]
      rw [M_mul_W]
      rfl
    · rw [Fin.le_zero_iff.mp hj]
      simp only [Fin.castSucc_zero, FrameDem.acc_zero]
      exact ⟨rfl, rfl⟩
  | succ j ih =>
    obtain ⟨c, hR, hc⟩ := ih
    set A := FrameDem.acc fX j.castSucc.castSucc
    set B := FrameDem.acc fZ j.castSucc.castSucc
    set d := FrameDem.data fX j.succ.castSucc
    set e := FrameDem.data fZ j.succ.castSucc
    have hA : FrameDem.acc fX j.succ.castSucc = d + A := acc_succ fX j
    have hB : FrameDem.acc fZ j.succ.castSucc = e + B := acc_succ fZ j
    set r := oZ j.succ + FrameDem.flip fX j.succ
    set r' := oX j.succ + FrameDem.flip fZ j.succ
    have hstep : G.rounds fX fZ oZ oX j.succ = G.round fX fZ oZ oX j.succ *
        G.rounds fX fZ oZ oX j.castSucc := by
      simp only [rounds, Fin.induction_succ]
    refine ⟨c * bitSign (e ⬝ᵥ A) * (if r + G.HZ *ᵥ (d + A) = G.sZ0 fX oZ ∧
      r' + G.HX *ᵥ (e + B) = G.sX0 fZ oX then 1 else 0), ?_, ?_⟩
    · rw [hstep, hR, round, Matrix.mul_smul, mul_assoc, ← mul_assoc (W d e), W_mul_W,
        smul_mul_assoc, Matrix.mul_smul, ← mul_assoc, M_mul_W, mul_assoc, M_mul_M G.orth, hA, hB,
        smul_smul]
      split_ifs with h
      · rw [mul_one, h.1, h.2]
      · simp
    · intro hc' k hk
      have hc0 : c ≠ 0 := fun h => hc' (by simp [h])
      have hcond : r + G.HZ *ᵥ (d + A) = G.sZ0 fX oZ ∧ r' + G.HX *ᵥ (e + B) = G.sX0 fZ oX := by
        by_contra hn
        exact hc' (by simp [hn])
      rcases (Fin.le_iff_val_le_val.mp hk).lt_or_eq with hlt | heq
      · exact hc hc0 k (Fin.le_iff_val_le_val.mpr (by simp at hlt ⊢; omega))
      · rw [show k = j.succ from Fin.ext heq, hA, hB]
        exact hcond

/-- **The Kraus operator of a noisy growth step**: `T + 1` noisy rounds, the data errors after
the last round, the perfect readout of all checks (outcomes `wZ`, `wX`), and the correction
`X^{cX} Z^{cZ}` computed from the record by the two spacetime decoders, each followed by the
gauge operator of the random first values (`corr`). -/
noncomputable def kraus (decX : Decoder (prob G.HZ G.oldZ G.zL T))
    (decZ : Decoder (prob G.HX G.oldX G.xL T)) (fX : FrameDem.Fault P QZ T → F2)
    (fZ : FrameDem.Fault P QX T → F2) (oZ : Fin (T + 1) → QZ → F2) (oX : Fin (T + 1) → QX → F2)
    (wZ : QZ → F2) (wX : QX → F2) : Matrix (P → F2) (P → F2) ℂ :=
  W (corr G.HZ G.oldZ G.zL G.gZ decX oZ wZ) (corr G.HX G.oldX G.xL G.gX decZ oX wX) *
    (M G.HZ G.HX wZ wX * (W (FrameDem.data fX (Fin.last (T + 1)))
      (FrameDem.data fZ (Fin.last (T + 1))) * G.rounds fX fZ oZ oX (Fin.last T)))

/-- **The law of a noisy growth step.** If neither decoder fails (and both are consistent),
the Kraus operator of every run acts on the input subspace `Sin` as a scalar multiple of the
projection onto the grown code: no frame is left. -/
theorem kraus_law (decX : Decoder (prob G.HZ G.oldZ G.zL T))
    (decZ : Decoder (prob G.HX G.oldX G.xL T)) (hX : decX.IsConsistent)
    (hZ : decZ.IsConsistent) {fX : FrameDem.Fault P QZ T → F2} {fZ : FrameDem.Fault P QX T → F2}
    (gx : ¬ Fails decX fX) (gz : ¬ Fails decZ fZ) (oZ : Fin (T + 1) → QZ → F2)
    (oX : Fin (T + 1) → QX → F2) (wZ : QZ → F2) (wX : QX → F2) :
    ∃ κ : ℂ, ∀ ψ ∈ G.Sin, G.kraus decX decZ fX fZ oZ oX wZ wX *ᵥ ψ = κ • (G.proj *ᵥ ψ) := by
  obtain ⟨c, hR, hcons⟩ := G.rounds_eq fX fZ oZ oX (Fin.last T)
  set sZ := G.sZ0 fX oZ
  set sX := G.sX0 fZ oX
  set cX := corr G.HZ G.oldZ G.zL G.gZ decX oZ wZ
  set cZ := corr G.HX G.oldX G.xL G.gX decZ oX wX
  set dl := FrameDem.data fX (Fin.last (T + 1))
  set el := FrameDem.data fZ (Fin.last (T + 1))
  set A := FrameDem.acc fX (Fin.last T).castSucc
  set F := FrameDem.final fX
  set E := FrameDem.final fZ
  have hK : G.kraus decX decZ fX fZ oZ oX wZ wX = (c * bitSign (el ⬝ᵥ A)) • (W cX cZ * (W F E *
      (if wZ + G.HZ *ᵥ F = sZ ∧ wX + G.HX *ᵥ E = sX then M G.HZ G.HX sZ sX else 0))) := by
    rw [kraus, hR, Matrix.mul_smul, ← mul_assoc (W dl el), W_mul_W, acc_final, acc_final,
      smul_mul_assoc]
    simp only [Matrix.mul_smul, smul_smul]
    rw [← mul_assoc (M _ _ wZ wX), M_mul_W, mul_assoc, M_mul_M G.orth]
    split_ifs with h
    · rw [h.1, h.2]
    · rfl
  by_cases hw : wZ + G.HZ *ᵥ F = sZ ∧ wX + G.HX *ᵥ E = sX
  swap
  · exact ⟨0, fun ψ _ => by rw [hK, ite_eq_right hw]; simp⟩
  by_cases hc : c = 0
  · exact ⟨0, fun ψ _ => by rw [hK, hc]; simp⟩
  by_cases hold : (∀ c, G.oldZ c = true → sZ c = 0) ∧ (∀ c, G.oldX c = true → sX c = 0)
  swap
  · refine ⟨0, fun ψ hψ => ?_⟩
    rw [hK, ite_eq_left hw, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      G.M_mulVec_Sin hψ, ite_eq_right hold]
    simp
  have hc' := hcons hc
  obtain ⟨hrX, hlX⟩ := corr_resid G.HZ G.oldZ G.zL G.gZ G.gZ_syn G.gZ_zL decX hX fX gx oZ wZ sZ
    hold.1 (fun j => (hc' j (Fin.le_last j)).1) hw.1
  obtain ⟨hrZ, hlZ⟩ := corr_resid G.HX G.oldX G.xL G.gX G.gX_syn G.gX_xL decZ hZ fZ gz oX wX sX
    hold.2 (fun j => (hc' j (Fin.le_last j)).2) hw.2
  obtain ⟨gx', hgx⟩ := G.stabX _ hrX hlX
  obtain ⟨gz', hgz⟩ := G.stabZ _ hrZ hlZ
  refine ⟨c * bitSign (el ⬝ᵥ A) * bitSign (cZ ⬝ᵥ F) * bitSign ((cZ + E) ⬝ᵥ G.gZ sZ),
    fun ψ hψ => ?_⟩
  rw [hK, ite_eq_left hw, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    G.M_mulVec_Sin hψ, ite_eq_left hold, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    W_mul_W, smul_mul_assoc, W_mul_W, smul_smul, Matrix.smul_mulVec, smul_smul, ← hgx, ← hgz,
    Matrix.mulVec_mulVec, G.W_stab_mul_proj]
  simp only [mul_assoc]

omit [DecidableEq QZ] in
/-- **The ideal growth is faithful**: the projection onto the grown code does not annihilate
any nonzero state of `Sin` (the measurement of all checks is complete, and every branch on
`Sin` is a Pauli image of the projection). -/
theorem proj_ne_zero {ψ : (P → F2) → ℂ} (hψ : ψ ∈ G.Sin) (hne : ψ ≠ 0) :
    G.proj *ᵥ ψ ≠ 0 := by
  classical
  intro h0
  apply hne
  have hsum := congrArg (· *ᵥ ψ) (sum_M G.HZ G.HX)
  simp only [Matrix.one_mulVec, Matrix.sum_mulVec] at hsum
  rw [← hsum]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => ?_
  rw [G.M_mulVec_Sin hψ, h0, Matrix.mulVec_zero, ite_self]

/-- **The noisy growth step as a gadget**: on run `ω`, the `X` faults sit at `locX ω` and the
`Z` faults at `locZ ω`, with reports `oZ ω`, `oX ω` and perfect readouts `wZ ω`, `wX ω`. Its ideal
operation is the projection onto the grown code; it fails when either decoder fails. -/
noncomputable def step {Ω : Type*} (decX : Decoder (prob G.HZ G.oldZ G.zL T))
    (decZ : Decoder (prob G.HX G.oldX G.xL T)) (hX : decX.IsConsistent)
    (hZ : decZ.IsConsistent) (locX : Ω → Finset (FrameDem.Fault P QZ T))
    (locZ : Ω → Finset (FrameDem.Fault P QX T)) (oZ : Ω → Fin (T + 1) → QZ → F2)
    (oX : Ω → Fin (T + 1) → QX → F2) (wZ : Ω → QZ → F2) (wX : Ω → QX → F2) :
    Gadget Ω (P → F2) (P → F2) G.Sin G.space where
  op ω := G.kraus decX decZ (F2.indicator (locX ω)) (F2.indicator (locZ ω)) (oZ ω) (oX ω) (wZ ω)
    (wX ω)
  ideal := G.proj
  fails ω := Fails decX (F2.indicator (locX ω)) ∨ Fails decZ (F2.indicator (locZ ω))
  law ω hf := by
    rw [not_or] at hf
    exact G.kraus_law decX decZ hX hZ hf.1 hf.2 _ _ _ _
  maps ψ _ := G.proj_mem ψ

omit [DecidableEq QZ] in
/-- **The ideal growth carries the encoded magic state of the small code to the encoded magic
state of the grown code**, up to a nonzero scalar. The input map `E` (the preparation of the
new qubits) maps the small code `C` into `Sin`, is injective, and carries the logical operators
of `C` to those of the grown code. -/
theorem proj_magic {Q RX RZ : Type} [Fintype Q] [DecidableEq Q] [Fintype RX] [DecidableEq RX]
    [Fintype RZ] (C : Code Q RX RZ) (E : Matrix (P → F2) (Q → F2) ℂ)
    (hE : ∀ φ ∈ C.space, E *ᵥ φ ∈ G.Sin) (hinj : ∀ φ, φ ≠ 0 → E *ᵥ φ ≠ 0)
    (hx : ∀ φ, E *ᵥ (shift C.xL *ᵥ φ) = shift G.xL *ᵥ (E *ᵥ φ))
    (hz : ∀ φ, E *ᵥ (zph C.zL *ᵥ φ) = zph G.zL *ᵥ (E *ᵥ φ)) (α β : ℂ) :
    ∃ l : ℂ, l ≠ 0 ∧ (G.proj * E) *ᵥ C.magic α β = l • G.magic α β := by
  set v := G.proj *ᵥ (E *ᵥ C.ket0) with hv
  have hvmem : v ∈ G.space := G.proj_mem _
  have hvz : zph G.zL *ᵥ v = v := by
    rw [hv, Matrix.mulVec_mulVec, ← G.proj_mul_zph_zL, ← Matrix.mulVec_mulVec, ← hz,
      C.zph_zL_ket0]
  have hv0 : v ≠ 0 := G.proj_ne_zero (hE _ C.ket0_mem) (hinj _ C.ket0_ne)
  obtain ⟨l, hl⟩ : ∃ l : ℂ, v = l • G.ket0 := ⟨_, G.eq_smul_ket0 hvmem hvz⟩
  have h2 : G.proj *ᵥ (shift G.xL *ᵥ (E *ᵥ C.ket0)) = shift G.xL *ᵥ v := by
    rw [hv, Matrix.mulVec_mulVec, G.proj_mul_shift_xL, ← Matrix.mulVec_mulVec]
  refine ⟨l, fun h0 => hv0 (by rw [hl, h0, zero_smul]), ?_⟩
  rw [Code.magic, Code.magic, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hx, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h2, ← hv,
    hl, Matrix.mulVec_smul, smul_add, smul_comm α, smul_comm β]

end Growth

/-! ### Preparing new qubits -/

section Prep

variable {Q P : Type} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]

/-- The qubits of `P` outside the image of `ι` (the new qubits). -/
def IsNew (ι : Q ↪ P) (p : P) : Prop := ∀ q, ι q ≠ p

instance (ι : Q ↪ P) : DecidablePred (IsNew ι) := fun _ => Fintype.decidableForallFintype

/-- The condition on a basis state `x` of the large register for the preparation: if `plus` is
false the new qubits are in `|0⟩`. -/
def PrepOK (ι : Q ↪ P) (plus : Bool) (x : P → F2) : Prop :=
  plus = true ∨ ∀ p, IsNew ι p → x p = 0

instance (ι : Q ↪ P) (plus : Bool) : DecidablePred (PrepOK ι plus) := fun _ =>
  instDecidableOr

/-- **Preparing the new qubits**: the map `|y⟩ ↦ |y⟩ ⊗ |0…0⟩` (`plus = false`) or
`|y⟩ ↦ |y⟩ ⊗ |+…+⟩` (unnormalized, `plus = true`) from the register `Q` to the register `P`
containing it through `ι`. -/
noncomputable def prep (ι : Q ↪ P) (plus : Bool) : Matrix (P → F2) (Q → F2) ℂ :=
  fun x y => if x ∘ ι = y ∧ PrepOK ι plus x then 1 else 0

theorem prep_mulVec_apply (ι : Q ↪ P) (plus : Bool) (ψ : (Q → F2) → ℂ) (x : P → F2) :
    (prep ι plus *ᵥ ψ) x = if PrepOK ι plus x then ψ (x ∘ ι) else 0 := by
  simp only [Matrix.mulVec, dotProduct, prep, ite_mul, one_mul, zero_mul]
  by_cases h : PrepOK ι plus x
  · simp only [h, and_true]
    rw [Finset.sum_ite_eq]
    simp
  · simp [h]

omit [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] in
theorem prepOK_add (ι : Q ↪ P) (plus : Bool) (u x : P → F2)
    (hu : plus = true ∨ ∀ p, IsNew ι p → u p = 0) : PrepOK ι plus (x + u) ↔ PrepOK ι plus x := by
  unfold PrepOK
  rcases hu with hu | hu
  · simp [hu]
  · constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr fun p hp => by simpa [hu p hp] using h p hp
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr fun p hp => by simp [hu p hp, h p hp]

/-- **An `X` operator commutes with the preparation** when it acts on new qubits only in `|+⟩`. -/
theorem shift_prep (ι : Q ↪ P) (plus : Bool) (u : P → F2)
    (hu : plus = true ∨ ∀ p, IsNew ι p → u p = 0) (ψ : (Q → F2) → ℂ) :
    shift u *ᵥ (prep ι plus *ᵥ ψ) = prep ι plus *ᵥ (shift (u ∘ ι) *ᵥ ψ) := by
  funext x
  rw [Code.shift_mulVec_apply, prep_mulVec_apply, prep_mulVec_apply]
  simp only [prepOK_add ι plus u x hu, Code.shift_mulVec_apply]
  rfl

omit [DecidableEq Q] in
theorem sum_split (ι : Q ↪ P) (v x : P → F2) :
    v ⬝ᵥ x = (v ∘ ι) ⬝ᵥ (x ∘ ι) + ∑ p ∈ univ.filter (IsNew ι), v p * x p := by
  have hc : (univ.map ι)ᶜ = univ.filter (IsNew ι) := by
    ext p
    simp [IsNew]
  rw [dotProduct, ← Finset.sum_add_sum_compl (univ.map ι), hc, Finset.sum_map]
  rfl

/-- **A `Z` operator commutes with the preparation** when it acts on new qubits only in `|0⟩`. -/
theorem zph_prep (ι : Q ↪ P) (plus : Bool) (v : P → F2)
    (hv : plus = false ∨ ∀ p, IsNew ι p → v p = 0) (ψ : (Q → F2) → ℂ) :
    zph v *ᵥ (prep ι plus *ᵥ ψ) = prep ι plus *ᵥ (zph (v ∘ ι) *ᵥ ψ) := by
  funext x
  rw [Code.zph_mulVec_apply, prep_mulVec_apply, prep_mulVec_apply, Code.zph_mulVec_apply]
  split_ifs with h
  · congr 2
    rw [sum_split ι v x]
    have : ∑ p ∈ univ.filter (IsNew ι), v p * x p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := (Finset.mem_filter.mp hp).2
      rcases hv with hv | hv
      · rcases h with h | h
        · simp [hv] at h
        · rw [h p hp', mul_zero]
      · rw [hv p hp', zero_mul]
    rw [this, add_zero]
  · simp

/-- The preparation is injective. -/
theorem prep_ne_zero (ι : Q ↪ P) (plus : Bool) {ψ : (Q → F2) → ℂ} (h : ψ ≠ 0) :
    prep ι plus *ᵥ ψ ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h
  intro h0
  set x : P → F2 := fun p => if hp : ∃ q, ι q = p then y hp.choose else 0
  have hx : x ∘ ι = y := by
    funext q
    have hq : ∃ q', ι q' = ι q := ⟨q, rfl⟩
    simp only [Function.comp_apply, x, dite_eq_left hq]
    rw [ι.injective hq.choose_spec]
  have hok : PrepOK ι plus x := Or.inr fun p hp => by
    simp only [x]
    rw [dite_eq_right (fun ⟨q, hq⟩ => hp q hq)]
  have := congrFun h0 x
  rw [prep_mulVec_apply, ite_eq_left hok, hx] at this
  exact hy this

end Prep

/-! ### Witnesses -/

section Witness

variable {P : Type} [Fintype P] [DecidableEq P] {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq P] in
/-- **Distance of a growth decoding problem.** If every error invisible to the old checks and
lighter than `d` commutes with `lo`, the problem has distance `d`, for every number of rounds. -/
theorem prob_distGE {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2) {d : ℕ}
    (hP : ∀ v : P → F2, (∀ c, old c = true → (B *ᵥ v) c = 0) → hammingNorm v < d →
      lo ⬝ᵥ v = 0) : (prob B old lo T).DistGE d :=
  LatticeSurgery.DeformDem.distGE (cut := fun _ => False)
    (fun v hv hw => funext fun _ => hP v hv hw) (fun _ _ _ => rfl) (fun _ _ h => h.elim)
    (fun _ _ h => h.elim)

/-- **Degree of a growth decoding problem** with checks of weight `≤ 4` on qubits in `≤ 2`
checks: `≤ 20`. -/
theorem prob_degree_le {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2)
    (hw : B.RowWeightLe 4) (hc : B.ColWeightLe 2) (f : FrameDem.Fault P Q T) :
    ((prob B old lo T).adjGraph.neighborFinset f).card ≤ 20 := by
  have h := LatticeSurgery.DeformDem.degree_le (old := fun c => old c = true) (Lo := rowMat lo)
    (T := T) hw hw hc hc f
  simpa using h

variable {Ω Loc : Type*} {path : Ω → Finset Loc}

/-- **The decoder of a growth step has a cluster witness**: with a cluster-halving (e.g.
minimum-weight) decoder, it fails with weight `clusterBound |Fault| 20 d p`. -/
theorem witnessed_fails {T : ℕ} (B : Matrix Q P F2) (old : Q → Bool) (lo : P → F2)
    (dec : Decoder (prob B old lo T)) (hdec : dec.IsClusterHalving) (hw : B.RowWeightLe 4)
    (hc : B.ColWeightLe 2) {d : ℕ} (hd : 1 ≤ d)
    (hP : ∀ v : P → F2, (∀ c, old c = true → (B *ᵥ v) c = 0) → hammingNorm v < d →
      lo ⬝ᵥ v = 0) (emb : FrameDem.Fault P Q T ↪ Loc) {p : ℝ} (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p < 1) (loc : Ω → Finset (FrameDem.Fault P Q T))
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) :
    SurfaceComputation.Witnessed path (fun _ => p) (univ.map emb)
      (fun ω => Fails dec (F2.indicator (loc ω)))
      (SurfaceComputation.clusterBound (Fintype.card (FrameDem.Fault P Q T)) 20 d p) :=
  SurfaceComputation.witnessed_decoder (prob B old lo T) hdec (prob_degree_le B old lo hw hc)
    (by norm_num) (prob_distGE B old lo hP) hd emb hp (by exact_mod_cast hr) loc hloc

end Witness

end CodeGrowth
