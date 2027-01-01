/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.TransversalSpread
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Transversal CNOT circuits as sector circuits

`AFT.SectorCircuit` (`FT/AlgorithmicFT/CNOT/TransversalSpread.lean`) describes one Pauli sector of a
transversal circuit by block matrices over `F₂`. Here a circuit of `AFT.TransversalCSSLayer`s
without transversal Hadamards is turned into its two sector circuits, and the block matrices are
shown to be the action of the layers on the Pauli operators (`AFT.TransversalCSSLayer.toPauliAut`):

* `X` sector: a transversal CNOT from block `c` to block `t` maps `x_t ↦ x_t + x_c`, the matrix
  `TransversalCSSLayer.xMat`;
* `Z` sector: it maps `z_c ↦ z_c + z_t`, the matrix `TransversalCSSLayer.zMat = xMatᵀ`.

Both matrices have row and column weight at most `2` (Zhou et al., arXiv:2406.17653v2, SI Lemma
*transversal*: a fault on one block spreads to at most two blocks per layer). With `a = 2` the
threshold of the sector theorem is `p₀ = zhouThreshold 3 (r + 2)`; on the surface code
(`r = 4`, `c = 2`) it is `p₀ = (1728 e)^{-2}`, and the theorem applies for
`p ≤ 3.8 · 10⁻⁸` (`AFT.lt_zhouThreshold_three_six`).

## Main results

* `AFT.TransversalCSSLayer.blockX_applyFun`, `AFT.TransversalCSSLayer.blockZ_applyFun`,
  `AFT.blockX_toPauliAutList`, `AFT.blockZ_toPauliAutList`: the block matrices are the action of
  the layers on the `X` and `Z` parts of a Pauli operator.
* `AFT.TransversalCSSLayer.xMat_rowWeightLe`, `xMat_colWeightLe`, `zMat_rowWeightLe`,
  `zMat_colWeightLe`: weights `≤ 2`.
* `AFT.CNOTCircuit`, `AFT.CNOTCircuit.xSector`, `AFT.CNOTCircuit.zSector`: a transversal CNOT
  circuit on a CSS code and its two sector circuits; `AFT.CNOTCircuit.prop_xSector`,
  `AFT.CNOTCircuit.prop_zSector`: the propagation matrices of the sectors are those of the layer
  sequence.
* `AFT.CNOTCircuit.xSector_tvDist_le`, `AFT.CNOTCircuit.zSector_tvDist_le`: SI Theorem 10 in
  total-variation form for each sector, with `t = 1`, `a = 2`.
* `AFT.CNOTCircuit.surface_xSector_tvDist_le`, `AFT.CNOTCircuit.surface_zSector_tvDist_le`,
  `AFT.CNOTCircuit.surface_tvDist_le_numeric`: the surface-code instances, with the numeric
  threshold.

**Scope restriction (transversal CNOT circuits, one sector):** layers with transversal `H` are
excluded (they exchange the sectors), each sector is a separate decoding problem, syndrome
extraction is ideal and the noise phenomenological; see
`docs/paper-gaps/zhou24_aft_boundary_cluster.tex`.
-/

open Finset Matrix
open ComposableFT (tvDist)

namespace AFT

/-- A row of a matrix supported on at most two given columns has weight at most `2`. -/
theorem hammingNorm_row_le_two {B : Type*} [Fintype B] (M : Matrix B B F2) (b : B)
    (u v : B) (h : ∀ c, M b c ≠ 0 → c = u ∨ c = v) : hammingNorm (M.row b) ≤ 2 := by
  classical
  refine (Finset.card_le_card (t := {u, v}) fun c hc => ?_).trans Finset.card_le_two
  have hc' : M b c ≠ 0 := (Finset.mem_filter.1 hc).2
  rcases h c hc' with rfl | rfl <;> simp

/-- A column of a matrix supported on at most two given rows has weight at most `2`. -/
theorem hammingNorm_col_le_two {B : Type*} [Fintype B] (M : Matrix B B F2) (c : B)
    (u v : B) (h : ∀ b, M b c ≠ 0 → b = u ∨ b = v) : hammingNorm (M.col c) ≤ 2 := by
  classical
  refine (Finset.card_le_card (t := {u, v}) fun b hb => ?_).trans Finset.card_le_two
  have hb' : M b c ≠ 0 := (Finset.mem_filter.1 hb).2
  rcases h b hb' with rfl | rfl <;> simp

/-- `∑ c, [c = b ∨ c₀ = c] v c = v b + v c₀` for `c₀ ≠ b`. -/
theorem sum_ite_or_mul {B : Type*} [Fintype B] [DecidableEq B] {b c₀ : B} (hne : c₀ ≠ b)
    (v : B → F2) : ∑ c, (if c = b ∨ c₀ = c then (1 : F2) else 0) * v c = v b + v c₀ := by
  have : ∀ c, (if c = b ∨ c₀ = c then (1 : F2) else 0) * v c =
      (if c = b then v c else 0) + (if c = c₀ then v c else 0) := by
    intro c
    by_cases h1 : c = b
    · subst h1; simp [hne, Ne.symm hne]
    · by_cases h2 : c = c₀
      · subst h2; simp [h1]
      · simp [h1, h2, Ne.symm h2]
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

namespace TransversalCSSLayer

variable {B : ℕ}

/-- A layer without transversal Hadamards (identities and disjoint transversal CNOTs). -/
def IsCNOTLayer (L : TransversalCSSLayer B) : Prop :=
  ∀ b, L.gate b ≠ .hadamard

/-- **The `X`-sector block matrix** of a transversal CNOT layer: the new `X` error of block `b` is
`∑ c, xMat b c · x_c`; a CNOT from `c` to `t` adds `x_c` to `x_t`. -/
def xMat (L : TransversalCSSLayer B) : Matrix (Fin B) (Fin B) F2 :=
  fun b c => if c = b ∨ L.gate b = .cnotTgt c then 1 else 0

/-- **The `Z`-sector block matrix** of a transversal CNOT layer: a CNOT from `c` to `t` adds `z_t`
to `z_c`. -/
def zMat (L : TransversalCSSLayer B) : Matrix (Fin B) (Fin B) F2 :=
  fun b c => if c = b ∨ L.gate b = .cnotCtrl c then 1 else 0

theorem partner_of_cnotTgt (L : TransversalCSSLayer B) {b c : Fin B} (h : L.gate b = .cnotTgt c) :
    L.partner b = c := by
  simp [partner, h]

theorem partner_of_cnotCtrl (L : TransversalCSSLayer B) {b c : Fin B}
    (h : L.gate b = .cnotCtrl c) : L.partner b = c := by
  simp [partner, h]

/-- The `Z`-sector matrix is the transpose of the `X`-sector matrix. -/
theorem zMat_eq_transpose (L : TransversalCSSLayer B) : L.zMat = L.xMatᵀ := by
  ext b c
  simp only [zMat, xMat, transpose_apply]
  congr 1
  apply propext
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (L.ctrl_pair b c h).2
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr (L.tgt_pair c b h).2

theorem xMat_rowWeightLe (L : TransversalCSSLayer B) : L.xMat.RowWeightLe 2 := fun b =>
  hammingNorm_row_le_two _ b b (L.partner b) fun c hc => by
    simp only [xMat, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hc
    rcases hc with h | h
    · exact Or.inl h
    · exact Or.inr (L.partner_of_cnotTgt h).symm

theorem xMat_colWeightLe (L : TransversalCSSLayer B) : L.xMat.ColWeightLe 2 := fun c =>
  hammingNorm_col_le_two _ c c (L.partner c) fun b hb => by
    simp only [xMat, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hb
    rcases hb with h | h
    · exact Or.inl h.symm
    · exact Or.inr (L.partner_of_cnotCtrl (L.tgt_pair b c h).2).symm

theorem zMat_rowWeightLe (L : TransversalCSSLayer B) : L.zMat.RowWeightLe 2 := by
  rw [zMat_eq_transpose, rowWeightLe_transpose]; exact L.xMat_colWeightLe

theorem zMat_colWeightLe (L : TransversalCSSLayer B) : L.zMat.ColWeightLe 2 := by
  rw [zMat_eq_transpose, colWeightLe_transpose]; exact L.xMat_rowWeightLe

end TransversalCSSLayer

/-- The `X` part of a multi-block Pauli operator as a block matrix. -/
def blockX {B : ℕ} {ι : Type*} [Fintype ι] (P : Pauli (Fin B × ι)) : Matrix (Fin B) ι F2 :=
  Matrix.of fun b i => P.x (b, i)

/-- The `Z` part of a multi-block Pauli operator as a block matrix. -/
def blockZ {B : ℕ} {ι : Type*} [Fintype ι] (P : Pauli (Fin B × ι)) : Matrix (Fin B) ι F2 :=
  Matrix.of fun b i => P.z (b, i)

namespace TransversalCSSLayer

variable {B : ℕ} {ι : Type*} [Fintype ι]

/-- **The `X`-sector matrix is the action of the layer on `X` parts.** -/
theorem blockX_applyFun (L : TransversalCSSLayer B) (hL : L.IsCNOTLayer)
    (P : Pauli (Fin B × ι)) : blockX (L.applyFun P) = L.xMat * blockX P := by
  ext b i
  simp only [blockX, Matrix.of_apply, Matrix.mul_apply, xMat, applyFun]
  cases hg : L.gate b with
  | id => simp
  | hadamard => exact absurd hg (hL b)
  | cnotCtrl t => simp
  | cnotTgt c =>
    simp only [BlockGate.cnotTgt.injEq]
    rw [sum_ite_or_mul (L.tgt_pair b c hg).1 fun c' => P.x (c', i)]

/-- **The `Z`-sector matrix is the action of the layer on `Z` parts.** -/
theorem blockZ_applyFun (L : TransversalCSSLayer B) (hL : L.IsCNOTLayer)
    (P : Pauli (Fin B × ι)) : blockZ (L.applyFun P) = L.zMat * blockZ P := by
  ext b i
  simp only [blockZ, Matrix.of_apply, Matrix.mul_apply, zMat, applyFun]
  cases hg : L.gate b with
  | id => simp
  | hadamard => exact absurd hg (hL b)
  | cnotCtrl t =>
    simp only [BlockGate.cnotCtrl.injEq]
    rw [sum_ite_or_mul (L.ctrl_pair b t hg).1.symm fun c' => P.z (c', i)]
  | cnotTgt c => simp

end TransversalCSSLayer

/-- The `X`-sector matrix of a sequence of layers, applied in list order (head first). -/
def listXMat {B : ℕ} : List (TransversalCSSLayer B) → Matrix (Fin B) (Fin B) F2
  | [] => 1
  | L :: Ls => listXMat Ls * L.xMat

/-- The `Z`-sector matrix of a sequence of layers, applied in list order (head first). -/
def listZMat {B : ℕ} : List (TransversalCSSLayer B) → Matrix (Fin B) (Fin B) F2
  | [] => 1
  | L :: Ls => listZMat Ls * L.zMat

theorem listXMat_concat {B : ℕ} (Ls : List (TransversalCSSLayer B)) (L : TransversalCSSLayer B) :
    listXMat (Ls.concat L) = L.xMat * listXMat Ls := by
  induction Ls with
  | nil => simp [listXMat]
  | cons L' Ls ih => simp only [List.concat_eq_append, List.cons_append, listXMat] at ih ⊢;
                     rw [ih, Matrix.mul_assoc]

theorem listZMat_concat {B : ℕ} (Ls : List (TransversalCSSLayer B)) (L : TransversalCSSLayer B) :
    listZMat (Ls.concat L) = L.zMat * listZMat Ls := by
  induction Ls with
  | nil => simp [listZMat]
  | cons L' Ls ih => simp only [List.concat_eq_append, List.cons_append, listZMat] at ih ⊢;
                     rw [ih, Matrix.mul_assoc]

/-- **The `X` parts of a Pauli operator propagate through a transversal CNOT circuit by the
product of the `X`-sector matrices.** -/
theorem blockX_toPauliAutList {B : ℕ} {ι : Type*} [Fintype ι] (Ls : List (TransversalCSSLayer B))
    (hLs : ∀ L ∈ Ls, L.IsCNOTLayer) (P : Pauli (Fin B × ι)) :
    blockX (toPauliAutList Ls P) = listXMat Ls * blockX P := by
  induction Ls generalizing P with
  | nil => simp [listXMat]
  | cons L Ls ih =>
    rw [toPauliAutList_cons, PauliAut.mul_apply, ih (fun L' h => hLs L' (List.mem_cons_of_mem _ h)),
      TransversalCSSLayer.toPauliAut_apply,
      L.blockX_applyFun (hLs L List.mem_cons_self), listXMat, Matrix.mul_assoc]

/-- **The `Z` parts of a Pauli operator propagate through a transversal CNOT circuit by the
product of the `Z`-sector matrices.** -/
theorem blockZ_toPauliAutList {B : ℕ} {ι : Type*} [Fintype ι] (Ls : List (TransversalCSSLayer B))
    (hLs : ∀ L ∈ Ls, L.IsCNOTLayer) (P : Pauli (Fin B × ι)) :
    blockZ (toPauliAutList Ls P) = listZMat Ls * blockZ P := by
  induction Ls generalizing P with
  | nil => simp [listZMat]
  | cons L Ls ih =>
    rw [toPauliAutList_cons, PauliAut.mul_apply, ih (fun L' h => hLs L' (List.mem_cons_of_mem _ h)),
      TransversalCSSLayer.toPauliAut_apply,
      L.blockZ_applyFun (hLs L List.mem_cons_self), listZMat, Matrix.mul_assoc]

/-! ### Transversal CNOT circuits on a CSS code -/

/-- **A non-adaptive transversal CNOT circuit on `B` blocks of a CSS code** with check matrices
`HX`, `HZ` and logical representatives `xLog` (read by transversal `X` measurement) and `zLog`
(read by transversal `Z` measurement). Block `b` is initialized in `|+⟩` when `plusBlk b`, in `|0⟩`
otherwise, and measured transversally in the `X` basis when `xMeasBlk b`, in the `Z` basis
otherwise. -/
structure CNOTCircuit (B : ℕ) (ι κX κZ LX LZ : Type*) where
  /-- The number of layers. -/
  T : ℕ
  /-- The layers. -/
  layers : Fin T → TransversalCSSLayer B
  /-- No layer contains a transversal Hadamard. -/
  isCNOT : ∀ n, (layers n).IsCNOTLayer
  /-- The `X` checks. -/
  HX : Matrix κX ι F2
  /-- The `Z` checks. -/
  HZ : Matrix κZ ι F2
  /-- The logical `X̄` representatives (read by `X` measurement). -/
  xLog : Matrix LX ι F2
  /-- The logical `Z̄` representatives (read by `Z` measurement). -/
  zLog : Matrix LZ ι F2
  /-- The blocks initialized in `|+⟩`. -/
  plusBlk : Fin B → Bool
  /-- The blocks measured in the `X` basis. -/
  xMeasBlk : Fin B → Bool

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX] [DecidableEq LX] [Fintype LZ]
  [DecidableEq LZ] (C : CNOTCircuit B ι κX κZ LX LZ)

/-- **The `X` sector**: `X` errors, detected by the `Z` checks, read by the `Z̄` outputs of the
`Z`-measured blocks; frame variables on the `|+⟩` blocks. -/
def xSector : SectorCircuit (Fin B) ι κZ LZ where
  T := C.T
  layer n := (C.layers n).xMat
  check := C.HZ
  logical := C.zLog
  frameBlk := C.plusBlk
  measBlk b := !C.xMeasBlk b

/-- **The `Z` sector**: `Z` errors, detected by the `X` checks, read by the `X̄` outputs of the
`X`-measured blocks; frame variables on the `|0⟩` blocks. -/
def zSector : SectorCircuit (Fin B) ι κX LX where
  T := C.T
  layer n := (C.layers n).zMat
  check := C.HX
  logical := C.xLog
  frameBlk b := !C.plusBlk b
  measBlk := C.xMeasBlk

/-- The layer list of the circuit. -/
def layerList : List (TransversalCSSLayer B) :=
  List.ofFn C.layers

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ]
  [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] in
theorem prop_xSector_aux (n : ℕ) (hn : n ≤ C.T) :
    C.xSector.prop n = listXMat (List.ofFn fun k : Fin n => C.layers (Fin.castLE hn k)) := by
  induction n with
  | zero => simp [SectorCircuit.prop, listXMat]
  | succ n ih =>
    rw [SectorCircuit.prop, ih (by omega), List.ofFn_succ', listXMat_concat]
    congr 1
    simp only [SectorCircuit.lay, xSector, show n < C.T by omega, ↓reduceDIte]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ]
  [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] in
theorem prop_zSector_aux (n : ℕ) (hn : n ≤ C.T) :
    C.zSector.prop n = listZMat (List.ofFn fun k : Fin n => C.layers (Fin.castLE hn k)) := by
  induction n with
  | zero => simp [SectorCircuit.prop, listZMat]
  | succ n ih =>
    rw [SectorCircuit.prop, ih (by omega), List.ofFn_succ', listZMat_concat]
    congr 1
    simp only [SectorCircuit.lay, zSector, show n < C.T by omega, ↓reduceDIte]
    rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ]
  [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] in
/-- **The `X` sector propagates errors as the circuit does**: the propagation matrix of the
sector over all layers is the `X`-sector matrix of the layer sequence, which is the action of
`toPauliAutList` on `X` parts (`blockX_toPauliAutList`). -/
theorem prop_xSector : C.xSector.prop C.T = listXMat C.layerList :=
  C.prop_xSector_aux C.T le_rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ]
  [Fintype LX] [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] in
/-- The `Z`-sector analogue of `prop_xSector`. -/
theorem prop_zSector : C.zSector.prop C.T = listZMat C.layerList :=
  C.prop_zSector_aux C.T le_rfl

omit [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX]
  [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] in
/-- The `X` parts of a Pauli fault at the start of the circuit arrive at the end as given by the
propagation matrix of the `X` sector. -/
theorem blockX_toPauliAutList_layerList (P : Pauli (Fin B × ι)) :
    blockX (toPauliAutList C.layerList P) = C.xSector.prop C.T * blockX P := by
  rw [prop_xSector]
  refine blockX_toPauliAutList _ (fun L hL => ?_) P
  obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hL
  exact C.isCNOT n

omit [DecidableEq ι] [Fintype κX] [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX]
  [DecidableEq LX] [Fintype LZ] [DecidableEq LZ] in
/-- The `Z`-sector analogue of `blockX_toPauliAutList_layerList`. -/
theorem blockZ_toPauliAutList_layerList (P : Pauli (Fin B × ι)) :
    blockZ (toPauliAutList C.layerList P) = C.zSector.prop C.T * blockZ P := by
  rw [prop_zSector]
  refine blockZ_toPauliAutList _ (fun L hL => ?_) P
  obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hL
  exact C.isCNOT n

omit [Fintype κX] [DecidableEq κX] [Fintype LX] [DecidableEq LX] in
/-- **Zhou et al., arXiv:2406.17653v2, SI Theorem 10, total-variation form, `X` sector of a
transversal CNOT circuit** (`t = 1`, layers of weight `a = 2`). For a code whose `Z̄`
representatives are independent and detect every `X` logical of weight `< d`, checks `HZ` of row
weight `≤ r` and column weight `≤ c`, local stochastic noise of rate
`p < (121/144) zhouThreshold (max c 3) (r + 2)` and a minimum-weight decoder, the decoded `Z̄`
outputs are within `|faults| / (4 e (max c 3) (r + 2)) · (p/p₀)^{d/2}` of the ideal ones. -/
theorem xSector_tvDist_le {d r c : ℕ} (hd : 0 < d) (hrow : C.HZ.RowWeightLe r)
    (hcol : C.HZ.ColWeightLe c)
    (hdist : ∀ x : ι → F2, C.HZ *ᵥ x = 0 → ∀ ℓ, C.zLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.zLog ℓ)
    {dec : Decoder C.xSector.recordModel.problem} (hdec : dec.IsMinWeight)
    {w : Finset C.xSector.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c 3) (r + 2)) :
    tvDist (C.xSector.recordModel.noisyDist w dec.decode) C.xSector.recordModel.idealDist ≤
      (Fintype.card C.xSector.Mech : ℝ) /
          (4 * Real.exp 1 * ((max c 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max c 3) (r + 2)) ^ ((d : ℝ) / 2) :=
  C.xSector.tvDist_le_zhou (a := 2) hd (by norm_num) hrow hcol
    (fun n => (C.layers n).xMat_rowWeightLe) (fun n => (C.layers n).xMat_colWeightLe) hdist hind
    hdec hw hp0 hp

omit [Fintype κZ] [DecidableEq κZ] [Fintype LZ] [DecidableEq LZ] in
/-- **The `Z`-sector analogue of `xSector_tvDist_le`.** -/
theorem zSector_tvDist_le {d r c : ℕ} (hd : 0 < d) (hrow : C.HX.RowWeightLe r)
    (hcol : C.HX.ColWeightLe c)
    (hdist : ∀ x : ι → F2, C.HX *ᵥ x = 0 → ∀ ℓ, C.xLog ℓ ⬝ᵥ x ≠ 0 → d ≤ hammingNorm x)
    (hind : LinearIndependent F2 fun ℓ => C.xLog ℓ)
    {dec : Decoder C.zSector.recordModel.problem} (hdec : dec.IsMinWeight)
    {w : Finset C.zSector.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold (max c 3) (r + 2)) :
    tvDist (C.zSector.recordModel.noisyDist w dec.decode) C.zSector.recordModel.idealDist ≤
      (Fintype.card C.zSector.Mech : ℝ) /
          (4 * Real.exp 1 * ((max c 3 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) *
        (p / zhouThreshold (max c 3) (r + 2)) ^ ((d : ℝ) / 2) :=
  C.zSector.tvDist_le_zhou (a := 2) hd (by norm_num) hrow hcol
    (fun n => (C.layers n).zMat_rowWeightLe) (fun n => (C.layers n).zMat_colWeightLe) hdist hind
    hdec hw hp0 hp

end CNOTCircuit

/-! ### The surface code -/

theorem surfaceCodeXLog_ne_zero (m : ℕ) : surfaceCodeXLog m ≠ 0 := by
  intro h
  have := surfaceCodeZLog_dotProduct_xLog m
  rw [h, dotProduct_zero] at this
  exact zero_ne_one this

theorem surfaceCodeXLog_mem_C_Z_dual (m : ℕ) :
    surfaceCodeXLog m ∈ (surfaceCode m).C_Z.dual := by
  rw [← ofGenerator_surfaceCodeHZ, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact surfaceCodeHZ_mulVec_xLog m

/-- **Logical `Z` detection by `surfaceCodeXLog m`**: a `Z`-type operator commuting with all
`X` checks and anticommuting with `surfaceCodeXLog m` has weight at least `m + 1`. -/
theorem surfaceCode_zDistance_of_xLog_dotProduct_ne_zero (m : ℕ) {z : SurfaceQubit m → F2}
    (hX : surfaceCodeHX m *ᵥ z = 0) (hL : surfaceCodeXLog m ⬝ᵥ z ≠ 0) :
    m + 1 ≤ hammingNorm z := by
  have hz_dual : z ∈ (surfaceCode m).C_X.dual := by
    rw [← ofGenerator_surfaceCodeHX, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hX
  have hz_not : z ∉ (surfaceCode m).C_Z := by
    intro hzC
    apply hL
    rw [dotProduct_comm]
    exact LinearCode.mem_dual.1 (surfaceCodeXLog_mem_C_Z_dual m) z hzC
  have hdist : (surfaceCode m).ZDistGE (m + 1) := by
    rw [← CSSCode.le_zDistance_iff, zDistance_surfaceCode]
  by_contra hlt
  exact hz_not (hdist z hz_dual (Nat.lt_of_not_ge hlt))

theorem linearIndependent_unit {ι : Type*} {v : ι → F2} (hv : v ≠ 0) :
    LinearIndependent F2 fun _ : Unit => v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg u
  rw [Fintype.sum_unique] at hg
  cases u
  rcases smul_eq_zero.1 hg with h0 | h0
  · exact h0
  · exact absurd h0 hv

/-- **A transversal CNOT circuit on `B` blocks of the unrotated surface code `surfaceCode m`**,
with one logical qubit per block. -/
def surfaceCNOTCircuit (m B T : ℕ) (layers : Fin T → TransversalCSSLayer B)
    (isCNOT : ∀ n, (layers n).IsCNOTLayer) (plusBlk xMeasBlk : Fin B → Bool) :
    CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit where
  T := T
  layers := layers
  isCNOT := isCNOT
  HX := surfaceCodeHX m
  HZ := surfaceCodeHZ m
  xLog := fun _ => surfaceCodeXLog m
  zLog := fun _ => surfaceCodeZLog m
  plusBlk := plusBlk
  xMeasBlk := xMeasBlk

/-- The threshold of the surface-code transversal CNOT instance: `p₀ = (1728 e)^{-2}`. -/
theorem zhouThreshold_three_six : zhouThreshold 3 6 = ((1728 * Real.exp 1) ^ 2)⁻¹ := by
  unfold zhouThreshold
  congr 2
  push_cast
  ring

/-- **Numeric threshold of the surface-code transversal CNOT instance**:
`3.8 · 10⁻⁸ < (121/144) (1728 e)^{-2}`. -/
theorem lt_zhouThreshold_three_six : (38 : ℝ) / 10 ^ 9 < (121 / 144 : ℝ) * zhouThreshold 3 6 := by
  rw [zhouThreshold_three_six]
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hlt : (1728 * Real.exp 1) ^ 2 < (1728 * 2.7182818286) ^ 2 := by
    have : 1728 * Real.exp 1 < 1728 * 2.7182818286 := by linarith
    exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
  have hinv : ((1728 * (2.7182818286 : ℝ)) ^ 2)⁻¹ < ((1728 * Real.exp 1) ^ 2)⁻¹ :=
    inv_strictAnti₀ (by positivity) hlt
  have hnum : (38 : ℝ) / 10 ^ 9 < (121 / 144 : ℝ) * ((1728 * (2.7182818286 : ℝ)) ^ 2)⁻¹ := by
    norm_num
  linarith

namespace CNOTCircuit

variable {m B : ℕ}

/-- A transversal CNOT circuit is **on the surface code** `surfaceCode m` when its checks and
logical representatives are those of `surfaceCode m` (as for `surfaceCNOTCircuit`). -/
structure IsSurface (m : ℕ)
    (C : CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit) :
    Prop where
  HX_eq : C.HX = surfaceCodeHX m
  HZ_eq : C.HZ = surfaceCodeHZ m
  xLog_eq : C.xLog = fun _ => surfaceCodeXLog m
  zLog_eq : C.zLog = fun _ => surfaceCodeZLog m

theorem isSurface_surfaceCNOTCircuit (T : ℕ) (layers : Fin T → TransversalCSSLayer B)
    (isCNOT : ∀ n, (layers n).IsCNOTLayer) (plusBlk xMeasBlk : Fin B → Bool) :
    (surfaceCNOTCircuit m B T layers isCNOT plusBlk xMeasBlk).IsSurface m :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {C : CNOTCircuit B (SurfaceQubit m) (Fin (surfaceNumX m)) (Fin (surfaceNumZ m)) Unit Unit}

/-- **Surface-code instance, `X` sector** (Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11
for transversal CNOT circuits, `t = 1`, `d = m + 1`): for `p < (121/144) p₀`,
`p₀ = zhouThreshold 3 6 = (1728 e)^{-2}`, the decoded `Z̄` outputs of the `X` sector are within
`|faults| / (72 e) · (p/p₀)^{(m+1)/2}` of the ideal ones in total variation. -/
theorem surface_xSector_tvDist_le (hC : C.IsSurface m)
    {dec : Decoder C.xSector.recordModel.problem} (hdec : dec.IsMinWeight)
    {w : Finset C.xSector.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold 3 6) :
    tvDist (C.xSector.recordModel.noisyDist w dec.decode) C.xSector.recordModel.idealDist ≤
      (Fintype.card C.xSector.Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have h := C.xSector_tvDist_le (d := m + 1) (r := 4) (c := 2) (Nat.succ_pos m)
    (hC.HZ_eq ▸ rowWeightLe_surfaceCodeHZ m) (hC.HZ_eq ▸ colWeightLe_surfaceCodeHZ m)
    (fun x hx _ hl => surfaceCode_xDistance_of_zLog_dotProduct_ne_zero m (hC.HZ_eq ▸ hx)
      (by rw [hC.zLog_eq] at hl; exact hl))
    (hC.zLog_eq ▸ linearIndependent_unit (surfaceCodeZLog_ne_zero m)) hdec hw hp0 hp
  have hc : (4 * Real.exp 1 * ((max 2 3 : ℕ) : ℝ) * ((4 + 2 : ℕ) : ℝ)) = 72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

/-- **Surface-code instance, `Z` sector**: the same bound for the decoded `X̄` outputs. -/
theorem surface_zSector_tvDist_le (hC : C.IsSurface m)
    {dec : Decoder C.zSector.recordModel.problem} (hdec : dec.IsMinWeight)
    {w : Finset C.zSector.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < (121 / 144 : ℝ) * zhouThreshold 3 6) :
    tvDist (C.zSector.recordModel.noisyDist w dec.decode) C.zSector.recordModel.idealDist ≤
      (Fintype.card C.zSector.Mech : ℝ) / (72 * Real.exp 1) *
        (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have h := C.zSector_tvDist_le (d := m + 1) (r := 4) (c := 2) (Nat.succ_pos m)
    (hC.HX_eq ▸ rowWeightLe_surfaceCodeHX m) (hC.HX_eq ▸ colWeightLe_surfaceCodeHX m)
    (fun x hx _ hl => surfaceCode_zDistance_of_xLog_dotProduct_ne_zero m (hC.HX_eq ▸ hx)
      (by rw [hC.xLog_eq] at hl; exact hl))
    (hC.xLog_eq ▸ linearIndependent_unit (surfaceCodeXLog_ne_zero m)) hdec hw hp0 hp
  have hc : (4 * Real.exp 1 * ((max 2 3 : ℕ) : ℝ) * ((4 + 2 : ℕ) : ℝ)) = 72 * Real.exp 1 := by
    norm_num; ring
  rw [hc] at h
  exact h

/-- **Numeric form, both sectors**: for `0 ≤ p ≤ 3.8 · 10⁻⁸`, both sectors of a transversal CNOT
circuit on `surfaceCode m` satisfy the total-variation bound
`|faults| / (72 e) · (p/p₀)^{(m+1)/2}`, `p₀ = (1728 e)^{-2}`. -/
theorem surface_tvDist_le_numeric (hC : C.IsSurface m)
    {decX : Decoder C.xSector.recordModel.problem} (hdecX : decX.IsMinWeight)
    {decZ : Decoder C.zSector.recordModel.problem} (hdecZ : decZ.IsMinWeight)
    {wX : Finset C.xSector.Mech → ℝ} {wZ : Finset C.zSector.Mech → ℝ} {p : ℝ}
    (hwX : IsLocalStochastic wX (fun _ => p)) (hwZ : IsLocalStochastic wZ (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p ≤ 38 / 10 ^ 9) :
    tvDist (C.xSector.recordModel.noisyDist wX decX.decode) C.xSector.recordModel.idealDist ≤
        (Fintype.card C.xSector.Mech : ℝ) / (72 * Real.exp 1) *
          (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) ∧
      tvDist (C.zSector.recordModel.noisyDist wZ decZ.decode) C.zSector.recordModel.idealDist ≤
        (Fintype.card C.zSector.Mech : ℝ) / (72 * Real.exp 1) *
          (p / zhouThreshold 3 6) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
  have hp' : p < (121 / 144 : ℝ) * zhouThreshold 3 6 := hp.trans_lt lt_zhouThreshold_three_six
  exact ⟨surface_xSector_tvDist_le hC hdecX hwX hp0 hp',
    surface_zSector_tvDist_le hC hdecZ hwZ hp0 hp'⟩

end CNOTCircuit

end AFT
