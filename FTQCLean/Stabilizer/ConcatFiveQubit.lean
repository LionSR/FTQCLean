/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ConcatDecoding

/-!
# The concatenated five-qubit codes and level-by-level decoding

This file makes Section 9.1 of Gottesman's book concrete for the five-qubit code and connects
the level-by-level decoder of Section 9.1.3 to the concatenated stabilizer code.

**Upper bounds on the distance of a concatenated code.** Proposition 9.1 gives
`d(S₁.concat S₂ L) ≥ d₁ d₂`. In the other direction, an encoded top logical operator
`L.encodeTop N`, multiplied by block stabilizer elements, is a nontrivial logical operator of the
concatenated code (`StabCode.toSymp_encodeTop_mul_blockProd_mem_hat_iff`), so the distance is at
most the weight of any such product (`StabCode.distance_concat_le`).

**Table 9.1: the `[[25, 1, 9]]` code.** The cyclic five-qubit code `XZZXI, IXZZX, XIXZZ, ZXIXZ`
with the transversal logical operators `X̄ = XXXXX`, `Z̄ = ZZZZZ` concatenated with itself is the
code of Table 9.1: its stabilizer has the `24` generators of the table (`20` block copies and the
`4` encoded top generators), it encodes one qubit, its logical operators are `X^{⊗25}` and
`Z^{⊗25}`, its distance is exactly `9`, and it is degenerate (its block stabilizers have weight
`4 < 9`). Concatenating once more with the five-qubit code gives the `125`-qubit code of
distance exactly `27`.

**Level-by-level decoding on the concatenated code (Section 9.1.3).** For a block frame `F₂`
(a correction table of the block code) the physical level-by-level procedure corrects each block
with the table of `F₂`, reads off the effective error `ē` on the top qubits (the logical
operator each block correction leaves on its block), and then applies the encoded image of a top
correction `R`. Whatever `R` is, the residual operator equals, up to block stabilizers, the
encoded image of `R⁻¹ ē` (`StabCode.Frame.toSymp_levelResidual`): the procedure succeeds on the
concatenated code exactly when the top correction succeeds on the effective error
(`StabCode.Frame.levelResidual_mem_normalizer_iff`, `StabCode.Frame.levelResidual_mem_hat_iff`).
With the table of a top frame `F₁`, the residual performs the logical operator
`F₁.logicalAction ē 0` of the concatenated frame (`StabCode.Frame.toSymp_levelResidual_table`),
and for a code concatenated with itself this is exactly the abstract level-by-level decoder
`LevelDecoding.levelDecode F.blockDecoder 2` of `FTQCLean.Stabilizer.ConcatDecoding`
(`StabCode.Frame.toSymp_levelResidual_eq_levelDecode`); applying the step once more, the same
holds for the three-fold concatenation and `levelDecode F.blockDecoder 3`
(`StabCode.Frame.toSymp_levelResidual3_eq_levelDecode`).

**The 125-qubit example.** Every correction table of least weight of the five-qubit code fails on
every error of weight two (the code is perfect, so its table has weight at most one). Hence the
level-by-level decoder of the three-fold concatenation, with any such table, fails on the
weight-`10` error made of two errors in each of five blocks of five qubits: two in each of two
blocks of the first and of the second 25-qubit sub-block, two in one block of the third
(`FiveQubit513.levelDecode_errorPattern_ne_zero`): on the 125-qubit code itself the physical
level-by-level correction of this error leaves a nontrivial logical operator
(`FiveQubit513.levelResidual_physicalError`), although the code has distance `27` and corrects
every error of weight at most `13` (`FiveQubit513.correctsPaulis_code125`). The book's count of
ten errors assumes the 25-qubit code is decoded as a whole (it corrects four errors); the formal
example uses the fully recursive decoder, for which the same error fails as well (by the same
argument, eight errors in two 25-qubit sub-blocks would already suffice; this remark is not
formalized).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 9.1.2 (Procedure 9.1, Table 9.1, the remark that the 25-qubit code is degenerate) and
Section 9.1.3 (decoding concatenated codes, the 125-qubit example).

## Main definitions

* `FiveQubit513.transversalFrame`: the logical frame `(XXXXX, ZZZZZ)` of the cyclic five-qubit
  code indexed by `Unit`.
* `FiveQubit513.code25`, `FiveQubit513.code125`: the `[[25, 1, 9]]` and `[[125, 1, 27]]` codes.
* `StabCode.Frame.blockCorrection`, `StabCode.Frame.effectiveError`: the block corrections and the
  effective top error of level-by-level decoding; `StabCode.Frame.levelCorrection2`,
  `StabCode.Frame.levelCorrection3`: the full level-by-level corrections of two- and three-fold
  concatenations.
* `FiveQubit513.errorPattern`, `FiveQubit513.physicalError`: the weight-`10` error of the
  125-qubit example, as a pattern on `LevelDecoding.Site 5 3` and as a Pauli operator.

## Main statements

* `StabCode.distance_le_weight`, `StabCode.distance_concat_le`: upper bounds on the distance.
* `FiveQubit513.isBasis_code25`, `FiveQubit513.toSymp_encodeTop_cyclicGenerators`: Table 9.1.
* `FiveQubit513.numLogical_code25`, `FiveQubit513.distance_code25`,
  `FiveQubit513.isDegenerate_code25`: the 25-qubit code is a degenerate `[[25, 1, 9]]` code.
* `FiveQubit513.distance_code125`: the 125-qubit code has distance `27`.
* `StabCode.Frame.toSymp_levelResidual`, `StabCode.Frame.toSymp_levelResidual_table`,
  `StabCode.Frame.toSymp_levelResidual_eq_levelDecode`,
  `StabCode.Frame.toSymp_levelResidual3_eq_levelDecode`: level-by-level decoding of the
  concatenated code (Section 9.1.3).
* `FiveQubit513.blockDecoder_ne_zero_of_card_eq_two`: the five-qubit table fails on two errors.
* `FiveQubit513.levelDecode_errorPattern_ne_zero`, `FiveQubit513.levelResidual_physicalError`:
  the 125-qubit example.
-/

open Finset Pauli

/-! ### Upper bounds on the distance of a concatenated code -/

namespace StabCode

section DistanceUpper

variable {ι : Type*} [Fintype ι]

/-- The distance is at most the weight of any nontrivial logical operator. -/
theorem distance_le_weight {S : StabCode ι} {P : Pauli ι} (hP : P ∈ S.normalizer)
    (hP' : P.toSymp ∉ S.hat) : S.distance ≤ P.weight := by
  rw [GenPauli.weight_def]
  exact iInf_le (fun v : {v : Symp ι F2 // v ∈ Symp.dual S.hat ∧ v ∉ S.hat} =>
    (Symp.weight v.val : ℕ∞)) ⟨P.toSymp, mem_normalizer_iff_toSymp.1 hP, hP'⟩

end DistanceUpper

namespace LogicalFrame

variable {ι lam : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam] {S : StabCode ι}

/-- The class of a logical operator depends only on the class of the logical Pauli operator. -/
theorem toSymp_toHom_congr (L : S.LogicalFrame lam) {P Q : Pauli lam}
    (h : P.toSymp = Q.toSymp) : (L.toHom P).toSymp = (L.toHom Q).toSymp := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  rw [map_mul, L.toHom_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]

private theorem f2_cases (a : F2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- For one logical qubit, the class of the logical operator of `P` is
`x(P) X̄ + z(P) Z̄`. -/
theorem toSymp_toHom_unit (L : S.LogicalFrame Unit) (P : Pauli Unit) :
    (L.toHom P).toSymp = P.x () • (L.xbar ()).toSymp + P.z () • (L.zbar ()).toSymp := by
  have hsymp : ∀ Q : Pauli Unit, Q.x () = P.x () → Q.z () = P.z () → P.toSymp = Q.toSymp :=
    fun Q hx hz => Symp.ext_xz (funext fun u => by cases u; exact hx.symm)
      (funext fun u => by cases u; exact hz.symm)
  rcases f2_cases (P.x ()) with hx | hx <;> rcases f2_cases (P.z ()) with hz | hz
  · rw [L.toSymp_toHom_congr (hsymp 1 (by rw [hx]; rfl) (by rw [hz]; rfl)), map_one, hx, hz]
    simp
  · rw [L.toSymp_toHom_congr (hsymp (Z ()) (by rw [hx]; rfl) (by rw [hz]; rfl)), L.toHom_Z,
      hx, hz]
    simp
  · rw [L.toSymp_toHom_congr (hsymp (X ()) (by rw [hx]; rfl) (by rw [hz]; rfl)), L.toHom_X,
      hx, hz]
    simp
  · rw [L.toSymp_toHom_congr (hsymp (X () * Z ()) (by rw [hx]; rfl) (by rw [hz]; rfl)),
      map_mul, L.toHom_X, L.toHom_Z, hx, hz, GenPauli.toSymp_mul]
    simp

/-- Encoding top-level operators respects classes. -/
theorem toSymp_encodeTop_congr {ι₁ : Type*} [Fintype ι₁] (L : S.LogicalFrame Unit)
    {P Q : Pauli ι₁} (h : P.toSymp = Q.toSymp) :
    (L.encodeTop P).toSymp = (L.encodeTop Q).toSymp := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  rw [map_mul, L.encodeTop_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]

/-- Block `i` of an encoded top operator is `x_i(N) X̄ + z_i(N) Z̄` (Gottesman, Procedure 9.1,
step 2). -/
theorem toSymp_blockSlice_encodeTop_unit {ι₁ : Type*} [Fintype ι₁] (L : S.LogicalFrame Unit)
    (N : Pauli ι₁) (i : ι₁) :
    (blockSlice (L.encodeTop N) i).toSymp =
      N.x i • (L.xbar ()).toSymp + N.z i • (L.zbar ()).toSymp := by
  rw [L.toSymp_blockSlice_encodeTop, L.toSymp_toHom_unit]
  rfl

end LogicalFrame

section ConcatUpper

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}
  {L : S₂.LogicalFrame Unit}

/-- An encoded logical operator of the top code times block stabilizer elements is a logical
operator of the concatenated code. -/
theorem encodeTop_mul_blockProd_mem_normalizer {N : Pauli ι₁} (hN : N ∈ S₁.normalizer)
    {M : ι₁ → Pauli ι₂} (hM : ∀ i, M i ∈ S₂) :
    L.encodeTop N * blockProd M ∈ (S₁.concat S₂ L).normalizer := by
  refine mul_mem (mem_normalizer_concat_iff.2 ⟨L.blockSlice_encodeTop_mem_normalizer N,
    (mem_normalizer_congr (L.toSymp_topLogical_encodeTop N)).2 hN⟩) ?_
  exact mem_normalizer_of_mem (blockProd_mem_concat S₁ S₂ L hM)

/-- Conversely, `L.encodeTop N * blockProd M` normalizes the concatenated code only if `N`
normalizes the top code. -/
theorem mem_normalizer_of_encodeTop_mul_blockProd {N : Pauli ι₁} {M : ι₁ → Pauli ι₂}
    (hM : ∀ i, M i ∈ S₂) (h : L.encodeTop N * blockProd M ∈ (S₁.concat S₂ L).normalizer) :
    N ∈ S₁.normalizer := by
  intro N' hN'
  have hc : Commute (L.encodeTop N') (L.encodeTop N * blockProd M) :=
    h _ (encodeTop_mem_concat S₁ S₂ L hN')
  rw [Pauli.commute_iff, GenPauli.toSymp_mul, map_add, L.form_encodeTop,
    Pauli.commute_iff.1 (L.commute_encodeTop_blockProd N' hM), add_zero] at hc
  exact Pauli.commute_iff.2 hc

/-- The encoded operator `L.encodeTop N` times block stabilizer elements is in the concatenated
stabilizer up to phase exactly when `N` is in the top stabilizer up to phase. -/
theorem toSymp_encodeTop_mul_blockProd_mem_hat_iff {N : Pauli ι₁} {M : ι₁ → Pauli ι₂}
    (hM : ∀ i, M i ∈ S₂) :
    (L.encodeTop N * blockProd M).toSymp ∈ (S₁.concat S₂ L).hat ↔ N.toSymp ∈ S₁.hat := by
  have hB : (blockProd M).toSymp ∈ (S₁.concat S₂ L).hat :=
    toSymp_mem_hat (blockProd_mem_concat S₁ S₂ L hM)
  constructor
  · intro h
    have hE : (L.encodeTop N).toSymp ∈ (S₁.concat S₂ L).hat := by
      have := sub_mem h hB
      rwa [GenPauli.toSymp_mul, add_sub_cancel_right] at this
    rw [toSymp_mem_hat_concat_iff (L.blockSlice_encodeTop_mem_normalizer N),
      L.toSymp_topLogical_encodeTop] at hE
    exact hE
  · intro h
    obtain ⟨N', hN', hNN'⟩ := mem_hat.1 h
    rw [GenPauli.toSymp_mul, ← L.toSymp_encodeTop_congr hNN', ← GenPauli.toSymp_mul]
    exact toSymp_mem_hat (mul_mem (encodeTop_mem_concat S₁ S₂ L hN')
      (blockProd_mem_concat S₁ S₂ L hM))

/-- The class of `E` is that of `L.encodeTop N * blockProd M` exactly when it agrees block by
block with `x_i(N) X̄ + z_i(N) Z̄ + M_i`. -/
theorem toSymp_eq_encodeTop_mul_blockProd_iff {E : Pauli (ι₁ × ι₂)} {N : Pauli ι₁}
    {M : ι₁ → Pauli ι₂} :
    E.toSymp = (L.encodeTop N * blockProd M).toSymp ↔
      ∀ i, (blockSlice E i).toSymp =
        N.x i • (L.xbar ()).toSymp + N.z i • (L.zbar ()).toSymp + (M i).toSymp := by
  rw [toSymp_eq_iff_blockSlice]
  refine forall_congr' fun i => ?_
  rw [toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeTop_unit, toSymp_blockSlice_blockProd]

/-- **An upper bound on the distance of a concatenated code**: any operator with the class of an
encoded nontrivial top logical operator times block stabilizer elements bounds the distance. -/
theorem distance_concat_le {N : Pauli ι₁} (hN : N ∈ S₁.normalizer) (hN' : N.toSymp ∉ S₁.hat)
    {M : ι₁ → Pauli ι₂} (hM : ∀ i, M i ∈ S₂) {E : Pauli (ι₁ × ι₂)}
    (hE : E.toSymp = (L.encodeTop N * blockProd M).toSymp) :
    (S₁.concat S₂ L).distance ≤ E.weight := by
  refine distance_le_weight ((mem_normalizer_congr hE).2
    (encodeTop_mul_blockProd_mem_normalizer hN hM)) ?_
  rw [hE, toSymp_encodeTop_mul_blockProd_mem_hat_iff hM]
  exact hN'

end ConcatUpper

end StabCode

/-! ### Table 9.1: the five-qubit code concatenated with itself -/

namespace FiveQubit513

open StabCode

/-- The transversal logical frame `(XXXXX, ZZZZZ)` of the cyclic five-qubit code, indexed by
`Unit`, as used in Table 9.1. -/
def transversalFrame : cyclic.LogicalFrame Unit where
  xbar _ := cyclicTransversalX
  zbar _ := cyclicTransversalZ
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := cyclicTransversalX_mem_normalizer
  zbar_mem _ := cyclicTransversalZ_eq_cyclicLogicalZ ▸ cyclicLogicalZ_mem_normalizer
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_unit, numLogical_cyclic]

/-- The `[[25, 1, 9]]` code of Table 9.1: the five-qubit code concatenated with itself. -/
def code25 : StabCode (Fin 5 × Fin 5) :=
  cyclic.concat cyclic transversalFrame

/-- The generators of Table 9.1: the four generators of the five-qubit code on each of the five
blocks (the first `20` rows) and the four encoded generators (the last `4` rows). -/
noncomputable def table91 : (Fin 5 × Fin 4) ⊕ Fin 4 → Pauli (Fin 5 × Fin 5) :=
  Sum.elim (fun p => embedBlock p.1 (cyclicGenerators p.2))
    (fun k => transversalFrame.encodeTop (cyclicGenerators k))

/-- **Table 9.1**: the `24` operators of the table form a basis of the stabilizer of the
25-qubit code (Gottesman, Procedure 9.1 and Table 9.1, p. 144). -/
theorem isBasis_code25 : code25.IsBasis table91 :=
  IsBasis.concat cyclic cyclic transversalFrame cyclic_isBasis cyclic_isBasis

theorem rank_code25 : code25.rank = 24 := by
  rw [code25, rank_concat, rank_cyclic, Fintype.card_fin]

/-- The 25-qubit code encodes one qubit. -/
theorem numLogical_code25 : code25.numLogical = 1 := by
  rw [code25, numLogical_concat, numLogical_cyclic]

/-- The block pattern of the last four rows of Table 9.1: block `i` of the encoded generator `k`
is `X̄ = XXXXX`, `Z̄ = ZZZZZ` or the identity, following the letter at position `i` of the
generator. -/
def table91Top : Fin 4 → Fin 5 → Pauli (Fin 5) :=
  ![![cyclicTransversalX, cyclicTransversalZ, cyclicTransversalZ, cyclicTransversalX, 1],
    ![1, cyclicTransversalX, cyclicTransversalZ, cyclicTransversalZ, cyclicTransversalX],
    ![cyclicTransversalX, 1, cyclicTransversalX, cyclicTransversalZ, cyclicTransversalZ],
    ![cyclicTransversalZ, cyclicTransversalX, 1, cyclicTransversalX, cyclicTransversalZ]]

/-- **The last four rows of Table 9.1**: the encoded generator `XZZXI` is
`XXXXX ZZZZZ ZZZZZ XXXXX IIIII`, and similarly for its cyclic shifts. -/
theorem toSymp_encodeTop_cyclicGenerators (k : Fin 4) :
    (transversalFrame.encodeTop (cyclicGenerators k)).toSymp =
      (blockProd (table91Top k)).toSymp := by
  rw [toSymp_eq_iff_blockSlice]
  intro i
  rw [LogicalFrame.toSymp_blockSlice_encodeTop_unit, toSymp_blockSlice_blockProd]
  revert k i
  decide

/-- **The logical operators of Table 9.1**: the encoded transversal operators are `X^{⊗25}` and
`Z^{⊗25}`. -/
theorem toSymp_logical_code25 :
    (transversalFrame.encodeTop cyclicTransversalX).toSymp =
      (Pauli.ofX 1 : Pauli (Fin 5 × Fin 5)).toSymp ∧
    (transversalFrame.encodeTop cyclicTransversalZ).toSymp =
      (Pauli.ofZ 1 : Pauli (Fin 5 × Fin 5)).toSymp := by
  constructor <;>
  · rw [toSymp_eq_iff_blockSlice]
    intro i
    rw [LogicalFrame.toSymp_blockSlice_encodeTop_unit]
    revert i
    decide

/-- `IZIXX`: a weight-three representative of `Z̄ = ZZZZZ`. -/
def repZ : Pauli (Fin 5) := Pauli.Z 1 * Pauli.X 3 * Pauli.X 4

/-- The stabilizer element relating `X̄ = XXXXX` to `ZIIZX`. -/
def stabX : Pauli (Fin 5) := cyclicGenerators 2 * cyclicGenerators 3

/-- The stabilizer element relating `Z̄ = ZZZZZ` to `IZIXX`. -/
def stabZ : Pauli (Fin 5) := cyclicGenerators 1 * cyclicGenerators 3

theorem stabX_mem : stabX ∈ cyclic :=
  mul_mem (cyclic_isBasis.isGeneratedBy.mem 2) (cyclic_isBasis.isGeneratedBy.mem 3)

theorem stabZ_mem : stabZ ∈ cyclic :=
  mul_mem (cyclic_isBasis.isGeneratedBy.mem 1) (cyclic_isBasis.isGeneratedBy.mem 3)

theorem cyclicLogicalX_toSymp_notMem_hat : cyclicLogicalX.toSymp ∉ cyclic.hat := by
  intro h
  have h' : (cyclicLogicalFrame.toHom (Pauli.X 0)).toSymp ∈ cyclic.hat := by
    rw [cyclicLogicalFrame.toHom_X]
    exact h
  exact absurd (cyclicLogicalFrame.toSymp_toHom_mem_hat_iff.1 h') (by decide)

/-- A weight-nine logical operator of the 25-qubit code: `IZIXX` on blocks `0` and `3` and
`ZIIZX` on block `4`, the image of the logical operator `ZIIZX` of the top code. -/
def logical25 : Pauli (Fin 5 × Fin 5) :=
  blockProd ![repZ, 1, 1, repZ, cyclicLogicalX]

/-- The block stabilizer elements turning the encoded `ZIIZX` into `logical25`. -/
def stab25 : Fin 5 → Pauli (Fin 5) := ![stabZ, 1, 1, stabZ, stabX]

theorem stab25_mem : ∀ i, stab25 i ∈ cyclic := by
  intro i
  fin_cases i
  exacts [stabZ_mem, one_mem _, one_mem _, stabZ_mem, stabX_mem]

theorem toSymp_logical25 :
    logical25.toSymp = (transversalFrame.encodeTop cyclicLogicalX * blockProd stab25).toSymp := by
  rw [toSymp_eq_encodeTop_mul_blockProd_iff]
  decide

theorem weight_logical25 : logical25.weight = 9 := by
  decide

theorem logical25_mem_normalizer : logical25 ∈ code25.normalizer :=
  (mem_normalizer_congr toSymp_logical25).2
    (encodeTop_mul_blockProd_mem_normalizer cyclicLogicalX_mem_normalizer stab25_mem)

theorem logical25_toSymp_notMem_hat : logical25.toSymp ∉ code25.hat := by
  rw [code25, toSymp_logical25,
    toSymp_encodeTop_mul_blockProd_mem_hat_iff stab25_mem]
  exact cyclicLogicalX_toSymp_notMem_hat

/-- **The 25-qubit code has distance exactly `9`** (Gottesman, Table 9.1, p. 144): at least
`3 · 3` by Proposition 9.1, and `logical25` is a logical operator of weight `9`. -/
theorem distance_code25 : code25.distance = 9 := by
  refine le_antisymm ?_ ?_
  · have h := distance_le_weight logical25_mem_normalizer logical25_toSymp_notMem_hat
    rwa [weight_logical25] at h
  · have h := mul_distance_le_distance_concat cyclic cyclic transversalFrame
    rw [distance_cyclic] at h
    exact h

/-- **The 25-qubit code is degenerate** (Gottesman, p. 144): the block stabilizer `XZZXI` on
the first block has weight `4 < 9`. -/
theorem isDegenerate_code25 : code25.IsDegenerate := by
  refine ⟨embedBlock 0 (cyclicGenerators 0),
    embedBlock_mem_concat cyclic cyclic transversalFrame 0 (cyclic_isBasis.isGeneratedBy.mem 0),
    fun h => ?_, ?_⟩
  · have h1 : cyclicGenerators 0 = 1 :=
      embedBlock_injective (ι₁ := Fin 5) 0 (h.trans (map_one _).symm)
    exact absurd h1 (by decide)
  · rw [weight_embedBlock, distance_code25,
      show (cyclicGenerators 0).weight = 4 by decide]
    decide

/-! ### The 125-qubit code -/

/-- The 125-qubit code: the 25-qubit code of Table 9.1 concatenated with the five-qubit code
(Gottesman, Section 9.1.3, p. 145).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/qubit_concatenated> -/
def code125 : StabCode ((Fin 5 × Fin 5) × Fin 5) :=
  code25.concat cyclic transversalFrame

theorem numLogical_code125 : code125.numLogical = 1 := by
  rw [code125, numLogical_concat, numLogical_code25]

/-- The block representative at a site of `logical25`: `ZIIZX` under an `X`, `IZIXX` under a
`Z`. -/
def block125 (p : Fin 5 × Fin 5) : Pauli (Fin 5) :=
  if logical25.x p = 1 then cyclicLogicalX else if logical25.z p = 1 then repZ else 1

/-- The block stabilizer elements for `logical125`. -/
def stab125 (p : Fin 5 × Fin 5) : Pauli (Fin 5) :=
  if logical25.x p = 1 then stabX else if logical25.z p = 1 then stabZ else 1

theorem stab125_mem (p : Fin 5 × Fin 5) : stab125 p ∈ cyclic := by
  unfold stab125
  split_ifs
  exacts [stabX_mem, stabZ_mem, one_mem _]

/-- A weight-`27` logical operator of the 125-qubit code. -/
def logical125 : Pauli ((Fin 5 × Fin 5) × Fin 5) :=
  blockProd block125

theorem toSymp_logical125 :
    logical125.toSymp = (transversalFrame.encodeTop logical25 * blockProd stab125).toSymp := by
  rw [toSymp_eq_encodeTop_mul_blockProd_iff]
  decide

theorem weight_logical125 : logical125.weight = 27 := by
  rw [logical125, weight_eq_sum_blockSlice]
  decide

/-- **The 125-qubit code has distance exactly `27`** (Gottesman, p. 145). -/
theorem distance_code125 : code125.distance = 27 := by
  refine le_antisymm ?_ ?_
  · have h := distance_concat_le (L := transversalFrame) logical25_mem_normalizer
      logical25_toSymp_notMem_hat stab125_mem toSymp_logical125
    rwa [weight_logical125] at h
  · have h := mul_distance_le_distance_concat code25 cyclic transversalFrame
    rw [distance_code25, distance_cyclic] at h
    exact h

/-- The 125-qubit code corrects every error of weight at most `13` (Gottesman, p. 145: "should
be able to correct 13 errors"). -/
theorem correctsPaulis_code125 : code125.CorrectsPaulis {P | P.weight ≤ 13} :=
  distGE_iff_correctsPaulis.1 (le_distance_iff.1 (by rw [distance_code125]; rfl))

end FiveQubit513

/-! ### The decomposition of an error by a correction table -/

namespace StabCode.Frame

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  (F : S.Frame lam κ)

/-- The stabilizer part of an error: what is left of it after the table correction and the
logical operator it performs are removed. -/
noncomputable def blockRest (E : Pauli ι) : Pauli ι :=
  (F.toHom (F.logicalAction E 0))⁻¹ * (F.transition E 0 : Pauli ι)

theorem blockRest_mem (E : Pauli ι) : F.blockRest E ∈ S :=
  F.toHom_logicalHom_inv_mul_mem (F.transition E 0)

/-- Every error is its table correction, the logical operator it performs, and a stabilizer
element. -/
theorem toSymp_eq_dec_add (E : Pauli ι) :
    E.toSymp = (F.dec (F.syndrome E)).toSymp + (F.toHom (F.logicalAction E 0)).toSymp +
      (F.blockRest E).toSymp := by
  have hval : (F.transition E 0 : Pauli ι) = (F.dec (F.syndrome E))⁻¹ * E := by
    simp [transition, F.dec_zero]
  rw [blockRest, hval, GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_mul,
    GenPauli.toSymp_inv]
  abel

end StabCode.Frame

/-! ### Level-by-level decoding of a concatenated stabilizer code (Section 9.1.3) -/

namespace StabCode.Frame

variable {ι₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂] {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}
  (F₂ : S₂.Frame Unit κ₂)

/-- The correction of the first level: the table entry of the syndrome of every block. -/
def blockCorrection (E : Pauli (ι₁ × ι₂)) : Pauli (ι₁ × ι₂) :=
  blockProd fun i => F₂.dec (F₂.syndrome (blockSlice E i))

/-- The effective error on the top qubits: at each block, the logical operator that the error
followed by the block correction performs on the encoded qubit (Gottesman, Section 9.1.3: "we
are left with `Q` with some errors on it"). -/
noncomputable def effectiveError (E : Pauli (ι₁ × ι₂)) : Pauli ι₁ :=
  ⟨fun i => (F₂.logicalAction (blockSlice E i) 0).x (),
    fun i => (F₂.logicalAction (blockSlice E i) 0).z (), 0⟩

variable {F₂}

/-- **Level-by-level decoding of a concatenated code** (Gottesman, Section 9.1.3). Correct each
block with the table of `F₂`, then apply the encoded image of a top correction `R`. The residual
operator equals, up to block stabilizer elements, the encoded image of `R⁻¹ ē`, where `ē` is the
effective error left on the top qubits by the block corrections. -/
theorem toSymp_levelResidual (R : Pauli ι₁) (E : Pauli (ι₁ × ι₂)) :
    ∃ M : ι₁ → Pauli ι₂, (∀ i, M i ∈ S₂) ∧
      ((F₂.encodeTop R * F₂.blockCorrection E)⁻¹ * E).toSymp =
        (F₂.encodeTop (R⁻¹ * F₂.effectiveError E) * blockProd M).toSymp := by
  refine ⟨fun i => F₂.blockRest (blockSlice E i), fun i => F₂.blockRest_mem _, ?_⟩
  rw [toSymp_eq_encodeTop_mul_blockProd_iff]
  intro i
  have h := F₂.toSymp_eq_dec_add (blockSlice E i)
  rw [F₂.toSymp_toHom_unit] at h
  simp only [mul_inv_rev, toSymp_blockSlice_mul, toSymp_blockSlice_inv, blockCorrection,
    toSymp_blockSlice_blockProd, F₂.toSymp_blockSlice_encodeTop_unit, GenPauli.mul_x,
    GenPauli.mul_z, GenPauli.inv_x, GenPauli.inv_z, Pi.add_apply, Pi.neg_apply, add_smul,
    neg_smul, h]
  change _ = _ + (F₂.logicalAction (blockSlice E i) 0).x () • _ + (_ +
    (F₂.logicalAction (blockSlice E i) 0).z () • _) + _
  abel

/-- Level-by-level decoding leaves a logical operator of the concatenated code exactly when the
top correction leaves a logical operator of the top code. -/
theorem levelResidual_mem_normalizer_iff (R : Pauli ι₁) (E : Pauli (ι₁ × ι₂)) :
    (F₂.encodeTop R * F₂.blockCorrection E)⁻¹ * E ∈ (S₁.concat S₂ F₂.toLogicalFrame).normalizer ↔
      R⁻¹ * F₂.effectiveError E ∈ S₁.normalizer := by
  obtain ⟨M, hM, h⟩ := toSymp_levelResidual (F₂ := F₂) R E
  rw [mem_normalizer_congr h]
  exact ⟨mem_normalizer_of_encodeTop_mul_blockProd hM,
    fun hN => encodeTop_mul_blockProd_mem_normalizer hN hM⟩

/-- **Level-by-level decoding succeeds exactly when the top correction succeeds on the effective
error**: the residual operator is in the concatenated stabilizer up to phase exactly when
`R⁻¹ ē` is in the top stabilizer up to phase. -/
theorem levelResidual_mem_hat_iff (R : Pauli ι₁) (E : Pauli (ι₁ × ι₂)) :
    ((F₂.encodeTop R * F₂.blockCorrection E)⁻¹ * E).toSymp ∈
        (S₁.concat S₂ F₂.toLogicalFrame).hat ↔
      (R⁻¹ * F₂.effectiveError E).toSymp ∈ S₁.hat := by
  obtain ⟨M, hM, h⟩ := toSymp_levelResidual (F₂ := F₂) R E
  rw [h]
  exact toSymp_encodeTop_mul_blockProd_mem_hat_iff hM

/-- **Level-by-level decoding with a correction table at the top** (Gottesman, Section 9.1.3):
after correcting each block with the table of `F₂` and the effective error `ē` with the table of
`F₁`, the residual operator performs, on the concatenated code, the logical operator
`F₁.logicalAction ē 0` of the concatenated logical frame, up to an element of the concatenated
stabilizer. -/
theorem toSymp_levelResidual_table {lam κ₁ : Type*} [Fintype lam] [DecidableEq lam]
    (F₁ : S₁.Frame lam κ₁) (E : Pauli (ι₁ × ι₂)) :
    ∃ Q ∈ S₁.concat S₂ F₂.toLogicalFrame,
      ((F₂.encodeTop (F₁.dec (F₁.syndrome (F₂.effectiveError E))) * F₂.blockCorrection E)⁻¹ *
          E).toSymp =
        ((F₁.toLogicalFrame.concat F₂.toLogicalFrame).toHom
          (F₁.logicalAction (F₂.effectiveError E) 0) * Q).toSymp := by
  set e := F₂.effectiveError E
  obtain ⟨M, hM, h⟩ := toSymp_levelResidual (F₂ := F₂) (F₁.dec (F₁.syndrome e)) E
  have htr : (F₁.dec (F₁.syndrome e))⁻¹ * e =
      F₁.toHom (F₁.logicalAction e 0) * F₁.blockRest e := by
    rw [blockRest, mul_inv_cancel_left]
    simp [transition, F₁.dec_zero]
  refine ⟨F₂.encodeTop (F₁.blockRest e) * blockProd M,
    mul_mem (encodeTop_mem_concat S₁ S₂ _ (F₁.blockRest_mem e)) (blockProd_mem_concat S₁ S₂ _ hM),
    ?_⟩
  rw [h, htr, LogicalFrame.toHom_concat, MonoidHom.comp_apply, map_mul, mul_assoc]

/-- The logical action of a table depends only on the class of the error. -/
theorem toSymp_logicalAction_congr {ι lam κ : Type*} [Fintype ι] [Fintype lam] [DecidableEq lam]
    {S : StabCode ι} (F : S.Frame lam κ) {P Q : Pauli ι} (h : P.toSymp = Q.toSymp)
    (s : κ → F2) : (F.logicalAction P s).toSymp = (F.logicalAction Q s).toSymp := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  have hsyn : F.syndrome (GenPauli.scalar a * P) = F.syndrome P := by
    simp [Frame.syndrome]
  have htr : F.transition (GenPauli.scalar a * P) s =
      ⟨GenPauli.scalar a, S.scalar_mem_normalizer a⟩ * F.transition P s := by
    apply Subtype.ext
    simp only [transition, hsyn, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (F.dec (s + F.syndrome P))⁻¹, ← GenPauli.scalar_mul_comm, mul_assoc]
  rw [logicalAction, logicalAction, htr, map_mul, F.logicalHom_scalar, GenPauli.toSymp_mul,
    GenPauli.toSymp_scalar, zero_add]

end StabCode.Frame

/-! ### The abstract level-by-level decoder of a code concatenated with itself -/

namespace StabCode.Frame

open LevelDecoding

variable {n : ℕ} {κ : Type*} {S : StabCode (Fin n)} (F : S.Frame Unit κ)

/-- The physical Pauli error on the `n × n` qubits of a code concatenated with itself whose
register `(i, j)` (qubit `j` of block `i`) carries the error `e ![i, j]` of a level-2 error
pattern. -/
def layout2 (e : Site n 2 → Symp Unit F2) : Pauli (Fin n × Fin n) :=
  ⟨fun p => Symp.x (e ![p.1, p.2]) (), fun p => Symp.z (e ![p.1, p.2]) (), 0⟩

theorem toSymp_blockSlice_layout2 (e : Site n 2 → Symp Unit F2) (i : Fin n) :
    (blockSlice (layout2 e) i).toSymp = assemble fun j => e ![i, j] := by
  apply Symp.ext_xz <;> rfl

theorem levelDecode_one_block (e : Site n 2 → Symp Unit F2) (i : Fin n) :
    levelDecode F.blockDecoder 1 (block e i) = F.blockDecoder fun j => e ![i, j] := by
  rfl

theorem toSymp_effectiveError_layout2 (e : Site n 2 → Symp Unit F2) :
    (F.effectiveError (layout2 e)).toSymp =
      assemble fun i => levelDecode F.blockDecoder 1 (block e i) := by
  have hi : ∀ i, (F.logicalAction (blockSlice (layout2 e) i) 0).toSymp =
      levelDecode F.blockDecoder 1 (block e i) := by
    intro i
    rw [levelDecode_one_block, blockDecoder]
    exact toSymp_logicalAction_congr F
      ((toSymp_blockSlice_layout2 e i).trans (GenPauli.toSymp_ofSymp _).symm) 0
  apply Symp.ext_xz <;> funext i
  · change (F.logicalAction (blockSlice (layout2 e) i) 0).x () = _
    rw [← GenPauli.x_toSymp, hi]
    rfl
  · change (F.logicalAction (blockSlice (layout2 e) i) 0).z () = _
    rw [← GenPauli.z_toSymp, hi]
    rfl

/-- **The abstract level-by-level decoder is the decoder of the concatenated code**
(Gottesman, Section 9.1.3). For a code with one encoded qubit concatenated with itself, decoding
the physical error `layout2 e` level by level with the table of `F` (first every block, then the
effective error) leaves, up to the concatenated stabilizer, the logical operator
`levelDecode F.blockDecoder 2 e` of the concatenated frame. -/
theorem toSymp_levelResidual_eq_levelDecode (e : Site n 2 → Symp Unit F2) :
    ∃ Q ∈ S.concat S F.toLogicalFrame,
      ((F.encodeTop (F.dec (F.syndrome (F.effectiveError (layout2 e)))) *
          F.blockCorrection (layout2 e))⁻¹ * layout2 e).toSymp =
        ((F.toLogicalFrame.concat F.toLogicalFrame).toHom
          (GenPauli.ofSymp (levelDecode F.blockDecoder 2 e)) * Q).toSymp := by
  obtain ⟨Q, hQ, h⟩ := toSymp_levelResidual_table (F₂ := F) F (layout2 e)
  refine ⟨Q, hQ, ?_⟩
  rw [h, GenPauli.toSymp_mul, GenPauli.toSymp_mul]
  congr 1
  refine LogicalFrame.toSymp_toHom_congr _ ?_
  rw [GenPauli.toSymp_ofSymp]
  change _ = (F.logicalAction (GenPauli.ofSymp (assemble fun i =>
    levelDecode F.blockDecoder 1 (block e i))) 0).toSymp
  exact toSymp_logicalAction_congr F
    ((toSymp_effectiveError_layout2 F e).trans (GenPauli.toSymp_ofSymp _).symm) 0

/-- The level-by-level correction of a code concatenated with itself: the table correction of
every block, followed by the encoded table correction of the effective error. -/
noncomputable def levelCorrection2 (E : Pauli (Fin n × Fin n)) : Pauli (Fin n × Fin n) :=
  F.encodeTop (F.dec (F.syndrome (F.effectiveError E))) * F.blockCorrection E

/-- The level-by-level correction of a code concatenated three times: the table correction of
every block of `n` qubits, followed by the encoded level-by-level correction of the effective
error on the `n × n` qubits of the twice-concatenated code. -/
noncomputable def levelCorrection3 (E : Pauli ((Fin n × Fin n) × Fin n)) :
    Pauli ((Fin n × Fin n) × Fin n) :=
  F.encodeTop (F.levelCorrection2 (F.effectiveError E)) * F.blockCorrection E

/-- The physical Pauli error on the `(n × n) × n` qubits of the three-fold concatenation whose
register `((i, j), k)` carries the error `e ![i, j, k]` of a level-3 error pattern. -/
def layout3 (e : Site n 3 → Symp Unit F2) : Pauli ((Fin n × Fin n) × Fin n) :=
  ⟨fun p => Symp.x (e ![p.1.1, p.1.2, p.2]) (), fun p => Symp.z (e ![p.1.1, p.1.2, p.2]) (), 0⟩

/-- The effective level-2 pattern left by the block corrections of the three-fold
concatenation. -/
noncomputable def effectivePattern (e : Site n 3 → Symp Unit F2) : Site n 2 → Symp Unit F2 :=
  fun s => (F.logicalAction (blockSlice (layout3 e) (s 0, s 1)) 0).toSymp

theorem effectiveError_layout3 (e : Site n 3 → Symp Unit F2) :
    F.effectiveError (layout3 e) = layout2 (F.effectivePattern e) :=
  rfl

theorem levelDecode_effectivePattern (e : Site n 3 → Symp Unit F2) :
    levelDecode F.blockDecoder 2 (F.effectivePattern e) = levelDecode F.blockDecoder 3 e := by
  have h : ∀ i j : Fin n, F.effectivePattern e ![i, j] =
      levelDecode F.blockDecoder 1 (block (block e i) j) := by
    intro i j
    refine toSymp_logicalAction_congr F ?_ 0
    rw [GenPauli.toSymp_ofSymp]
    apply Symp.ext_xz <;> rfl
  change F.blockDecoder (fun i => F.blockDecoder fun j => F.effectivePattern e ![i, j]) =
    F.blockDecoder (fun i => F.blockDecoder fun j =>
      levelDecode F.blockDecoder 1 (block (block e i) j))
  simp_rw [h]

/-- **Level-by-level decoding of a three-fold concatenation** (Gottesman, Section 9.1.3). For a
code with one encoded qubit concatenated three times, the physical level-by-level correction of
`layout3 e` leaves, up to the stabilizer of the concatenated code, the logical operator
`levelDecode F.blockDecoder 3 e` of the concatenated frame. -/
theorem toSymp_levelResidual3_eq_levelDecode (e : Site n 3 → Symp Unit F2) :
    ∃ Q ∈ (S.concat S F.toLogicalFrame).concat S F.toLogicalFrame,
      ((F.levelCorrection3 (layout3 e))⁻¹ * layout3 e).toSymp =
        (((F.toLogicalFrame.concat F.toLogicalFrame).concat F.toLogicalFrame).toHom
          (GenPauli.ofSymp (levelDecode F.blockDecoder 3 e)) * Q).toSymp := by
  obtain ⟨M, hM, h⟩ := toSymp_levelResidual (F₂ := F)
    (F.levelCorrection2 (F.effectiveError (layout3 e))) (layout3 e)
  obtain ⟨Q, hQ, h2⟩ := toSymp_levelResidual_eq_levelDecode F (F.effectivePattern e)
  rw [← effectiveError_layout3] at h2
  have h2' : ((F.levelCorrection2 (F.effectiveError (layout3 e)))⁻¹ *
      F.effectiveError (layout3 e)).toSymp = _ := h2
  refine ⟨F.encodeTop Q * blockProd M,
    mul_mem (encodeTop_mem_concat _ S _ hQ) (blockProd_mem_concat _ S _ hM), ?_⟩
  rw [levelCorrection3, h, GenPauli.toSymp_mul, LogicalFrame.toSymp_encodeTop_congr _ h2',
    levelDecode_effectivePattern, LogicalFrame.toHom_concat, MonoidHom.comp_apply, map_mul,
    GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_mul, add_assoc]
  simp only [LogicalFrame.toHom_concat, MonoidHom.comp_apply]

end StabCode.Frame

/-! ### The 125-qubit example: level-by-level decoding fails on ten errors -/

namespace FiveQubit513

open StabCode LevelDecoding

/-- The sixteen Pauli operators of weight at most one on five qubits. -/
def lowWeight : Fin 16 → Pauli (Fin 5) :=
  ![1, Pauli.X 0, Pauli.X 1, Pauli.X 2, Pauli.X 3, Pauli.X 4,
    Pauli.Z 0, Pauli.Z 1, Pauli.Z 2, Pauli.Z 3, Pauli.Z 4,
    Pauli.X 0 * Pauli.Z 0, Pauli.X 1 * Pauli.Z 1, Pauli.X 2 * Pauli.Z 2,
    Pauli.X 3 * Pauli.Z 3, Pauli.X 4 * Pauli.Z 4]

theorem weight_lowWeight_le : ∀ j, (lowWeight j).weight ≤ 1 := by
  decide

/-- **The five-qubit code is perfect**: every syndrome is the syndrome of an operator of weight
at most one. -/
theorem exists_lowWeight_syndrome :
    ∀ t : Fin 4 → F2, ∃ j : Fin 16, Pauli.syndrome cyclicGenerators (lowWeight j) = t := by
  decide

variable {κ : Type*} (F : cyclic.Frame Unit κ)

/-- Every Pauli operator on five qubits has the same syndrome, for any basis of the stabilizer,
as an operator of weight at most one. -/
theorem exists_weight_le_one_syndrome_eq (s : κ → F2) :
    ∃ E : Pauli (Fin 5), E.weight ≤ 1 ∧ F.syndrome E = s := by
  obtain ⟨E, rfl⟩ := F.isBasis.exists_syndrome_eq s
  obtain ⟨j, hj⟩ := exists_lowWeight_syndrome (Pauli.syndrome cyclicGenerators E)
  refine ⟨lowWeight j, weight_lowWeight_le j, ?_⟩
  have h0 : Pauli.syndrome cyclicGenerators ((lowWeight j)⁻¹ * E) = 0 := by
    rw [syndrome_mul, syndrome_inv, hj]
    funext i
    exact CharTwo.add_self_eq_zero _
  have hN := cyclic_isBasis.isGeneratedBy.syndrome_eq_zero_iff.1 h0
  have h1 : Pauli.syndrome F.gen ((lowWeight j)⁻¹ * E) = 0 :=
    F.isBasis.isGeneratedBy.syndrome_eq_zero_iff.2 hN
  rw [syndrome_mul, syndrome_inv] at h1
  funext i
  have := congrFun h1 i
  rw [Pi.add_apply, Pi.zero_apply] at this
  exact CharTwo.add_eq_zero.1 this

variable {F}

/-- A correction table of least weight of the five-qubit code has weight at most one. -/
theorem weight_dec_le_one (hF : F.IsMinWeight) (s : κ → F2) : (F.dec s).weight ≤ 1 := by
  obtain ⟨E, hE, rfl⟩ := exists_weight_le_one_syndrome_eq F s
  exact (hF E).trans hE

/-- **A least-weight table of the five-qubit code fails on every error of weight two**: the
correction has weight at most one, so the residual operator is a nontrivial logical operator. -/
theorem logicalAction_ne_of_weight_eq_two (hF : F.IsMinWeight) {E : Pauli (Fin 5)}
    (hE : E.weight = 2) : (F.logicalAction E 0).toSymp ≠ 0 := by
  rw [Ne, Frame.logicalAction_toSymp_eq_zero_iff]
  intro h
  have hD := weight_dec_le_one hF (F.syndrome E)
  generalize F.dec (F.syndrome E) = D at h hD
  have hv : E.toSymp - D.toSymp = (D⁻¹ * E).toSymp := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv]
    abel
  rw [hv] at h
  obtain ⟨P, hP, hPv⟩ := mem_hat.1 h
  by_cases hP1 : P = 1
  · rw [hP1, GenPauli.toSymp_one, GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hPv
    have hED : E.toSymp = D.toSymp := by
      rw [eq_comm, neg_add_eq_zero] at hPv
      exact hPv.symm
    rw [GenPauli.weight_congr hED] at hE
    omega
  · have h4 := weight_eq_four_of_mem_cyclic hP hP1
    rw [GenPauli.weight_congr hPv] at h4
    have := weight_inv_mul_le D E
    omega

/-- The block decoder of a least-weight table of the five-qubit code corrects one error. -/
theorem blockDecoder_eq_zero_of_card_le_one (hF : F.IsMinWeight) {e : Fin 5 → Symp Unit F2}
    (he : #{i | e i ≠ 0} ≤ 1) : F.blockDecoder e = 0 :=
  F.blockDecoder_correctsUpTo hF (t := 1) distGE_cyclic e (by convert he)

/-- The block decoder of a least-weight table of the five-qubit code fails on two errors. -/
theorem blockDecoder_ne_zero_of_card_eq_two (hF : F.IsMinWeight) {e : Fin 5 → Symp Unit F2}
    (he : #{i | e i ≠ 0} = 2) : F.blockDecoder e ≠ 0 := by
  refine logicalAction_ne_of_weight_eq_two hF ?_
  rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp, Frame.weight_assemble]
  convert he

/-- The level-0 blocks that carry two errors: two blocks in each of the first two 25-qubit
sub-blocks, and one block in the third. -/
def badBlock (i j : Fin 5) : Prop :=
  (i.val ≤ 1 ∧ j.val ≤ 1) ∨ (i = 2 ∧ j = 0)

instance (i j : Fin 5) : Decidable (badBlock i j) := by
  unfold badBlock
  infer_instance

/-- **The error pattern of the 125-qubit example** (Gottesman, p. 145): an `X` error on the
first two qubits of each of the five bad five-qubit blocks, ten errors in all. -/
def errorPattern (s : Site 5 3) : Symp Unit F2 :=
  if badBlock (s 0) (s 1) ∧ (s 2).val ≤ 1 then (Pauli.X () : Pauli Unit).toSymp else 0

theorem errorPattern_cons (i j k : Fin 5) :
    errorPattern (Fin.cons i (Fin.cons j (Fin.cons k Fin.elim0))) =
      if badBlock i j ∧ k.val ≤ 1 then (Pauli.X () : Pauli Unit).toSymp else 0 :=
  rfl

/-- The error pattern has weight ten. -/
theorem card_errorPattern : #{s | errorPattern s ≠ 0} = 10 := by
  decide

private theorem card_level0 (i j : Fin 5) :
    #{k | errorPattern (Fin.cons i (Fin.cons j (Fin.cons k Fin.elim0))) ≠ 0} =
      if badBlock i j then 2 else 0 := by
  simp only [errorPattern_cons]
  revert i j
  decide

variable (hF : F.IsMinWeight)
include hF

private theorem level1_ne_zero_iff (i j : Fin 5) :
    levelDecode F.blockDecoder 1 (block (block errorPattern i) j) ≠ 0 ↔ badBlock i j := by
  change F.blockDecoder (fun k => errorPattern (Fin.cons i (Fin.cons j (Fin.cons k Fin.elim0))))
    ≠ 0 ↔ _
  have hc := card_level0 i j
  by_cases hb : badBlock i j
  · rw [ite_eq_left hb] at hc
    exact iff_of_true (blockDecoder_ne_zero_of_card_eq_two hF hc) hb
  · rw [ite_eq_right hb] at hc
    exact iff_of_false (not_not.2 (blockDecoder_eq_zero_of_card_le_one hF (by omega))) hb

private theorem level2_ne_zero_iff (i : Fin 5) :
    levelDecode F.blockDecoder 2 (block errorPattern i) ≠ 0 ↔ i.val ≤ 1 := by
  change F.blockDecoder (fun j => levelDecode F.blockDecoder 1 (block (block errorPattern i) j))
    ≠ 0 ↔ _
  have hc : #{j | levelDecode F.blockDecoder 1 (block (block errorPattern i) j) ≠ 0} =
      #{j | badBlock i j} := by
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    exact level1_ne_zero_iff hF i j
  have hcount : ∀ i : Fin 5, #{j | badBlock i j} =
      if i.val ≤ 1 then 2 else if i = 2 then 1 else 0 := by
    decide
  rw [hcount] at hc
  by_cases hi : i.val ≤ 1
  · rw [ite_eq_left hi] at hc
    exact iff_of_true (blockDecoder_ne_zero_of_card_eq_two hF hc) hi
  · rw [ite_eq_right hi] at hc
    refine iff_of_false (not_not.2 (blockDecoder_eq_zero_of_card_le_one hF ?_)) hi
    rw [hc]
    split_ifs <;> omega

/-- **The 125-qubit example** (Gottesman, Section 9.1.3, p. 145). Level-by-level decoding of the
five-qubit code concatenated three times, with any correction table of least weight at every
level, fails on the weight-`10` error `errorPattern` (two errors in each of five blocks of five
qubits), although the 125-qubit code has distance `27` (`distance_code125`) and corrects every
error of weight at most `13` (`correctsPaulis_code125`). -/
theorem levelDecode_errorPattern_ne_zero : levelDecode F.blockDecoder 3 errorPattern ≠ 0 := by
  change F.blockDecoder (fun i => levelDecode F.blockDecoder 2 (block errorPattern i)) ≠ 0
  refine blockDecoder_ne_zero_of_card_eq_two hF ?_
  have hc : #{i | levelDecode F.blockDecoder 2 (block errorPattern i) ≠ 0} =
      #{i : Fin 5 | i.val ≤ 1} := by
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact level2_ne_zero_iff hF i
  rw [hc]
  decide

/-- The physical weight-`10` error of the 125-qubit example. -/
def physicalError : Pauli ((Fin 5 × Fin 5) × Fin 5) :=
  Frame.layout3 errorPattern

omit hF in
theorem weight_physicalError : physicalError.weight = 10 := by
  decide

/-- **The 125-qubit example on the code itself** (Gottesman, Section 9.1.3, p. 145). For a
least-weight table of the five-qubit code with the transversal logical operators, physical
level-by-level decoding of the 125-qubit code (first the 25 blocks of five qubits, then the five
blocks of the effective error, then the top block) leaves, after the weight-`10` error
`physicalError`, a nontrivial logical operator of the 125-qubit code, which has distance `27`. -/
theorem levelResidual_physicalError (hL : F.toLogicalFrame = transversalFrame) :
    (F.levelCorrection3 physicalError)⁻¹ * physicalError ∈ code125.normalizer ∧
      ((F.levelCorrection3 physicalError)⁻¹ * physicalError).toSymp ∉ code125.hat := by
  obtain ⟨Q, hQ, h⟩ := F.toSymp_levelResidual3_eq_levelDecode errorPattern
  rw [hL] at hQ h
  set L3 := (transversalFrame.concat transversalFrame).concat transversalFrame
  set a : Pauli Unit := GenPauli.ofSymp (levelDecode F.blockDecoder 3 errorPattern)
  have hQ' : Q ∈ code125 := hQ
  constructor
  · refine (mem_normalizer_congr h).2 (mul_mem ?_ (mem_normalizer_of_mem hQ'))
    exact L3.toHom_mem_normalizer a
  · intro hmem
    unfold physicalError at hmem
    rw [h, GenPauli.toSymp_mul] at hmem
    have h1 : (L3.toHom a).toSymp ∈ code125.hat := by
      have := sub_mem hmem (toSymp_mem_hat hQ')
      rwa [add_sub_cancel_right] at this
    have h2 := L3.toSymp_toHom_mem_hat_iff.1 h1
    rw [GenPauli.toSymp_ofSymp] at h2
    exact levelDecode_errorPattern_ne_zero hF h2

omit hF in
/-- Least-weight tables of the five-qubit code exist, so `levelDecode_errorPattern_ne_zero` is
not vacuous. -/
theorem exists_isMinWeight_frame : ∃ F : cyclic.Frame Unit (Fin 4), F.IsMinWeight := by
  obtain ⟨F, -, -, hF⟩ := exists_frame cyclic_isBasis transversalFrame
  exact ⟨F, hF⟩

end FiveQubit513
