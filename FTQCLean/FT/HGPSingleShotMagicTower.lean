/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotPairTower
import FTQCLean.FT.Tower.CSSChoiPair
import FTQCLean.FT.Tower.MagicJunctionLaw

/-!
# A tower that delivers encoded magic pairs

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate `U` through
the encoded ancilla `(I ⊗ U)(|00⟩ + |11⟩)` on two blocks of the code. For a non-Clifford `U` this
ancilla, a magic state, is not a stabilizer state; the source builds it by simulating a circuit
that produces it in a concatenated code and decoding each block level by level (l.449). This file
gives this library's construction for the `T` gate on one logical qubit `q` of a CSS code `C`,
which is different: a Steane tower of level `n` (preparation and unencoding of a concatenated
code, as in the source) prepares only a CSS state, the Choi state of the logical `Z` of the
second block on the encoded Bell pairs (`choiCode (bellXCode C) (pairLogZ C q)`), on the two
blocks and one extra qubit `a'`; a junction of four physical locations (`magicOut`) then joins
`a'` to one raw qubit carrying the one-qubit magic state and measures both. The frame of the
composite (`magicFr`) shifts the logical Pauli operators of the two junction outcomes.

The quality of this tower (`magicPT_quality`) is the quality of the Steane tower of the Choi
state on the two blocks, plus two further failure events: a fault at one of the four junction
locations, and a bad unencoding of the extra qubit `a'`. Both put a logical Pauli operator on the
pair, which is not a stabilizer of the encoded magic pair, so they are counted as failure; each
has probability `O(p)`: at most `4 p` and `40 p`. Outside the failure event, the residual is
supported in the bad region of the two blocks modulo the subspace `magicSp C q` of the Pauli
operators with `X` part a word of the encoded Bell pairs with even pairing with the logical `Z`
of the second block, and `Z` part in the dual of the encoded Bell pairs. These operators fix the
encoded magic pair (`mem_stateStab_of_mem_magicSp`), and for the hypergraph product code they
have zero syndrome on both blocks (`halves_of_mem_magicSp`).

## Main definitions

* `CircuitMemory.UnencodeGadget.restrict`: an unencoding gadget carried along embeddings of the
  locations and of the output qubits.
* `FTQCLean.Tower.choiPrep`: the preparation of the Choi state.
* `FTQCLean.Tower.magicPT`: the tower of the encoded magic pair.
* `FTQCLean.Tower.magicFail`: its failure event.
* `FTQCLean.Tower.magicPairStab`, `FTQCLean.Tower.magicSp`: the stabilizers of the encoded magic
  pair that the tower leaves as residual.

## Main statements

* `FTQCLean.Tower.mem_stateStab_cosetRho`: the stabilizers of an encoded one-qubit state.
* `FTQCLean.Tower.magicPT_quality`: the quality of the tower.
* `FTQCLean.Tower.mem_stateStab_of_mem_magicSp`: the residual subspace fixes the encoded `T` pair.
* `FTQCLean.Tower.halves_of_mem_magicSp`: zero syndrome on both blocks for `hgp H H`.
* `FTQCLean.Tower.card_magicPT_q`, `FTQCLean.Tower.card_magicPT_loc`: the junction adds `2`
  qubits and `4` locations to the Steane tower of the Choi state.
* `FTQCLean.Tower.card_choiPrep_loc_le`, `FTQCLean.Tower.card_magicPT_le`,
  `FTQCLean.Tower.card_magicPT_le_towerConst`: the size of the preparation of the Choi state and
  of the tower, polylogarithmic in the parameter of the level.
-/

open Finset Matrix SmallSetFlip CircuitMemory CSSTower CSSInput PhaseTeleport

namespace CircuitMemory.UnencodeGadget

variable {Λ Λ' O O' : Type*}

/-- **An unencoding gadget carried along embeddings**: for an embedding `e` of the locations and
an embedding `f` of the output qubits, the output qubit `o` gets the locations and the bad family
of `f o`, carried along `e`. -/
def restrict (U : UnencodeGadget Λ O) (e : Λ ↪ Λ') (f : O' ↪ O) : UnencodeGadget Λ' O' where
  loc o := (U.loc (f o)).map e
  bad o := (U.bad (f o)).map (Finset.mapEmbedding e).toEmbedding
  bad_subset o g hg := by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.1 hg
    exact Finset.map_subset_map.2 (U.bad_subset (f o) S hS)
  disjoint o o' h := (Finset.disjoint_map e).2 (U.disjoint (f o) (f o') (f.injective.ne h))

/-- The bad family of a carried gadget has the enumerator of the original one. -/
theorem enumerator_bad_restrict (U : UnencodeGadget Λ O) (e : Λ ↪ Λ') (f : O' ↪ O) (o : O')
    (p : Λ' → ℝ) : ((U.restrict e f).bad o).enumerator p = (U.bad (f o)).enumerator (p ∘ e) := by
  simp only [restrict, BadFamily.enumerator, Finset.sum_map, RelEmbedding.coe_toEmbedding,
    Finset.mapEmbedding_apply, Finset.prod_map, Function.comp_apply]

/-- **The bad region of a carried gadget**: `o` is in it exactly when `f o` is in the bad region
of the original gadget for the locations that `e` sends into the fault path. -/
theorem mem_region_restrict [DecidableEq Λ] [DecidableEq Λ'] [Fintype O] [Fintype O']
    (U : UnencodeGadget Λ O) (e : Λ ↪ Λ') (f : O' ↪ O)
    (Φ : Finset Λ') (o : O') :
    o ∈ (U.restrict e f).region Φ ↔ f o ∈ U.region (Φ.preimage e e.injective.injOn) := by
  simp only [region, mem_filter, mem_univ, true_and, BadFamily.not_avoiding_iff]
  constructor
  · rintro ⟨g, hg, hgΦ⟩
    obtain ⟨S, hS, rfl⟩ := Finset.mem_map.1 hg
    exact ⟨S, hS, fun x hx => mem_preimage.2 (hgΦ (Finset.mem_map_of_mem e hx))⟩
  · rintro ⟨S, hS, hSΦ⟩
    refine ⟨S.map e, Finset.mem_map_of_mem _ hS, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact mem_preimage.1 (hSΦ hx)

end CircuitMemory.UnencodeGadget

namespace FTQCLean.Tower

open Steane SingleShotBlocks.BlockCSS

/-! ### The stabilizers of an encoded one-qubit state -/

section Coset

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The stabilizers of an encoded one-qubit state**: a Pauli operator whose `X` part `u` is a
word of `V` with `w · u = 0` and whose `Z` part lies in `V^⊥` fixes `cosetRho V w τ`, whatever the
one-qubit matrix `τ`: it moves no coefficient of the encoded state (`ppCoef_cosetRho`). -/
theorem mem_stateStab_cosetRho {V : LinearCode F2 R} {w : R → F2}
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) {v : Symp R F2} (hx : Symp.x v ∈ V)
    (hw : w ⬝ᵥ Symp.x v = 0) (hz : Symp.z v ∈ V.dual) : v ∈ stateStab (cosetRho V w τ) := by
  classical
  refine ⟨GenPauli.ofSymp v, GenPauli.toSymp_ofSymp v, ?_⟩
  refine (sum_ppCoef_smul _).symm.trans (Eq.trans ?_ (sum_ppCoef_smul (cosetRho V w τ)))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  have h1 : toF (x + ofF (Symp.x v)) = toF x + Symp.x v := by rw [toF_add, toF_ofF]
  have h2 : ∀ c : F2, toF (z + ofF (Symp.z v)) + c • w ∈ V.dual ↔ toF z + c • w ∈ V.dual :=
    fun c => by
      rw [toF_add, toF_ofF, add_right_comm]
      exact V.dual.add_mem_iff_left hz
  rw [ppCoef_pauli_conj, ppCoef_cosetRho, ppCoef_cosetRho, h1, V.add_mem_iff_left hx,
    dotProduct_add, hw, add_zero]
  simp only [h2]

end Coset

/-! ### The residual subspace of the encoded magic pair -/

section Stab

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q) (q : cssLogPiv C)

/-- **The stabilizers of the encoded `T` pair left as residual by its tower**: the Pauli operators
on the two blocks whose `X` part `u` is a word of the encoded Bell pairs with `w · u = 0`, for `w`
the logical `Z` of the second block at `q`, and whose `Z` part lies in the dual of the encoded Bell
pairs. -/
def magicPairStab : Submodule F2 (Symp (Q ⊕ Q) F2) where
  carrier := {v | Symp.x v ∈ bellXCode C ∧ pairLogZ C q ⬝ᵥ Symp.x v = 0 ∧
    Symp.z v ∈ (bellXCode C).dual}
  add_mem' {u v} hu hv := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_add]
      exact add_mem hu.1 hv.1
    · rw [map_add, dotProduct_add, hu.2.1, hv.2.1, add_zero]
    · rw [map_add]
      exact add_mem hu.2.2 hv.2.2
  zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, by rw [map_zero, dotProduct_zero],
    by rw [map_zero]; exact zero_mem _⟩
  smul_mem' c v hv := by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_smul]
      exact Submodule.smul_mem _ c hv.1
    · rw [map_smul, dotProduct_smul, hv.2.1, smul_zero]
    · rw [map_smul]
      exact Submodule.smul_mem _ c hv.2.2

/-- **The residual subspace of the tower of the encoded `T` pair**, in the coordinates of
`CircuitMemory.pairSymp`: the preimage of `magicPairStab C q`. -/
def magicSp : Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :=
  (magicPairStab C q).comap pairSymp.symm.toLinearMap

/-- **The residual subspace fixes the encoded `T` pair** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449, for the ancilla `(I ⊗ T_q)(|00⟩ + |11⟩)^{⊗ k}`): every operator of
`magicSp C q` fixes `cssPairInRho C (teleState T_q)`, which is the raw magic state encoded along
the logical `Z` of the second block (`cssPairInRho_teleState_tGate`,
`mem_stateStab_cosetRho`). -/
theorem mem_stateStab_of_mem_magicSp {v : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2} (hv : v ∈ magicSp C q) :
    pairSymp.symm v ∈ stateStab (cssPairInRho C (teleState (Clifford.tGate q))) := by
  rw [cssPairInRho_teleState_tGate]
  exact mem_stateStab_cosetRho magicRho hv.1 hv.2.1 hv.2.2

/-- **Both halves of an operator of `magicPairStab C q`**: its `X` part is in `C_Z^⊥` and its `Z`
part in `C_X^⊥` on each block. -/
theorem halves_of_mem_magicPairStab {v : Symp (Q ⊕ Q) F2} (hv : v ∈ magicPairStab C q) :
    (fstBlock (Symp.x v) ∈ C.C_Z.dual ∧ sndBlock (Symp.x v) ∈ C.C_Z.dual) ∧
      fstBlock (Symp.z v) ∈ C.C_X.dual ∧ sndBlock (Symp.z v) ∈ C.C_X.dual := by
  obtain ⟨hx, -, hz⟩ := hv
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  rw [Submodule.mem_comap] at h1 h2
  rw [LinearMap.add_apply] at h2
  have hsnd : sndBlock (Symp.x v) =
      (sndBlock (Symp.x v) + fstBlock (Symp.x v)) - fstBlock (Symp.x v) :=
    (add_sub_cancel_right _ _).symm
  refine ⟨⟨h1, hsnd ▸ C.C_Z.dual.sub_mem (C.orth h2) h1⟩, LinearCode.mem_dual.2 fun s hs => ?_,
    LinearCode.mem_dual.2 fun s hs => ?_⟩
  · have hm : Sum.elim s (0 : Q → F2) ∈ bellXCode C := Submodule.mem_inf.2
      ⟨by rw [Submodule.mem_comap, fstBlock_sumElim]; exact C.orth hs, by
        rw [Submodule.mem_comap, LinearMap.add_apply, sndBlock_sumElim, fstBlock_sumElim,
          zero_add]
        exact hs⟩
    have h := LinearCode.mem_dual.1 hz _ hm
    rwa [CSSCode.dotProduct_blocks, fstBlock_sumElim, sndBlock_sumElim, zero_dotProduct,
      add_zero] at h
  · have hm : Sum.elim (0 : Q → F2) s ∈ bellXCode C := Submodule.mem_inf.2
      ⟨by rw [Submodule.mem_comap, fstBlock_sumElim]; exact zero_mem _, by
        rw [Submodule.mem_comap, LinearMap.add_apply, sndBlock_sumElim, fstBlock_sumElim,
          add_zero]
        exact hs⟩
    have h := LinearCode.mem_dual.1 hz _ hm
    rwa [CSSCode.dotProduct_blocks, fstBlock_sumElim, sndBlock_sumElim, zero_dotProduct,
      zero_add] at h

end Stab

section HGP

open SingleShotCSS HGPSSF

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] (H : Matrix κ ι F2)

/-- **The residual subspace of the tower of the encoded `T` pair has zero syndrome on both
blocks** of `hgp H H`: the `X` part of each half is in `C_Z^⊥` and its `Z` part in `C_X^⊥`
(`halves_of_mem_magicPairStab`). -/
theorem halves_of_mem_magicSp (q : cssLogPiv (hgpEngineCode H))
    {v : (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2} (hv : v ∈ magicSp (hgpEngineCode H) q) :
    hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := by
  obtain ⟨⟨hx1, hx2⟩, hz1, hz2⟩ := halves_of_mem_magicPairStab _ q hv
  have e : v = pairSymp (pairSymp.symm v) := (LinearEquiv.apply_symm_apply _ v).symm
  rw [e, fstBlock_pairSymp, sndBlock_pairSymp]
  exact ⟨hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx1)
      ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz1),
    hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx2)
      ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz2)⟩

end HGP

/-! ### The tower -/

section Tower

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q) (q : cssLogPiv C)

/-- **The preparation of the Choi state** of the logical `Z` of the second block on the encoded
Bell pairs: `cssState` of `choiCode (bellXCode C) (pairLogZ C q)`, on the two blocks and the
extra qubit `a'`. -/
noncomputable abbrev choiPrep : OutCirc Unit ((Q ⊕ Q) ⊕ Unit) :=
  cssState (choiCode (bellXCode C) (pairLogZ C q))

/-- **The tower of the encoded `T` pair at level `n`** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449, builds the magic ancilla by simulating its
preparation in a concatenated code): the Steane tower of level `n` over the preparation of the
Choi state, followed by the junction (`magicOut`) with the raw magic qubit, whose preparation is
the placeholder location `0` of the junction. The frame is `magicFr` with the logical `X` of both
blocks `pairLogX C q` and the logical `Z` of the second block `pairLogZ C q`; the gadget of each
output qubit is that of the Steane tower. -/
noncomputable def magicPT (n : ℕ) : PairTower Unit Q where
  out := magicOut (steaneUnenc.lev (choiPrep C q) n)
  fr := magicFr _ (steaneUnenc.frLev (choiPrep C q) decTrX decTrZ n) (pairLogX C q)
    (pairLogZ C q)
  gadget := (steaneUnenc.unencodeGadget 1 (choiPrep C q) n).restrict Function.Embedding.inl
    Function.Embedding.inl

/-- **The failure event of the tower of the encoded `T` pair**: the Steane tower of the Choi
state fails on the part of the fault path in it, or a junction location is faulty, or the
unencoding of the extra qubit `a'` is bad. -/
def magicFail (n : ℕ) (Φ : Finset (magicPT C q n).out.circ.Loc) : Prop :=
  steaneUnenc.fail 1 (choiPrep C q) n (Φ.preimage Sum.inl Sum.inl_injective.injOn) ∨
    (∃ j : Fin 4, (Sum.inr j : (magicPT C q n).out.circ.Loc) ∈ Φ) ∨
    ¬ ((steaneUnenc.unencodeGadget 1 (choiPrep C q) n).bad (Sum.inr ())).Avoiding
      (Φ.preimage Sum.inl Sum.inl_injective.injOn)

/-- The failure event is decidable (classically). -/
noncomputable instance instDecidablePredMagicFail (n : ℕ) : DecidablePred (magicFail C q n) :=
  Classical.decPred _

/-- The logical Pauli operators of the junction add. -/
theorem junctionPauli_add {O : Type} (ℓ w : O → F2) (a b a' b' : F2) :
    junctionPauli ℓ w a b + junctionPauli ℓ w a' b' = junctionPauli ℓ w (a + a') (b + b') := by
  rw [junctionPauli, junctionPauli, junctionPauli, Symp.mk_add, add_smul, add_smul]

/-- **A stabilizer of the Choi state, read on the two blocks**: the residual left on the pair by
a stabilizer `y` of the Choi state is its part on the two blocks plus the logical Pauli operator
of its part at `a'`; it lies in `magicPairStab C q`. -/
theorem mem_magicPairStab_of_mem_cssPhase {y : Symp ((Q ⊕ Q) ⊕ Unit) F2}
    (hy : y ∈ cssPhase (choiCode (bellXCode C) (pairLogZ C q))) :
    Symp.comap Sum.inl y + junctionPauli (pairLogX C q) (pairLogZ C q) (y (.inl (.inr ())))
      (y (.inr (.inr ()))) ∈ magicPairStab C q := by
  obtain ⟨⟨hu, hw⟩, hz⟩ := (mem_cssPhase.1 hy).imp_left mem_choiCode.1
  have hz' := mem_dual_choiCode.1 hz
  have ex : Symp.x (Symp.comap Sum.inl y + junctionPauli (pairLogX C q) (pairLogZ C q)
      (y (.inl (.inr ()))) (y (.inr (.inr ())))) =
      (fun r => Symp.x y (Sum.inl r)) + Symp.x y (Sum.inr ()) • pairLogX C q := rfl
  have ez : Symp.z (Symp.comap Sum.inl y + junctionPauli (pairLogX C q) (pairLogZ C q)
      (y (.inl (.inr ()))) (y (.inr (.inr ())))) =
      (fun r => Symp.z y (Sum.inl r)) + Symp.z y (Sum.inr ()) • pairLogZ C q := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ex]
    exact add_mem hu (Submodule.smul_mem _ _ (pairLogX_mem C q))
  · rw [ex, dotProduct_add, dotProduct_smul, pairLogZ_dotProduct_pairLogX, hw, smul_eq_mul,
      mul_one]
    exact CharTwo.add_self_eq_zero _
  · rw [ez]
    exact hz'

/-- **The Steane tower of the Choi state is sound** modulo the stabilizers of the Choi state,
with the bad region of its unencoding gadget (`steanePT_quality` for an arbitrary set of output
qubits). -/
theorem choiPrep_isUnencodingSound (n : ℕ) :
    Gadgets.Unenc.IsUnencodingSound (steaneUnenc.lev (choiPrep C q) n)
      (steaneUnenc.frLev (choiPrep C q) decTrX decTrZ n)
      (steaneUnenc.unencodeGadget 1 (choiPrep C q) n).region
      (steaneUnenc.fail 1 (choiPrep C q) n)
      (cssPhase (choiCode (bellXCode C) (pairLogZ C q))) :=
  (steaneUnenc.isUnencodingSound_lev_of_base 1 (choiPrep C q) steaneCertificate.isFT
    steaneCertificate.dist steaneCertificate.frameLogical steaneCertificate.tracked
    steaneUnenc_isDecoding steaneCertificate.wellFormed steaneUnenc_isWellFormed
    (cssState_wellFormed _) (cssState_out_mem _) steaneLogical
    (steaneCertificate.cert.supportedIn_of steaneCertificate.tracked steaneCertificate.R
      steaneCertificate.Rec steaneCertificate.cert_R steaneCertificate.cert_Rec)
    steaneLogical_supportedIn (cssState_not_isMeas _) n le_rfl
    fun v hv => mem_cssPhase.2 (cssState_mem _ v hv)).mono
    (steaneUnenc.region_subset 1 (choiPrep C q) n)

/-- **The tower of the encoded `T` pair** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449, builds the magic ancilla by simulating its
preparation in a concatenated code and decoding level by level, l.449, and states the outcome as
"a small probability of complete failure of the ancilla, plus local stochastic noise", Section 7,
l.573). The tower `magicPT C q n` has quality modulo `magicSp C q` for the failure event
`magicFail C q n`, with the threshold `pairThreshold` and constant `40` of the Steane towers, and
failure probability `|X| p (C(A, 2) p) ^ (2 ^ n - 1) + 44 p`: the first term is the failure of the
Steane tower of the Choi state (`|X|` the number of locations of its preparation), `4 p` bounds a
fault at one of the four junction locations and `40 p` a bad unencoding of the extra qubit `a'`.
Each of the last two events leaves a logical Pauli operator on the pair and is counted as failure;
the error per tower is therefore of order `p`, not vanishing with the level. -/
theorem magicPT_quality (n : ℕ) :
    (magicPT C q n).Quality (magicSp C q) (magicFail C q n) pairThreshold 40
      (fun p => Fintype.card (choiPrep C q).circ.Loc *
        (p * steane.levelRatio 1 p ^ (2 ^ n - 1)) + 44 * p) := by
  set X' := steaneUnenc.lev (choiPrep C q) n
  set G := steaneUnenc.unencodeGadget 1 (choiPrep C q) n
  refine ⟨?_, fun o p hp hθ => ?_, fun {Ω} _ {μ} {Φ} {p} hμ hp hθ hΦ => ?_⟩
  · intro Φ F hF hfail s hs
    simp only [magicFail, not_or, not_not] at hfail
    obtain ⟨hA, hB, hD⟩ := hfail
    have hJ : ∀ j : Fin 4, (Sum.inr j : (magicPT C q n).out.circ.Loc) ∉ Φ :=
      fun j hj => hB ⟨j, hj⟩
    obtain ⟨y, hy, hP⟩ := choiPrep_isUnencodingSound C q n
      (Φ.preimage Sum.inl Sum.inl_injective.injOn) (choiFaults X' F) (adm_choiFaults hF) hA
      (fun l => s (Sum.inl l)) (recLaw_magicOut_ne_zero hs)
    set r := X'.residual (steaneUnenc.frLev (choiPrep C q) decTrX decTrZ n) (choiFaults X' F)
      fun l => s (Sum.inl l) with hr
    have ha' : (Sum.inr () : (Q ⊕ Q) ⊕ Unit) ∉ G.region
        (Φ.preimage Sum.inl Sum.inl_injective.injOn) := fun h =>
      (mem_filter.1 h).2 hD
    have hzero : ∀ i, (r + y) i ≠ 0 →
        (Sum.elim id id i : (Q ⊕ Q) ⊕ Unit) ≠ Sum.inr () := fun i hi h =>
      ha' (h ▸ mem_sympRegion_iff.1 (hP i hi))
    have hax : r (.inl (.inr ())) + y (.inl (.inr ())) = 0 :=
      by_contra fun h => hzero (.inl (.inr ())) h rfl
    have haz : r (.inr (.inr ())) + y (.inr (.inr ())) = 0 :=
      by_contra fun h => hzero (.inr (.inr ())) h rfl
    refine ⟨Symp.comap Sum.inl y + junctionPauli (pairLogX C q) (pairLogZ C q)
      (y (.inl (.inr ()))) (y (.inr (.inr ()))), ?_, fun i hi => ?_⟩
    · rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, magicSp, Submodule.mem_comap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact mem_magicPairStab_of_mem_cssPhase C q hy
    · have key : (magicPT C q n).out.residual (magicPT C q n).fr F s +
          (Symp.comap Sum.inl y + junctionPauli (pairLogX C q) (pairLogZ C q)
            (y (.inl (.inr ()))) (y (.inr (.inr ())))) = Symp.comap Sum.inl (r + y) := by
        have h := residual_magicOut_of_notMem
          (steaneUnenc.frLev (choiPrep C q) decTrX decTrZ n) (pairLogX C q) (pairLogZ C q) hF
          hJ s
        refine (congrArg (· + _) h).trans ?_
        rw [← hr, add_add_add_comm, junctionPauli_add, hax, haz, map_add]
        simp [junctionPauli]
      rw [key] at hi
      rw [mem_sympRegion_iff]
      rcases i with o | o
      · exact (UnencodeGadget.mem_region_restrict _ _ _ _ _).2
          (mem_sympRegion_iff.1 (hP (.inl (.inl o)) hi))
      · exact (UnencodeGadget.mem_region_restrict _ _ _ _ _).2
          (mem_sympRegion_iff.1 (hP (.inr (.inl o)) hi))
  · exact le_of_eq_of_le (UnencodeGadget.enumerator_bad_restrict G Function.Embedding.inl
      Function.Embedding.inl o _) (enumerator_unencodeGadget_bad_le (choiPrep C q) n (Sum.inl o)
        hp (levelRatio_le_of_le_pairThreshold hθ))
  · classical
    have hc := levelRatio_le_of_le_pairThreshold hθ
    set Ψ : Ω → Finset (X'.circ.Loc ⊕ Fin 4) := fun ω => Φ ω with hΨ
    have hΨs : IsLocalStochasticSet μ Ψ p := hΦ
    set Φ₁ : Ω → Finset X'.circ.Loc :=
      fun ω => (Ψ ω).preimage Sum.inl Sum.inl_injective.injOn with hΦ₁
    have hΦ₁s : IsLocalStochasticSet μ Φ₁ p := by
      intro A
      refine le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun ω _ => ?_)
        fun _ _ => rfl) (hΨs.comap hμ Function.Embedding.inl A)
      simp only [Finset.subset_iff, mem_filter, mem_univ, true_and, hΦ₁, Finset.mem_preimage,
        Function.Embedding.inl_apply]
    have hor : ∀ (P R : Ω → Prop) [DecidablePred P] [DecidablePred R],
        ∑ ω with P ω ∨ R ω, μ ω ≤ ∑ ω with P ω, μ ω + ∑ ω with R ω, μ ω := by
      intro P R _ _
      rw [filter_or, ← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun ω _ => hμ ω)
    have h1 : ∑ ω with steaneUnenc.fail 1 (choiPrep C q) n (Φ₁ ω), μ ω ≤
        Fintype.card (choiPrep C q).circ.Loc * (p * steane.levelRatio 1 p ^ (2 ^ n - 1)) :=
      steaneUnenc.prob_fail_le 1 (choiPrep C q) hμ n hp hΦ₁s le_rfl (hc.trans (by norm_num))
    have h2 : ∑ ω with ∃ j : Fin 4, Sum.inr j ∈ Ψ ω, μ ω ≤ 4 * p := by
      calc ∑ ω with ∃ j : Fin 4, Sum.inr j ∈ Ψ ω, μ ω
          ≤ ∑ ω ∈ (univ : Finset (Fin 4)).biUnion (fun j =>
              univ.filter fun ω => Sum.inr j ∈ Ψ ω), μ ω := by
            refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hμ ω
            obtain ⟨j, hj⟩ := (mem_filter.1 hω).2
            exact mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨mem_univ _, hj⟩⟩
        _ ≤ ∑ j : Fin 4, ∑ ω with Sum.inr j ∈ Ψ ω, μ ω := sum_biUnion_le_sum_of_nonneg _ _ _ hμ
        _ ≤ ∑ _j : Fin 4, p := sum_le_sum fun j _ => by
            have h := hΨs {Sum.inr j}
            rw [card_singleton, pow_one] at h
            exact le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun _ _ =>
              singleton_subset_iff.symm) fun _ _ => rfl) h
        _ = 4 * p := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have h3 : ∑ ω with ¬ (G.bad (Sum.inr ())).Avoiding (Φ₁ ω), μ ω ≤ 40 * p := by
      have h := G.isLocalStochasticSet_region hμ hp hΦ₁s
        (fun o => enumerator_unencodeGadget_bad_le (choiPrep C q) n o hp hc) {Sum.inr ()}
      rw [card_singleton, pow_one] at h
      refine le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun ω _ => ?_)
        fun _ _ => rfl) h
      rw [singleton_subset_iff]
      simp only [UnencodeGadget.region, mem_filter, mem_univ, true_and]
    calc ∑ ω with magicFail C q n (Φ ω), μ ω
        ≤ ∑ ω with steaneUnenc.fail 1 (choiPrep C q) n (Φ₁ ω) ∨
            ((∃ j : Fin 4, Sum.inr j ∈ Ψ ω) ∨ ¬ (G.bad (Sum.inr ())).Avoiding (Φ₁ ω)), μ ω :=
          sum_le_sum_of_subset_of_nonneg
            (fun ω hω => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hω).2⟩) fun ω _ _ => hμ ω
      _ ≤ _ := (hor _ _).trans (add_le_add h1 ((hor _ _).trans (add_le_add h2 h3)))
      _ = _ := by ring

end Tower

/-! ### The size of the tower of an encoded `T` pair -/

section MagicSize

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q) (q : cssLogPiv C) (n : ℕ)

/-- **The qubits of the tower of an encoded `T` pair**: those of the Steane tower of the Choi
state plus `2`, the raw magic qubit and the qubit that the junction measures. -/
theorem card_magicPT_q :
    Fintype.card (magicPT C q n).out.circ.Q =
      Fintype.card (Steane.steaneUnenc.lev (choiPrep C q) n).circ.Q + 2 :=
  (Fintype.card_congr' (β := (Steane.steaneUnenc.lev (choiPrep C q) n).circ.Q ⊕ Fin 2)
    rfl).trans (by rw [Fintype.card_sum, Fintype.card_fin])

/-- **The locations of the tower of an encoded `T` pair**: those of the Steane tower of the Choi
state plus the `4` locations of the junction (`magicOut`). -/
theorem card_magicPT_loc :
    Fintype.card (magicPT C q n).out.circ.Loc =
      Fintype.card (Steane.steaneUnenc.lev (choiPrep C q) n).circ.Loc + 4 :=
  (Fintype.card_congr' (β := (Steane.steaneUnenc.lev (choiPrep C q) n).circ.Loc ⊕ Fin 4)
    rfl).trans (by rw [Fintype.card_sum, Fintype.card_fin])

/-- **The preparation of the Choi state has at most `m + m²` locations**, with
`m = 2 |Q| + 1` its number of qubits, the two blocks and the extra qubit
(`card_cssState_loc_le`). -/
theorem card_choiPrep_loc_le :
    Fintype.card (choiPrep C q).circ.Loc ≤
      (2 * Fintype.card Q + 1) + (2 * Fintype.card Q + 1) ^ 2 := by
  have h := card_cssState_loc_le (choiCode (bellXCode C) (pairLogZ C q))
  rwa [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ← two_mul] at h

/-- **The size of the tower of an encoded `T` pair** at the level `towerLevel β N`: at most
`(2 m + m²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9 + 6` qubits plus locations, with `m = 2 |Q| + 1` the
number of qubits of the Choi state: the bound of a Steane tower of a preparation on `m` qubits
(`Steane.card_lev_le_of_isTowerPrep`), plus `2` qubits and `4` locations of the junction. -/
theorem card_magicPT_le (β N : ℕ) :
    Fintype.card (magicPT C q (towerLevel β N)).out.circ.Q +
        Fintype.card (magicPT C q (towerLevel β N)).out.circ.Loc ≤
      (2 * (2 * Fintype.card Q + 1) + (2 * Fintype.card Q + 1) ^ 2) *
        (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ 9 + 6 := by
  have h := Steane.card_lev_le_of_isTowerPrep (X := choiPrep C q)
    (cssState_isTowerPrep (choiCode (bellXCode C) (pairLogZ C q))) β N
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ← two_mul] at h
  rw [card_magicPT_q, card_magicPT_loc]
  omega

open SingleShotSpace in
/-- **The size of the tower of an encoded `T` pair is polylogarithmic**: for blocks of
`|Q| ≤ K₀ (⌊log₂ W⌋ + 1)²` qubits, the tower at level `towerLevel βt W` has at most
`(towerConst K₀ βt + 6) (⌊log₂ W⌋ + 1) ^ 13` qubits plus locations (`card_magicPT_le`), the
bound `towerConst K₀ βt (⌊log₂ W⌋ + 1) ^ 13` of a Steane tower of a pair ancilla
(`SingleShotSpace.towerTime_le`) plus `6`. -/
theorem card_magicPT_le_towerConst {K₀ βt W : ℕ}
    (hN : Fintype.card Q ≤ K₀ * (Nat.log 2 W + 1) ^ 2) :
    Fintype.card (magicPT C q (towerLevel βt W)).out.circ.Q +
        Fintype.card (magicPT C q (towerLevel βt W)).out.circ.Loc ≤
      (towerConst K₀ βt + 6) * (Nat.log 2 W + 1) ^ 13 := by
  set L := Nat.log 2 W
  set N := Fintype.card Q
  have hc : Nat.clog 2 W ≤ L + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two W).le
  have hX : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (L + 1) ^ 2 := by nlinarith
  have h1 : 2 * (2 * N + 1) + (2 * N + 1) ^ 2 ≤ 4 * ((K₀ + 1) * (L + 1) ^ 2) ^ 2 := by
    have h : 2 * (2 * N + 1) + (2 * N + 1) ^ 2 ≤ 4 * (N + 1) ^ 2 := by ring_nf; omega
    exact h.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hN1 2))
  have h2 : 2 * ((βt + 1) * Nat.clog 2 W + 1) ≤ 4 * (βt + 1) * (L + 1) := by nlinarith
  have h13 : 1 ≤ (L + 1) ^ 13 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc _ ≤ (2 * (2 * N + 1) + (2 * N + 1) ^ 2) * (2 * ((βt + 1) * Nat.clog 2 W + 1)) ^ 9 + 6 :=
        card_magicPT_le C q βt W
    _ ≤ 4 * ((K₀ + 1) * (L + 1) ^ 2) ^ 2 * (4 * (βt + 1) * (L + 1)) ^ 9 + 6 * (L + 1) ^ 13 := by
        gcongr
        omega
    _ = 4 * ((K₀ + 1) ^ 2 * (4 * (βt + 1)) ^ 9) * (L + 1) ^ 13 + 6 * (L + 1) ^ 13 := by ring
    _ ≤ (towerConst K₀ βt + 6) * (L + 1) ^ 13 := by
        rw [towerConst, add_mul, mul_assoc 8]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end MagicSize

end FTQCLean.Tower
