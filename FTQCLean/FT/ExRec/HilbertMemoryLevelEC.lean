/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryDecode

/-!
# The multi-level threshold with EC between the levels, from the good rectangles

This file assembles Lemma 14.5 for the compiler `QSpec.compile` (Steane code, verified
preparations and EC gadgets on every link, noiseless classical memory) in the noise class of
`FTQCLean.FT.ExRec.HilbertMemoryViewNoise` (block-local CP faults seeing the selected gate), and
the multi-level threshold of the tower `towerSpec`, from **one remaining hypothesis**:
`QSpec.RectsOK`, the correctness of the good rectangles in decoded coordinates (Gottesman,
Theorem 14.1 for the six gadgets of the compiler).

## Main definitions

* `QSpec.badSet`, `QSpec.before`, `QSpec.sLead`: the bad locations of Procedure 14.1, the earlier
  locations acting on a block, and the number of faults of the leading EC gadget of a block.
* `rawFilt s b`: the `s`-filter of the Steane code on the data qubits of the block `b`, the
  identity on everything else (raw coordinates); `psiB`: the coordinates of `QSpec.ec_isECb`.
* `QSpec.RectsOK` (**the remaining hypothesis**), `QSpec.LeadInv` (proved, `QSpec.leadInv`).

## Main results

* `Wd_filt_eq`, `single_filt_eq`, `Wd_log_eq`, `single_log_eq`: the filters and the logical
  operators of a block, in the decoded coordinates of all the blocks and in those of the EC
  gadget of `ec_isECb`, are the same operators on the data qubits of the block (`rawOp`).
* `QSpec.ecrp_decoded`, `QSpec.eccp_decoded` (**Theorem 12.5 in situ, in the decoded coordinates
  of all the blocks**): every Kraus operator of the EC gadget of a block `b` with `s ≤ 1` faults
  outputs states passing the `s`-filter of `b`, and on the inputs passing the `r`-filter of `b`
  with `r + s ≤ 1` it is the logical identity of all the blocks times an operator on the
  syndrome registers (from the ECCP of `ec_isECb`, `raw_commute_of_eccp`, the block-locality of
  the gadget and the commutant of the logical operators, `eq_one_kronecker_of_commute`).
* `QSpec.rawFilt_mul_chain` (**the ECRP in raw coordinates**): every Kraus operator of the EC
  gadget of `b` with at most one fault lands in the range of the raw filter of its fault count.
* `QSpec.card_stretchFaults_le`, `QSpec.not_procCut`: the leading EC gadget of a good location
  has at most one fault (its sites are in the exRec, `siteE_segLoc_mem_exRec`) and is not cut.
* `QSpec.rawFilt_mul_listComp_rect`, `QSpec.mul_step_decRect_lead`: the rectangle containing the
  leading EC gadget of `b` outputs states passing its filter (the locations after the EC gadget
  act on other blocks, `QSpec.blk_late`, `rawFilt_commute`).
* `QSpec.leadInv` (**the filter invariant, proved**): in every realization of the compiled
  circuit and for the truncation of Procedure 14.1, the decoded state before a good location `j`
  passes, on every block `b` of `j`, the filter of the number of faults of the leading EC gadget
  of `b` (the trailing EC gadget of the last earlier location acting on `b`; the encoded input
  with zero syndromes if there is none), from the ECRP of `QSpec.ec_isECb` (Theorem 12.5 in
  situ) and the block-locality of the decoded rectangles (`commute_of_isBlockLocal`).
* `QSpec.exists_sim` (**Lemma 14.5 for the compiler**): with `RectsOK`, every realization of the
  compiled circuit has the outcome distribution of a realization of `A` with block-local faults
  seeing the selected gate, confined to the bad locations of Procedure 14.1.
* `QSpec.cmLevelV`: one level of the tower in the class (`HilbertMB.CMLevelV`).
* `toleratesRate_towerSpec_of`, `statDist_le_towerSpec_of` (**the multi-level threshold with EC
  between the levels**, Theorem 10.4 with eqs. (14.50), (14.57)): with `RectsOK` at every level,
  the tower `towerSpec A` tolerates every rate below `thresholdRate (C(1363, 2)) 1`;
  `toleratesRate_feedTower_of`: the instance `feedTower`.
* Non-vacuity: `QSpec.badSet_empty` (without faults every location is good), `leadInv_feedQ`
  (the invariant on the fault-free realization of the compiled `feedQ`).

## What remains

`QSpec.RectsOK`: for every good location `j` (at most one fault in its exRec), an ideal location
of the instrument of `j` agreeing, branch by branch of the next memory, with the decoded rectangle
on the inputs passing the leading-EC filters `sLead`. `CMCircuit.goodLoc_ofKraus` reduces it, for
the locations other than the preparation, to the Kraus-level form "every Kraus operator of the
decoded rectangle on the filtered inputs is the ideal Kraus operator of its decoded outcome times
a syndrome operator". The trailing EC gadgets of a good rectangle are handled by
`QSpec.eccp_decoded`; what is missing is the GPP and GCP, in the decoded coordinates of all the
blocks with the workspaces and environments, of the column gadgets with at most one faulty column
(transversal `H`, the memory-controlled Paulis `X^a Z^b`, transversal `CNOT`, the `Z` and `X`
measurements with the Hamming decoding of the seven outcomes) and of the verified preparation
(`QSpec.v_mem`) followed by `X̄^o`, and their composition with `eccp_decoded` along the paths of
the rectangle (Gottesman, eqs. (14.9)–(14.14)). For a preparation the correctness holds only as a
channel (the discarded input), which `GoodLoc` allows.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 10.6, 10.17, 14.2–14.6,
Procedure 14.1, Theorem 14.1, Lemma 14.5, Theorems 10.4, 12.5, 14.6, 14.7, eqs. (14.49), (14.50),
(14.57).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection

/-! ### Product filters -/

section Filters

variable {B Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb]

theorem gFilt_insert {Y : Type} [Fintype Y] [DecidableEq Y] (Qc : BlockCode Y Lb Rb)
    {S : Finset B} {b : B} (hb : b ∉ S) (s : B → ℕ) :
    Qc.gFilt (insert b S) s = place1 b (Qc.filt (s b)) * Qc.gFilt S s := by
  rw [gFilt, gFilt, place1_mul_piKron]
  congr 1
  funext c
  by_cases hc : c = b
  · subst hc
    simp [hb]
  · simp [hc]

/-- **A state passing the filter of every block of `S` passes their product filter.** -/
theorem gFilt_mul_eq {Y : Type} [Fintype Y] [DecidableEq Y] (Qc : BlockCode Y Lb Rb)
    (S : Finset B) (s : B → ℕ) (ρ : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ)
    (h : ∀ b ∈ S, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ place1 b (Qc.filt (s b))) * ρ = ρ) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Qc.gFilt S s) * ρ = ρ := by
  induction S using Finset.induction_on with
  | empty =>
    have h1 : Qc.gFilt ∅ s = 1 := by
      rw [gFilt]
      simp
    rw [h1, one_kronecker_one, Matrix.one_mul]
  | insert b S hb ih =>
    rw [gFilt_insert Qc hb, ← Matrix.one_mul (1 : Matrix (B → Lb) (B → Lb) ℂ),
      mul_kronecker_mul, Matrix.mul_assoc, ih fun c hc => h c (mem_insert_of_mem hc),
      h b (mem_insert_self b S)]

end Filters

/-! ### The filter of one block in raw coordinates -/

section RawFilter

/-- The `s`-filter of the Steane code pulled back to the seven data qubits. -/
noncomputable def phiF (s : ℕ) : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  DepthOne.sCode.Dᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt s) *
    DepthOne.sCode.D

/-- **The filter of a code with environments, pulled back**, is that of the code times the
identity on the environments. -/
theorem envExt_conj_filt {Y Lb Rb E : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb]
    [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] [Fintype E] [DecidableEq E]
    (Qc : BlockCode Y Lb Rb) (e₀ : E) (s : ℕ) :
    (Qc.envExt E e₀).Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Qc.envExt E e₀).filt s) * (Qc.envExt E e₀).D =
      (Qc.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Qc.filt s) * Qc.D) ⊗ₖ (1 : Matrix E E ℂ) := by
  have h1 : (1 : Matrix Lb Lb ℂ) ⊗ₖ (Qc.envExt E e₀).filt s =
      (((1 : Matrix Lb Lb ℂ) ⊗ₖ Qc.filt s) ⊗ₖ (1 : Matrix E E ℂ)).submatrix
        (Equiv.prodAssoc Lb Rb E).symm (Equiv.prodAssoc Lb Rb E).symm := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [envExt_filt, kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_symm_apply]
    ring
  change ((Qc.D ⊗ₖ (1 : Matrix E E ℂ)).submatrix (Equiv.prodAssoc Lb Rb E).symm
    (Equiv.refl _))ᴴ * _ * (Qc.D ⊗ₖ (1 : Matrix E E ℂ)).submatrix
      (Equiv.prodAssoc Lb Rb E).symm (Equiv.refl _) = _
  rw [h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem sCodeF_conj_filt (s : ℕ) :
    sCodeF.Dᴴ * ((1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt s) * sCodeF.D = phiF s := by
  have h1 : (1 : Matrix F2 F2 ℂ) ⊗ₖ sCodeF.filt s =
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt s).submatrix
        (Equiv.prodCongr eF (Equiv.refl _)) (Equiv.prodCongr eF (Equiv.refl _)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, Matrix.one_apply, eF.injective.eq_iff]
    rfl
  change (DepthOne.sCode.D.submatrix (Equiv.prodCongr eF (Equiv.refl _)) id)ᴴ * _ *
    DepthOne.sCode.D.submatrix (Equiv.prodCongr eF (Equiv.refl _)) id = _
  rw [h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]
  rfl

/-- **A filter of one block in decoded coordinates, pulled back by the product decoder.** -/
theorem gDec_conj_place1 {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Qc : BlockCode Y Lb Rb) (b : B) (G : Matrix Rb Rb ℂ) :
    (Qc.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ place1 b G) * Qc.gDec B =
      place1 b (Qc.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ G) * Qc.D) := by
  have h1 : (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ place1 b G =
      (place1 b ((1 : Matrix Lb Lb ℂ) ⊗ₖ G)).submatrix (pairEquiv B Lb Rb).symm
        (pairEquiv B Lb Rb).symm := by
    rw [place1, one_kronecker_piKron, place1]
    congr 2
    funext c
    by_cases hc : c = b
    · subst hc
      simp
    · simp [hc]
  rw [h1, BlockCode.gDec, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
    submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id, piKron_conjTranspose]
  have h2 := piKron_place1_conj (B := B) (D := fun _ => Qc.Dᴴ)
    (fun _ => by rw [conjTranspose_conjTranspose]; exact Qc.D_isometry) b
    ((1 : Matrix Lb Lb ℂ) ⊗ₖ G)
  rw [piKron_conjTranspose, conjTranspose_conjTranspose] at h2
  convert h2 using 2

variable {Q : Type} {Eb : Type}

/-- **Two raw configurations agreeing outside the data qubits of the block `b`** (the workspace
of `b`, all other blocks and all environments). -/
def RestEq (b : Q) (p p' : (Q × MQ → F2) × (Q × MQ → Eb)) : Prop :=
  (∀ x : Q × MQ, (∀ i, x ≠ (b, dq i)) → p.1 x = p'.1 x) ∧ p.2 = p'.2

open Classical in
/-- **An operator on the data qubits of the block `b`, in raw coordinates**: `Φ` on the seven data
qubits of `b`, the identity on everything else. -/
noncomputable def rawOp (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (b : Q) :
    Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ :=
  fun p p' => if RestEq b p p' then Φ (fun i => p.1 (b, dq i)) (fun i => p'.1 (b, dq i)) else 0

/-- **The `s`-filter of the block `b` in raw coordinates**: the filter of the Steane code on its
seven data qubits, the identity on everything else. -/
noncomputable abbrev rawFilt (s : ℕ) (b : Q) :
    Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ :=
  rawOp (phiF s) b

/-- The workspace of the block `b` of a raw configuration. -/
def wsOfB (b : Q) (σ : Q × MQ → F2) : QSpec.WSM :=
  (SteaneCh.b1 fun z => σ (b, .inl z), SteaneCh.b2 fun z => σ (b, .inl z), fun z => σ (b, .inr z))

theorem wsOfB_eq_iff (b : Q) (σ σ' : Q × MQ → F2) :
    wsOfB b σ = wsOfB b σ' ↔ ∀ z : MQ, (∀ i, z ≠ dq i) → σ (b, z) = σ' (b, z) := by
  constructor
  · intro h z hz
    rcases z with ⟨c, i⟩ | z
    · have hc : c ≠ 0 := fun hc => hz i (by rw [hc]; rfl)
      fin_cases c
      · exact absurd rfl hc
      · exact congrFun (congrArg Prod.fst h) i
      · exact congrFun (congrArg (fun w => w.2.1) h) i
    · exact congrFun (congrArg (fun w => w.2.2) h) z
  · intro h
    refine Prod.ext (funext fun i => h _ fun i' h' => ?_) (Prod.ext (funext fun i => h _
      fun i' h' => ?_) (funext fun z => h _ fun i' h' => ?_))
    · simp [dq] at h'
    · simp [dq] at h'
    · simp [dq] at h'

theorem restEq_iff (b : Q) (p p' : (Q × MQ → F2) × (Q × MQ → Eb)) :
    RestEq b p p' ↔ wsOfB b p.1 = wsOfB b p'.1 ∧ (∀ x : Q × MQ, x.1 ≠ b → p.1 x = p'.1 x) ∧
      p.2 = p'.2 := by
  rw [wsOfB_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun z hz => h1 _ fun i h => hz i (Prod.ext_iff.1 h).2, fun x hx => h1 x fun i h =>
      hx (Prod.ext_iff.1 h).1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ?_, h3⟩
    by_cases hb : x.1 = b
    · obtain ⟨c, z⟩ := x
      simp only at hb
      subst hb
      exact h1 z fun i h => hx i (by rw [h])
    · exact h2 x hb

theorem place1_apply' {Y : Type} [DecidableEq Y] [Fintype Q] [DecidableEq Q] (b : Q)
    (X : Matrix Y Y ℂ) (y y' : Q → Y) :
    place1 b X y y' = X (y b) (y' b) * if ∀ c, c ≠ b → y c = y' c then 1 else 0 := by
  rw [place1, piKron_apply, ← Finset.mul_prod_erase univ _ (mem_univ b)]
  simp only [Function.update_self]
  congr 1
  rw [Finset.prod_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)],
    show ∏ c ∈ univ.erase b, (1 : Matrix Y Y ℂ) (y c) (y' c) =
      ∏ c ∈ univ.erase b, (if y c = y' c then 1 else 0) from
      Finset.prod_congr rfl fun c _ => Matrix.one_apply, Finset.prod_ite_zero,
      Finset.prod_const_one]
  congr 1
  apply propext
  simp only [mem_erase, mem_univ, and_true]

theorem blkM_symm_eq_iff (c : Q) (σ σ' : Q × MQ → F2) (e e' : Q × MQ → Eb) :
    (blkM Q Eb).symm (σ, e) c = (blkM Q Eb).symm (σ', e') c ↔
      (∀ z, σ (c, z) = σ' (c, z)) ∧ ∀ z, e (c, z) = e' (c, z) := by
  change (eqM (MQ → Eb)).symm (fun z => σ (c, z), fun z => e (c, z)) =
    (eqM (MQ → Eb)).symm (fun z => σ' (c, z), fun z => e' (c, z)) ↔ _
  rw [(eqM (MQ → Eb)).symm.injective.eq_iff, Prod.mk.injEq, funext_iff, funext_iff]

theorem blkM_symm_snd_eq_iff (b : Q) (σ σ' : Q × MQ → F2) (e e' : Q × MQ → Eb) :
    ((blkM Q Eb).symm (σ, e) b).2 = ((blkM Q Eb).symm (σ', e') b).2 ↔
      wsOfB b σ = wsOfB b σ' ∧ ∀ z, e (b, z) = e' (b, z) := by
  change (wsOfB b σ, fun z => e (b, z)) = (wsOfB b σ', fun z => e' (b, z)) ↔ _
  rw [Prod.mk.injEq, funext_iff]

/-- **An operator on the data qubits of one block, block by block, in raw coordinates.** -/
theorem place1_submatrix_blkM [Fintype Q] [DecidableEq Q]
    (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (b : Q) :
    (place1 b (Φ ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ))).submatrix (blkM Q Eb).symm (blkM Q Eb).symm =
      rawOp Φ b := by
  classical
  ext ⟨σ, e⟩ ⟨σ', e'⟩
  rw [submatrix_apply, place1_apply', kroneckerMap_apply, Matrix.one_apply]
  have key : (((blkM Q Eb).symm (σ, e) b).2 = ((blkM Q Eb).symm (σ', e') b).2 ∧
      ∀ c, c ≠ b → (blkM Q Eb).symm (σ, e) c = (blkM Q Eb).symm (σ', e') c) ↔
      RestEq b (σ, e) (σ', e') := by
    rw [restEq_iff, blkM_symm_snd_eq_iff]
    simp only [blkM_symm_eq_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun x hx => (h3 x.1 hx).1 x.2, funext fun x => ?_⟩
      by_cases hx : x.1 = b
      · obtain ⟨c, z⟩ := x
        simp only at hx
        subst hx
        exact h2 z
      · exact (h3 x.1 hx).2 x.2
    · rintro ⟨h1, h2, h3⟩
      subst h3
      exact ⟨⟨h1, fun _ => rfl⟩, fun c hc => ⟨fun z => h2 (c, z) hc, fun _ => rfl⟩⟩
  unfold rawOp
  by_cases h : RestEq b (σ, e) (σ', e')
  · obtain ⟨h1, h2⟩ := key.2 h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      ite_eq_left_of_eq_true _ _ (eq_true h), mul_one, mul_one]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    by_cases h1 : ((blkM Q Eb).symm (σ, e) b).2 = ((blkM Q Eb).symm (σ', e') b).2
    · have h2 : ¬ ∀ c, c ≠ b → (blkM Q Eb).symm (σ, e) c = (blkM Q Eb).symm (σ', e') c :=
        fun h2 => h (key.1 ⟨h1, h2⟩)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h2), mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), mul_zero, zero_mul]

set_option synthInstance.maxSize 256 in
/-- **The filter of one block in decoded coordinates is the raw filter of the block.** -/
theorem Wd_filt_eq [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    (s : ℕ) (b : Q) :
    (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt s)) * Wd Q e₀ =
      rawFilt s b := by
  rw [QSpec.Wd_conjTranspose_conj, gDec_conj_place1, envExt_conj_filt, sCodeF_conj_filt,
    place1_submatrix_blkM]

variable (Eb) in
/-- The register of the compiled circuit in the coordinates of the EC gadget of the block `b`
(`QSpec.ec_isECb`): its data qubits times the syndrome register of the memory gadget (the
workspace of `b`, the other qubits and all environments). -/
noncomputable def psiB [Fintype Q] [DecidableEq Q] (b : Q) :
    (Fin 7 → F2) × EME ((Compl (ιB b) → F2) × (Q × MQ → Eb)) ≃
      (Q × MQ → F2) × (Q × MQ → Eb) :=
  (eqM _).trans (regE (ιB_injective b) Eb)

theorem psiB_symm_snd_eq_iff [Fintype Q] [DecidableEq Q] (b : Q) (p p' :
    (Q × MQ → F2) × (Q × MQ → Eb)) :
    ((psiB Eb b).symm p).2 = ((psiB Eb b).symm p').2 ↔ RestEq b p p' := by
  obtain ⟨σ, e⟩ := p
  obtain ⟨σ', e'⟩ := p'
  change (wsOfB b σ, (fun g : Compl (ιB b) => σ g.val), e) =
    (wsOfB b σ', (fun g : Compl (ιB b) => σ' g.val), e') ↔ _
  rw [restEq_iff]
  constructor
  · intro h
    have h2 := congrArg (fun z => z.2.1) h
    exact ⟨congrArg Prod.fst h, fun x hx => congrFun h2 ⟨x, fun a ha => hx (by rw [← ha]; rfl)⟩,
      congrArg (fun z => z.2.2) h⟩
  · rintro ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    rw [h1, h3, show (fun g : Compl (ιB b) => σ g.val) = fun g => σ' g.val from
      funext fun g => h2 g.val fun hb => g.property g.val.2 (Prod.ext hb.symm rfl)]

/-- **An operator on the data qubits in the coordinates of `ec_isECb`, in raw coordinates.** -/
theorem kron_submatrix_psiB [Fintype Q] [DecidableEq Q] (b : Q)
    (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :
    (Φ ⊗ₖ (1 : Matrix (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb)))
      (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) ℂ)).submatrix (psiB Eb b).symm
        (psiB Eb b).symm = rawOp Φ b := by
  classical
  ext p p'
  rw [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  unfold rawOp
  have hd : ∀ q : (Q × MQ → F2) × (Q × MQ → Eb), ((psiB Eb b).symm q).1 =
      fun i => q.1 (b, dq i) := fun _ => rfl
  rw [hd, hd]
  by_cases h : RestEq b p p'
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((psiB_symm_snd_eq_iff b p p').2 h)),
      ite_eq_left_of_eq_true _ _ (eq_true h), mul_one]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (psiB_symm_snd_eq_iff b p p').1 h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]

set_option synthInstance.maxSize 256 in
/-- **The filter of the code of `ec_isECb` is the raw filter of the block.** -/
theorem single_filt_eq [Fintype Q] [DecidableEq Q] [Fintype Eb] (b : Q)
    (e₀ : EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) (s : ℕ) :
    ((DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).Dᴴ *
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
        (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).filt s) *
      (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).D).submatrix
        (psiB Eb b).symm (psiB Eb b).symm = rawFilt s b := by
  rw [envExt_conj_filt]
  exact kron_submatrix_psiB b _

theorem blkOpM_regE [Fintype Q] [DecidableEq Q] (b : Q)
    (N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) :
    blkOpM (N.submatrix (regE (ιB_injective b) Eb) (regE (ιB_injective b) Eb)) =
      N.submatrix (psiB Eb b) (psiB Eb b) :=
  rfl

set_option synthInstance.maxSize 256 in
/-- **The ECRP in the coordinates of `ec_isECb` gives the range of the raw filter.** -/
theorem rawFilt_mul_of_ecrp [Fintype Q] [DecidableEq Q] [Fintype Eb] (b : Q)
    (e₀ : EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) (s : ℕ)
    (N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (h : ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
        (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).filt s) *
      ((DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).D *
        N.submatrix (psiB Eb b) (psiB Eb b) *
        (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).Dᴴ) =
      (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).D *
        N.submatrix (psiB Eb b) (psiB Eb b) *
        (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).Dᴴ) :
    rawFilt s b * N = N := by
  set Qe := DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀
  set ψ := psiB Eb b
  have h1 : Qe.Dᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ Qe.filt s) * Qe.D *
      N.submatrix ψ ψ = N.submatrix ψ ψ := by
    calc _ = Qe.Dᴴ * (((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ Qe.filt s) *
          (Qe.D * N.submatrix ψ ψ * Qe.Dᴴ)) * Qe.D := by
          simp only [Matrix.mul_assoc, Qe.D_isometry, Matrix.mul_one]
      _ = Qe.Dᴴ * (Qe.D * N.submatrix ψ ψ * Qe.Dᴴ) * Qe.D := by rw [h]
      _ = N.submatrix ψ ψ := by
          simp only [Matrix.mul_assoc, Qe.D_isometry, Matrix.mul_one]
          rw [← Matrix.mul_assoc, Qe.D_isometry, Matrix.one_mul]
  have h2 : (Qe.Dᴴ * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ Qe.filt s) * Qe.D *
      N.submatrix ψ ψ).submatrix ψ.symm ψ.symm = (N.submatrix ψ ψ).submatrix ψ.symm ψ.symm := by
    rw [h1]
  rw [← submatrix_mul_equiv _ _ _ ψ.symm _, submatrix_submatrix, Equiv.self_comp_symm,
    submatrix_id_id, single_filt_eq] at h2
  exact h2

/-! #### Logical operators of one block in raw coordinates -/

/-- **A logical operator of one block in decoded coordinates, pulled back by the product
decoder.** -/
theorem gDec_conj_place1_log {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Qc : BlockCode Y Lb Rb) (b : B) (L : Matrix Lb Lb ℂ) :
    (Qc.gDec B)ᴴ * (place1 b L ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) * Qc.gDec B =
      place1 b (Qc.Dᴴ * (L ⊗ₖ (1 : Matrix Rb Rb ℂ)) * Qc.D) := by
  have h1 : place1 b L ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ) =
      (place1 b (L ⊗ₖ (1 : Matrix Rb Rb ℂ))).submatrix (pairEquiv B Lb Rb).symm
        (pairEquiv B Lb Rb).symm := by
    rw [place1, ← piKron_one (X := fun _ : B => Rb), ← piKron_kronecker_submatrix, place1]
    congr 2
    funext c
    by_cases hc : c = b
    · subst hc
      simp
    · simp [hc]
  rw [h1, BlockCode.gDec, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
    submatrix_mul_equiv, Equiv.coe_refl, submatrix_id_id, piKron_conjTranspose]
  have h2 := piKron_place1_conj (B := B) (D := fun _ => Qc.Dᴴ)
    (fun _ => by rw [conjTranspose_conjTranspose]; exact Qc.D_isometry) b
    (L ⊗ₖ (1 : Matrix Rb Rb ℂ))
  rw [piKron_conjTranspose, conjTranspose_conjTranspose] at h2
  convert h2 using 2

/-- **A logical operator of a code with environments, pulled back.** -/
theorem envExt_conj_log {Y Lb Rb E : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb]
    [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] [Fintype E] [DecidableEq E]
    (Qc : BlockCode Y Lb Rb) (e₀ : E) (L : Matrix Lb Lb ℂ) :
    (Qc.envExt E e₀).Dᴴ * (L ⊗ₖ (1 : Matrix (Rb × E) (Rb × E) ℂ)) * (Qc.envExt E e₀).D =
      (Qc.Dᴴ * (L ⊗ₖ (1 : Matrix Rb Rb ℂ)) * Qc.D) ⊗ₖ (1 : Matrix E E ℂ) := by
  have h1 : L ⊗ₖ (1 : Matrix (Rb × E) (Rb × E) ℂ) =
      ((L ⊗ₖ (1 : Matrix Rb Rb ℂ)) ⊗ₖ (1 : Matrix E E ℂ)).submatrix
        (Equiv.prodAssoc Lb Rb E).symm (Equiv.prodAssoc Lb Rb E).symm := by
    rw [← one_kronecker_one (m := Rb) (n := E)]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodAssoc_symm_apply]
    ring
  change ((Qc.D ⊗ₖ (1 : Matrix E E ℂ)).submatrix (Equiv.prodAssoc Lb Rb E).symm
    (Equiv.refl _))ᴴ * _ * (Qc.D ⊗ₖ (1 : Matrix E E ℂ)).submatrix
      (Equiv.prodAssoc Lb Rb E).symm (Equiv.refl _) = _
  rw [h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]
  rfl

theorem sCodeF_conj_log (L : Matrix F2 F2 ℂ) :
    sCodeF.Dᴴ * (L ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) * sCodeF.D =
      DepthOne.sCode.Dᴴ * (L.submatrix eF.symm eF.symm ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) *
        DepthOne.sCode.D := by
  have h1 : L ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ) =
      (L.submatrix eF.symm eF.symm ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)).submatrix
        (Equiv.prodCongr eF (Equiv.refl _)) (Equiv.prodCongr eF (Equiv.refl _)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [kroneckerMap_apply, submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, Equiv.symm_apply_apply]
  change (DepthOne.sCode.D.submatrix (Equiv.prodCongr eF (Equiv.refl _)) id)ᴴ * _ *
    DepthOne.sCode.D.submatrix (Equiv.prodCongr eF (Equiv.refl _)) id = _
  rw [h1, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

/-- The operator on the data qubits of a logical operator of the Steane code. -/
noncomputable def phiL (L : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  DepthOne.sCode.Dᴴ * (L ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) * DepthOne.sCode.D

set_option synthInstance.maxSize 256 in
/-- **A logical operator of one block in decoded coordinates, in raw coordinates.** -/
theorem Wd_log_eq [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    (b : Q) (L : Matrix F2 F2 ℂ) :
    (Wd Q e₀)ᴴ * (place1 b L ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * Wd Q e₀ =
      rawOp (phiL (L.submatrix eF.symm eF.symm)) b := by
  rw [QSpec.Wd_conjTranspose_conj, gDec_conj_place1_log, envExt_conj_log, sCodeF_conj_log,
    place1_submatrix_blkM]
  rfl

set_option synthInstance.maxSize 256 in
/-- **A logical operator in the coordinates of `ec_isECb`, in raw coordinates.** -/
theorem single_log_eq [Fintype Q] [DecidableEq Q] [Fintype Eb] (b : Q)
    (e₀ : EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) (L : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    ((DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).Dᴴ *
      (L ⊗ₖ (1 : Matrix ((κS → F2) × EME ((Compl (ιB b) → F2) × (Q × MQ → Eb)))
        ((κS → F2) × EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) ℂ)) *
      (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).D).submatrix
        (psiB Eb b).symm (psiB Eb b).symm = rawOp (phiL L) b := by
  rw [envExt_conj_log]
  exact kron_submatrix_psiB b _

set_option synthInstance.maxSize 256 in
/-- **The ECCP in the coordinates of `ec_isECb`, in raw coordinates**: on the inputs filtered by
`rawFilt r b`, an operator acting as the logical identity of `b` commutes with every logical
operator of `b`. -/
theorem raw_commute_of_eccp [Fintype Q] [DecidableEq Q] [Fintype Eb] (b : Q)
    (e₀ : EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) (r : ℕ)
    (N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (h : ∃ A, (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).D *
      N.submatrix (psiB Eb b) (psiB Eb b) *
      (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).Dᴴ *
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ
        (DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀).filt r) =
      (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ A)
    (L : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    rawOp (phiL L) b * (N * rawFilt r b) = (N * rawFilt r b) * rawOp (phiL L) b := by
  obtain ⟨A, hA⟩ := h
  set Qe := DepthOne.sCode.envExt (EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) e₀
  set ψ := psiB Eb b
  set N' := N.submatrix ψ ψ
  set L1 := L ⊗ₖ (1 : Matrix ((κS → F2) × EME ((Compl (ιB b) → F2) × (Q × MQ → Eb)))
    ((κS → F2) × EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) ℂ)
  set F1 := (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ Qe.filt r
  have hc : L1 * ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ A) =
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ A) * L1 := by
    simp only [L1, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have key : (Qe.Dᴴ * L1 * Qe.D) * (N' * (Qe.Dᴴ * F1 * Qe.D)) =
      (N' * (Qe.Dᴴ * F1 * Qe.D)) * (Qe.Dᴴ * L1 * Qe.D) := by
    have e1 : (Qe.Dᴴ * L1 * Qe.D) * (N' * (Qe.Dᴴ * F1 * Qe.D)) =
        Qe.Dᴴ * (L1 * (Qe.D * N' * Qe.Dᴴ * F1)) * Qe.D := by
      simp only [Matrix.mul_assoc]
    have e2 : (N' * (Qe.Dᴴ * F1 * Qe.D)) * (Qe.Dᴴ * L1 * Qe.D) =
        Qe.Dᴴ * ((Qe.D * N' * Qe.Dᴴ * F1) * L1) * Qe.D := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Qe.Dᴴ Qe.D, Qe.D_isometry, Matrix.one_mul,
        ← Matrix.mul_assoc Qe.D Qe.Dᴴ, Qe.D_unitary, Matrix.one_mul]
    rw [e1, e2, hA, hc]
  have h2 : ((Qe.Dᴴ * L1 * Qe.D) * (N' * (Qe.Dᴴ * F1 * Qe.D))).submatrix ψ.symm ψ.symm =
      ((N' * (Qe.Dᴴ * F1 * Qe.D)) * (Qe.Dᴴ * L1 * Qe.D)).submatrix ψ.symm ψ.symm := by
    rw [key]
  rw [← submatrix_mul_equiv _ _ _ ψ.symm _, ← submatrix_mul_equiv _ _ _ ψ.symm _,
    ← submatrix_mul_equiv _ _ _ ψ.symm _, ← submatrix_mul_equiv _ _ _ ψ.symm _] at h2
  simp only [N', submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h2
  rwa [single_log_eq, single_filt_eq] at h2

/-- **The commutant of the logical operators**: an operator commuting with every logical
operator `K ⊗ 1` is the identity on the logical register times an operator on the syndromes. -/
theorem eq_one_kronecker_of_commute {L S : Type} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty L] {M : Matrix (L × S) (L × S) ℂ}
    (h : ∀ x y : L, M * (Matrix.single x y (1 : ℂ) ⊗ₖ (1 : Matrix S S ℂ)) =
      (Matrix.single x y (1 : ℂ) ⊗ₖ (1 : Matrix S S ℂ)) * M) :
    ∃ A : Matrix S S ℂ, M = (1 : Matrix L L ℂ) ⊗ₖ A := by
  obtain ⟨x0⟩ := ‹Nonempty L›
  refine ⟨Matrix.of fun s s' => M (x0, s) (x0, s'), ?_⟩
  ext ⟨a, s⟩ ⟨a', s'⟩
  have h1 := congrFun (congrFun (h a' x0) (a, s)) (x0, s')
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.single_apply,
    Matrix.one_apply] at h1
  rw [kroneckerMap_apply, Matrix.one_apply, of_apply]
  by_cases ha : a = a'
  · subst ha
    simpa using h1
  · have ha' : ¬ a' = a := Ne.symm ha
    simp only [ha, ite_false, zero_mul]
    simpa [ha'] using h1

theorem single_eq_piKron {B Y : Type} [Fintype B] [DecidableEq Y]
    (x y : B → Y) :
    Matrix.single x y (1 : ℂ) = piKron fun c => Matrix.single (x c) (y c) (1 : ℂ) := by
  ext a a'
  rw [piKron_apply, Matrix.single_apply]
  simp only [Matrix.single_apply]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  apply propext
  simp only [mem_univ, true_implies, funext_iff]
  exact ⟨fun h c => ⟨h.1 c, h.2 c⟩, fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩⟩

/-- **An operator commuting with the logical operators of every single block commutes with the
logical product operators.** -/
theorem commute_piKron_of_place1 {B Y S : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype S] [DecidableEq S] {M : Matrix ((B → Y) × S) ((B → Y) × S) ℂ}
    (h : ∀ c (L : Matrix Y Y ℂ), M * (place1 c L ⊗ₖ (1 : Matrix S S ℂ)) =
      (place1 c L ⊗ₖ (1 : Matrix S S ℂ)) * M) (K : B → Matrix Y Y ℂ) :
    M * (piKron K ⊗ₖ (1 : Matrix S S ℂ)) = (piKron K ⊗ₖ (1 : Matrix S S ℂ)) * M := by
  suffices hT : ∀ T : Finset B, M * (piKron (fun c => if c ∈ T then K c else 1) ⊗ₖ
      (1 : Matrix S S ℂ)) = (piKron (fun c => if c ∈ T then K c else 1) ⊗ₖ
      (1 : Matrix S S ℂ)) * M by
    simpa using hT univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp [piKron_one]
  | insert c T hc ih =>
    have hins : piKron (fun d => if d ∈ insert c T then K d else 1) =
        place1 c (K c) * piKron (fun d => if d ∈ T then K d else 1) := by
      rw [place1_mul_piKron]
      congr 1
      funext d
      by_cases hd : d = c
      · subst hd
        simp [hc]
      · simp [hd]
    rw [hins, ← Matrix.one_mul (1 : Matrix S S ℂ), mul_kronecker_mul, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

set_option synthInstance.maxSize 256 in
/-- **The decoded form of the raw ECCP**: if the operator `N` acts on the inputs filtered by the
raw filter of `b` commuting with every logical operator of `b`, so does its decoded form on the
decoded filtered inputs. -/
theorem decoded_commute_log [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb]
    (e₀ : EM Eb) (b : Q) (r : ℕ)
    (N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (h : ∀ L, rawOp (phiL L) b * (N * rawFilt r b) = (N * rawFilt r b) * rawOp (phiL L) b)
    (L : Matrix F2 F2 ℂ) :
    (Wd Q e₀ * N * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt r))) *
      (place1 b L ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
    (place1 b L ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
      (Wd Q e₀ * N * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt r))) := by
  have hWW : (Wd Q e₀)ᴴ * Wd Q e₀ = 1 := Wd_isometry Q e₀
  have hWW' : Wd Q e₀ * (Wd Q e₀)ᴴ = 1 := Wd_unitary Q e₀
  have hconj : ∀ X : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ,
      X = Wd Q e₀ * ((Wd Q e₀)ᴴ * X * Wd Q e₀) * (Wd Q e₀)ᴴ := fun X => by
    simp only [← Matrix.mul_assoc, hWW', Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  rw [hconj ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt r)), Wd_filt_eq,
    hconj (place1 b L ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)), Wd_log_eq]
  have hh := h (L.submatrix eF.symm eF.symm)
  have hc : ∀ X : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ,
      (Wd Q e₀)ᴴ * (Wd Q e₀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hWW, Matrix.one_mul]
  calc _ = Wd Q e₀ * (N * rawFilt r b * rawOp (phiL (L.submatrix eF.symm eF.symm)) b) *
        (Wd Q e₀)ᴴ := by simp only [Matrix.mul_assoc, hc]
    _ = Wd Q e₀ * (rawOp (phiL (L.submatrix eF.symm eF.symm)) b * (N * rawFilt r b)) *
        (Wd Q e₀)ᴴ := by rw [hh]
    _ = _ := by simp only [Matrix.mul_assoc, hc]

end RawFilter

/-! ### The leading EC gadgets and the remaining hypothesis -/

/-- The position of the EC gadget of the block `b` in the segment of a location. -/
def ecOff {Q : Type} [DecidableEq Q] : QK Q → Q → ℕ
  | .prep _, _ => 92
  | .had _, _ => 7
  | .cx q _, b => if b = q then 7 else 233
  | .measZ _, _ => 106
  | .measX _, _ => 106
  | .pauli _ _, _ => 7
  | .phase _ _, _ => 7
  | .inj _, _ => 21

theorem mem_ecStarts_ecOff {Q : Type} [DecidableEq Q] :
    ∀ (a : QK Q) {b : Q}, b ∈ a.supp → (b, ecOff a b) ∈ ecStarts a
  | .prep q, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]
  | .had q, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]
  | .cx q q', b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at h
    by_cases hb : b = q
    · subst hb
      simp [ecStarts, ecOff]
    · rcases h with h | h
      · exact absurd h hb
      · subst h
        simp [ecStarts, ecOff, hb]
  | .measZ q, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]
  | .measX q, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]
  | .pauli q f, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]
  | .phase q f, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]
  | .inj q, b, h => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp [ecStarts, ecOff]

theorem isBlockLocal_one' {B Lb E : Type} [Fintype B] [DecidableEq Lb]
    [DecidableEq E] (T : Finset B) :
    IsBlockLocal (1 : Matrix ((B → Lb) × (B → E)) ((B → Lb) × (B → E)) ℂ) T := by
  unfold IsBlockLocal regroupOp
  rw [submatrix_one_equiv]
  exact Matrix.isSupportedOn_one T

/-- **A chain of block-local memory-controlled instruments is block-local.** -/
theorem isBlockLocal_chainOp {B Lb E M : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
    [DecidableEq Lb] [Fintype E] [DecidableEq E] (f : ℕ → CKFam ((B → Lb) × (B → E)) M) (a : ℕ)
    (T : Finset B) :
    ∀ m, (∀ l < m, ∀ mr k, IsBlockLocal (((f (a + l)).fam mr).op k) T) →
      ∀ mr p, IsBlockLocal (((CKFam.chain f a m).fam mr).op p) T
  | 0, _, _, _ => isBlockLocal_one' T
  | m + 1, h, mr, p =>
    (h m (Nat.lt_succ_self m) _ p.2).mul
      (isBlockLocal_chainOp f a T m (fun l hl => h l (Nat.lt_succ_of_lt hl)) mr p.1)

theorem ecPos_ecOff {Q : Type} [DecidableEq Q] :
    ∀ (a : QK Q), a.Valid → ∀ {b : Q}, b ∈ a.supp → ∀ (l : ℕ) (hl : l < 226),
      ecPos a (ecOff a b + l) = some (b, ⟨l, hl⟩)
  | .prep q, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.prep b) (92 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .had q, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.had b) (7 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .cx q q', hv, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at h
    by_cases hb : b = q
    · subst hb
      rw [show ecOff (QK.cx b q') b = 7 by simp [ecOff]]
      simp only [ecPos]
      split_ifs <;> first | omega |
        (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
    · have hb' : b = q' := h.resolve_left hb
      subst hb'
      rw [show ecOff (QK.cx q b) b = 233 by simp [ecOff, hb]]
      simp only [ecPos]
      split_ifs <;> first | omega |
        (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .measZ q, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.measZ b) (106 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .measX q, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.measX b) (106 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .pauli q f, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.pauli b f) (7 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .phase q f, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.phase b f) (7 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)
  | .inj q, _, b, h, l, hl => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    change ecPos (QK.inj b) (21 + l) = _
    simp only [ecPos]
    split_ifs <;> first | omega |
      (simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]; omega)

set_option maxRecDepth 8000 in
/-- **After the EC gadget of `b`, a segment acts on other blocks only** (the EC gadget of the
second block of a `CNOT`). -/
theorem segOp_supp_late {Q : Type} [DecidableEq Q] :
    ∀ (a : QK Q), a.Valid → ∀ {b : Q}, b ∈ a.supp → ∀ t, ecOff a b + 226 ≤ t → t < a.len →
      ∀ x ∈ (segOp a t).supp, x.1 ≠ b
  | .prep q, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega
  | .had q, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega
  | .cx q q', hv, b, h, t, h1, h2, x, hx => by
    simp only [QK.supp, QK.op, QOp.supp, mem_insert, mem_singleton] at h
    by_cases hb : b = q
    · subst hb
      simp only [ecOff, ite_true] at h1
      have e1 : segOp (QK.cx b q') t = ecK q' (t - 233) := by
        rw [segOp_cx, segCx, ite_eq_right_of_eq_false _ _ (eq_false (show ¬ t < 7 by omega)),
          ite_eq_right_of_eq_false _ _ (eq_false (show ¬ t < 233 by omega))]
      rw [e1] at hx
      have hq : x.1 = q' := ecK_supp q' (t - 233) x hx
      exact fun h' => hv.ne (hq.symm.trans h').symm
    · simp only [ecOff, hb, ite_false, QK.len] at h1 h2
      omega
  | .measZ q, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega
  | .measX q, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega
  | .pauli q f, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega
  | .phase q f, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega
  | .inj q, _, b, h, t, h1, h2, _, _ => by
    simp only [QK.supp, QK.op, QOp.supp, mem_singleton] at h
    subst h
    simp only [ecOff, QK.len] at h1 h2
    omega

namespace QSpec

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

/-- **The bad locations of Procedure 14.1** for the faults `F'` of the compiled circuit (at most
one fault per good exRec). -/
noncomputable abbrev badSet (F' : Finset (Fin (A.nc + 2))) : Finset (Fin (n + 2)) :=
  A.layout.W.badBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
    (F'.map A.siteE)

/-- **Without faults every location is good.** -/
theorem badSet_empty : A.badSet ∅ = ∅ := by
  ext j
  simp only [notMem_empty, iff_false]
  intro h
  have h' := A.layout.W.mem_badBy_iff.1 h
  have h3 : ∀ c, (A.layout.W.faultsIn (Le := Fin 226) (Lg := fun _ => Fin 459)
      (Finset.map A.siteE ∅) j c).card = 0 := fun c => Finset.card_eq_zero.2
    (Finset.subset_empty.1 (by simpa using A.layout.W.faultsIn_subset (Finset.map A.siteE ∅) j c))
  have h4 : 1 + 1 ≤ (A.layout.W.faultsIn (Le := Fin 226) (Lg := fun _ => Fin 459)
      (Finset.map A.siteE ∅) j (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226)
        (Lg := fun _ => Fin 459) 1) (Finset.map A.siteE ∅) j)).card := h'
  rw [h3] at h4
  omega

/-- The earlier locations acting on the block `b`. -/
def before (j : Fin (n + 2)) (b : Q) : Finset (Fin (n + 2)) :=
  univ.filter fun u => u < j ∧ b ∈ A.blk u

/-- **The number of faults of the leading EC gadget** of the block `b` at the location `j`: the
faulty locations of the EC gadget of `b` at the end of the segment of the last earlier location
acting on `b`; `0` if no earlier location acts on `b` (the block is in its encoded input). -/
noncomputable def sLead (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (b : Q) : ℕ :=
  if h : (A.before j b).Nonempty then
    (A.stretchFaults F' ((A.before j b).max' h) (ecOff (A.kind ((A.before j b).max' h)) b)
      226).card
  else 0

/-- **The correctness of the good rectangles** (Gottesman, Theorem 14.1 for the gadgets of the
compiler, in decoded coordinates, in the memory model): for every realization of the compiled
circuit with block-local faults seeing the selected gate and every location `j` good for
Procedure 14.1, a correct good rectangle (`CMCircuit.GoodLoc`) of the decoded rectangles for the
truncation of Procedure 14.1, whose filter is the filter of the leading EC gadgets of the blocks
of `j`. **This is the hypothesis that remains.** -/
def RectsOK : Prop :=
  ∀ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (F' : Finset (Fin (A.nc + 2)))
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2)),
    j ∉ A.badSet F' → ∃ G : CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j,
      G.Pf = (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)

/-- **The filter invariant** (proved in `leadInv`): before a good location, the decoded state
passes the filter of the leading EC gadget of each of its blocks. -/
def LeadInv : Prop :=
  ∀ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (F' : Finset (Fin (A.nc + 2)))
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2)),
    j ∉ A.badSet F' → ∀ b ∈ A.blk j, ∀ d,
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt (A.sLead F' j b))) *
        (A.decRect e₀ r (A.procCut F')).state (A.rho0 r) j.val d =
      (A.decRect e₀ r (A.procCut F')).state (A.rho0 r) j.val d

/-! ### The filter invariant -/

section Inv

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}

omit [Fintype Eb] [DecidableEq Eb] in
theorem before_max_lt {j : Fin (n + 2)} {b : Q} (hne : (A.before j b).Nonempty) :
    (A.before j b).max' hne < j ∧ b ∈ A.blk ((A.before j b).max' hne) :=
  (mem_filter.1 ((A.before j b).max'_mem hne)).2

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The next location acting on `b` after the last earlier one is `j`.** -/
theorem nextUse_before {j : Fin (n + 2)} {b : Q} (hb : b ∈ A.blk j)
    (hne : (A.before j b).Nonempty) :
    ∃ hn : Layout.HasNext A.blk ((A.before j b).max' hne).val b,
      Layout.nextUse A.blk _ b hn = j.val := by
  set u := (A.before j b).max' hne
  obtain ⟨hu, -⟩ := A.before_max_lt hne
  have hn : Layout.HasNext A.blk u.val b := ⟨j, hu, hb⟩
  refine ⟨hn, le_antisymm (Nat.find_min' (p := fun v => u.val < v ∧ ∃ h : v < n + 2,
    b ∈ A.blk ⟨v, h⟩) _ ⟨hu, j.isLt, hb⟩) ?_⟩
  obtain ⟨h1, h2, h3⟩ := Layout.nextUse_spec A.blk u.val b hn
  by_contra hlt
  push Not at hlt
  have hmem : (⟨Layout.nextUse A.blk u.val b hn, h2⟩ : Fin (n + 2)) ∈ A.before j b :=
    mem_filter.2 ⟨mem_univ _, hlt, h3⟩
  have h4 := (A.before j b).le_max' _ hmem
  have h5 : Layout.nextUse A.blk u.val b hn ≤ u.val := h4
  omega

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The trailing EC gadget of `b` at the last earlier location is not cut** when `j` is good. -/
theorem not_procCut {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {b : Q} (hb : b ∈ A.blk j)
    (hne : (A.before j b).Nonempty) : ¬ A.procCut F' ((A.before j b).max' hne) b := by
  rintro ⟨hn, hbad⟩
  obtain ⟨hn', he⟩ := A.nextUse_before hb hne
  apply hj
  have : (⟨Layout.nextUse A.blk _ b hn, Layout.nextUse_lt A.blk _ _ hn⟩ : Fin (n + 2)) = j :=
    Fin.ext (by rw [← he])
  rw [← this]
  exact hbad

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The EC gadget of `b` at the last earlier location belongs to the exRec of `j`**: its
locations are sites of the leading EC gadget of `j` on `b`. -/
theorem siteE_segLoc_mem_exRec {j : Fin (n + 2)} {b : Q} (hb : b ∈ A.blk j)
    (hne : (A.before j b).Nonempty) (cut : Layout.ULink A.blk → Bool) {l : ℕ} (hl : l < 226) :
    A.layout.W.inExRec (Le := Fin 226) (Lg := fun _ => Fin 459) j cut
      (A.siteE (A.segLoc ((A.before j b).max' hne)
        (ecOff (A.kind ((A.before j b).max' hne)) b + l))) = true := by
  set u := (A.before j b).max' hne
  obtain ⟨-, hbu⟩ := A.before_max_lt hne
  obtain ⟨hn, he⟩ := A.nextUse_before hb hne
  have hst := ecStarts_spec (A.kind u) _ (mem_ecStarts_ecOff (A.kind u) hbu)
  have hlt : ecOff (A.kind u) b + l < (A.kind u).len := by have := hst.1; omega
  have hpos := ecPos_ecOff (A.kind u) (A.valid u) hbu l hl
  have hloc : A.locEq.symm (A.segLoc u (ecOff (A.kind u) b + l)) =
      ⟨u, ⟨ecOff (A.kind u) b + l, hlt⟩⟩ := by
    rw [segLoc, Equiv.symm_apply_apply]
    congr 2
    omega
  change A.layout.W.inExRec j cut (A.siteOf (A.locEq.symm (A.segLoc u _)).1
    (A.locEq.symm (A.segLoc u _)).2) = true
  rw [hloc]
  have hex : ∃ x, ecPos (A.kind u) (ecOff (A.kind u) b + l) = some x ∧
      Layout.HasNext A.blk u.val x.1 := ⟨_, hpos, hn⟩
  simp only [siteOf]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hch : hex.choose = (b, ⟨l, hl⟩) := Option.some.inj (hex.choose_spec.1.symm.trans hpos)
  rw [DagExRec.Wiring.inExRec_ec]
  left
  exact Fin.ext ((A.nextUse_congr (congrArg Prod.fst hch) hex.choose_spec.2 hn).trans he)

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The leading EC gadget of a good location has at most one fault.** -/
theorem card_stretchFaults_le {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {b : Q}
    (hb : b ∈ A.blk j) (hne : (A.before j b).Nonempty) :
    (A.stretchFaults F' ((A.before j b).max' hne)
      (ecOff (A.kind ((A.before j b).max' hne)) b) 226).card ≤ 1 := by
  set u := (A.before j b).max' hne
  have hbad : ¬ (1 + 1 ≤ (A.layout.W.faultsIn (F'.map A.siteE) j
      (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
        (F'.map A.siteE) j)).card) := fun h => hj (A.layout.W.mem_badBy_iff.2 h)
  obtain ⟨-, hbu⟩ := A.before_max_lt hne
  have hst := ecStarts_spec (A.kind u) _ (mem_ecStarts_ecOff (A.kind u) hbu)
  refine le_trans (card_le_card_of_injOn (t := A.layout.W.faultsIn (F'.map A.siteE) j
    (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
      (F'.map A.siteE) j)) (fun l => A.siteE (A.segLoc u (ecOff (A.kind u) b + l)))
    (fun l hl => ?_) (fun l hl l' hl' h => ?_)) (by omega)
  · simp only [Finset.mem_coe, stretchFaults, filtF, mem_filter, mem_range] at hl
    refine mem_filter.2 ⟨mem_map_of_mem _ hl.2, ?_⟩
    exact A.siteE_segLoc_mem_exRec hb hne _ hl.1
  · simp only [Finset.mem_coe, stretchFaults, filtF, mem_filter, mem_range] at hl hl'
    have h' := A.siteE.injective h
    have := congrArg Fin.val h'
    have h1 : ecOff (A.kind u) b + l < (A.kind u).len := by have := hst.1; omega
    have h2 : ecOff (A.kind u) b + l' < (A.kind u).len := by have := hst.1; omega
    rw [segLoc_val A h1, segLoc_val A h2] at this
    omega

/-- **The ECRP of the EC gadget of `b` at the end of the segment of `u`, in raw coordinates**
(`ec_isECb`, Theorem 12.5 in situ): with at most one faulty location in the gadget, every Kraus
operator of the gadget lands in the range of the raw filter of `b` of its number of faults. -/
theorem rawFilt_mul_chain (rl : A.compile.circuit.LocalRealization A.compile.blk Eb F')
    (u : Fin (n + 2)) {b : Q} (hb : b ∈ A.blk u)
    (e₀ : EME ((Compl (ιB b) → F2) × (Q × MQ → Eb)))
    (hs : (A.stretchFaults F' u (ecOff (A.kind u) b) 226).card ≤ 1)
    (mr : rl.Mr) (p : ((CKFam.chain rl.toRealization.locN
      (A.off u + ecOff (A.kind u) b) 226).fam mr).idx) :
    rawFilt (A.stretchFaults F' u (ecOff (A.kind u) b) 226).card b *
        ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam mr).op p =
      ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam mr).op p := by
  have hst := ecStarts_spec (A.kind u) _ (mem_ecStarts_ecOff (A.kind u) hb)
  have h := (A.ec_isECb rl (z := DepthOne.sZero) DepthOne.sFrame_isMinWeight u b
    (ecOff (A.kind u) b) hst.1 hst.2 e₀ mr p).ecrp hs
  rw [blkOpM_regE] at h
  exact rawFilt_mul_of_ecrp b e₀ _ _ h

/-- **The rectangle of `u` as a list of times**: its locations are the times `v` whose
rectangle is `u`. -/
theorem listComp_rectL_eq (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')
    (cut : Fin (n + 2) → Q → Prop) [∀ j q, Decidable (cut j q)] (u : Fin (n + 2)) :
    listComp (fun y => (r.loc y).step) (A.rectL cut u) =
      listComp (fun v => (r.toLocal.toRealization.locN v).step)
        ((List.range (A.nc + 2)).filter fun v =>
          decide (∃ h : v < A.nc + 2, A.rkey cut ⟨v, h⟩ / 2 = u.val)) := by
  rw [← List.map_coe_finRange_eq_range, List.filter_map, listComp_map]
  have hp : ((fun v => decide (∃ h : v < A.nc + 2, A.rkey cut ⟨v, h⟩ / 2 = u.val)) ∘
      fun y : Fin (A.nc + 2) => y.val) = fun y => decide (A.rkey cut y / 2 = u.val) := by
    funext y
    simp only [Function.comp, decide_eq_decide]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.isLt, h⟩⟩
  rw [hp]
  have hT : ((fun v => (r.toLocal.toRealization.locN v).step) ∘ fun y : Fin (A.nc + 2) => y.val) =
      fun y => (r.loc y).step := by
    funext y
    simp only [Function.comp, CMCircuit.Realization.locN, dite_eq_left y.isLt]
    rfl
  rw [hT]
  rfl

/-- **Filters commuting with every location of a list pass its outputs.** -/
theorem mul_listComp_of_commute {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]
    (f : ℕ → CKFam X M) {P : Matrix X X ℂ} :
    ∀ (l : List ℕ), (∀ v ∈ l, ∀ m k, P * ((f v).fam m).op k = ((f v).fam m).op k * P) →
      ∀ (Y : M → Matrix X X ℂ), (∀ m, P * Y m = Y m) →
        ∀ m, P * listComp (fun v => (f v).step) l Y m = listComp (fun v => (f v).step) l Y m
  | [], _, _, hY, m => hY m
  | v :: l, h, Y, hY, m => by
    rw [listComp_cons, Function.comp_apply]
    exact mul_listComp_of_commute f l (fun v' hv' => h v' (List.mem_cons_of_mem _ hv')) _
      (CKFam.mul_step_of_commute _ (h v List.mem_cons_self) hY) m

/-- **Operators acting on disjoint sets of blocks commute.** -/
theorem commute_of_isBlockLocal {B Lb E : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
    [Fintype E] {M N : Matrix ((B → Lb) × (B → E)) ((B → Lb) × (B → E)) ℂ} {S T : Finset B}
    (hM : IsBlockLocal M S) (hN : IsBlockLocal N T) (hST : Disjoint S T) : M * N = N * M := by
  have h := hM.commute_of_disjoint hN hST
  rw [← regroupOp_mul, ← regroupOp_mul] at h
  have h2 := congrArg (fun Z => Z.submatrix (BlockCode.pairEquiv B Lb E).symm
    (BlockCode.pairEquiv B Lb E).symm) h
  simpa [regroupOp, submatrix_submatrix] using h2

omit [DecidableEq Eb] in
set_option synthInstance.maxSize 256 in
/-- **The raw filter of `b` commutes with an operator acting away from the block `b`.** -/
theorem rawFilt_commute (e₀ : EM Eb) (s : ℕ) {b : Q}
    {N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    {T : Finset (Q × MQ)} (hN : IsBlockLocal N T) (hT : ∀ x ∈ T, x.1 ≠ b) :
    rawFilt s b * N = N * rawFilt s b := by
  classical
  rw [← Wd_filt_eq e₀]
  set W := Wd Q e₀
  set P := (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt s)
  have hN' : IsBlockLocal N (univ.filter fun x : Q × MQ => x.1 ∈ univ.erase b) :=
    Matrix.IsSupportedOn.mono hN fun x hx =>
      mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨hT x hx, mem_univ _⟩⟩
  have hc : P * (W * N * Wᴴ) = (W * N * Wᴴ) * P :=
    commute_of_isBlockLocal (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
      (isSupportedOn_place1 b _)) (isBlockLocal_Wd_conj e₀ hN')
      (Finset.disjoint_singleton_left.2 (Finset.notMem_erase b univ))
  have hWW : Wᴴ * W = 1 := Wd_isometry Q e₀
  calc Wᴴ * P * W * N = Wᴴ * (P * (W * N * Wᴴ)) * W := by
        simp only [Matrix.mul_assoc, hWW, Matrix.mul_one]
    _ = Wᴴ * ((W * N * Wᴴ) * P) * W := by rw [hc]
    _ = N * (Wᴴ * P * W) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Wᴴ W, hWW, Matrix.one_mul]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The locations of the rectangle of `u` after the EC gadget of `b` act on other blocks**
(the EC gadget of the other block of a `CNOT`). -/
theorem blk_late (cut : Fin (n + 2) → Q → Prop) [∀ j q, Decidable (cut j q)] {u : Fin (n + 2)}
    {b : Q} (hbu : b ∈ A.blk u) {v : ℕ} (hv : v < A.nc + 2)
    (hva : A.off u + ecOff (A.kind u) b + 226 ≤ v) (hk : A.rkey cut ⟨v, hv⟩ / 2 = u.val) :
    ∀ x ∈ A.compile.blk ⟨v, hv⟩, x.1 ≠ b := by
  obtain ⟨⟨j', t'⟩, hy⟩ := A.locEq.surjective ⟨v, hv⟩
  rw [← hy, rkey_locEq] at hk
  have hge := A.tgt_ge cut j' t'
  have hval := A.locEq_val ⟨j', t'⟩
  rw [hy] at hval
  simp only at hk hge hval
  have hj' : j' = u := by
    refine le_antisymm (by
      change j'.val ≤ u.val
      omega) (le_of_not_gt fun hlt => ?_)
    have := A.off_add_len_le hlt
    have := t'.isLt
    omega
  subst hj'
  intro x hx
  rw [← hy] at hx
  change x ∈ (A.compile.kind (A.locEq ⟨j', t'⟩)).supp at hx
  rw [compile_kind] at hx
  exact segOp_supp_late (A.kind j') (A.valid j') hbu t' (by omega) t'.isLt x hx

omit [DecidableEq Eb] in
theorem off_add_len_le_nc (u : Fin (n + 2)) : A.off u + (A.kind u).len ≤ A.nc + 2 := by
  have h := (A.locEq ⟨u, ⟨(A.kind u).len - 1, by have := QK.len_pos (A.kind u); omega⟩⟩).isLt
  rw [locEq_val] at h
  simp only at h
  have := QK.len_pos (A.kind u)
  omega

set_option maxRecDepth 8000 in
/-- **The rectangle of the last earlier location acting on `b` outputs states passing the raw
filter of `b` of the number of faults of its EC gadget on `b`** (ECRP; the EC gadget of `b` is not
cut, and the locations after it act on other blocks). -/
theorem rawFilt_mul_listComp_rect (e₀ : EM Eb)
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') {j : Fin (n + 2)}
    (hj : j ∉ A.badSet F') {b : Q} (hb : b ∈ A.blk j) (hne : (A.before j b).Nonempty)
    (Y : (Q × MQ → F2) → Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
      ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) (m : Q × MQ → F2) :
    rawFilt (A.sLead F' j b) b * listComp (fun y => (r.loc y).step)
        (A.rectL (A.procCut F') ((A.before j b).max' hne)) Y m =
      listComp (fun y => (r.loc y).step) (A.rectL (A.procCut F') ((A.before j b).max' hne)) Y m
    := by
  set u := (A.before j b).max' hne with hu
  set s0 := ecOff (A.kind u) b
  set a := A.off u + s0
  set rl := r.toLocal
  obtain ⟨-, hbu⟩ := A.before_max_lt hne
  have hst := ecStarts_spec (A.kind u) _ (mem_ecStarts_ecOff (A.kind u) hbu)
  have hsl : A.sLead F' j b = (A.stretchFaults F' u s0 226).card := by
    simp only [sLead, hne, ↓reduceDIte]
    rfl
  have hs := A.card_stretchFaults_le hj hb hne
  have hN : a + 226 ≤ A.nc + 2 := by
    have := A.off_add_len_le_nc u
    have := hst.1
    simp only [a, s0] at *
    omega
  rw [hsl, A.listComp_rectL_eq r]
  set q : ℕ → Bool := fun v => decide (∃ h : v < A.nc + 2, A.rkey (A.procCut F') ⟨v, h⟩ / 2 = u.val)
  have hrange : List.range (A.nc + 2) = List.range' 0 a ++ (List.range' a 226 ++
      List.range' (a + 226) (A.nc + 2 - (a + 226))) := by
    rw [List.range_eq_range']
    have e1 : List.range' a 226 ++ List.range' (a + 226) (A.nc + 2 - (a + 226)) =
        List.range' a (A.nc + 2 - a) := by
      rw [List.range'_append_1]
      congr 1
      omega
    have e2 : List.range' 0 a ++ List.range' a (A.nc + 2 - a) = List.range' 0 (A.nc + 2) := by
      have h := @List.range'_append_1 0 a (A.nc + 2 - a)
      rw [zero_add] at h
      rw [h]
      congr 1
      omega
    rw [e1, e2]
  have hmid : (List.range' a 226).filter q = List.range' a 226 := by
    refine List.filter_eq_self.2 fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := List.mem_range'_1.1 hv
    simp only [q, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    obtain ⟨l, hl, rfl⟩ : ∃ l, l < 226 ∧ v = a + l := ⟨v - a, by omega, by omega⟩
    have hlt : s0 + l < (A.kind u).len := by have := hst.1; omega
    have hloc : (⟨a + l, by omega⟩ : Fin (A.nc + 2)) = A.locEq ⟨u, ⟨s0 + l, hlt⟩⟩ :=
      Fin.ext (by rw [locEq_val]; simp only [a]; omega)
    rw [hloc, rkey_locEq]
    simp only
    have hpos := ecPos_ecOff (A.kind u) (A.valid u) hbu l hl
    rcases A.tgt_cases (A.procCut F') u (s0 + l) with h | ⟨x, hx, hn, hc, -⟩
    · rw [h]
      omega
    · rw [hpos] at hx
      cases hx
      exact absurd hc (A.not_procCut hj hb hne)
  rw [hrange, List.filter_append, List.filter_append, hmid, listComp_append, listComp_append]
  refine mul_listComp_of_commute rl.toRealization.locN _ (fun v hv mr k => ?_) _ (fun mr => ?_) m
  · obtain ⟨hv1, hq⟩ := List.mem_filter.1 hv
    obtain ⟨hva, -⟩ := List.mem_range'_1.1 hv1
    simp only [q, decide_eq_true_eq] at hq
    obtain ⟨hvN, hk⟩ := hq
    have hloc : rl.toRealization.locN v = r.loc ⟨v, hvN⟩ := by
      simp only [CMCircuit.Realization.locN, dite_eq_left hvN]
      rfl
    revert k
    rw [hloc]
    intro k
    exact rawFilt_commute e₀ _ (r.loc_local ⟨v, hvN⟩ _ k)
      (A.blk_late (A.procCut F') hbu hvN (by omega) hk)
  · rw [← CKFam.step_chain_eq_listComp]
    obtain ⟨q0⟩ : Nonempty Eb := ⟨e₀.2 (dq 0)⟩
    exact CKFam.mul_step_of_range _ _ (fun mr' p =>
      A.rawFilt_mul_chain rl u hbu (0, (0, fun _ => q0)) hs mr' p) mr

omit [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb] in
/-- A decoded state as the sum over the fibres of a raw state (supported on `canon`). -/
theorem fibreSum_liftC {X : Type} [Fintype Q] [DecidableEq Q] (σ : (Q → F2) → Matrix X X ℂ) :
    fibreSum (memDecQ (Q := Q))
      (fun m => if m = canon (memDecQ m) then σ (memDecQ m) else 0) = σ := by
  classical
  funext d
  simp only [fibreSum]
  rw [Finset.sum_eq_single (canon d)]
  · simp [memDecQ_canon]
  · intro m hm hne
    rw [(mem_filter.1 hm).2]
    simp [hne]
  · intro h
    exact absurd (by simp [memDecQ_canon]) h

set_option synthInstance.maxSize 256 in
/-- **The rectangle of the last earlier location acting on `b`, in decoded coordinates, outputs
states passing the filter of `b` of the faults of its EC gadget on `b`.** -/
theorem mul_step_decRect_lead (e₀ : EM Eb)
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') {j : Fin (n + 2)}
    (hj : j ∉ A.badSet F') {b : Q} (hb : b ∈ A.blk j) (hne : (A.before j b).Nonempty)
    (ρ : (Q → F2) → Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ) (m : Q → F2) :
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt (A.sLead F' j b))) *
        ((A.decRect e₀ r (A.procCut F')).loc ((A.before j b).max' hne)).step ρ m =
      ((A.decRect e₀ r (A.procCut F')).loc ((A.before j b).max' hne)).step ρ m := by
  set u := (A.before j b).max' hne
  set P := (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt (A.sLead F' j b))
  have hWW : (Wd Q e₀)ᴴ * Wd Q e₀ = 1 := Wd_isometry Q e₀
  have hWW' : Wd Q e₀ * (Wd Q e₀)ᴴ = 1 := Wd_unitary Q e₀
  set σ : (Q → F2) → Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ := fun m => (Wd Q e₀)ᴴ * ρ m * Wd Q e₀
  have hρ : ρ = fun m => Wd Q e₀ * σ m * (Wd Q e₀)ᴴ := by
    funext m
    simp only [σ, ← Matrix.mul_assoc, hWW', Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  rw [hρ]
  have hstep : ((A.decRect e₀ r (A.procCut F')).loc u).step
      (fun m => Wd Q e₀ * σ m * (Wd Q e₀)ᴴ) = fun m' =>
        Wd Q e₀ * (A.rectK (A.procCut F') r.toViewRealization u).step σ m' * (Wd Q e₀)ᴴ :=
    step_uni_conj hWW _ _ σ
  rw [hstep]
  have hP : P = Wd Q e₀ * rawFilt (A.sLead F' j b) b * (Wd Q e₀)ᴴ := by
    rw [← Wd_filt_eq e₀]
    simp only [← Matrix.mul_assoc, hWW', Matrix.one_mul]
    rw [Matrix.mul_assoc, hWW', Matrix.mul_one]
  have hX : rawFilt (A.sLead F' j b) b * (A.rectK (A.procCut F') r.toViewRealization u).step σ m =
      (A.rectK (A.procCut F') r.toViewRealization u).step σ m := by
    rw [← fibreSum_liftC σ, ← A.fibreSum_rect (A.procCut F') r.toViewRealization u]
    simp only [fibreSum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun m' _ => A.rawFilt_mul_listComp_rect e₀ r hj hb hne _ m'
  rw [hP]
  calc Wd Q e₀ * rawFilt (A.sLead F' j b) b * (Wd Q e₀)ᴴ *
        (Wd Q e₀ * (A.rectK (A.procCut F') r.toViewRealization u).step σ m * (Wd Q e₀)ᴴ)
      = Wd Q e₀ * (rawFilt (A.sLead F' j b) b *
          (A.rectK (A.procCut F') r.toViewRealization u).step σ m) * (Wd Q e₀)ᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Wd Q e₀)ᴴ (Wd Q e₀), hWW, Matrix.one_mul]
    _ = _ := by rw [hX]

omit [Fintype Eb] [DecidableEq Eb] in
set_option synthInstance.maxSize 256 in
/-- **The encoded input passes the filter of every block** (zero syndromes). -/
theorem place1_filt_mul_rho0 [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb)
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (b : Q) (s : ℕ) :
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt s)) * A.rho0 r = A.rho0 r := by
  rw [rho0, ← mul_kronecker_mul, Matrix.one_mul]
  congr 1
  rw [env0, envExt_filt, DepthOne.place1_kronecker_one, submatrix_mul_equiv, ← mul_kronecker_mul,
    place1_filt_mul_synZeroG, Matrix.one_mul]

/-- **The filter invariant** (Gottesman, proof of Theorem 14.1: the leading EC gadgets of a good
exRec filter its input): in every realization of the compiled circuit, before every good location
`j` of Procedure 14.1, the decoded state of the rectangles passes, on every block `b` of `j`, the
filter of the number of faults of the leading EC gadget of `b`. -/
theorem leadInv : A.LeadInv := by
  intro Eb _ _ e₀ F' r j hj b hb d
  set R := A.decRect e₀ r (A.procCut F')
  set P := (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt (A.sLead F' j b))
  have hPl : IsBlockLocal P {b} :=
    isBlockLocal_kronecker (Matrix.isSupportedOn_one _) (isSupportedOn_place1 b _)
  have hcomm : ∀ t, (∀ ht : t < n + 2, b ∉ A.blk ⟨t, ht⟩) → ∀ (h : t < n + 2) m p,
      P * R.op ⟨t, h⟩ m p = R.op ⟨t, h⟩ m p * P := fun t ht h m p =>
    commute_of_isBlockLocal hPl (R.loc_local ⟨t, h⟩ m p)
      (Finset.disjoint_singleton_left.2 (ht h))
  by_cases hne : (A.before j b).Nonempty
  · set u := (A.before j b).max' hne
    obtain ⟨hu, -⟩ := A.before_max_lt hne
    refine R.mul_state_eq (A.rho0 r) (j₀ := u.val + 1) hu
      (fun t h1 h2 => hcomm t fun ht hbt => ?_)
      (Or.inr ⟨u.val, u.isLt, rfl, fun ρ m => A.mul_step_decRect_lead e₀ r hj hb hne ρ m⟩) d
    have hmem : (⟨t, ht⟩ : Fin (n + 2)) ∈ A.before j b := mem_filter.2 ⟨mem_univ _, h2, hbt⟩
    have := (A.before j b).le_max' _ hmem
    have : t ≤ u.val := this
    omega
  · have hs : A.sLead F' j b = 0 := by
      simp only [sLead, hne, ↓reduceDIte]
    refine R.mul_state_eq (A.rho0 r) (j₀ := 0) (Nat.zero_le _)
      (fun t _ h2 => hcomm t fun ht hbt => hne ⟨⟨t, ht⟩, mem_filter.2 ⟨mem_univ _, h2, hbt⟩⟩)
      (Or.inl ⟨rfl, A.place1_filt_mul_rho0 e₀ r b _⟩) d

set_option maxRecDepth 8000 in
/-- **The EC gadget of `b` at the end of the segment of `u` acts on the block `b`.** -/
theorem isBlockLocal_chain_ec (rl : A.compile.circuit.LocalRealization A.compile.blk Eb F')
    (u : Fin (n + 2)) {b : Q} (hbu : b ∈ A.blk u) (mr : rl.Mr)
    (p : ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam mr).idx) :
    IsBlockLocal (((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam
      mr).op p) (univ.filter fun x : Q × MQ => x.1 ∈ ({b} : Finset Q)) := by
  have hst := ecStarts_spec (A.kind u) _ (mem_ecStarts_ecOff (A.kind u) hbu)
  refine isBlockLocal_chainOp _ _ _ 226 (fun l hl mr' k => ?_) mr p
  have hlt : ecOff (A.kind u) b + l < (A.kind u).len := by have := hst.1; omega
  have hv : A.off u + ecOff (A.kind u) b + l < A.nc + 2 := by
    have := (A.segLoc u (ecOff (A.kind u) b + l)).isLt
    rw [segLoc_val A hlt] at this
    omega
  have hy : (⟨A.off u + ecOff (A.kind u) b + l, hv⟩ : Fin (A.nc + 2)) =
      A.segLoc u (ecOff (A.kind u) b + l) := Fin.ext (by
    rw [segLoc_val A hlt]
    change A.off u + ecOff (A.kind u) b + l = _
    omega)
  have hloc : rl.toRealization.locN (A.off u + ecOff (A.kind u) b + l) =
      rl.toRealization.loc ⟨_, hv⟩ := by
    simp only [CMCircuit.Realization.locN, dite_eq_left hv]
  revert k
  rw [hloc]
  intro k
  refine Matrix.IsSupportedOn.mono (rl.loc_local ⟨_, hv⟩ mr' k) fun x hx => ?_
  change x ∈ (A.compile.kind ⟨_, hv⟩).supp at hx
  rw [hy, kind_segLoc A hlt, hst.2 l hl] at hx
  exact mem_filter.2 ⟨mem_univ _, mem_singleton.2 (ecK_supp b l x hx)⟩

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 256 in
/-- **The ECCP of the EC gadget of `b`, in the decoded coordinates of all the blocks**
(Theorem 12.5 in situ, `QSpec.ec_isECb`, transferred to the \*-decoder of the compiled
circuit): every Kraus operator of the EC gadget of `b` at the end of the segment of `u`, on the
inputs passing the `r`-filter of `b` with `r + s ≤ 1` (`s` its faulty locations), is the logical
identity of all the blocks times an operator on the syndrome registers. -/
theorem eccp_decoded (e₀ : EM Eb) (rl : A.compile.circuit.LocalRealization A.compile.blk Eb F')
    (u : Fin (n + 2)) {b : Q} (hbu : b ∈ A.blk u) (rin : ℕ)
    (hr : rin + (A.stretchFaults F' u (ecOff (A.kind u) b) 226).card ≤ 1) (mr : rl.Mr)
    (p : ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam mr).idx) :
    ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      Wd Q e₀ * ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam
        mr).op p * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt rin)) =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ Aop := by
  have hst := ecStarts_spec (A.kind u) _ (mem_ecStarts_ecOff (A.kind u) hbu)
  have hE := (A.ec_isECb rl (z := DepthOne.sZero) DepthOne.sFrame_isMinWeight u b
    (ecOff (A.kind u) b) hst.1 hst.2 ((0, (0, fun _ => e₀.2 (dq 0))) :
      EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) mr p).eccp rin hr
  rw [blkOpM_regE] at hE
  have hraw := raw_commute_of_eccp b _ rin _ hE
  have hM : IsBlockLocal (Wd Q e₀ * ((CKFam.chain rl.toRealization.locN
      (A.off u + ecOff (A.kind u) b) 226).fam mr).op p * (Wd Q e₀)ᴴ *
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt rin))) {b} :=
    (isBlockLocal_Wd_conj e₀ (A.isBlockLocal_chain_ec rl u hbu mr p)).mul
      (isBlockLocal_kronecker (Matrix.isSupportedOn_one _) (isSupportedOn_place1 b _))
  apply eq_one_kronecker_of_commute
  intro x y
  rw [single_eq_piKron]
  refine commute_piKron_of_place1 (fun c L => ?_) _
  by_cases hc : c = b
  · subst hc
    exact decoded_commute_log e₀ c rin _ hraw L
  · exact commute_of_isBlockLocal hM (isBlockLocal_kronecker (isSupportedOn_place1 c L)
      (Matrix.isSupportedOn_one _)) (Finset.disjoint_singleton.2 (Ne.symm hc))

set_option synthInstance.maxSize 256 in
/-- **The ECRP of the EC gadget of `b`, in the decoded coordinates of all the blocks**: with at
most one faulty location, every Kraus operator of the gadget outputs states passing the filter of
`b` of its number of faults. -/
theorem ecrp_decoded (e₀ : EM Eb) (rl : A.compile.circuit.LocalRealization A.compile.blk Eb F')
    (u : Fin (n + 2)) {b : Q} (hbu : b ∈ A.blk u)
    (hs : (A.stretchFaults F' u (ecOff (A.kind u) b) 226).card ≤ 1) (mr : rl.Mr)
    (p : ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam mr).idx) :
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ
        place1 b ((cB Eb e₀).filt (A.stretchFaults F' u (ecOff (A.kind u) b) 226).card)) *
      (Wd Q e₀ * ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam
        mr).op p * (Wd Q e₀)ᴴ) =
    Wd Q e₀ * ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam
        mr).op p * (Wd Q e₀)ᴴ := by
  have hWW : (Wd Q e₀)ᴴ * Wd Q e₀ = 1 := Wd_isometry Q e₀
  have hWW' : Wd Q e₀ * (Wd Q e₀)ᴴ = 1 := Wd_unitary Q e₀
  have h := A.rawFilt_mul_chain rl u hbu ((0, (0, fun _ => e₀.2 (dq 0))) :
    EME ((Compl (ιB b) → F2) × (Q × MQ → Eb))) hs mr p
  rw [← Wd_filt_eq e₀] at h
  calc _ = Wd Q e₀ * ((Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b
        ((cB Eb e₀).filt (A.stretchFaults F' u (ecOff (A.kind u) b) 226).card)) * Wd Q e₀ *
        ((CKFam.chain rl.toRealization.locN (A.off u + ecOff (A.kind u) b) 226).fam mr).op p) *
        (Wd Q e₀)ᴴ := by
        simp only [← Matrix.mul_assoc, hWW', Matrix.one_mul]
    _ = _ := by rw [h]

end Inv

/-! ### Lemma 14.5 for the compiler -/

/-- **Lemma 14.5 for the compiler, in the class of faults seeing the selected gate**: with the
correctness of the good rectangles (the filter invariant is `leadInv`), every realization of the
compiled circuit has the outcome distribution of a realization of `A` with block-local faults
seeing the selected gate (the syndrome registers as environments), confined to the bad locations
of Procedure 14.1. -/
theorem exists_sim [DecidableEq Out] (hR : A.RectsOK) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (e₀ : EM Eb) {F' : Finset (Fin (A.nc + 2))}
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') :
    ∃ r0 : A.circuit.ViewLocalRealization A.blk (Sb Eb) (A.badSet F'),
      r0.toViewRealization.out = r.toViewRealization.out := by
  classical
  let G : ∀ j, j ∉ A.badSet F' → CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j :=
    fun j hj => (hR Eb e₀ F' r j hj).choose
  have hG : ∀ j hj, (G j hj).Pf =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) :=
    fun j hj => (hR Eb e₀ F' r j hj).choose_spec
  refine ⟨CMCircuit.simView (A.decRect e₀ r (A.procCut F')) (A.badSet F') G (env0 r.env)
    (env0_psd r.env_psd) (env0_trace r.env_trace), ?_⟩
  funext o
  rw [CMCircuit.simView_out (A.decRect e₀ r (A.procCut F')) (A.badSet F') G rfl
    (fun j hj d => by
      rw [hG j hj]
      exact gFilt_mul_eq _ _ _ _ fun b hb => A.leadInv Eb e₀ F' r j hj b hb d) o,
    A.out_eq_decRect e₀ r (A.procCut F') o]
  rfl

/-- **One level of the tower with EC between the levels, in the class of faults seeing the
selected gate** (`HilbertMB.CMLevelV`, Lemma 14.5 with Procedure 14.1, `t = 1`), from the
correctness of the good rectangles. -/
noncomputable def cmLevelV [Nonempty Q] [Fintype Out] [DecidableEq Out] (hR : A.RectsOK) :
    CMLevelV A.compile.circuit A.compile.blk A.circuit A.layout 1 (Fin 226) (Fin 459) where
  e := A.siteE
  sim {F'} (r : A.compile.circuit.AnyViewRealization A.compile.blk F') := by
    obtain ⟨f⟩ := DepthOne.nonempty_of_trace_eq_one r.real.toViewRealization.env_trace
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    let e₀ : EM r.Eb := (0, fun _ => f (q₀, dq 0))
    obtain ⟨r0, h0⟩ := A.exists_sim hR e₀ r.real
    exact ⟨(⟨Sb r.Eb, r0⟩ : A.circuit.AnyViewRealization A.blk _), h0⟩

end QSpec

/-! ### The multi-level threshold -/

instance towerQ.instNonempty (Q : Type) [Nonempty Q] : ∀ k, Nonempty (towerQ Q k)
  | 0 => ‹Nonempty Q›
  | k + 1 => by
    have := towerQ.instNonempty Q k
    exact inferInstanceAs (Nonempty (towerQ Q k × MQ))

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

omit [Fintype Out] [DecidableEq Out] in
theorem card_exRec_towerSpec_le (A : QSpec Q n Out) (k : ℕ) (j : Fin ((towerSpec A k).1 + 2)) :
    #((towerSpec A k).2.layout.W.exRec (Le := Fin 226) (Lg := fun _ => Fin 459) j
      fun _ => false) ≤ 1363 :=
  (towerSpec A k).2.card_exRec_le j _

/-- **Theorem 10.4 with error correction between the levels, multi-level, in the memory model**
(Gottesman, Theorem 10.4 with Definition 10.1 item 5, Definitions 10.2, 10.3, 10.6,
Theorems 14.6, 14.7, eq. (14.50), `t = 1`, exRecs of at most `1363` locations): if the good
rectangles of every level are correct (`RectsOK`, Theorem 14.1 for the gadgets of the compiler),
the tower of Steane compilations `towerSpec A`, with verified preparations and EC gadgets on every
link, under block-local CP faults seeing the selected gate, tolerates every rate below
`thresholdRate (C(1363, 2)) 1`. -/
theorem toleratesRate_towerSpec_of [Nonempty Q] (A : QSpec Q n Out)
    (hR : ∀ k, (towerSpec A k).2.RectsOK) (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (towerSpec A k).2.circuit.noisyViewAny
      (towerSpec A k).2.layout.blk) p :=
  toleratesRate_cmTowerV (Lb := fun _ => F2) (Le := fun _ => Fin 226) (Lg := fun _ => Fin 459)
    (fun k => (towerSpec A k).2.circuit) (fun k => (towerSpec A k).2.layout)
    (fun k => (towerSpec A k).2.cmLevelV (hR k)) one_ne_zero (by norm_num)
    (card_exRec_towerSpec_le A) I hp0 hp

/-- **The accuracy of the level `l` of the tower** (Gottesman, Theorem 14.7, eq. (14.57)), from
the correctness of the good rectangles of every level. -/
theorem statDist_le_towerSpec_of [Nonempty Q] (A : QSpec Q n Out)
    (hR : ∀ k, (towerSpec A k).2.RectsOK) {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ thresholdRate ((1363).choose 2) 1) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out A.circuit.ideal ≤ (n + 2 : ℕ) * (thresholdRate ((1363).choose 2) 1 *
      (p / thresholdRate ((1363).choose 2) 1) ^ ((1 + 1) ^ l)) :=
  statDist_le_cmTowerV (Lb := fun _ => F2) (Le := fun _ => Fin 226) (Lg := fun _ => Fin 459)
    (fun k => (towerSpec A k).2.circuit) (fun k => (towerSpec A k).2.layout)
    (fun k => (towerSpec A k).2.cmLevelV (hR k)) one_ne_zero (by norm_num)
    (card_exRec_towerSpec_le A) hp0 hp l ν hν

/-- **The instance**: the tower of compilations of the measurement-controlled Pauli `feedQ`,
with EC gadgets and verified preparations at every level, tolerates every rate below
`thresholdRate (C(1363, 2)) 1` if its good rectangles are correct. -/
theorem toleratesRate_feedTower_of (hR : ∀ k, (feedTower k).2.RectsOK) (I : Type) [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (feedTower k).2.circuit.noisyViewAny (feedTower k).2.layout.blk) p :=
  toleratesRate_towerSpec_of feedQ hR I hp0 hp

omit [Fintype Out] [DecidableEq Out] in
set_option synthInstance.maxSize 256 in
/-- **Non-vacuity of the filter invariant**: the fault-free realization of the compiled
measurement-controlled Pauli, every location good, satisfies it on every block. -/
theorem leadInv_feedQ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e0 : Fin 2 × MQ → Eb)
    (e₀ : EM Eb) (j : Fin (2 + 2)) (b : Fin 2) (hb : b ∈ feedQ.blk j) (d : Fin 2 → F2) :
    ((1 : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt (feedQ.sLead ∅ j b))) *
        (feedQ.decRect e₀ (CMCircuit.trivialViewLocalRealization feedQ.compile.gateLocal Eb e0)
          (feedQ.procCut ∅)).state (feedQ.rho0 (CMCircuit.trivialViewLocalRealization
            feedQ.compile.gateLocal Eb e0)) j.val d =
      (feedQ.decRect e₀ (CMCircuit.trivialViewLocalRealization feedQ.compile.gateLocal Eb e0)
          (feedQ.procCut ∅)).state (feedQ.rho0 (CMCircuit.trivialViewLocalRealization
            feedQ.compile.gateLocal Eb e0)) j.val d :=
  feedQ.leadInv Eb e₀ ∅ _ j (by rw [feedQ.badSet_empty]; exact notMem_empty j) b hb d

end MemTower

end HilbertMB
