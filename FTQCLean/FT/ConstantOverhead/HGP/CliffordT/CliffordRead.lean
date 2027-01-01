/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.CliffordAncilla

/-!
# Logical read-outs and logical inputs of teleported Clifford gates

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) performs logical Clifford gates on
blocks of a CSS code by teleportation through encoded ancillas, and reads the blocks out
transversally in the `Z` or in the `X` basis. This file collects the facts that relate the
physical read-outs of the blocks of `hgp H H` to the logical coordinates of the logical pivots,
and the logical input states of the data blocks to encoded CSS states.

The joint read-out `logReadEquiv` identifies the logical coordinates with the pairs of logical
`X` and `Z` classes; it sends the `X` part to the first component and the `Z` part to the second,
so it commutes with the transversal controlled-NOT gates between blocks and with the read-out of
a block in one basis. A product of logical `|0⟩` and `|+⟩` states on the logical pivots, encoded
by the two networks of the code, is the CSS state of the code `cssInCode`, a logical CSS state of
the block.

## Main definitions

* `FTQCLean.Tower.logInCode`, `FTQCLean.Tower.logInPair`: the codes of the product of `|0⟩` and
  `|+⟩` states on a set of logical qubits, and on two copies of it.
* `FTQCLean.Tower.cssInCode`: the code of the encoding of such a product state on one block.

## Main statements

* `SingleShotCSS.logReadEquiv_linkSymp`, `SingleShotCSS.selPair_logReadEquiv`: the joint read-out
  commutes with the transversal controlled-NOT gates and with the read-out in one basis.
* `FTQCLean.Tower.cssRho_cssInCode`, `FTQCLean.Tower.cssRho_pairCode_cssInCode`: the encoded
  product states of one block and of a pair of blocks.
* `SingleShotCSS.isLogicalCSS_cssInCode`: the encoded product states are logical CSS states (so
  a pair of them has no syndrome, `SingleShotCSS.pairCodeSynFree_pairCode`).
* `SingleShotCSSFamily.card_cssLogPiv_lt`: a code of the family has fewer logical pivots than
  qubits.
* `SingleShotCSSFamily.card_cssLogPiv_eq`: a code of the family has as many logical pivots as
  `hgp H H` has logical qubits.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Section 6,
lines 441–449.
-/

open Matrix Finset CircuitMemory CSSTower

namespace FTQCLean.Tower

/-! ### Product states of logical `|0⟩` and `|+⟩` -/

section LogIn

variable {Q : Type} {L : Finset Q}

/-- **The code of a product of logical `|0⟩` and `|+⟩` states** on a set `L` of logical qubits:
the words vanishing on the qubits `p` with `q p = false` (in `|0⟩`) and free on those with
`q p = true` (in `|+⟩`). -/
def logInCode (q : L → Bool) : LinearCode F2 L where
  carrier := {a | ∀ p, q p = false → a p = 0}
  add_mem' ha hb p hp := by simp [ha p hp, hb p hp]
  zero_mem' _ _ := rfl
  smul_mem' c a ha p hp := by simp [ha p hp]

/-- **The code of a product of logical `|0⟩` and `|+⟩` states on two copies** of a set `L` of
logical qubits: `q₁` on the first copy and `q₂` on the second. -/
def logInPair (q₁ q₂ : L → Bool) : LinearCode F2 (pairReg L) where
  carrier := {a | (∀ p, q₁ p = false → a (logFst p) = 0) ∧ ∀ p, q₂ p = false → a (logSnd p) = 0}
  add_mem' ha hb := ⟨fun p hp => by simp [ha.1 p hp, hb.1 p hp],
    fun p hp => by simp [ha.2 p hp, hb.2 p hp]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' c a ha := ⟨fun p hp => by simp [ha.1 p hp], fun p hp => by simp [ha.2 p hp]⟩

theorem mem_logInPair {q₁ q₂ : L → Bool} {a : pairReg L → F2} :
    a ∈ logInPair q₁ q₂ ↔
      (∀ p, q₁ p = false → a (logFst p) = 0) ∧ ∀ p, q₂ p = false → a (logSnd p) = 0 :=
  Iff.rfl

end LogIn

section CSSNet

variable {Q : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q)

/-- **The logical coordinates of the `X` part of a point** are the `X` part of its logical
coordinates. -/
theorem cssLogCoord_mk_x (v : Symp Q F2) :
    cssLogCoord C (Symp.mk (Symp.x v) 0) = Symp.mk (Symp.x (cssLogCoord C v)) 0 := by
  refine Symp.ext_xz rfl (funext fun p => ?_)
  simp [cssLogCoord_apply]

/-- **The logical coordinates of the `Z` part of a point** are the `Z` part of its logical
coordinates. -/
theorem cssLogCoord_mk_z (v : Symp Q F2) :
    cssLogCoord C (Symp.mk 0 (Symp.z v)) = Symp.mk 0 (Symp.z (cssLogCoord C v)) := by
  refine Symp.ext_xz (funext fun p => ?_) rfl
  simp [cssLogCoord_apply, encX_eq_self (cssStabBasis C) (x := 0) fun _ _ => rfl]

/-- **The code of an encoded product of logical `|0⟩` and `|+⟩` states** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): the words `u` that the network of the `X`
stabilizers sends into the code of the first network with logical coordinates in
`logInCode q`. Its CSS state is the encoding of the logical product state
(`cssRho_cssInCode`). -/
noncomputable def cssInCode (q : cssLogPiv C → Bool) : LinearCode F2 Q where
  carrier := {u | (cssStabBasis C).encX u ∈ cssPrepCode C ∧
    (fun p : cssLogPiv C => (cssStabBasis C).encX u p) ∈ logInCode q}
  add_mem' {u v} hu hv := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [SingleShotBlocks.BlockCSS.encX_add]
      exact add_mem hu.1 hv.1
    · have h1 : (cssStabBasis C).encX u p = 0 := hu.2 p hp
      have h2 : (cssStabBasis C).encX v p = 0 := hv.2 p hp
      simp only [SingleShotBlocks.BlockCSS.encX_add, Pi.add_apply]
      rw [h1, h2, add_zero]
  zero_mem' := by
    refine ⟨?_, fun p _ => ?_⟩ <;>
      rw [encX_eq_self (cssStabBasis C) (x := 0) fun _ _ => rfl]
    · exact zero_mem _
    · rfl
  smul_mem' c u hu := by
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · refine ⟨?_, fun p _ => ?_⟩ <;>
        rw [zero_smul, encX_eq_self (cssStabBasis C) (x := 0) fun _ _ => rfl]
      · exact zero_mem _
      · rfl
    · rw [one_smul]
      exact hu

theorem mem_cssInCode_iff (q : cssLogPiv C → Bool) (u : Q → F2) :
    u ∈ cssInCode C q ↔ (cssStabBasis C).encX u ∈ cssPrepCode C ∧
      (fun p : cssLogPiv C => (cssStabBasis C).encX u p) ∈ logInCode q :=
  Iff.rfl

/-- **The encoded product state is the CSS state of `cssInCode`** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449). -/
theorem cssRho_cssInCode (q : cssLogPiv C → Bool) :
    CSSInput.cssRho (cssInCode C q) =
      netRho (cssStabBasis C) (cssPrepCode C) (cssLogPiv C) (CSSInput.cssRho (logInCode q)) :=
  (netRho_cssRho _ (netSplit_css C).sub _ (mem_cssInCode_iff C q)).symm

/-- **The encoded product state of a pair of blocks** (Gottesman `arXiv:1310.2984v3`, Section 6,
lines 441–449): the CSS state of the pair of codes `cssInCode C q₁`, `cssInCode C q₂` is the
encoding by the networks of the pair of the logical product state `logInPair q₁ q₂`. -/
theorem cssRho_pairCode_cssInCode (q₁ q₂ : cssLogPiv C → Bool) :
    CSSInput.cssRho (SingleShotCSS.pairCode (cssInCode C q₁) (cssInCode C q₂)) =
      netRho (cssStabBasis C).pair
        ((cssPrepCode C).comap fstBlock ⊓ (cssPrepCode C).comap sndBlock)
        (pairReg (cssLogPiv C)) (CSSInput.cssRho (logInPair q₁ q₂)) := by
  refine (netRho_cssRho _ (netSplit_cssPair C).sub _ fun u => ?_).symm
  rw [PivotBasis.pair_encX]
  simp only [SingleShotCSS.pairCode, Submodule.mem_inf, Submodule.mem_comap, fstBlock_sumElim,
    sndBlock_sumElim, mem_cssInCode_iff, mem_logInPair]
  simp only [logFst, logSnd, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- **The encoded product state is a logical CSS state**: its code contains the `X`
stabilizers `C_X` and lies in `C_Z^⊥`. -/
theorem cssInCode_le (q : cssLogPiv C → Bool) :
    C.C_X ≤ cssInCode C q ∧ cssInCode C q ≤ C.C_Z.dual := by
  refine ⟨fun u hu => ⟨(encX_mem_cssPrepCode_iff C u).2 (C.orth hu), fun p _ => ?_⟩,
    fun u hu => (encX_mem_cssPrepCode_iff C u).1 hu.1⟩
  exact (netSplit_css C).encX_apply_of_mem hu p.property

/-- **A code satisfying the `X`-distance bound `d ≥ 2` has fewer logical pivots than qubits.** If
every qubit were a logical pivot, the pivot basis of `C_X` would have no pivots, so `C_X = 0`,
and every unit vector would be a basis vector of `C_Z^⊥`; a unit vector has weight `1 < d` and
lies in `C_Z^⊥`, so it would lie in `C_X = 0`. -/
theorem card_cssLogPiv_lt [Nonempty Q] {d : ℕ} (hd : 1 < d) (hC : C.XDistGE d) :
    #(cssLogPiv C) < Fintype.card Q := by
  refine lt_of_le_of_ne (card_le_univ _) fun hc => ?_
  have hu := eq_univ_of_card _ hc
  have hall : ∀ q, q ∈ cssLogPiv C := fun q => hu ▸ mem_univ q
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hpiv : ∀ j, j ∈ (cssDualBasis C).piv := fun j => (mem_sdiff.1 (hall j)).1
  have hvec : (cssDualBasis C).vec q = Pi.single q 1 := funext fun j => by
    rw [(cssDualBasis C).vec_piv q (hpiv q) j (hpiv j), Pi.single_apply]
  have hmem : (Pi.single q 1 : Q → F2) ∈ C.C_X := by
    refine hC _ (hvec ▸ (cssDualBasis C).vec_mem q (hpiv q)) ?_
    rw [hammingNorm_single q one_ne_zero]
    exact hd
  have h0 := (cssStabBasis C).eq_sum _ hmem
  rw [sum_eq_zero fun p hp => absurd hp (mem_sdiff.1 (hall p)).2] at h0
  simpa using congrFun h0 q

end CSSNet

end FTQCLean.Tower

namespace SingleShotCSS

open FTQCLean.Tower HGPSSF SingleShotBlocks

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### The product structure of the joint read-out -/

/-- **A logical point without `X` part is read as `0` in the `Z` basis**: the section of its
logical coordinates has `X` part in `C_X` (`mem_sympStab_of_cssLogCoord_eq_zero`). -/
theorem logReadEquiv_fst_of_x_eq_zero {a : Symp (cssLogPiv (hgpEngineCode H)) F2}
    (ha : Symp.x a = 0) : (logReadEquiv H a).1 = 0 := by
  have hs : Symp.mk (Symp.x (cssLogSection (hgpEngineCode H) a)) 0 ∈
      (hgpEngineCode H).sympStab := by
    refine mem_sympStab_of_cssLogCoord_eq_zero _ (cssLogSection_mem _ a).1 (zero_mem _) ?_
    rw [cssLogCoord_mk_x, cssLogCoord_cssLogSection, ha, Symp.mk_zero]
  have h := logRead_stab (H := H) _ hs
  exact h

/-- **A logical point without `Z` part is read as `0` in the `X` basis.** -/
theorem logReadEquiv_snd_of_z_eq_zero {a : Symp (cssLogPiv (hgpEngineCode H)) F2}
    (ha : Symp.z a = 0) : (logReadEquiv H a).2 = 0 := by
  have hs : Symp.mk 0 (Symp.z (cssLogSection (hgpEngineCode H) a)) ∈
      (hgpEngineCode H).sympStab := by
    refine mem_sympStab_of_cssLogCoord_eq_zero _ (zero_mem _) (cssLogSection_mem _ a).2 ?_
    rw [cssLogCoord_mk_z, cssLogCoord_cssLogSection, ha, Symp.mk_zero]
  have h := logReadZ_stab (H := H) _ hs
  exact h

/-- **The joint read-out of the `X` part of a logical point** is its read-out in the `Z` basis,
paired with `0`. -/
theorem logReadEquiv_mk_x (a : Symp (cssLogPiv (hgpEngineCode H)) F2) :
    logReadEquiv H (Symp.mk (Symp.x a) 0) = ((logReadEquiv H a).1, 0) := by
  refine Prod.ext ?_ (logReadEquiv_snd_of_z_eq_zero (Symp.z_mk _ _))
  calc (logReadEquiv H (Symp.mk (Symp.x a) 0)).1 =
        (logReadEquiv H (Symp.mk (Symp.x a) 0)).1 + (logReadEquiv H (Symp.mk 0 (Symp.z a))).1 := by
        rw [logReadEquiv_fst_of_x_eq_zero (Symp.x_mk _ _), add_zero]
    _ = (logReadEquiv H a).1 := by
        rw [← Prod.fst_add, ← map_add, Symp.mk_add, add_zero, zero_add, Symp.mk_x_z]

/-- **The joint read-out of the `Z` part of a logical point** is `0` paired with its read-out in
the `X` basis. -/
theorem logReadEquiv_mk_z (a : Symp (cssLogPiv (hgpEngineCode H)) F2) :
    logReadEquiv H (Symp.mk 0 (Symp.z a)) = (0, (logReadEquiv H a).2) := by
  refine Prod.ext (logReadEquiv_fst_of_x_eq_zero (Symp.x_mk _ _)) ?_
  calc (logReadEquiv H (Symp.mk 0 (Symp.z a))).2 =
        (logReadEquiv H (Symp.mk (Symp.x a) 0)).2 + (logReadEquiv H (Symp.mk 0 (Symp.z a))).2 := by
        rw [logReadEquiv_snd_of_z_eq_zero (Symp.z_mk _ _), zero_add]
    _ = (logReadEquiv H a).2 := by
        rw [← Prod.snd_add, ← map_add, Symp.mk_add, add_zero, zero_add, Symp.mk_x_z]

/-- **The joint read-out commutes with a transversal controlled-NOT gate** between blocks
(Gottesman `arXiv:1310.2984v3`, Section 6): the link `linkSymp` on logical points is read as the
link `linkXZ` on the joint read-outs. -/
theorem logReadEquiv_linkSymp {B : ℕ} (e : Fin B × Fin B)
    (F : Fin B → Symp (cssLogPiv (hgpEngineCode H)) F2) (i : Fin B) :
    logReadEquiv H (TeleChain.linkSymp e F i) =
      TeleChain.linkXZ e (fun j => logReadEquiv H (F j)) i :=
  TeleChain.prod_linkSymp (LinearMap.fst F2 _ _ ∘ₗ (logReadEquiv H).toLinearMap)
    (LinearMap.snd F2 _ _ ∘ₗ (logReadEquiv H).toLinearMap)
    (fun _ hv => logReadEquiv_fst_of_x_eq_zero hv) (fun _ hv => logReadEquiv_snd_of_z_eq_zero hv)
    e F i

/-- **The read-out of a block in one basis** (Gottesman `arXiv:1310.2984v3`, Section 6): reading
the joint read-out of a logical point in the `Z` basis (`b = false`) or in the `X` basis
(`b = true`) is the joint read-out of its `X` part or of its `Z` part. -/
theorem selPair_logReadEquiv (b : Bool) (a : Symp (cssLogPiv (hgpEngineCode H)) F2) :
    LogicalCSS.selPair b (logReadEquiv H a) =
      logReadEquiv H (if b then Symp.mk 0 (Symp.z a) else Symp.mk (Symp.x a) 0) := by
  cases b <;> simp [LogicalCSS.selPair, logReadEquiv_mk_x, logReadEquiv_mk_z]

/-! ### Logical input states -/

/-- **The encoded product of logical `|0⟩` and `|+⟩` states is a logical CSS state** of a block
of `hgp H H`. -/
theorem isLogicalCSS_cssInCode (q : cssLogPiv (hgpEngineCode H) → Bool) :
    IsLogicalCSS H (cssInCode (hgpEngineCode H) q) :=
  cssInCode_le _ q

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS FTQCLean.Tower HGPSSF

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

/-- **A code of the family has fewer logical pivots than qubits**, `#cssLogPiv < N_m`: the
`Z`-distance bound of `hgp H_m H_m` at the width `W_m ≥ 11` is the `X`-distance bound of the
engine code `hgpEngineCode H_m`, whose sectors are exchanged (`FTQCLean.Tower.card_cssLogPiv_lt`).
This is the bound `2 k + 1 ≤ 2 N` that lets an ancilla with one logical gate fit a tower. -/
theorem card_cssLogPiv_lt (F : SingleShotCSSFamily κ ι D R) (m : ℕ) :
    #(cssLogPiv (hgpEngineCode (F.H m))) < Fintype.card (Qb (κ m) (ι m)) := by
  have : Nonempty (Qb (κ m) (ι m)) := Fintype.card_pos_iff.1 (F.card_pos m)
  have hZ := F.zDistGE m
  rw [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hZ
  refine FTQCLean.Tower.card_cssLogPiv_lt _ (d := F.width m) ?_ ?_
  · have := F.width_ge m
    nlinarith
  · rw [hgpEngineCode, CSSCode.xDistGE_ofCheck_iff]
    exact hZ

/-- **A code of the family has as many logical pivots as `hgp H_m H_m` has logical qubits**: the
engine code `hgpEngineCode H_m` is `hgp H_m H_m` with the two sectors exchanged, and
`k + dim C_X + dim C_Z = n` is symmetric in the sectors (`FTQCLean.Tower.card_cssLogPiv`). -/
theorem card_cssLogPiv_eq (F : SingleShotCSSFamily κ ι D R) (m : ℕ) :
    #(cssLogPiv (hgpEngineCode (F.H m))) =
      (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical := by
  have h1 : (hgpEngineCode (F.H m)).toStabCode.numLogical +
      Module.finrank F2 (CSSCode.hgp (F.H m) (F.H m)).C_Z +
      Module.finrank F2 (CSSCode.hgp (F.H m) (F.H m)).C_X =
      Fintype.card (ι m × ι m ⊕ κ m × κ m) :=
    (hgpEngineCode (F.H m)).numLogical_toStabCode_add
  have h2 := (CSSCode.hgp (F.H m) (F.H m)).numLogical_toStabCode_add
  rw [card_cssLogPiv]
  omega

end SingleShotCSSFamily
