/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.D5.PrepDetectors
import FTQCLean.FT.Tower.Codes.D5.SelAncEC

/-!
# The verification of the verified ancillas reads the record flip only

The selected locations of `[[17, 1, 5]]` error correction on the ancillas
(`Gadgets.selAnc`) are the verified preparation of `|0̄⟩` followed by that of `|+̄⟩`, on disjoint
ancillas. Each preparation is a block on fresh qubits of it (`Frag.Block`), so a record of
nonzero ideal law restricts to a record of nonzero ideal law of each preparation
(`Frag.Block.recLaw_ne_zero`), on which the parities of the verification vanish
(`D5.detVal_eq_zero_of_recLaw_ne_zero_zero`). Hence the rule `D5.ecAccFlip` on a fault-free
record shifted by a flip is the rule on the flip (`D5.ecAccFlip_add_of_recLaw_ne_zero`), the
hypothesis of `D5.ecAccRec_add_flip`; with `D5.acc_add_of_recLaw_ne_zero`, the acceptance of an
attempt encoded `d + 1` more times is the acceptance of one simulated physical fault at every
site, without hypotheses (`D5.exists_siteAcc_succ_iff`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.1 and
14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.

## Main statements

* `FTQCLean.Tower.D5.ecAccFlip_add_of_recLaw_ne_zero`: the rule of the verified ancillas reads
  the flip only.
* `FTQCLean.Tower.D5.zeroBlock`, `FTQCLean.Tower.D5.plusBlock`: the two verified preparations
  are blocks on fresh qubits of the verified ancillas.
* `FTQCLean.Tower.D5.exists_siteAcc_succ_iff`: acceptance at every depth is the acceptance of a
  simulated physical fault.
* `FTQCLean.Tower.D5.levelReduces_selLevel_one_zero`: the step from level `1` to level `0` of the
  model with selection at every level, at the rate `92231275465 q ^ 3`.
-/

open Finset

namespace FTQCLean.Tower.D5

open Tower.CSS

/-- The ancillas of the preparation of `|0̄⟩` inside error correction. -/
def zA : (Fin 1 × Fin 17 ⊕ Fin 51) ↪ Fin 136 where
  toFun q := match q with
    | .inl p => ⟨p.2.val, by have := p.2.isLt; omega⟩
    | .inr a => ⟨17 + a.val, by have := a.isLt; omega⟩
  inj' := by
    rintro (⟨i, p⟩ | a) (⟨i', p'⟩ | a') h <;> have h' := congrArg Fin.val h <;>
      dsimp only at h'
    · rw [Subsingleton.elim i i', Fin.ext (by omega : p.val = p'.val)]
    · omega
    · omega
    · rw [Fin.ext (by omega : a.val = a'.val)]

/-- The ancillas of the preparation of `|+̄⟩` inside error correction. -/
def pA : (Fin 1 × Fin 17 ⊕ Fin 51) ↪ Fin 136 where
  toFun q := match q with
    | .inl p => ⟨68 + p.2.val, by have := p.2.isLt; omega⟩
    | .inr a => ⟨85 + a.val, by have := a.isLt; omega⟩
  inj' := by
    rintro (⟨i, p⟩ | a) (⟨i', p'⟩ | a') h <;> have h' := congrArg Fin.val h <;>
      dsimp only at h'
    · rw [Subsingleton.elim i i', Fin.ext (by omega : p.val = p'.val)]
    · omega
    · omega
    · rw [Fin.ext (by omega : a.val = a'.val)]

theorem zA_val_lt (x : Fin 1 × Fin 17 ⊕ Fin 51) : (zA x).val < 68 := by
  rcases x with ⟨_, p⟩ | a
  · change p.val < 68
    omega
  · change 17 + a.val < 68
    omega

theorem pA_val_ge (x : Fin 1 × Fin 17 ⊕ Fin 51) : 68 ≤ (pA x).val := by
  rcases x with ⟨_, p⟩ | a
  · change 68 ≤ 68 + p.val
    omega
  · change 68 ≤ 85 + a.val
    omega

theorem zA_ne_pA (x y : Fin 1 × Fin 17 ⊕ Fin 51) : zA x ≠ pA y := fun h => by
  have h1 := zA_val_lt x
  have h2 := pA_val_ge y
  rw [h] at h1
  omega

theorem mz_injective : Function.Injective mz := fun _ _ h =>
  Sum.inl_injective (congrArg Subtype.val h)

theorem mp_injective : Function.Injective mp := fun _ _ h =>
  Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val h))

theorem mz_ne_mp (y : zeroFrag.Loc) (y' : plusFrag.Loc) : mz y ≠ mp y' := fun h =>
  Sum.inl_ne_inr (congrArg Subtype.val h)

/-- The selected fragment on the ancillas. -/
abbrev selA : Frag (Fin 136) := (gadgets (data ecFrag ecTrack)).selAnc ecSelG ecSel_anc

set_option maxRecDepth 4000 in
/-- The locations of the preparation of `|0̄⟩` among the verified ancillas. -/
def mzA : zeroFrag.Loc ↪ selA.Loc := ⟨mz, mz_injective⟩

/-- The locations of the preparation of `|+̄⟩` among the verified ancillas. -/
def mpA : plusFrag.Loc ↪ selA.Loc := ⟨mp, mp_injective⟩

theorem mzA_ne_mpA (y : zeroFrag.Loc) (y' : plusFrag.Loc) : mzA y ≠ mpA y' := mz_ne_mp y y'

set_option maxRecDepth 4000 in
theorem selA_order : selA.order = zeroFrag.order.map mzA ++ plusFrag.order.map mpA :=
  restrict_order

theorem ancOf_eq_map {A : Type} (o : Op (Fin 17 ⊕ Fin 136)) (h : ∀ j, (o.qubit j).isRight)
    (o' : Op A) (e : A ↪ Fin 136) (ho : o = o'.map (e.trans ⟨Sum.inr, Sum.inr_injective⟩)) :
    (gadgets (data ecFrag ecTrack)).ancOf o h = o'.map e := by
  subst ho
  rfl

theorem zA_trans_inr : zA.trans ⟨Sum.inr, Sum.inr_injective⟩ = zEmb := by
  ext q
  rcases q with _ | _ <;> rfl

theorem pA_trans_inr : pA.trans ⟨Sum.inr, Sum.inr_injective⟩ = pEmb := by
  ext q
  rcases q with _ | _ <;> rfl

theorem selA_op_mz (y : zeroFrag.Loc) : selA.op (mzA y) = (zeroFrag.op y).map zA :=
  ancOf_eq_map _ _ _ _ (by rw [zA_trans_inr]; rfl)

theorem selA_op_mp (y : plusFrag.Loc) : selA.op (mpA y) = (plusFrag.op y).map pA :=
  ancOf_eq_map _ _ _ _ (by rw [pA_trans_inr]; rfl)

/-- **The preparation of `|0̄⟩` is a block on fresh qubits** of the verified ancillas. -/
def zeroBlock : selA.Block zeroFrag where
  loc := mzA
  qubit := zA
  op_loc := selA_op_mz
  order_filter := by
    have h1 : (zeroFrag.order.map mzA).filter (fun l => decide (∃ b, mzA b = l)) =
        zeroFrag.order.map mzA := List.filter_eq_self.2 fun a ha => decide_eq_true (by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      exact ⟨y, rfl⟩)
    have h2 : (plusFrag.order.map mpA).filter (fun l => decide (∃ b, mzA b = l)) = [] :=
      List.filter_eq_nil_iff.2 fun a ha h => by
        obtain ⟨y', -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y, hy⟩ := of_decide_eq_true h
        exact mzA_ne_mpA y y' hy
    rw [selA_order, List.filter_append, h1, h2, List.append_nil]
  fresh := by
    rw [selA_order]
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun a ha _ _ h _ => ?_,
      List.pairwise_of_forall_mem_list fun _ _ b hb _ h => ?_, fun a ha _ _ h _ => ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      exact absurd rfl (h y)
    · obtain ⟨y', -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨y, hy⟩ := h
      exact absurd hy (mzA_ne_mpA y y')
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      exact absurd rfl (h y)

/-- **The preparation of `|+̄⟩` is a block on fresh qubits** of the verified ancillas: the
preparation of `|0̄⟩` before it acts on other ancillas. -/
def plusBlock : selA.Block plusFrag where
  loc := mpA
  qubit := pA
  op_loc := selA_op_mp
  order_filter := by
    have h1 : (zeroFrag.order.map mzA).filter (fun l => decide (∃ b, mpA b = l)) = [] :=
      List.filter_eq_nil_iff.2 fun a ha h => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
        obtain ⟨y', hy⟩ := of_decide_eq_true h
        exact mzA_ne_mpA y y' hy.symm
    have h2 : (plusFrag.order.map mpA).filter (fun l => decide (∃ b, mpA b = l)) =
        plusFrag.order.map mpA := List.filter_eq_self.2 fun a ha => decide_eq_true (by
      obtain ⟨y', -, rfl⟩ := List.mem_map.1 ha
      exact ⟨y', rfl⟩)
    rw [selA_order, List.filter_append, h1, h2, List.nil_append]
  fresh := by
    rw [selA_order]
    refine List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun _ _ b hb _ h => ?_,
      List.pairwise_of_forall_mem_list fun a ha _ _ h _ => ?_, fun a ha _ _ _ _ => ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hb
      obtain ⟨y', hy⟩ := h
      exact absurd hy.symm (mzA_ne_mpA y y')
    · obtain ⟨y', -, rfl⟩ := List.mem_map.1 ha
      exact absurd rfl (h y')
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
      rw [selA_op_mz, Op.support_map, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨v, -, hv⟩ := Finset.mem_map.1 hx'
      exact zA_ne_pA u v hv.symm

/-- **The rule of the verified ancillas reads the flip only** (Gottesman, Section 13.1): on a
record `s` of nonzero ideal law of the verified ancillas, `D5.ecAccFlip (s + f)` is
`D5.ecAccFlip f`. -/
theorem ecAccFlip_add_of_recLaw_ne_zero (s f : selA.Loc → F2) (hs : selA.recLaw s ≠ 0) :
    ecAccFlip (s + f) = ecAccFlip f := by
  have hz := detVal_eq_zero_of_recLaw_ne_zero_zero _ (zeroBlock.recLaw_ne_zero hs)
  have hp := detVal_eq_zero_of_recLaw_ne_zero_plus _ (plusBlock.recLaw_ne_zero hs)
  exact congrArg₂ (· && ·) (accRule_add_of_detVal_eq_zero zeroDets hz fun y => f (mzA y))
    (accRule_add_of_detVal_eq_zero plusDets hp fun y => f (mpA y))

/-! ### Acceptance at every depth -/

/-- **The postselected certificate of the `[[17, 1, 5]]` gadgets** with Steane error correction
by verified ancillas (`D5.certificatePE` at `D5.core`). -/
noncomputable def certPE : (gadgets (data ecFrag ecTrack)).CertificatePE 2 :=
  certificatePE ecFrag ecTrack ecSelG ecAcc core ecAcc_zero ec_isFTEC

instance : DecidablePred certPE.ecSel := inferInstanceAs (DecidablePred ecSelG)

/-- **The selection data of the `[[17, 1, 5]]` gadgets** (Gottesman, Section 13.1): the
verified preparations and the verified ancillas of error correction of `D5.certPE`, read on
records by their own verification rules. -/
noncomputable abbrev selRules : (gadgets (data ecFrag ecTrack)).SelRules :=
  certPE.selRules (acc ecFrag ecTrack) ecAccFlip

/-- The record rule of the verified ancillas is `D5.ecAccFlip`. -/
theorem selRules_ecAccRec : selRules.ecAccRec = ecAccFlip := by
  unfold selRules Gadgets.CertificatePE.selRules
  with_reducible rfl

/-- The rule of the verified ancillas on faults is `D5.ecAcc`. -/
theorem selRules_ecAcc : selRules.ecAcc = ecAcc := by
  unfold selRules Gadgets.CertificatePE.selRules certPE certificatePE CSS.certificatePWE checksPWE
  with_reducible rfl

set_option maxRecDepth 8000 in
/-- **Acceptance at every depth is the acceptance of a simulated physical fault** for the
`[[17, 1, 5]]` gadgets (Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman,
Sections 13.1 and 14.5.2): `Gadgets.CertificatePE.exists_siteAcc_succ_iff` with the hypotheses on
the record rules discharged by `D5.acc_add_of_recLaw_ne_zero` and
`D5.ecAccFlip_add_of_recLaw_ne_zero`. For every effective fault `X` on `C` encoded `d + 2` times
there is one fault `F₀` of `C` encoded once, with the record identity of the decoded records, such
that the attempt at every site of `C` is accepted at depth `d + 1` exactly when the physical
attempt with `F₀` is accepted. -/
theorem exists_siteAcc_succ_iff {Out : Type} {C : Circ Out} (hC : C.frag.WellFormed) (d : ℕ)
    (X : ((gadgets (data ecFrag ecTrack)).compile^[d + 1]
      ((gadgets (data ecFrag ecTrack)).compile C)).Loc →
      Symp ((gadgets (data ecFrag ecTrack)).compile^[d + 1]
        ((gadgets (data ecFrag ecTrack)).compile C)).Q F2)
    (hX : ∀ l, Symp.support (X l) ⊆ (((gadgets (data ecFrag ecTrack)).compile^[d + 1]
      ((gadgets (data ecFrag ecTrack)).compile C)).frag.op l).support) :
    ∃ F₀ : (gadgets (data ecFrag ecTrack)).EncLoc C →
        Symp ((gadgets (data ecFrag ecTrack)).EncQ C) F2,
      (∀ x, Symp.support (F₀ x) ⊆ ((gadgets (data ecFrag ecTrack)).encOp C x).support) ∧
      (∀ r, ((gadgets (data ecFrag ecTrack)).compile^[d + 1]
          ((gadgets (data ecFrag ecTrack)).compile C)).frag.recLaw r ≠ 0 →
        (gadgets (data ecFrag ecTrack)).decN (d + 1) ((gadgets (data ecFrag ecTrack)).compile C)
          (r + ((gadgets (data ecFrag ecTrack)).compile^[d + 1]
            ((gadgets (data ecFrag ecTrack)).compile C)).frag.flip X) =
          (gadgets (data ecFrag ecTrack)).decN (d + 1) ((gadgets (data ecFrag ecTrack)).compile C)
            r + ((gadgets (data ecFrag ecTrack)).compile C).frag.flip F₀) ∧
      ∀ s : Gadgets.Site C,
        Gadgets.SiteAcc (gadgets (data ecFrag ecTrack)) selRules C (d + 1) s X ↔
          Gadgets.SiteAcc (gadgets (data ecFrag ecTrack)) selRules C 0 s F₀ :=
by
  have hprep : ∀ k, k.IsPrep → ∀ s f, ((gadgets (data ecFrag ecTrack)).gate k).recLaw s ≠ 0 →
      selRules.accRec k (s + f) = selRules.acc k f :=
    fun k hk s f hs => acc_add_of_recLaw_ne_zero k hk s f hs
  have hec0 := ecAccRec_add_flip ecAccFlip fun s f hs => ecAccFlip_add_of_recLaw_ne_zero s f hs
  have hec : ∀ s (φ : {e // selRules.sel e} → Symp (Fin 17 ⊕ Fin 136) F2),
      ((gadgets (data ecFrag ecTrack)).selAnc selRules.sel ecSel_anc).recLaw s ≠ 0 →
      (∀ a, Symp.support (φ a) ⊆ ((gadgets (data ecFrag ecTrack)).ec.op a.val).support) →
      selRules.ecAccRec (s + ((gadgets (data ecFrag ecTrack)).selAnc selRules.sel ecSel_anc).flip
        fun a => Symp.comap Sum.inr (φ a)) = selRules.ecAcc φ := by
    rw [selRules_ecAccRec, selRules_ecAcc]
    exact hec0
  exact certPE.exists_siteAcc_succ_iff selRules hC d hprep ecSel_anc ecSel_first hec X hX

/-- **The step from level `1` to level `0` of the `[[17, 1, 5]]` tower with repeat-until-success
ancillas at every level** (Gottesman, Theorem 14.6 with Sections 13.1 and 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9): with three attempts of every verified
ancilla, the level `1` model with the verification rules read on records reduces to the level `0`
model at the rate `92231275465 q ^ 3 = C(3 · 2737, 3) q ^ 3`. -/
theorem levelReduces_selLevel_one_zero {Out : Type} [Fintype Out] [DecidableEq Out]
    {I : Type*} [Fintype I] (C : Circ Out) (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 1 C)
      (Gadgets.selLevel (gadgets (data ecFrag ecTrack)) selRules 2 0 C) q
      (92231275465 * q ^ 3) := by
  have h := Gadgets.CertificatePE.levelReduces_selLevel_one_zero (Γ := certPE) (I := I)
    (acc ecFrag ecTrack) ecAccFlip le_rfl (three_le_card_prep ecFrag ecTrack)
    three_le_card_ecSel hC hq
  rwa [cast_choose_exRecBound_ecFrag] at h

end FTQCLean.Tower.D5
