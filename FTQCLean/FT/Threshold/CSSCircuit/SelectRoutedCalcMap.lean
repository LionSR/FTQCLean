/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalc
import FTQCLean.FT.ExRec.Hilbert.Memory.PadFrame

/-!
# Explicit Pauli frames along an embedding of qubits

The gadgets of a level of a tower act on the qubits of a few code blocks inside a large register
(Gottesman, Section 14.3.3). This file moves the explicit Pauli frames of
`FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalc` along an embedding `κ : Q ↪ Q'` of qubits, so
that the frames of a gadget can be computed on the qubits of the gadget alone.

A Pauli operator `v` of `Q'` is read on `Q` as `CSSTower.comapSP κ v`, and a Pauli operator `w` of
`Q` is placed back into `v` as `CSSTower.extSP κ w v` (the operator `w` on the image of `κ`, and
`v` elsewhere). The classical rules of a location moved along `κ` (`CSSTower.RLoc.map`) are those
of the location read on `Q`, the rest of `v` being untouched; its Kraus operators are those of the
location, placed on the image of `κ` (`DistillTower.liftM`).

## Main statements

* `CSSTower.pathPush_map`, `CSSTower.flipPath_map`, `CSSTower.pathBack_map`,
  `CSSTower.pathSgn_map`: **the classical rules of a list of locations moved along an embedding.**
* `CSSTower.pathK_map`: **its ideal operator is the ideal operator placed on the image.**
* `HilbertStrip.CMCircuit.RView.pad`: the view of the padded circuit
  (`HilbertStrip.CMCircuit.pad`), with `HilbertStrip.CMCircuit.RView.path_pad`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 6.4 and 14.3.3, Definition 14.1.
-/

open Finset Matrix

namespace CSSTower

open HilbertMB.Kit

section Rules

variable {Q Q' : Type} [DecidableEq Q] [DecidableEq Q'] (κ : Q ↪ Q')

/-- **A location moved along an embedding of qubits.** -/
def RLoc.map (i : RLoc Q) : RLoc Q' :=
  ⟨i.β, i.op.map κ κ.injective, i.sw.map (Prod.map κ κ)⟩

omit [DecidableEq Q] [DecidableEq Q'] in
/-- A Pauli operator of `Q'` read on the image of `κ`. -/
def comapSP (v : SP Q') : SP Q :=
  (v.1 ∘ κ, v.2 ∘ κ)

omit [DecidableEq Q] [DecidableEq Q'] in
/-- The Pauli operator `w` of `Q` on the image of `κ`, and `v` elsewhere. -/
noncomputable def extSP (w : SP Q) (v : SP Q') : SP Q' :=
  (Function.extend κ w.1 v.1, Function.extend κ w.2 v.2)

omit [DecidableEq Q] [DecidableEq Q'] in
@[simp]
theorem comapSP_extSP (w : SP Q) (v : SP Q') : comapSP κ (extSP κ w v) = w := by
  refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;>
    exact κ.injective.extend_apply _ _ a

omit [DecidableEq Q] [DecidableEq Q'] in
@[simp]
theorem extSP_extSP (w w' : SP Q) (v : SP Q') : extSP κ w' (extSP κ w v) = extSP κ w' v := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    by_cases hq : ∃ a, κ a = q
  all_goals first
    | (obtain ⟨a, rfl⟩ := hq; simp only [extSP, κ.injective.extend_apply])
    | simp only [extSP, Function.extend_apply' _ _ _ hq]

omit [DecidableEq Q] [DecidableEq Q'] in
@[simp]
theorem extSP_comapSP (v : SP Q') : extSP κ (comapSP κ v) v = v := by
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    by_cases hq : ∃ a, κ a = q
  all_goals first
    | (obtain ⟨a, rfl⟩ := hq; exact κ.injective.extend_apply _ _ a)
    | exact Function.extend_apply' _ _ _ hq

omit [DecidableEq Q] [DecidableEq Q'] in
/-- A bit vector equals its part on the image of `κ` extended by itself, pointwise. -/
theorem eq_extend_of_forall {x y : Q' → F2} {w : Q → F2}
    (hin : ∀ a, x (κ a) = w a) (hout : ∀ q, (∀ a, κ a ≠ q) → x q = y q) :
    x = Function.extend κ w y := by
  funext q
  by_cases hq : ∃ a, κ a = q
  · obtain ⟨a, rfl⟩ := hq
    rw [κ.injective.extend_apply, hin]
  · rw [Function.extend_apply' _ _ _ hq]
    exact hout q fun a ha => hq ⟨a, ha⟩

theorem swVec_map (sw : Option (Q × Q)) (x : Q' → F2) :
    swVec (sw.map (Prod.map κ κ)) x = Function.extend κ (swVec sw (x ∘ κ)) x := by
  refine eq_extend_of_forall κ (fun a => ?_) (fun q hq => ?_)
  · cases sw with
    | none => rfl
    | some p =>
      change x (Equiv.swap (κ p.1) (κ p.2) (κ a)) = x (κ (Equiv.swap p.1 p.2 a))
      rw [κ.injective.swap_apply]
  · cases sw with
    | none => rfl
    | some p =>
      change x (Equiv.swap (κ p.1) (κ p.2) q) = x q
      rw [Equiv.swap_apply_of_ne_of_ne (fun h => hq _ h.symm) (fun h => hq _ h.symm)]

theorem swSP_map (sw : Option (Q × Q)) (v : SP Q') :
    swSP (sw.map (Prod.map κ κ)) v = extSP κ (swSP sw (comapSP κ v)) v := by
  rw [swSP, swVec_map, swVec_map]
  rfl

theorem opX_map (β : Bool) (op : Op Q) (x : Q' → F2) :
    opX β (op.map κ κ.injective) x = Function.extend κ (opX β op (x ∘ κ)) x := by
  refine eq_extend_of_forall κ (fun a => ?_) (fun q hq => ?_)
  · cases op <;> cases β <;>
      simp [opX, Op.map, Function.update_apply, κ.injective.eq_iff]
  · have hq' : ∀ a, q ≠ κ a := fun a h => hq a h.symm
    cases op <;> cases β <;> simp [opX, Op.map, hq']

theorem opPush_map (β : Bool) (op : Op Q) (v : SP Q') :
    opPush β (op.map κ κ.injective) v = extSP κ (opPush β op (comapSP κ v)) v := by
  rw [opPush, opX_map, opX_map]
  rfl

omit [DecidableEq Q] [DecidableEq Q'] in
theorem opFlip_map (β : Bool) (op : Op Q) (v : SP Q') :
    opFlip β (op.map κ κ.injective) v = opFlip β op (comapSP κ v) := by
  cases op <;> rfl

omit [DecidableEq Q] [DecidableEq Q'] in
theorem opIsMeas_map (op : Op Q) :
    opIsMeas (op.map κ κ.injective) = opIsMeas op := by
  cases op <;> rfl

theorem clr_map (q : Q) (v : SP Q') : clr (κ q) v = extSP κ (clr q (comapSP κ v)) v := by
  have h : ∀ x : Q' → F2, Function.update x (κ q) 0 =
      Function.extend κ (Function.update (x ∘ κ) q 0) x := fun x =>
    eq_extend_of_forall κ (fun a => by simp [Function.update_apply, κ.injective.eq_iff])
      (fun p hp => by
        have hp' : p ≠ κ q := fun h => hp q h.symm
        simp [hp'])
  exact Prod.ext (h v.1) (h v.2)

theorem single_map (q : Q) (x : Q' → F2) :
    x + Pi.single (κ q) 1 = Function.extend κ (x ∘ κ + Pi.single q 1) x :=
  eq_extend_of_forall κ (fun a => by simp [Pi.single_apply, κ.injective.eq_iff])
    (fun p hp => by
      have hp' : p ≠ κ q := fun h => hp q h.symm
      simp [hp'])

theorem opBack_map (β s : Bool) (op : Op Q) (v : SP Q') :
    opBack β s (op.map κ κ.injective) v =
      (opBack β s op (comapSP κ v)).map fun w => extSP κ w v := by
  cases op with
  | prep q =>
    change (if obsBit β (κ q) v = 0 then some (clr (κ q) v) else none) =
      (if obsBit β q (comapSP κ v) = 0 then some (clr q (comapSP κ v)) else none).map _
    have hb : obsBit β (κ q) v = obsBit β q (comapSP κ v) := rfl
    rw [hb, clr_map]
    split_ifs <;> rfl
  | cnot a c h =>
    change some (opPush β ((Op.cnot a c h).map κ κ.injective) v) = _
    rw [opPush_map]
    rfl
  | meas q =>
    have hb : obsBit β (κ q) v = obsBit β q (comapSP κ v) := rfl
    have h1 : extSP κ ((comapSP κ v).1 + Pi.single q 1, (comapSP κ v).2) v =
        (v.1 + Pi.single (κ q) 1, v.2) :=
      have h0 := congrArg Prod.snd (extSP_comapSP κ v)
      Prod.ext (single_map κ q v.1).symm h0
    have h2 : extSP κ ((comapSP κ v).1, (comapSP κ v).2 + Pi.single q 1) v =
        (v.1, v.2 + Pi.single (κ q) 1) :=
      have h0 := congrArg Prod.fst (extSP_comapSP κ v)
      Prod.ext h0 (single_map κ q v.2).symm
    simp only [opBack, Op.map, hb]
    split_ifs <;> simp only [Option.map_some, Option.map_none, h1, h2, extSP_comapSP]
  | wait q =>
    exact congrArg some (extSP_comapSP κ v).symm

theorem RLoc.push_map (i : RLoc Q) (v : SP Q') :
    (i.map κ).push v = extSP κ (i.push (comapSP κ v)) v := by
  change opPush i.β (i.op.map κ κ.injective) (swSP (i.sw.map (Prod.map κ κ)) v) = _
  rw [swSP_map, opPush_map, comapSP_extSP, extSP_extSP]
  rfl

theorem RLoc.flip_map (i : RLoc Q) (v : SP Q') :
    (i.map κ).flip v = i.flip (comapSP κ v) := by
  change opFlip i.β (i.op.map κ κ.injective) (swSP (i.sw.map (Prod.map κ κ)) v) = _
  rw [swSP_map, opFlip_map, comapSP_extSP]
  rfl

omit [DecidableEq Q] [DecidableEq Q'] in
theorem RLoc.isMeas_map (i : RLoc Q) :
    (i.map κ).isMeas = i.isMeas :=
  opIsMeas_map κ i.op

theorem RLoc.back_map (i : RLoc Q) (s : Bool) (v : SP Q') :
    (i.map κ).back s v = (i.back s (comapSP κ v)).map fun w => extSP κ w v := by
  change (opBack i.β s (i.op.map κ κ.injective) v).map (swSP (i.sw.map (Prod.map κ κ))) = _
  rw [opBack_map, RLoc.back, Option.map_map, Option.map_map]
  congr 1
  funext w
  simp only [Function.comp_apply, swSP_map, comapSP_extSP, extSP_extSP]

/-- **The Pauli operator after a list of locations moved along an embedding** is computed on the
image of the embedding. -/
theorem pathPush_map (L : List (RLoc Q)) (v : SP Q') :
    pathPush (L.map (RLoc.map κ)) v = extSP κ (pathPush L (comapSP κ v)) v := by
  induction L generalizing v with
  | nil => exact (extSP_comapSP κ v).symm
  | cons i L ih =>
    rw [List.map_cons, pathPush, ih, RLoc.push_map, comapSP_extSP, extSP_extSP]
    rfl

/-- **The flips of the outcome bits of a list of locations moved along an embedding** are
computed on the image of the embedding. -/
theorem flipPath_map (L : List (RLoc Q × Bool)) (v : SP Q') :
    flipPath (L.map (Prod.map (RLoc.map κ) id)) v =
      (flipPath L (comapSP κ v)).map (Prod.map (RLoc.map κ) id) := by
  induction L generalizing v with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, flipPath, flipPath, List.map_cons]
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    rw [ih, RLoc.push_map, comapSP_extSP, RLoc.flip_map]
    rfl

/-- **The Pauli operator before a list of locations moved along an embedding** is computed on the
image of the embedding. -/
theorem pathBack_map (L : List (RLoc Q)) (ss : List Bool) (v : SP Q') :
    pathBack (L.map (RLoc.map κ)) ss v =
      (pathBack L ss (comapSP κ v)).map fun w => extSP κ w v := by
  induction L generalizing ss v with
  | nil => exact congrArg some (extSP_comapSP κ v).symm
  | cons i L ih =>
    rw [List.map_cons, pathBack, pathBack, ih, Option.bind_map, Option.map_bind]
    congr 1
    funext u
    simp only [Function.comp_apply, RLoc.back_map, comapSP_extSP, extSP_extSP]

omit [DecidableEq Q] [DecidableEq Q'] in
/-- The sign bit of a list of locations moved along an embedding is unchanged. -/
theorem pathSgn_map (L : List (RLoc Q × Bool)) (ss : List Bool) :
    pathSgn (L.map (Prod.map (RLoc.map κ) id)) ss = pathSgn L ss := by
  induction L generalizing ss with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, pathSgn, pathSgn, ih]
    simp only [Prod.map_fst, Prod.map_snd, id_eq, RLoc.isMeas_map]

end Rules

section Kraus

variable {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] (κ : Q ↪ Q')

/-- An exchange of two qubits placed on the image of `κ` is the exchange of their images. -/
theorem liftM_swap (a b : Q) :
    DistillTower.liftM κ (Clifford.swap a b) = Clifford.swap (κ a) (κ b) := by
  ext σ τ
  simp only [DistillTower.liftM, Matrix.of_apply, Clifford.swap]
  have key : (F2.EqOffRange κ σ τ ∧ σ ∘ κ = (τ ∘ κ) ∘ Equiv.swap a b) ↔
      σ = τ ∘ Equiv.swap (κ a) (κ b) := by
    constructor
    · rintro ⟨h1, h2⟩
      funext q
      by_cases hq : ∃ c, κ c = q
      · obtain ⟨c, rfl⟩ := hq
        rw [Function.comp_apply, κ.injective.swap_apply]
        exact congrFun h2 c
      · have hq' : ∀ c, κ c ≠ q := fun c hc => hq ⟨c, hc⟩
        rw [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h => hq' _ h.symm) (fun h => hq' _ h.symm)]
        exact h1 q hq'
    · rintro rfl
      refine ⟨fun q hq => ?_, funext fun c => ?_⟩
      · rw [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (fun h => hq _ h.symm) (fun h => hq _ h.symm)]
      · simp only [Function.comp_apply, κ.injective.swap_apply]
  by_cases h : σ = τ ∘ Equiv.swap (κ a) (κ b)
  · rw [ite_eq_left h, ite_eq_left (key.2 h).1, ite_eq_left (key.2 h).2]
  · rw [ite_eq_right h]
    by_cases h1 : F2.EqOffRange κ σ τ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (key.1 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

theorem swMat_map (sw : Option (Q × Q)) :
    swMat (sw.map (Prod.map κ κ)) = DistillTower.liftM κ (swMat sw) := by
  cases sw with
  | none => exact (DistillTower.liftM_one κ.injective).symm
  | some p => exact (liftM_swap κ p.1 p.2).symm

/-- **The Kraus operators of a location moved along an embedding** are those of the location,
placed on the image. -/
theorem RLoc.kraus_map (i : RLoc Q) (b : Bool) :
    (i.map κ).kraus b = DistillTower.liftM κ (i.kraus b) := by
  change baseKraus i.β (i.op.map κ κ.injective) b * swMat (i.sw.map (Prod.map κ κ)) =
    DistillTower.liftM κ (baseKraus i.β i.op b * swMat i.sw)
  rw [DistillTower.liftM_mul κ.injective, HilbertMB.Kit.liftM_baseKraus κ.injective, swMat_map]

/-- **The ideal operator of a list of locations moved along an embedding** is the ideal operator,
placed on the image. -/
theorem pathK_map (L : List (RLoc Q × Bool)) :
    pathK (L.map (Prod.map (RLoc.map κ) id)) = DistillTower.liftM κ (pathK L) := by
  induction L with
  | nil => exact (DistillTower.liftM_one κ.injective).symm
  | cons i L ih =>
    rw [List.map_cons, pathK_cons, pathK_cons, ih, DistillTower.liftM_mul κ.injective]
    simp only [Prod.map_fst, Prod.map_snd, id_eq, RLoc.kraus_map]

/-- A Pauli operator placed on the image of `κ`. -/
theorem liftM_spMat (w : SP Q) : DistillTower.liftM κ (spMat w) = spMat (extSP κ w 0) :=
  DistillTower.liftM_pmat κ.injective w.1 w.2

end Kraus

end CSSTower

namespace HilbertStrip.Pad

variable {B B₂ : Type} [Fintype B] [DecidableEq B] [Fintype B₂] [DecidableEq B₂] (ι : B ↪ B₂)

omit [DecidableEq B] in
/-- The operator placed on the image of `ι` of the padding is `DistillTower.liftM`. -/
theorem op_eq_liftM (A : Matrix (B → F2) (B → F2) ℂ) : op ι A = DistillTower.liftM ι A := by
  ext σ τ
  rw [op_apply, DistillTower.liftM, Matrix.of_apply, Matrix.one_apply]
  have key : ((fun p : Sys ι => σ p.val) = fun p => τ p.val) ↔ F2.EqOffRange ι σ τ :=
    ⟨fun h b hb => congrFun h ⟨b, hb⟩, fun h => funext fun p => h p.val p.property⟩
  by_cases h : F2.EqOffRange ι σ τ
  · rw [ite_eq_left (key.2 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right fun h' => h (key.1 h'), ite_eq_right h, mul_zero]

end HilbertStrip.Pad

namespace HilbertStrip.CMCircuit

open CSSTower

variable {n : ℕ} {B B₂ M Out : Type} [Fintype B] [DecidableEq B] [Fintype B₂] [DecidableEq B₂]
  (ι : B ↪ B₂) {C : CMCircuit n (B → F2) M Out} (V : C.RView)

namespace RView

/-- **The view of the padded circuit**: the locations moved along `ι`. -/
noncomputable def pad : (C.pad ι).RView where
  loc j m := (V.loc j m).map ι
  bit := V.bit
  gate_eq j m o := by
    change Pad.op ι (C.gate j m o) = _
    rw [V.gate_eq, RLoc.kraus_map, Pad.op_eq_liftM]

/-- The locations of a list in the padded circuit are those of `C`, moved along `ι`. -/
theorem path_pad : ∀ (l : List (Fin (n + 2))) (m : M) (o q : (C.pad ι).OPath l),
    (V.pad ι).path l m o q =
      (V.path l m (C.opathPad ι l o) (C.opathPad ι l q)).map (Prod.map (RLoc.map ι) id)
  | [], _, _, _ => rfl
  | x :: l, m, o, q => by
    change ((V.loc x m).map ι, V.bit x q.1) :: (V.pad ι).path l (C.upd x m o.1) o.2 q.2 =
      ((V.loc x m).map ι, V.bit x q.1) ::
        (V.path l (C.upd x m o.1) (C.opathPad ι l o.2) (C.opathPad ι l q.2)).map _
    rw [path_pad l]

end RView

end HilbertStrip.CMCircuit
