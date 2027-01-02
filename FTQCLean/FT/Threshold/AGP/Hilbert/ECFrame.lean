/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECLocality
import FTQCLean.FT.Threshold.CSSCircuit.RoutedFrameStore

/-!
# The EC gadget with attempts in its Pauli frames

The Pauli frame moved through a list of locations (`CSSTower.frPath`, Sections 10.1.3 and
12.5.2) agrees with the Pauli operator moved through it (`CSSTower.pathPush`) on every qubit that
no location measures, when no location touches a qubit after its measurement, and holds on a
measured qubit the bit its measurement stores: the outcome bit flipped by the frame before it.

For the EC gadget with attempts placed on a padded Steane block (`AGP.Compile.ecLoc`, Section
14.5.2), this reads the frame after the gadget on its data qubits and on its slots. When the
frame after the gadget is the frame moved through it, with the data qubits corrected by the
Steane decoder on the bits stored by the slot measurements (Section 5.1), the operator of a
branch of the gadget with at most one fault, read in its two frames, satisfies the ECRP and the
ECCP of Definitions 10.17 and 10.18 with `t = 1`.

## Main statements

* `CSSTower.frPath_apply`: the frame on a qubit that no location measures.
* `CSSTower.frPath_stored`: the frame on a measured qubit.
* `HilbertMB.MemTower.ecFrame_isECb_zero`, `HilbertMB.MemTower.ecFrame_isECb_one`: **the EC
  gadget in its Pauli frames, with no fault and with one fault**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 5.1, 6.4, 10.1.3, 12.5.2, 14.5.2, Definitions 10.17, 10.18.
-/

open Matrix

namespace CSSTower

section Frames

variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
theorem sp_add_add_self (u x : SP Q) : u + (x + u) = x :=
  Prod.ext (by rw [Prod.fst_add, Prod.fst_add, add_comm x.1, ← add_assoc, F2.vec_add_self,
    zero_add]) (by rw [Prod.snd_add, Prod.snd_add, add_comm x.2, ← add_assoc, F2.vec_add_self,
    zero_add])

theorem measStore_of_measQ_none {i : RLoc Q} (h : i.measQ = none) (c : Bool) (u : SP Q) :
    measStore i c u = u := by
  unfold measStore
  unfold RLoc.measQ at h
  split
  · next q hq => rw [hq] at h; cases h
  · rfl

theorem measStore_add_zero_off {i : RLoc Q} {q₀ : Q} (h : i.measQ = some q₀) (c : Bool) (u : SP Q)
    (p : Q) (hp : decide (p = q₀) = false) :
    (measStore i c u + u).1 p = 0 ∧ (measStore i c u + u).2 p = 0 := by
  have hp' : p ≠ q₀ := by simpa using hp
  unfold measStore
  unfold RLoc.measQ at h
  split
  · next q hq =>
    rw [hq] at h
    cases h
    split <;> simp [Function.update_of_ne hp', F2.add_self]
  · simp [F2.add_self]

/-- **The frame after a list of locations on a qubit not measured there** is the Pauli operator
moved through it, when no location touches a qubit after its measurement. -/
theorem frPath_apply : ∀ (L : List (RLoc Q × Bool)), deadOK (L.map Prod.fst) = true →
    ∀ (v : SP Q) (q : Q), (∀ i ∈ L, i.1.measQ ≠ some q) →
      (frPath L v).1 q = (pathPush (L.map Prod.fst) v).1 q ∧
        (frPath L v).2 q = (pathPush (L.map Prod.fst) v).2 q
  | [], _, _, _, _ => ⟨rfl, rfl⟩
  | (i, b) :: L, hL, v, q, hq => by
    rw [List.map_cons, deadOK, Bool.and_eq_true] at hL
    rw [frPath, List.map_cons, pathPush, frLoc]
    have hq' : ∀ j ∈ L, j.1.measQ ≠ some q := fun j hj => hq j (List.mem_cons_of_mem _ hj)
    cases hm : i.measQ with
    | none =>
      rw [measStore_of_measQ_none hm]
      exact frPath_apply L hL.2 _ q hq'
    | some q₀ =>
      rw [hm] at hL
      have hne : q ≠ q₀ := fun h => hq (i, b) (List.mem_cons_self ..) (by rw [hm, h])
      set u := i.push v
      set x := measStore i (xor b (i.flip v)) u
      have hd := measStore_add_zero_off hm (xor b (i.flip v)) u
      have e : x = u + (x + u) := (sp_add_add_self u x).symm
      obtain ⟨h1, h2⟩ := frPath_apply L hL.2 x q hq'
      rw [h1, h2, e, pathPush_add_of_avoids hd _ hL.1]
      have h0 := hd q (by simpa using hne)
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] at h0 ⊢
      exact ⟨by rw [h0.1, add_zero], by rw [h0.2, add_zero]⟩

/-- The frame after a location moved through a list of later locations flips the same outcomes
as the Pauli operator moved alone. -/
theorem flips_frLoc (i : RLoc Q) (b : Bool) (v : SP Q) (L : List (RLoc Q))
    (hL : (match i.measQ with
      | some q => L.all (RLoc.avoids fun p => decide (p = q))
      | none => true) = true) :
    flips L (frLoc i b v) = flips L (i.push v) := by
  rw [frLoc]
  cases hm : i.measQ with
  | none => rw [measStore_of_measQ_none hm]
  | some q₀ =>
    rw [hm] at hL
    have hd := measStore_add_zero_off hm (xor b (i.flip v)) (i.push v)
    rw [← sp_add_add_self (i.push v) (measStore i (xor b (i.flip v)) (i.push v)),
      flips_add_of_avoids hd L hL]

/-- **The frame on a measured qubit after the list of locations** is the bit stored by the
measurement: its outcome plus the flip by the frame before it, in the part of the frame the
measurement does not read. -/
theorem frPath_stored : ∀ (L : List (RLoc Q × Bool)), deadOK (L.map Prod.fst) = true →
    ∀ (v : SP Q) (k : ℕ) (i : RLoc Q) (b : Bool), L[k]? = some (i, b) → ∀ q : Q,
      i.measQ = some q →
      (bif i.β then (frPath L v).1 q else (frPath L v).2 q) =
        F2.ofBool (xor b ((flips (L.map Prod.fst) v).getD k false))
  | [], _, _, _, _, _, h, _, _ => by cases h
  | (i, b) :: L, hL, v, 0, i', b', h, q, hm => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.map_cons, deadOK, Bool.and_eq_true, hm] at hL
    have hnm : ∀ j ∈ L, j.1.measQ ≠ some q := fun j hj =>
      RLoc.measQ_ne_of_avoids (List.all_eq_true.1 hL.1 j.1 (List.mem_map_of_mem hj))
    obtain ⟨h1, h2⟩ := frPath_apply L hL.2 (frLoc i b v) q hnm
    obtain ⟨h3, h4⟩ := pathPush_apply_of_avoids (V := fun p => decide (p = q))
      (decide_eq_true rfl) _ hL.1 (frLoc i b v)
    rw [frPath, List.map_cons, flips, List.getD_cons_zero, h1, h2, h3, h4, frLoc, measStore]
    unfold RLoc.measQ at hm
    split at hm
    · next q' hq =>
      cases hm
      simp only [hq]
      cases i.β <;> simp
    · cases hm
  | (i', b') :: L, hL, v, k + 1, i, b, h, q, hm => by
    rw [List.getElem?_cons_succ] at h
    rw [List.map_cons, deadOK, Bool.and_eq_true] at hL
    rw [frPath, frPath_stored L hL.2 (frLoc i' b' v) k i b h q hm, List.map_cons, flips,
      List.getD_cons_succ, flips_frLoc i' b' v _ hL.1]

end Frames

end CSSTower

namespace HilbertMB.MemTower

open CSSTower Hamming743 Stab AGP.Compile

variable {X : Type} [Fintype X] [DecidableEq X] {κ : Fin 105 ↪ Fin 7 ⊕ X}

variable (h : IsDataEmb κ) {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3)
  {P : List (RLoc (Fin 7 ⊕ X) × Bool)} (hP : P.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ))

omit [Fintype X] in
include ha₀ haP hP in
theorem deadOK_path : deadOK (P.map Prod.fst) = true := by
  rw [hP, deadOK_map, deadOK_ecLoc z a₀ ha₀ aP haP]

omit [Fintype X] in
include h ha₀ haP hP in
/-- The frame after the gadget on a data qubit is the frame before it moved through it. -/
theorem frPath_data (win : SP (Fin 7 ⊕ X)) (j : Fin 7) :
    (frPath P win).1 (Sum.inl j) = (pathPush (P.map Prod.fst) win).1 (Sum.inl j) ∧
      (frPath P win).2 (Sum.inl j) = (pathPush (P.map Prod.fst) win).2 (Sum.inl j) := by
  refine frPath_apply P (deadOK_path ha₀ haP hP) win _ fun i hi hm => ?_
  have hi' : i.1 ∈ (ecLoc z a₀ aP).map (RLoc.map κ) := hP ▸ List.mem_map_of_mem hi
  obtain ⟨loc, hl, he⟩ := List.mem_map.1 hi'
  rw [← he, RLoc.measQ_map] at hm
  obtain ⟨q, hq, hκ⟩ := Option.map_eq_some_iff.1 hm
  exact h.pad q (measQ_ecLoc hl hq) j hκ

omit [Fintype X] in
include ha₀ haP hP in
/-- **The frame after the gadget on a slot qubit is the bit stored by its measurement**: the
outcome plus the flip by the frame before the gadget (Section 12.5.2). -/
theorem frPath_slot (win : SP (Fin 7 ⊕ X)) (zs : Bool) (i : Fin 7) :
    sideOf (!zs) (frPath P win) (κ (slotQ zs i)) =
      F2.ofBool ((measBits (flipPath P win)).getD (sBase zs + i) false) := by
  obtain ⟨loc, hl, hβ, hm⟩ := slot_ecLoc z a₀ aP zs i
  have hPk : (P.map Prod.fst)[sBase zs + i]? = some (loc.map κ) := by
    rw [hP, List.getElem?_map, hl]
    rfl
  rw [List.getElem?_map] at hPk
  obtain ⟨⟨i', b⟩, hPk', he⟩ := Option.map_eq_some_iff.1 hPk
  simp only at he
  subst he
  have hm' : (loc.map κ).measQ = some (κ (slotQ zs i)) := by rw [RLoc.measQ_map, hm]; rfl
  have hst := frPath_stored P (deadOK_path ha₀ haP hP) win _ _ b hPk' _ hm'
  rw [getD_measBits_flipPath_of hPk' (CSSTower.RLoc.isMeas_of_measQ hm'), ← hst]
  change _ = (bif loc.β then _ else _)
  rw [hβ]
  cases zs <;> rfl

include h ha₀ haP hP in
/-- **The EC gadget read in its Pauli frames, without faults** (Definitions 10.17 and 10.18,
the frames of Section 12.5.2): when the frame after the gadget is the frame moved through it, the
data qubits corrected by the decoder on the bits stored by the slot measurements, the operator
of the gadget in its two frames satisfies the ECRP and the ECCP with no fault. -/
theorem ecFrame_isECb_zero (win wout : SP (Fin 7 ⊕ X))
    (hout : ∀ (zs : Bool) (j : Fin 7), sideOf zs wout (Sum.inl j) =
      sideOf zs (frPath P win) (Sum.inl j) + F2.ofBool (corr (syn fun i =>
        decide (sideOf (!zs) (frPath P win) (κ (slotQ zs i)) = 1)) (Fin.rev j)))
    (c : ℂ) : (sCodeF.padded X).IsECb 1 (spMat wout * (c • pathK P) * (spMat win)ᴴ) 0 := by
  have e0 : c • pathK P = c • (spMat (0 : SP (Fin 7 ⊕ X)) * pathK P) := by
    rw [show spMat (0 : SP (Fin 7 ⊕ X)) = 1 from pmat_zero_zero, Matrix.one_mul]
  obtain ⟨c', hc'⟩ := exists_frame_conj wout win 0 P c
  rw [e0, hc', ← Matrix.smul_mul]
  refine ecLoc_isECb_zero h ha₀ haP (flipPath P win) (by rw [map_fst_flipPath, hP]) _ c'
    fun zs => ?_
  rw [hamLeader_synM]
  funext j
  have hj := hout zs j
  have hd := frPath_data h ha₀ haP hP win j
  simp only [frPath_slot ha₀ haP hP win zs, decide_ofBool_eq_one] at hj
  have e1 : sideOf zs ((dataPart X (⟨wout.1 + (0 : SP (Fin 7 ⊕ X)).1 +
      (pathPush (P.map Prod.fst) win).1, wout.2 + (0 : SP (Fin 7 ⊕ X)).2 +
      (pathPush (P.map Prod.fst) win).2, 0⟩ : Pauli (Fin 7 ⊕ X))).x, (dataPart X (⟨wout.1 +
      (0 : SP (Fin 7 ⊕ X)).1 + (pathPush (P.map Prod.fst) win).1, wout.2 +
      (0 : SP (Fin 7 ⊕ X)).2 + (pathPush (P.map Prod.fst) win).2, 0⟩ : Pauli (Fin 7 ⊕ X))).z) j =
      sideOf zs wout (Sum.inl j) + sideOf zs (frPath P win) (Sum.inl j) := by
    cases zs <;> simp [sideOf, dataPart, hd.1, hd.2]
  have e2 : ∀ a b : F2, a + b + a = b := by decide
  rw [e1, hj, e2]

include h ha₀ haP in
/-- **The EC gadget read in its Pauli frames, with one fault** (Definitions 10.17 and 10.18 at
`t = 1`, the frames of Section 12.5.2, the attempts of Section 14.5.2). The branch has the outcome
bits of `L₁ ++ (i, b₀) :: L₂`, the fault at `i`, the Pauli operator `v` on the qubits of a fault
there left after it and the bit `b` in place of `b₀`; the chosen attempts are the first accepted
ones of the recorded verifier words. When the frame after the gadget is the frame moved through
it, the data qubits corrected by the decoder on the stored bits of the slot measurements, the
operator of the branch in its two frames satisfies the ECRP and the ECCP with one fault. -/
theorem ecFrame_isECb_one (L₁ L₂ : List (RLoc (Fin 7 ⊕ X) × Bool)) (i : RLoc (Fin 7 ⊕ X))
    (b₀ b : Bool) (hP : (L₁ ++ (i, b₀) :: L₂).map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ))
    (hsel : ∀ zs : Bool, (bif zs then aP else a₀) = selW fun a => accW fun t =>
      (measBits (L₁ ++ (i, b₀) :: L₂)).getD (vBase zs + a + 3 * t) false)
    (loc : RLoc (Fin 105)) (hloc : (ecLoc z a₀ aP)[L₁.length]? = some loc) (v : SP (Fin 7 ⊕ X))
    (hv : ∀ q, (∀ a : Fin 105, (a : ℕ) ∈ faultQ L₁.length loc → κ a ≠ q) → v.1 q = 0 ∧ v.2 q = 0)
    (win wout : SP (Fin 7 ⊕ X))
    (hout : ∀ (zs : Bool) (j : Fin 7), sideOf zs wout (Sum.inl j) =
      sideOf zs (frPath (L₁ ++ (i, b₀) :: L₂) win) (Sum.inl j) + F2.ofBool (corr (syn fun q =>
        decide (sideOf (!zs) (frPath (L₁ ++ (i, b₀) :: L₂) win) (κ (slotQ zs q)) = 1)) (Fin.rev j)))
    (c : ℂ) : (sCodeF.padded X).IsECb 1 (spMat wout * (c • (spMat (pathPush (L₂.map Prod.fst) v) *
      pathK (L₁ ++ (i, b) :: flipPath L₂ v))) * (spMat win)ᴴ) 1 := by
  set P := L₁ ++ (i, b₀) :: L₂ with hPdef
  set L' := L₁ ++ (i, b) :: flipPath L₂ v with hL'def
  set p := L₁.length with hpdef
  have hL' : L'.map Prod.fst = P.map Prod.fst := by
    simp only [hL'def, hPdef, List.map_append, List.map_cons, map_fst_flipPath]
  have hL'' : (flipPath L' win).map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ) := by
    rw [map_fst_flipPath, hL', hP]
  obtain ⟨hp, hlp⟩ := List.getElem?_eq_some_iff.1 hloc
  obtain ⟨c', hc'⟩ := exists_frame_conj wout win (pathPush (L₂.map Prod.fst) v) L' c
  rw [hc', ← Matrix.smul_mul]
  by_cases hK : pathK (flipPath L' win) = 0
  · rw [hK, Matrix.mul_zero]
    exact isECb_zero_mat
  have hL₂ : L₂.map Prod.fst = ((ecLoc z a₀ aP).drop (p + 1)).map (RLoc.map κ) := by
    have e := congrArg (List.drop (p + 1)) hP
    simp only [← List.map_drop] at e
    have hd : P.drop (p + 1) = L₂ := by
      rw [hPdef, hpdef, show L₁.length + 1 = (L₁ ++ [(i, b₀)]).length by simp,
        show L₁ ++ (i, b₀) :: L₂ = (L₁ ++ [(i, b₀)]) ++ L₂ by simp, List.drop_left]
    rw [← e, hd]
  set vl := comapSP κ v with hvl
  have hv' : ∀ q : Fin 105, (q : ℕ) ∉ faultQ p (ecLoc z a₀ aP)[p] → vl.1 q = 0 ∧ vl.2 q = 0 :=
    fun q hq => hv (κ q) fun a ha he => hq (by rw [hlp, ← κ.injective he]; exact ha)
  have he : pathPush (L₂.map Prod.fst) v =
      extSP κ (pathPush ((ecLoc z a₀ aP).drop (p + 1)) vl) v := by
    rw [hL₂, pathPush_map]
  set M := faultFlips (ecLoc z a₀ aP) p vl (xor b b₀) with hM
  have hmeas : measAt (P.map Prod.fst) = measAt (ecLoc z a₀ aP) := by rw [hP, measAt_map]
  have hflW : flips (ecLoc z a₀ aP) (comapSP κ win) = flips (P.map Prod.fst) win := by
    rw [hP, flips_map]
  have hbits : ∀ k, (L'.map Prod.snd).getD k false = xor ((P.map Prod.snd).getD k false) (M k) := by
    intro k
    rw [hL'def, hPdef, getD_snd_fault L₁ L₂ i b₀ b v k, hM, faultFlips, hL₂, flips_map]
  have R1 : ∀ k, measAt (ecLoc z a₀ aP) k = true → (measBits (flipPath P win)).getD k false =
      xor ((measBits (flipPath L' win)).getD k false) (M k) := by
    intro k hk
    rw [getD_measBits_flipPath, getD_measBits_flipPath, getD_measBits, getD_measBits, hL', hbits,
      hmeas, hk]
    cases (P.map Prod.snd).getD k false <;> cases M k <;>
      cases (flips (P.map Prod.fst) win).getD k false <;> rfl
  have R2 : ∀ k, measAt (ecLoc z a₀ aP) k = true → (measBits P).getD k false =
      xor (xor ((measBits (flipPath L' win)).getD k false)
        ((flips (ecLoc z a₀ aP) (comapSP κ win)).getD k false)) (M k) := by
    intro k hk
    rw [getD_measBits_flipPath, getD_measBits, getD_measBits, hL', hbits, hmeas, hk, hflW]
    cases (P.map Prod.snd).getD k false <;> cases M k <;>
      cases (flips (P.map Prod.fst) win).getD k false <;> rfl
  have hsel' : ∀ zs : Bool, (bif zs then aP else a₀) = selW fun a => accW fun t =>
      M (vBase zs + a + 3 * t) := by
    intro zs
    rw [hsel zs, ← selW_recorded ha₀ haP (flipPath L' win) hL'' hK (comapSP κ win) M zs]
    apply selW_congr <;>
    · congr 1
      funext t
      exact R2 _ ((measAt_ecLoc z a₀ aP).1 zs _ (by norm_num) t t.isLt)
  refine ecLoc_isECb_one h ha₀ haP hp (flipPath L' win) hL'' vl hv' (xor b b₀) hsel' _ c'
    fun zs => ?_
  rw [← synM_congr (M := fun k => (measBits (flipPath P win)).getD k false) fun j hj =>
      R1 _ (by have := (measAt_ecLoc z a₀ aP).2 zs (6 - j) (by omega)
               rwa [show sBase zs + 6 - (6 - j) = sBase zs + j by omega] at this),
    hamLeader_synM]
  funext j
  have hj := hout zs j
  have hd := frPath_data h ha₀ haP hP win j
  simp only [frPath_slot ha₀ haP hP win zs, decide_ofBool_eq_one] at hj
  have hκ : κ (dataQ j) = Sum.inl j := by
    rw [h.data (dataQ j) (by simp [dataQ]; omega)]
    congr 1
    ext
    simp [dataQ]
    omega
  have hds : sideOf zs (frPath P win) (Sum.inl j) =
      sideOf zs (pathPush (P.map Prod.fst) win) (Sum.inl j) := by
    cases zs
    · exact hd.1
    · exact hd.2
  have e2 : sideOf zs (pathPush (L₂.map Prod.fst) v) (Sum.inl j) =
      dataS zs (pathPush ((ecLoc z a₀ aP).drop (p + 1)) vl) j := by
    rw [he, ← hκ]
    cases zs <;> simp [sideOf, AGP.Compile.dataS, extSP, κ.injective.extend_apply]
  have e1 : ∀ x y w : SP (Fin 7 ⊕ X), sideOf zs ((dataPart X
      (⟨x.1 + y.1 + w.1, x.2 + y.2 + w.2, 0⟩ : Pauli (Fin 7 ⊕ X))).x, (dataPart X
      (⟨x.1 + y.1 + w.1, x.2 + y.2 + w.2, 0⟩ : Pauli (Fin 7 ⊕ X))).z) j =
        sideOf zs x (Sum.inl j) + sideOf zs y (Sum.inl j) +
        sideOf zs w (Sum.inl j) := fun x y w => by
    cases zs <;> simp [sideOf, dataPart]
  have e3 : ∀ a c d : F2, a + c + d + a = c + d := by decide
  rw [hL', e1, e2, hj, hds, e3]
  rfl

end HilbertMB.MemTower
