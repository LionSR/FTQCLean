/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECBlock

/-!
# Locality of Pauli operators along lists of locations

A Pauli operator on qubits that a list of locations does not touch passes it unchanged and flips
none of its outcomes, and the Pauli operator on a qubit that no location touches is unchanged
(Section 6.4). A list of locations in which no location touches a qubit after its measurement
(`CSSTower.deadOK`) keeps the bit a measurement stores there, which is what the Pauli frames of
Section 12.5.2 read. For the EC gadget with attempts `AGP.Compile.ecLoc` (Section 14.5.2): no
location touches a qubit after its measurement, the data qubits are not measured, and the slot
qubits are measured at the local locations `328 + j` (basis `X`) and `335 + j` (basis `Z`). The
leader of the syndrome read off a slot is the correction of the Steane decoder of Section 5.1,
and a branch read in two Pauli frames is one Pauli operator after the ideal operator with the
outcome bits flipped by the frame before it.

## Main statements

* `CSSTower.pathPush_add_of_avoids`, `CSSTower.flips_add_of_avoids`: a Pauli operator on qubits
  a list of locations does not touch.
* `CSSTower.deadOK_map`: moving the locations along an embedding keeps `deadOK`.
* `CSSTower.exists_frame_conj`: a branch read in two Pauli frames.
* `AGP.Compile.deadOK_ecLoc`, `AGP.Compile.slot_ecLoc`, `AGP.Compile.measQ_ecLoc`: the
  measurements of the EC gadget.
* `HilbertMB.MemTower.hamLeader_synM`: the leader of the syndrome of a slot.
-/

open Finset Matrix

namespace CSSTower

section Local

variable {Q : Type} [DecidableEq Q]

theorem swVec_apply_of_notMem {sw : Option (Q × Q)} {q : Q} (hq : q ∉ swList sw) (x : Q → F2) :
    swVec sw x q = x q := by
  cases sw with
  | none => rfl
  | some p =>
    simp only [swList, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    simp [swVec, Equiv.swap_apply_of_ne_of_ne hq.1 hq.2]

theorem opX_apply_of_notMem {β : Bool} {op : Op Q} {q : Q} (hq : q ∉ op.supp) (x : Q → F2) :
    opX β op x q = x q := by
  cases op with
  | prep a =>
    simp only [Op.supp, List.mem_singleton] at hq
    simp [opX, hq]
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    cases β <;> simp [opX, hq.1, hq.2]
  | meas a => cases β <;> rfl
  | wait a => cases β <;> rfl

/-- **A location leaves the Pauli operator on a qubit it does not touch.** -/
theorem RLoc.push_apply_of_avoids {V : Q → Bool} {i : RLoc Q} (hi : i.avoids V = true) {q : Q}
    (hq : V q = true) (v : SP Q) : (i.push v).1 q = v.1 q ∧ (i.push v).2 q = v.2 q := by
  simp only [RLoc.avoids, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
  have hn : q ∉ i.op.supp ++ swList i.sw := fun h => by
    have := hi q h
    rw [hq] at this
    exact Bool.false_ne_true this.symm
  rw [List.mem_append, not_or] at hn
  refine ⟨?_, ?_⟩ <;>
  · simp only [RLoc.push, opPush, swSP]
    rw [opX_apply_of_notMem hn.1, swVec_apply_of_notMem hn.2]

theorem RLoc.swSP_of_zero_off {V : Q → Bool} {i : RLoc Q} (hi : i.avoids V = true) {d : SP Q}
    (hd : ∀ q, V q = false → d.1 q = 0 ∧ d.2 q = 0) : swSP i.sw d = d := by
  simp only [RLoc.avoids, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
  cases hsw : i.sw with
  | none => rfl
  | some p =>
    rw [hsw] at hi
    have h1 := hd _ (hi p.1 (List.mem_append_right _ (by simp [swList])))
    have h2 := hd _ (hi p.2 (List.mem_append_right _ (by simp [swList])))
    exact Prod.ext (swVec_some_of_eq (h1.1.trans h2.1.symm))
      (swVec_some_of_eq (h1.2.trans h2.2.symm))

/-- **A location passes a Pauli operator on qubits it does not touch.** -/
theorem RLoc.push_of_zero_off {V : Q → Bool} {i : RLoc Q} (hi : i.avoids V = true) {d : SP Q}
    (hd : ∀ q, V q = false → d.1 q = 0 ∧ d.2 q = 0) : i.push d = d := by
  have hsw := RLoc.swSP_of_zero_off hi hd
  obtain ⟨β, op, sw⟩ := i
  simp only [RLoc.avoids, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
  have hop : ∀ q ∈ op.supp, d.1 q = 0 ∧ d.2 q = 0 := fun q hq =>
    hd q (hi q (List.mem_append_left _ hq))
  simp only [RLoc.push] at hsw ⊢
  rw [hsw]
  cases op with
  | prep q =>
    obtain ⟨h1, h2⟩ := hop q (by simp [Op.supp])
    exact Prod.ext (Function.update_eq_self_iff.2 h1.symm) (Function.update_eq_self_iff.2 h2.symm)
  | cnot a c h =>
    obtain ⟨ha1, ha2⟩ := hop a (by simp [Op.supp])
    obtain ⟨hc1, hc2⟩ := hop c (by simp [Op.supp])
    refine Prod.ext ?_ ?_ <;> cases β <;> simp [opPush, opX, ha1, ha2, hc1, hc2]
  | meas q => cases β <;> rfl
  | wait q => cases β <;> rfl

/-- **A Pauli operator on qubits a location does not touch flips none of its outcomes.** -/
theorem RLoc.flip_of_zero_off {V : Q → Bool} {i : RLoc Q} (hi : i.avoids V = true) {d : SP Q}
    (hd : ∀ q, V q = false → d.1 q = 0 ∧ d.2 q = 0) : i.flip d = false := by
  have hsw := RLoc.swSP_of_zero_off hi hd
  obtain ⟨β, op, sw⟩ := i
  simp only [RLoc.avoids, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
  have hop : ∀ q ∈ op.supp, d.1 q = 0 ∧ d.2 q = 0 := fun q hq =>
    hd q (hi q (List.mem_append_left _ hq))
  simp only [RLoc.flip] at hsw ⊢
  rw [hsw]
  cases op with
  | prep q =>
    obtain ⟨h1, h2⟩ := hop q (by simp [Op.supp])
    cases β <;> simp [opFlip, obsBit, h1, h2]
  | cnot a c h => rfl
  | meas q =>
    obtain ⟨h1, h2⟩ := hop q (by simp [Op.supp])
    cases β <;> simp [opFlip, obsBit, h1, h2]
  | wait q => rfl

theorem RLoc.push_add (i : RLoc Q) (u d : SP Q) : i.push (u + d) = i.push u + i.push d := by
  simp only [RLoc.push]
  rw [swSP_add, opPush_add]

theorem decide_add_eq_one (a b : F2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    decide

theorem RLoc.flip_add (i : RLoc Q) (u d : SP Q) :
    i.flip (u + d) = xor (i.flip u) (i.flip d) := by
  simp only [RLoc.flip]
  rw [swSP_add]
  cases i.op with
  | prep q => simp only [opFlip]; rw [obsBit_add, decide_add_eq_one]
  | cnot a c h => rfl
  | meas q => simp only [opFlip]; rw [obsBit_add, decide_add_eq_one]
  | wait q => rfl

theorem pathPush_add_of_avoids {V : Q → Bool} {d : SP Q}
    (hd : ∀ q, V q = false → d.1 q = 0 ∧ d.2 q = 0) :
    ∀ (L : List (RLoc Q)), L.all (RLoc.avoids V) = true → ∀ u : SP Q,
      pathPush L (u + d) = pathPush L u + d
  | [], _, _ => rfl
  | i :: L, hL, u => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [pathPush, pathPush, i.push_add, i.push_of_zero_off hL.1 hd,
      pathPush_add_of_avoids hd L hL.2]

theorem pathPush_apply_of_avoids {V : Q → Bool} {q : Q} (hq : V q = true) :
    ∀ (L : List (RLoc Q)), L.all (RLoc.avoids V) = true → ∀ v : SP Q,
      (pathPush L v).1 q = v.1 q ∧ (pathPush L v).2 q = v.2 q
  | [], _, _ => ⟨rfl, rfl⟩
  | i :: L, hL, v => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [pathPush]
    obtain ⟨h1, h2⟩ := pathPush_apply_of_avoids hq L hL.2 (i.push v)
    obtain ⟨h3, h4⟩ := i.push_apply_of_avoids hL.1 hq v
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem flips_add_of_avoids {V : Q → Bool} {d : SP Q}
    (hd : ∀ q, V q = false → d.1 q = 0 ∧ d.2 q = 0) :
    ∀ (L : List (RLoc Q)), L.all (RLoc.avoids V) = true → ∀ u : SP Q,
      flips L (u + d) = flips L u
  | [], _, _ => rfl
  | i :: L, hL, u => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    rw [flips, flips, i.flip_add, i.flip_of_zero_off hL.1 hd, Bool.xor_false, i.push_add,
      i.push_of_zero_off hL.1 hd, flips_add_of_avoids hd L hL.2]

/-- The qubit a location measures, if any. -/
def RLoc.measQ (i : RLoc Q) : Option Q :=
  match i.op with
  | .meas q => some q
  | _ => none

/-- **No location touches a qubit after its measurement.** -/
def deadOK : List (RLoc Q) → Bool
  | [] => true
  | i :: L => (match i.measQ with
      | some q => L.all (RLoc.avoids fun p => decide (p = q))
      | none => true) && deadOK L

theorem RLoc.measQ_ne_of_avoids {j : RLoc Q} {q : Q}
    (h : j.avoids (fun p => decide (p = q)) = true) : j.measQ ≠ some q := by
  intro hm
  simp only [RLoc.avoids, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at h
  unfold RLoc.measQ at hm
  split at hm
  · next q' hq =>
    cases hm
    exact h q (List.mem_append_left _ (by rw [hq]; simp [Op.supp])) rfl
  · cases hm

end Local

section Lists

variable {Q : Type} [DecidableEq Q]

/-- The measurement marks of a list of locations. -/
def measAt (L : List (RLoc Q)) (k : ℕ) : Bool :=
  (L.map RLoc.isMeas).getD k false

omit [DecidableEq Q] in
theorem getD_measBits (L : List (RLoc Q × Bool)) (k : ℕ) :
    (measBits L).getD k false = (measAt (L.map Prod.fst) k && (L.map Prod.snd).getD k false) := by
  induction L generalizing k with
  | nil => simp [measBits, measAt]
  | cons i L ih =>
    cases k with
    | zero => simp [measBits, measAt]
    | succ k => simpa [measBits, measAt] using ih k

theorem getD_measBits_flipPath (L : List (RLoc Q × Bool)) (w : SP Q) (k : ℕ) :
    (measBits (flipPath L w)).getD k false = xor ((measBits L).getD k false)
      (measAt (L.map Prod.fst) k && (flips (L.map Prod.fst) w).getD k false) := by
  induction L generalizing k w with
  | nil => simp [measBits, measAt, flipPath, flips]
  | cons i L ih =>
    cases k with
    | zero =>
      simp only [flipPath, measBits, List.map_cons, List.getD_cons_zero, measAt, flips]
      cases i.1.isMeas <;> simp
    | succ k =>
      have := ih (i.1.push w) k
      simp only [measBits, measAt] at this
      simpa [flipPath, measBits, measAt, flips] using this

theorem getD_snd_flipPath (L : List (RLoc Q × Bool)) (w : SP Q) (k : ℕ) :
    ((flipPath L w).map Prod.snd).getD k false =
      xor ((L.map Prod.snd).getD k false) ((flips (L.map Prod.fst) w).getD k false) := by
  induction L generalizing k w with
  | nil => simp [flipPath, flips]
  | cons i L ih =>
    cases k with
    | zero => simp [flipPath, flips]
    | succ k => simpa [flipPath, flips] using ih (i.1.push w) k

/-- The bits of a branch with one fault: the outcome bits, the bit `b` in place of `b₀` at the
location of the fault, flipped after it by the Pauli operator `v` of the fault. -/
theorem getD_snd_fault (L₁ L₂ : List (RLoc Q × Bool)) (i : RLoc Q) (b₀ b : Bool) (v : SP Q)
    (k : ℕ) :
    ((L₁ ++ (i, b) :: flipPath L₂ v).map Prod.snd).getD k false =
      xor (((L₁ ++ (i, b₀) :: L₂).map Prod.snd).getD k false)
        (if k = L₁.length then xor b b₀ else if L₁.length < k then
          (flips (L₂.map Prod.fst) v).getD (k - (L₁.length + 1)) false else false) := by
  simp only [List.map_append, List.map_cons]
  rcases lt_trichotomy k L₁.length with hk | rfl | hk
  · rw [List.getD_append _ _ _ _ (by simpa using hk), List.getD_append _ _ _ _ (by simpa using hk),
      ite_eq_right hk.ne, ite_eq_right (lt_asymm hk), Bool.xor_false]
  · rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, Nat.sub_self, List.getD_cons_zero, ite_true]
    cases b <;> cases b₀ <;> rfl
  · rw [List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega), ite_eq_right hk.ne', ite_eq_left hk]
    obtain ⟨m, rfl⟩ : ∃ m, k = L₁.length + 1 + m := ⟨k - (L₁.length + 1), by omega⟩
    simp only [List.length_map, show L₁.length + 1 + m - L₁.length = m + 1 by omega,
      List.getD_cons_succ, show L₁.length + 1 + m - (L₁.length + 1) = m by omega]
    exact getD_snd_flipPath L₂ v m

end Lists

section Map

variable {Q Q' : Type} [DecidableEq Q] [DecidableEq Q'] (κ : Q ↪ Q')

theorem flips_map (L : List (RLoc Q)) (v : SP Q') :
    flips (L.map (RLoc.map κ)) v = flips L (comapSP κ v) := by
  induction L generalizing v with
  | nil => rfl
  | cons i L ih => rw [List.map_cons, flips, flips, ih, RLoc.flip_map, RLoc.push_map, comapSP_extSP]

omit [DecidableEq Q] [DecidableEq Q'] in
theorem measAt_map (L : List (RLoc Q)) : measAt (L.map (RLoc.map κ)) = measAt L := by
  funext k
  simp only [measAt, List.map_map]
  congr 2
  funext i
  exact RLoc.isMeas_map κ i

omit [DecidableEq Q] [DecidableEq Q'] in
theorem RLoc.measQ_map (i : RLoc Q) : (i.map κ).measQ = i.measQ.map κ := by
  obtain ⟨β, op, sw⟩ := i
  cases op <;> rfl

omit [DecidableEq Q] [DecidableEq Q'] in
theorem swList_map (sw : Option (Q × Q)) :
    swList (sw.map (Prod.map κ κ)) = (swList sw).map κ := by
  cases sw <;> rfl

theorem RLoc.avoids_map_eq (i : RLoc Q) (q : Q) :
    (i.map κ).avoids (fun p => decide (p = κ q)) = i.avoids (fun p => decide (p = q)) := by
  simp only [RLoc.avoids, RLoc.map, Op.supp_map, swList_map, ← List.map_append, List.all_map]
  congr 1
  funext p
  simp [κ.injective.eq_iff]

theorem deadOK_map (L : List (RLoc Q)) : deadOK (L.map (RLoc.map κ)) = deadOK L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons, deadOK, deadOK, ih, RLoc.measQ_map]
    cases i.measQ with
    | none => rfl
    | some q =>
      simp only [Option.map_some, List.all_map]
      congr 2
      funext j
      exact RLoc.avoids_map_eq κ j q

end Map

section Frames

theorem RLoc.isMeas_of_measQ {Q : Type} {i : RLoc Q} {q : Q}
    (hm : i.measQ = some q) : i.isMeas = true := by
  obtain ⟨β, op, sw⟩ := i
  cases op <;> first | rfl | cases hm

theorem getD_measBits_flipPath_of {Q : Type} [DecidableEq Q] {L : List (RLoc Q × Bool)} {k : ℕ}
    {i : RLoc Q} {b : Bool} (hk : L[k]? = some (i, b)) (hm : i.isMeas = true) (w : SP Q) :
    (measBits (flipPath L w)).getD k false = xor b ((flips (L.map Prod.fst) w).getD k false) := by
  have hf : (L.map Prod.fst)[k]? = some i := by rw [List.getElem?_map, hk]; rfl
  have hs : (L.map Prod.snd)[k]? = some b := by rw [List.getElem?_map, hk]; rfl
  have hma : measAt (L.map Prod.fst) k = true := by
    rw [measAt, List.getD_eq_getElem?_getD, List.getElem?_map, hf]
    exact hm
  rw [getD_measBits_flipPath, getD_measBits, hma, List.getD_eq_getElem?_getD, hs]
  simp

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem spMat_conjTranspose (v : SP Q) :
    (spMat v)ᴴ = F2.sign ℂ (v.2 ⬝ᵥ v.1) • spMat v := by
  ext t s
  rw [conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, spMat, pmat_apply, pmat_apply]
  by_cases h : t = s + v.1
  · have h' : s = t + v.1 := by rw [h, add_assoc, F2.vec_add_self, add_zero]
    rw [ite_eq_left h', ite_eq_left h, h, dotProduct_add, F2.sign_add, mul_comm,
      F2.sign_eq_ite (v.2 ⬝ᵥ s), F2.sign_eq_ite (v.2 ⬝ᵥ v.1)]
    split_ifs <;> simp
  · have h' : ¬ s = t + v.1 := fun h' => h (by rw [h', add_assoc, F2.vec_add_self, add_zero])
    rw [ite_eq_right h', ite_eq_right h, star_zero, mul_zero]

/-- **A branch read in two Pauli frames**: the frame after it, the Pauli operator `e` after the
ideal operator, and the frame before it moved through the ideal operator combine into one Pauli
operator after the ideal operator with the outcome bits flipped by the frame before it. -/
theorem exists_frame_conj (wout win e : SP Q) (L : List (RLoc Q × Bool)) (c : ℂ) :
    ∃ c' : ℂ, spMat wout * (c • (spMat e * pathK L)) * (spMat win)ᴴ =
      c' • (Pauli.toMatrix (⟨wout.1 + e.1 + (pathPush (L.map Prod.fst) win).1,
        wout.2 + e.2 + (pathPush (L.map Prod.fst) win).2, 0⟩ : Pauli Q) *
          pathK (flipPath L win)) := by
  obtain ⟨c₁, h₁⟩ := pathK_mul_spMat L win
  refine ⟨c * F2.sign ℂ (win.2 ⬝ᵥ win.1) * c₁ * F2.sign ℂ (wout.2 ⬝ᵥ e.1) *
    F2.sign ℂ ((wout + e).2 ⬝ᵥ (pathPush (L.map Prod.fst) win).1), ?_⟩
  rw [spMat_conjTranspose, toMatrix_eq_smul_spMat]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have e1 : spMat wout * (spMat e * pathK L) * spMat win =
      (c₁ * F2.sign ℂ (wout.2 ⬝ᵥ e.1) *
        F2.sign ℂ ((wout + e).2 ⬝ᵥ (pathPush (L.map Prod.fst) win).1)) •
      (spMat (wout + e + pathPush (L.map Prod.fst) win) * pathK (flipPath L win)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h₁, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, spMat_mul_spMat wout e, Matrix.smul_mul,
      Matrix.smul_mul, spMat_mul_spMat, Matrix.smul_mul, smul_smul, smul_smul]
  rw [e1, smul_smul, AddChar.map_zero_eq_one, mul_one]
  congr 1
  ring

end Frames

end CSSTower

namespace AGP.Compile

open CSSTower

theorem map_isMeas_ecLoc (z : Bool) (a₀ aP : ℕ) :
    (ecLoc z a₀ aP).map RLoc.isMeas = (ecLoc z 0 0).map RLoc.isMeas := by
  simp only [ecLoc, ecMain, List.map_append, List.map_map]
  rfl

theorem measAt_ecLoc_false :
    (∀ zs : Bool, ∀ a < 3, ∀ t < 7, measAt (ecLoc false 0 0) (vBase zs + a + 3 * t) = true) ∧
      ∀ zs : Bool, ∀ j < 7, measAt (ecLoc false 0 0) (sBase zs + 6 - j) = true := by
  decide +kernel

theorem measAt_ecLoc_true :
    (∀ zs : Bool, ∀ a < 3, ∀ t < 7, measAt (ecLoc true 0 0) (vBase zs + a + 3 * t) = true) ∧
      ∀ zs : Bool, ∀ j < 7, measAt (ecLoc true 0 0) (sBase zs + 6 - j) = true := by
  decide +kernel

theorem measAt_ecLoc (z : Bool) (a₀ aP : ℕ) :
    (∀ zs : Bool, ∀ a < 3, ∀ t < 7, measAt (ecLoc z a₀ aP) (vBase zs + a + 3 * t) = true) ∧
      ∀ zs : Bool, ∀ j < 7, measAt (ecLoc z a₀ aP) (sBase zs + 6 - j) = true := by
  have h : measAt (ecLoc z a₀ aP) = measAt (ecLoc z 0 0) := by
    funext k
    rw [measAt, measAt, map_isMeas_ecLoc]
  rw [h]
  cases z
  · exact measAt_ecLoc_false
  · exact measAt_ecLoc_true

/-- No location of the EC gadget touches a qubit after its measurement. -/
theorem deadOK_ecLoc : ∀ z : Bool, ∀ a₀ < 3, ∀ aP < 3, deadOK (ecLoc z a₀ aP) = true := by
  decide +kernel

/-- The bases and measured qubits of the EC gadget do not depend on the chosen attempts. -/
theorem map_measQ_ecLoc (z : Bool) (a₀ aP : ℕ) :
    (ecLoc z a₀ aP).map (fun i => (i.β, i.measQ)) =
      (ecLoc z 0 0).map (fun i => (i.β, i.measQ)) := by
  simp only [ecLoc, ecMain, List.map_append, List.map_map]
  rfl

/-- **The measurements of the EC gadget, for one choice of the side read last**: no data qubit is
measured, and the slot qubits `7 + j` and `14 + j` are measured in the bases `X` and `Z` at the
local locations `328 + j` and `335 + j`. -/
def measFacts (L : List (RLoc (Fin 105))) : Bool :=
  (L.all fun i => match i.measQ with | some q => decide (7 ≤ q.val) | none => true) &&
    ((List.range 7).all fun j => (L[328 + j]?).map (fun i => (i.β, i.measQ)) ==
      some (true, some (Fin.ofNat 105 (7 + j)))) &&
    (List.range 7).all fun j => (L[335 + j]?).map (fun i => (i.β, i.measQ)) ==
      some (false, some (Fin.ofNat 105 (14 + j)))

theorem measFacts_ecLoc : ∀ z : Bool, measFacts (ecLoc z 0 0) = true := by
  decide +kernel

/-- The slot qubit `i` read on a side: `14 + i` (the `|+̄⟩` ancilla, measured in `Z`) on the `X`
side, `7 + i` (the `|0̄⟩` ancilla, measured in `X`) on the `Z` side. -/
def slotQ (zs : Bool) (i : Fin 7) : Fin 105 :=
  Fin.ofNat 105 (bif zs then 7 + i else 14 + i)

theorem slot_ecLoc (z : Bool) (a₀ aP : ℕ) (zs : Bool) (i : Fin 7) :
    ∃ loc, (ecLoc z a₀ aP)[sBase zs + i]? = some loc ∧ loc.β = zs ∧
      loc.measQ = some (slotQ zs i) := by
  have hF := measFacts_ecLoc z
  simp only [measFacts, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hF
  have key : ((ecLoc z a₀ aP)[sBase zs + i]?).map (fun i => (i.β, i.measQ)) =
      ((ecLoc z 0 0)[sBase zs + i]?).map (fun i => (i.β, i.measQ)) := by
    rw [← List.getElem?_map, ← List.getElem?_map, map_measQ_ecLoc]
  cases zs
  · have h := hF.2 i i.isLt
    rw [← show sBase false = 335 from rfl, ← key] at h
    obtain ⟨loc, hl, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    exact ⟨loc, hl, he.1, he.2⟩
  · have h := hF.1.2 i i.isLt
    rw [← show sBase true = 328 from rfl, ← key] at h
    obtain ⟨loc, hl, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    exact ⟨loc, hl, he.1, he.2⟩

theorem measQ_ecLoc {z : Bool} {a₀ aP : ℕ} {loc : RLoc (Fin 105)} (hl : loc ∈ ecLoc z a₀ aP)
    {q : Fin 105} (hq : loc.measQ = some q) : 7 ≤ q.val := by
  have hF := measFacts_ecLoc z
  simp only [measFacts, Bool.and_eq_true, List.all_eq_true] at hF
  have hm : (loc.β, loc.measQ) ∈ (ecLoc z 0 0).map (fun i => (i.β, i.measQ)) := by
    rw [← map_measQ_ecLoc z a₀ aP]
    exact List.mem_map_of_mem hl
  obtain ⟨loc', hl', he⟩ := List.mem_map.1 hm
  simp only [Prod.mk.injEq] at he
  have := hF.1.1 loc' hl'
  rw [he.2, hq] at this
  simpa using this

end AGP.Compile

namespace HilbertMB.MemTower

open CSSTower Hamming743 Stab AGP.Compile

variable {X : Type} [Fintype X] [DecidableEq X]

theorem check_corr_rev : ∀ w : W7,
    checkMatrix *ᵥ (fun j => F2.ofBool (w (Fin.rev j))) =
      checkMatrix *ᵥ (fun j => F2.ofBool (corr (syn w) (Fin.rev j))) ∧
    hammingNorm (fun j => F2.ofBool (corr (syn w) (Fin.rev j))) ≤ 1 := by
  decide +kernel

/-- **The leader of the syndrome read off a slot is the correction of the Steane decoder**
(Section 5.1), the data qubit `i` at the data position `Fin.rev i`. -/
theorem hamLeader_synM (zs : Bool) (M : ℕ → Bool) :
    hamLeader (synM zs M) =
      fun j => F2.ofBool (corr (syn fun i => M (sBase zs + i)) (Fin.rev j)) := by
  obtain ⟨h1, h2⟩ := check_corr_rev fun i => M (sBase zs + i)
  have e : synM zs M = checkMatrix *ᵥ fun j => F2.ofBool (M (sBase zs + Fin.rev j)) := by
    unfold synM
    congr 1
    funext j
    rw [Fin.val_rev]
    congr 2
    have := j.isLt
    omega
  rw [e, h1, hamLeader_check h2]

theorem isECb_zero_mat {t s : ℕ} : (sCodeF.padded X).IsECb t (0 : Matrix _ _ ℂ) s :=
  ⟨fun _ => by simp, fun _ _ => ⟨0, by simp⟩⟩

theorem selW_congr {f g : ℕ → Bool} (h0 : f 0 = g 0) (h1 : f 1 = g 1) : selW f = selW g := by
  simp only [selW, h0, h1]

theorem synM_congr {zs : Bool} {M M' : ℕ → Bool}
    (h : ∀ j < 7, M (sBase zs + j) = M' (sBase zs + j)) :
    synM zs M = synM zs M' := by
  unfold synM
  congr 1
  funext j
  have := h (6 - j) (by omega)
  rw [show sBase zs + 6 - j = sBase zs + (6 - j) by omega, this]

end HilbertMB.MemTower
