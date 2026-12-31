/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitSteaneAlphabet
import FTQCLean.FT.Generic.KitSteaneCode
import FTQCLean.FT.Generic.KitMemory

/-!
# The Steane code as a gadget kit

The gadget kit of the Steane code on blocks of `49` qubits (`MemEC.MQ`), over the qubit alphabet
`SteaneKit.alphabet`: the EC gadget is the Steane EC gadget `MemEC.ecOp` (`226` locations), the
gadgets of the Hadamard, the `CNOT`, the Paulis and the phases are transversal, the gadget of a
preparation is the verified preparation `MemEC.vOp`, the gadget of a measurement is the
transversal measurement followed by a verified preparation and the logical Pauli of the decoded
outcome, and the gadget of an injection is the encoder of the injected state `MemEC.injOp`. The
scratch of a block is one bit per qubit, written by the measurements of the qubit.

## Main definitions

* `SteaneKit.ecQ`, `gq`: the locations of the EC gadget and of the gadgets, as `MemEC.QOp`.
* `SteaneKit.steaneKit`: **the Steane kit**.
* `SteaneKit.wq`, `SlotW`, `SelEq`: the slot a location writes, its measurements writing the
  slot of the measured qubit, two memories giving a location the same control.

## Main statements

* `SteaneKit.ec_self`, `gad_self`, `fin_indep`: the gadgets read only records they wrote.
* `SteaneKit.ec_agree`, `gad_agree`: two runs of a gadget with the same outcomes agree on the
  slots it wrote, whatever the memories they start from.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 12.3, 13.1, 13.3, 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace SteaneKit

open MemEC MemTower BlockCode SteaneCh Kit PauliFrame.TInjection

variable {u : Prop}

/-! ### The EC gadget -/

/-- The memory of the EC gadget, read from the slots of the qubits of the block. -/
def ecRd1 (m : MQ → F2) : R2 :=
  fun c p => m (ecSlot c p)

/-- **The location `i` of the EC gadget**, with one slot of memory per qubit. -/
noncomputable def ecQ (i : ℕ) : QOp MQ (MQ → F2) :=
  slotOp id ecRd1 (ecOp i)

theorem injOK_ecQ (i : ℕ) : InjOK u (ecQ i) :=
  injOK_slotOp _ _ _ (injOK_of_notInj (notInj_ecOp i))

theorem cxNe_ecQ (i : ℕ) : CxNe (ecQ i) :=
  cxNe_slotOp Function.injective_id _ _ (cxNe_ecOp i)

/-- **The EC gadget of the Steane kit**: the `226` locations of `MemEC.ecOp`. -/
noncomputable def ecProg (u : Prop) : Prog (alphabet u) MQ (MQ → F2) 224 :=
  progOf (fun i : Fin 226 => ecQ i.val) (fun i => injOK_ecQ i.val) fun i => cxNe_ecQ i.val

/-! ### The gadgets -/

/-- The memory of a gadget: the parameter of the location and one slot per qubit. -/
abbrev GM (σ : SSh u) : Type := σ.P × (Fin σ.ar × MQ → F2)

/-- A location with one slot of memory per qubit, in a memory that carries a parameter. -/
def wrap {P V : Type} (a : QOp V (V → F2)) : QOp V (P × (V → F2)) :=
  a.mapMem Prod.snd fun r s => (r.1, s)

/-- The location `i` of the verified preparation of the block `c`. -/
def vprepQ {k : ℕ} (c : Fin k) (i : ℕ) : QOp (Fin k × MQ) (Fin k × MQ → F2) :=
  slotOp (fun p => (c, Sum.inl p)) (fun m p => m (c, Sum.inl (p.1.succ, p.2))) (vOp i)

/-- The location `i` of the encoder of the injected state on the data qubits of the block
`c`. -/
def injQ {k : ℕ} (c : Fin k) (i : ℕ) : QOp (Fin k × MQ) (Fin k × MQ → F2) :=
  slotOp (fun j => (c, dq j)) (fun _ => ()) (injOp i)

/-- The measurement of the data qubit `i` of the block `c` in the basis `Z` (`x = false`) or
`X`, written in the slot of the qubit. -/
def measQ {k : ℕ} (x : Bool) (c : Fin k) (i : ℕ) : QOp (Fin k × MQ) (Fin k × MQ → F2) :=
  if x then .measX (c, dq (fin7 i)) fun m o => Function.update m (c, dq (fin7 i)) o
  else .meas (c, dq (fin7 i)) fun m o => Function.update m (c, dq (fin7 i)) o

/-- The location `i` of the gadget of a measurement: the seven measurements of the data qubits,
the verified preparation, and the logical `X` controlled by the decoded outcome. -/
def measG {P : Type} (x : Bool) (i : ℕ) : QOp (Fin 1 × MQ) (P × (Fin 1 × MQ → F2)) :=
  if i < 7 then wrap (measQ x 0 i)
  else if i < 99 then wrap (vprepQ 0 (i - 7))
  else .pauli (0, dq (fin7 i)) fun r => (decodeBit fun j => r.2 (0, dq j), 0)

/-- **The location `i` of the gadget of a shape.** -/
def gq : ∀ σ : SSh u, ℕ → QOp (Fin σ.ar × MQ) (GM σ)
  | .prep, i => wrap (vprepQ (0 : Fin 1) i)
  | .had, i => .had ((0 : Fin 1), dq (fin7 i))
  | .cx, i => .cx ((0 : Fin 2), dq (fin7 i)) ((1 : Fin 2), dq (fin7 i))
  | .measZ, i => measG false i
  | .measX, i => measG true i
  | .pauli, i => .pauli ((0 : Fin 1), dq (fin7 i)) fun r => r.1
  | .phase, i => .phase ((0 : Fin 1), dq (fin7 i)) fun r => show ZMod 4 from -(show ZMod 4 from r.1)
  | .inj _, i => wrap (injQ (0 : Fin 1) i)

/-- The number of locations of the gadget of a shape, less two. -/
def ngS : SSh u → ℕ
  | .prep => 90
  | .had => 5
  | .cx => 5
  | .measZ => 104
  | .measX => 104
  | .pauli => 5
  | .phase => 5
  | .inj _ => 19

theorem injOK_of (h : u) {α R : Type} (a : QOp α R) : InjOK u a := by
  cases a <;> first | exact h | trivial

theorem injOK_measG {P : Type} (x : Bool) (i : ℕ) :
    InjOK u (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · refine injOK_mapMem _ _ _ ?_
    unfold measQ
    split_ifs <;> trivial
  · exact injOK_mapMem _ _ _ (injOK_slotOp _ _ _ (injOK_of_notInj (notInj_vOp _)))
  · trivial

theorem injOK_gq : ∀ (σ : SSh u) (i : ℕ), InjOK u (gq σ i)
  | .prep, i => injOK_mapMem _ _ _ (injOK_slotOp _ _ _ (injOK_of_notInj (notInj_vOp i)))
  | .had, _ => trivial
  | .cx, _ => trivial
  | .measZ, i => injOK_measG false i
  | .measX, i => injOK_measG true i
  | .pauli, _ => trivial
  | .phase, _ => trivial
  | .inj h, _ => injOK_of h _

theorem cxNe_measG {P : Type} (x : Bool) (i : ℕ) : CxNe (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · refine cxNe_mapMem _ _ _ ?_
    unfold measQ
    split_ifs <;> exact fun _ _ e => by cases e
  · exact cxNe_mapMem _ _ _
      (cxNe_slotOp (fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).2) _ _ (cxNe_vOp _))
  · exact fun _ _ e => by cases e

theorem cxNe_gq : ∀ (σ : SSh u) (i : ℕ), CxNe (gq σ i)
  | .prep, i => cxNe_mapMem _ _ _
    (cxNe_slotOp (fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).2) _ _ (cxNe_vOp i))
  | .had, _ => fun _ _ e => by cases e
  | .cx, _ => fun _ _ e => by
    cases e
    exact fun h => absurd (show (0 : Fin 2) = 1 from congrArg Prod.fst h) (by decide)
  | .measZ, i => cxNe_measG false i
  | .measX, i => cxNe_measG true i
  | .pauli, _ => fun _ _ e => by cases e
  | .phase, _ => fun _ _ e => by cases e
  | .inj _, i => cxNe_mapMem _ _ _
    (cxNe_slotOp (fun _ _ h => dq_injective (Prod.ext_iff.1 h).2) _ _ (cxNe_injOp i))

/-- The scratch of the blocks of a location as a memory of one slot per qubit. -/
def unc {k : ℕ} (s : Fin k → MQ → F2) : Fin k × MQ → F2 :=
  fun x => s x.1 x.2

/-- The shape of the location `i` of the gadget of `σ`. -/
def gshS (σ : SSh u) (i : ℕ) : SSh u :=
  shOf (gq σ i) (injOK_gq σ i)

/-- The parameter of the location `i` of the gadget of `σ`. -/
def gselS (σ : SSh u) (i : ℕ) (p : σ.P) (s : Fin σ.ar → MQ → F2) : (gshS σ i).P :=
  selOf (gq σ i) (injOK_gq σ i) (p, unc s)

/-- The update of the scratch by the location `i` of the gadget of `σ`. -/
def gupdS (σ : SSh u) (i : ℕ) (p : σ.P) (s : Fin σ.ar → MQ → F2) (v : (gshS σ i).Ov) :
    Fin σ.ar → MQ → F2 :=
  fun c w => (updOf (gq σ i) (injOK_gq σ i) (p, unc s) v).2 (c, w)

/-- **The visible outcome of a location, read off the scratch after its gadget**: the Hamming
decoding of the slots of the data qubits, for a measurement. -/
def finS : ∀ σ : SSh u, (Fin σ.ar → MQ → F2) → σ.Ov
  | .prep, _ => ()
  | .had, _ => ()
  | .cx, _ => ()
  | .measZ, s => decodeBit fun j => s (0 : Fin 1) (dq j)
  | .measX, s => decodeBit fun j => s (0 : Fin 1) (dq j)
  | .pauli, _ => ()
  | .phase, _ => ()
  | .inj _, _ => ()

/-- The gadget of the shape `σ` for the parameter `p`, as a program. -/
def gadProg (σ : SSh u) (p : σ.P) :
    Prog (alphabet u) (Fin σ.ar × MQ) (Fin σ.ar → MQ → F2) (ngS σ) :=
  ⟨fun i => gshS σ i.val, fun i => posOf (gq σ i.val) (injOK_gq σ i.val) (cxNe_gq σ i.val),
    fun i => gselS σ i.val p, fun i => gupdS σ i.val p⟩

/-! ### Memories agreeing on the records written so far -/

/-- A relation between memories that holds initially and is carried by every location with the
same outcome holds between the memories reached from two initial memories. -/
theorem runTo_rel {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Kit.Alphabet Lb} {V Mm : Type}
    {n : ℕ} (P : Prog A V Mm n) (R : ℕ → Mm → Mm → Prop) {s s' : Mm} (h0 : R 0 s s')
    (hs : ∀ (i : Fin (n + 2)) m m' v, R i m m' → R (i.val + 1) (P.upd i m v) (P.upd i m' v))
    (o : ∀ i, A.Ov (P.sh i)) : ∀ k ≤ n + 2, R k (P.runTo s o k) (P.runTo s' o k)
  | 0, _ => h0
  | k + 1, hk => by
    have e := fun m => P.runTo_succ m o ⟨k, by omega⟩
    simp only at e
    rw [e, e]
    exact hs ⟨k, by omega⟩ _ _ _ (runTo_rel P R h0 hs o k (by omega))

/-- The qubit whose memory slot a location writes: the measured qubit. -/
def wq {α R : Type} : QOp α R → Option α
  | .meas x _ => some x
  | .measX x _ => some x
  | _ => none

/-- A location placed along a map writes the slot of the image of its measured qubit. -/
theorem wq_map {α β R : Type} (j : α → β) (a : QOp α R) : wq (a.map j) = (wq a).map j := by
  cases a <;> rfl

/-- A location reading its memory through a lens writes the slot of the same qubit. -/
theorem wq_mapMem {α R R' : Type} (get : R' → R) (set : R' → R → R') (a : QOp α R) :
    wq (a.mapMem get set) = wq a := by
  cases a <;> rfl

/-- A gadget location with one slot per qubit writes the slot of the image of its measured
qubit. -/
theorem wq_slotOp {α R V : Type} [DecidableEq V] (ι : α → V) (rd : (V → F2) → R)
    (a : QOp α R) : wq (slotOp ι rd a) = (wq a).map ι := by
  cases a <;> rfl

/-- **The measurements of a location write their outcome into the slot of the measured qubit**,
the slots being read off the memory through `get`. -/
def SlotW {α R : Type} [DecidableEq α] (get : R → α → F2) (a : QOp α R) : Prop :=
  ∀ x w, (a = .meas x w ∨ a = .measX x w) → ∀ r o, get (w r o) = Function.update (get r) x o

/-- A gadget location with one slot per qubit writes its outcome into the slot of the measured
qubit. -/
theorem slotW_slotOp {α R V : Type} [DecidableEq V] (ι : α → V) (rd : (V → F2) → R)
    (a : QOp α R) : SlotW id (slotOp ι rd a) := by
  intro x w h r o
  cases a <;> rcases h with h | h <;> cases h <;> rfl

/-- A location with one slot per qubit keeps doing so beside a parameter. -/
theorem SlotW.wrap {α P : Type} [DecidableEq α] {a : QOp α (α → F2)} (h : SlotW id a) :
    SlotW Prod.snd (wrap (P := P) a) := by
  intro x w hx r o
  obtain ⟨w', hw', rfl⟩ := mapMem_eq_meas hx
  exact h x w' hw' r.2 o

/-- **A location carries the agreement of two memories** on a set of slots, extended by the slot
it writes. -/
theorem upd_agree {α R : Type} [DecidableEq α] {get : R → α → F2} {a : QOp α R}
    (ha : SlotW get a) (h : InjOK u a) {S : Set α} {r r' : R}
    (hr : ∀ y ∈ S, get r y = get r' y) (v : (shOf a h).Ov) {y : α}
    (hy : y ∈ S ∨ wq a = some y) : get (updOf a h r v) y = get (updOf a h r' v) y := by
  cases a with
  | meas x w | measX x w =>
    revert v
    change ∀ v : F2, get (w r v) y = get (w r' v) y
    intro v
    rw [ha x w (by simp), ha x w (by simp)]
    by_cases hxy : y = x
    · subst hxy
      simp
    · rw [Function.update_of_ne hxy, Function.update_of_ne hxy]
      exact hr y (hy.resolve_right fun e => hxy (Option.some_injective _ e).symm)
  | _ => exact hr y (hy.resolve_right nofun)

/-! ### The controls of the gadgets -/

/-- Two memories give a location the same control. -/
def SelEq {α R : Type} : QOp α R → R → R → Prop
  | .pauli _ f, r, r' => f r = f r'
  | .phase _ f, r, r' => f r = f r'
  | _, _, _ => True

/-- Two memories giving a location the same control select the same parameter. -/
theorem selOf_eq_of_selEq {α R : Type} {a : QOp α R} (h : InjOK u a) {r r' : R}
    (he : SelEq a r r') : selOf a h r = selOf a h r' := by
  cases a <;> first | exact he | rfl

/-- A gadget location with one slot per qubit reads its control off the gadget memory. -/
theorem selEq_slotOp {α R V : Type} [DecidableEq V] (ι : α → V) (rd : (V → F2) → R)
    (a : QOp α R) (m m' : V → F2) : SelEq (slotOp ι rd a) m m' ↔ SelEq a (rd m) (rd m') := by
  cases a <;> exact Iff.rfl

/-- A location reading its memory through a lens reads its control through the lens. -/
theorem selEq_mapMem {α R R' : Type} (get : R' → R) (set : R' → R → R') (a : QOp α R)
    (r r' : R') : SelEq (a.mapMem get set) r r' ↔ SelEq a (get r) (get r') := by
  cases a <;> exact Iff.rfl

/-- Placing a location along a map does not change its control. -/
theorem selEq_map {α β R : Type} (j : α → β) (a : QOp α R) (r r' : R) :
    SelEq (a.map j) r r' ↔ SelEq a r r' := by
  cases a <;> exact Iff.rfl

/-- A location without control gets the same control from any two memories. -/
theorem selEq_of_noCtl {α R : Type} {a : QOp α R} (h : NoCtl a) (r r' : R) : SelEq a r r' := by
  cases a with
  | pauli x f => exact absurd rfl (h.1 x f)
  | phase x f => exact absurd rfl (h.2 x f)
  | _ => trivial

/-- A location gets the same control from equal memories. -/
theorem selEq_of_eq {α R : Type} (a : QOp α R) {r r' : R} (h : r = r') : SelEq a r r' := by
  subst h
  cases a <;> trivial

/-- The controls of the verified preparation read all its records, from its location `85` on. -/
theorem selEq_vOp {j : ℕ} {r r' : R1} (h : 85 ≤ j → r = r') : SelEq (vOp j) r r' := by
  by_cases hj : j < 85
  · exact selEq_of_noCtl (vOp_noCtl hj) r r'
  · exact selEq_of_eq _ (h (by omega))

/-- The controls of the syndrome extraction read all its records, from its location `35` on. -/
theorem selEq_eTail {j : ℕ} {r r' : R1} (h : 35 ≤ j → r = r') : SelEq (eTail j) r r' := by
  by_cases hj : j < 35
  · exact selEq_of_noCtl (eTail_noCtl hj) r r'
  · exact selEq_of_eq _ (h (by omega))

/-- The record `q` of the verified preparation is written by its location `71 + 7 q₁ + q₂`, on
the copy `q₁ + 1`. -/
theorem wq_vOp (q : Fin 2 × Fin 7) :
    wq (vOp (71 + (7 * q.1.val + q.2.val))) = some (q.1.succ, q.2) := by
  rw [vOp_meas_pos (lt_14 q)]
  change some (sV _) = _
  rw [sV_eq, vSlot_surj]

/-- The record `q` of the syndrome extraction is written by its location `21 + 7 q₁ + q₂`. -/
theorem wq_eTail (q : Fin 2 × Fin 7) :
    wq (eTail (21 + (7 * q.1.val + q.2.val))) = some (q.1.succ, q.2) := by
  obtain ⟨w, hw | hw⟩ := eTail_meas_pos (lt_14 q) <;>
  · rw [hw]
    change some (sV _) = _
    rw [sV_eq, vSlot_surj]

/-! ### The EC gadget -/

/-- **The EC gadget keeps the agreement of two memories** on the slots written by its earlier
locations. -/
theorem ec_agree (s s' : MQ → F2) (o : ∀ i, (alphabet u).Ov ((ecProg u).sh i)) (k : ℕ)
    (hk : k ≤ 224 + 2) {y : MQ} (hy : ∃ t < k, wq (ecQ t) = some y) :
    (ecProg u).runTo s o k y = (ecProg u).runTo s' o k y := by
  refine runTo_rel (ecProg u) (fun k m m' => ∀ y, (∃ t < k, wq (ecQ t) = some y) → m y = m' y)
    (fun y ⟨t, ht, _⟩ => absurd ht (Nat.not_lt_zero t)) (fun i m m' v hm y ⟨t, ht, hty⟩ => ?_)
    o k hk y hy
  refine upd_agree (get := id) (slotW_slotOp _ _ _) _ (S := {y | ∃ t < i.val, wq (ecQ t) = some y})
    hm v ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
  · exact Or.inl ⟨t, ht, hty⟩
  · exact Or.inr hty

/-- The location `92 κ + j` of the EC gadget is the location `j` of the verification `κ`. -/
theorem ecOp_ver {κ : Fin 2} {j : ℕ} (hj : j < 92) :
    ecOp (92 * κ.val + j) = ((vOp j).map (jV κ)).mapMem (fun r => r κ.castSucc)
      (fun r s => Function.update r κ.castSucc s) := by
  fin_cases κ
  · exact ecOp_ver0 hj
  · exact ecOp_ver1 hj

/-- The record `q` of the verification `κ` is written by the location `92 κ + 71 + 7 q₁ + q₂` of
the EC gadget. -/
theorem wq_ecQ_ver (κ : Fin 2) (q : Fin 2 × Fin 7) :
    wq (ecQ (92 * κ.val + (71 + (7 * q.1.val + q.2.val)))) = some (ecSlot κ.castSucc q) := by
  rw [ecQ, wq_slotOp, ecOp_ver (by have := lt_14 q; omega), wq_mapMem, wq_map, wq_vOp]
  simp only [Option.map_some, id]
  fin_cases κ <;> rfl

/-- The record `q` of the syndrome extraction is written by the location `205 + 7 q₁ + q₂` of
the EC gadget. -/
theorem wq_ecQ_ext (q : Fin 2 × Fin 7) :
    wq (ecQ (184 + (21 + (7 * q.1.val + q.2.val)))) = some (ecSlot 2 q) := by
  rw [ecQ, wq_slotOp, ecOp_ec (by have := lt_14 q; omega), wq_mapMem, wq_map, wq_eTail]
  rfl

/-- **The controls of the EC gadget read only records written earlier in the gadget.** -/
theorem selEq_ecQ {i : ℕ} {m m' : MQ → F2}
    (hm : ∀ y, (∃ t < i, wq (ecQ t) = some y) → m y = m' y) : SelEq (ecQ i) m m' := by
  rw [ecQ, selEq_slotOp]
  by_cases h1 : i < 184
  · obtain ⟨κ, j, rfl, hj⟩ : ∃ (κ : Fin 2) (j : ℕ), i = 92 * κ.val + j ∧ j < 92 := by
      by_cases h2 : i < 92
      · exact ⟨0, i, by simp, h2⟩
      · exact ⟨1, i - 92, by simp; omega, by omega⟩
    rw [ecOp_ver hj, selEq_mapMem, selEq_map]
    refine selEq_vOp fun h85 => funext fun q => hm (ecSlot κ.castSucc q)
      ⟨92 * κ.val + (71 + (7 * q.1.val + q.2.val)), ?_, wq_ecQ_ver κ q⟩
    have := lt_14 q
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = 184 + j := ⟨i - 184, by omega⟩
    rw [ecOp, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      selEq_mapMem, selEq_map]
    refine selEq_eTail fun h35 => funext fun q => hm (ecSlot 2 q)
      ⟨184 + (21 + (7 * q.1.val + q.2.val)), ?_, wq_ecQ_ext q⟩
    have := lt_14 q
    omega

/-- **The EC gadget reads only records it wrote.** -/
theorem ec_self (s s' : MQ → F2) (o : ∀ i, (alphabet u).Ov ((ecProg u).sh i))
    (i : Fin (224 + 2)) :
    (ecProg u).sel i ((ecProg u).runTo s o i) = (ecProg u).sel i ((ecProg u).runTo s' o i) :=
  selOf_eq_of_selEq _ (selEq_ecQ fun _ hy => ec_agree s s' o i.val i.isLt.le hy)

/-! ### The gadgets -/

/-- The measurement of a data qubit writes its outcome into the slot of the qubit. -/
theorem slotW_measQ {k : ℕ} (x : Bool) (c : Fin k) (i : ℕ) : SlotW id (measQ x c i) := by
  unfold measQ
  split <;> intro y w h r o <;> rcases h with h | h <;> cases h <;> rfl

/-- The measurement of a data qubit has no control. -/
theorem noCtl_measQ {k : ℕ} (x : Bool) (c : Fin k) (i : ℕ) : NoCtl (measQ x c i) := by
  unfold measQ
  split <;> exact ⟨fun _ _ e => (by cases e), fun _ _ e => (by cases e)⟩

/-- The measurements of the gadget of a measurement write the slot of the measured qubit. -/
theorem slotW_measG {P : Type} (x : Bool) (i : ℕ) : SlotW Prod.snd (measG (P := P) x i) := by
  unfold measG
  split_ifs
  · exact (slotW_measQ _ _ _).wrap
  · exact (slotW_slotOp _ _ _).wrap
  · exact fun _ _ h => by rcases h with h | h <;> cases h

/-- **The measurements of the gadgets write the slot of the measured qubit.** -/
theorem slotW_gq : ∀ (σ : SSh u) (i : ℕ), SlotW Prod.snd (gq σ i)
  | .prep, _ => (slotW_slotOp _ _ _).wrap
  | .had, _ => fun _ _ h => by rcases h with h | h <;> cases h
  | .cx, _ => fun _ _ h => by rcases h with h | h <;> cases h
  | .measZ, i => slotW_measG false i
  | .measX, i => slotW_measG true i
  | .pauli, _ => fun _ _ h => by rcases h with h | h <;> cases h
  | .phase, _ => fun _ _ h => by rcases h with h | h <;> cases h
  | .inj _, _ => (slotW_slotOp _ _ _).wrap

/-- **A gadget keeps the agreement of two scratch memories** on the slots written by its
earlier locations. -/
theorem gad_agree (σ : SSh u) (p : σ.P) (s s' : Fin σ.ar → MQ → F2)
    (o : ∀ i, (alphabet u).Ov ((gadProg σ p).sh i)) (k : ℕ) (hk : k ≤ ngS σ + 2)
    {y : Fin σ.ar × MQ} (hy : ∃ t < k, wq (gq σ t) = some y) :
    unc ((gadProg σ p).runTo s o k) y = unc ((gadProg σ p).runTo s' o k) y := by
  refine runTo_rel (gadProg σ p)
    (fun k m m' => ∀ y, (∃ t < k, wq (gq σ t) = some y) → unc m y = unc m' y)
    (fun y ⟨t, ht, _⟩ => absurd ht (Nat.not_lt_zero t)) (fun i m m' v hm y ⟨t, ht, hty⟩ => ?_)
    o k hk y hy
  refine upd_agree (get := Prod.snd) (slotW_gq σ i.val) _ (r := (p, unc m)) (r' := (p, unc m'))
    (S := {y | ∃ t < i.val, wq (gq σ t) = some y}) hm v ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
  · exact Or.inl ⟨t, ht, hty⟩
  · exact Or.inr hty

/-- The record `q` of the verified preparation of the block `c` is written by its location
`71 + 7 q₁ + q₂`. -/
theorem wq_vprepQ {k : ℕ} (c : Fin k) (q : Fin 2 × Fin 7) :
    wq (vprepQ c (71 + (7 * q.1.val + q.2.val))) = some (c, .inl (q.1.succ, q.2)) := by
  rw [vprepQ, wq_slotOp, wq_vOp]
  rfl

/-- The controls of the verified preparation of the block `c` read only the records it
wrote. -/
theorem selEq_vprepQ {k : ℕ} (c : Fin k) (j : ℕ) {m m' : Fin k × MQ → F2}
    (h : 85 ≤ j → ∀ q : Fin 2 × Fin 7,
      m (c, .inl (q.1.succ, q.2)) = m' (c, .inl (q.1.succ, q.2))) :
    SelEq (vprepQ c j) m m' := by
  rw [vprepQ, selEq_slotOp]
  exact selEq_vOp fun hj => funext (h hj)

/-- The measurement of the data qubit `j` is the location `j` of the gadget of a measurement. -/
theorem wq_measG_data {P : Type} (x : Bool) (j : Fin 7) :
    wq (measG (P := P) x j.val) = some (0, dq j) := by
  have hj : fin7 j.val = j := Fin.ext (fin7_val_of_lt j.isLt)
  rw [measG, ite_eq_left j.isLt, wrap, wq_mapMem]
  unfold measQ
  split <;> rw [hj] <;> rfl

/-- The record `q` of the verified preparation in the gadget of a measurement is written by its
location `78 + 7 q₁ + q₂`. -/
theorem wq_measG_ver {P : Type} (x : Bool) (q : Fin 2 × Fin 7) :
    wq (measG (P := P) x (7 + (71 + (7 * q.1.val + q.2.val)))) =
      some (0, .inl (q.1.succ, q.2)) := by
  have := lt_14 q
  rw [measG, ite_eq_right (by omega), ite_eq_left (by omega), wrap, wq_mapMem,
    Nat.add_sub_cancel_left, wq_vprepQ]

/-- **The controls of the gadget of a measurement read only records it wrote**: the verified
preparation its own records, the logical `X` the outcomes of the seven data qubits. -/
theorem selEq_measG {P : Type} (x : Bool) (p : P) {i : ℕ} {m m' : Fin 1 × MQ → F2}
    (hm : ∀ y, (∃ t < i, wq (measG (P := P) x t) = some y) → m y = m' y) :
    SelEq (measG x i) (p, m) (p, m') := by
  unfold measG
  split_ifs with h1 h2
  · rw [wrap, selEq_mapMem]
    exact selEq_of_noCtl (noCtl_measQ _ _ _) _ _
  · rw [wrap, selEq_mapMem]
    refine selEq_vprepQ 0 (i - 7) fun hi q => hm _ ⟨7 + (71 + (7 * q.1.val + q.2.val)), ?_,
      wq_measG_ver x q⟩
    have := lt_14 q
    omega
  · change (decodeBit fun j => m (0, dq j), (0 : F2)) = (decodeBit fun j => m' (0, dq j), 0)
    rw [funext fun j : Fin 7 => hm (0, dq j) ⟨j.val, by omega, wq_measG_data x j⟩]

/-- **The controls of the gadgets read only records written earlier in the gadget.** -/
theorem selEq_gq (σ : SSh u) (p : σ.P) {i : ℕ} {m m' : Fin σ.ar × MQ → F2}
    (hm : ∀ y, (∃ t < i, wq (gq σ t) = some y) → m y = m' y) :
    SelEq (gq σ i) (p, m) (p, m') := by
  cases σ with
  | prep =>
    refine (selEq_mapMem _ _ (vprepQ (0 : Fin 1) i) (p, m) (p, m')).2
      (selEq_vprepQ 0 i fun hi q => hm _ ⟨71 + (7 * q.1.val + q.2.val), ?_, ?_⟩)
    · have := lt_14 q
      omega
    · exact (wq_mapMem _ _ (vprepQ (0 : Fin 1) _)).trans (wq_vprepQ 0 q)
  | had => trivial
  | cx => trivial
  | measZ => exact selEq_measG false p hm
  | measX => exact selEq_measG true p hm
  | pauli => rfl
  | phase => rfl
  | inj h =>
    exact (selEq_mapMem _ _ (injQ (0 : Fin 1) i) (p, m) (p, m')).2
      ((selEq_slotOp _ _ _ m m').2 (selEq_of_eq _ rfl))

/-- **The gadgets read only records they wrote.** -/
theorem gad_self (σ : SSh u) (p : σ.P) (s s' : Fin σ.ar → MQ → F2)
    (o : ∀ i, (alphabet u).Ov ((gadProg σ p).sh i)) (i : Fin (ngS σ + 2)) :
    (gadProg σ p).sel i ((gadProg σ p).runTo s o i) =
      (gadProg σ p).sel i ((gadProg σ p).runTo s' o i) :=
  selOf_eq_of_selEq _ (selEq_gq σ p fun _ hy => gad_agree σ p s s' o i.val i.isLt.le hy)

/-- **The visible outcome of a gadget depends only on its outcomes.** -/
theorem fin_indep (σ : SSh u) (p p' : σ.P) (s s' : Fin σ.ar → MQ → F2)
    (o : ∀ i, (alphabet u).Ov ((gadProg σ p).sh i)) :
    finS σ ((gadProg σ p).runTo s o (ngS σ + 2)) =
      finS σ ((gadProg σ p').runTo s' o (ngS σ + 2)) := by
  cases σ
  case measZ | measX =>
    cases p
    cases p'
    have h := fun j : Fin 7 => gad_agree _ _ s s' o _ le_rfl
      ⟨j.val, by simp [ngS]; omega, wq_measG_data _ j⟩
    simp only [unc] at h
    exact congrArg decodeBit (funext h)
  all_goals exact (rfl : (() : Unit) = ())

/-- **The Steane kit** (Gottesman, Definition 10.5, Sections 12.3, 13.1, 13.3): blocks of `49`
qubits, the Steane EC gadget, transversal Clifford gadgets, verified preparations, measurements
followed by a fresh logical state, and, when `u` holds, the encoder of an injected magic
state. -/
noncomputable def steaneKit (u : Prop) :
    Kit (alphabet u) (alphabet u) MQ (MQ → F2) ((κS → F2) × MemTower.QSpec.WSM) where
  code := steaneCode
  rdW := rdW
  rdW_dec := rdW_of_ne_zero
  s0 := 0
  ne := 224
  ec := ecProg u
  ec_self := ec_self
  ng := ngS
  gsh σ i := gshS σ i.val
  gpos σ i := posOf (gq σ i.val) (injOK_gq σ i.val) (cxNe_gq σ i.val)
  gsel σ i := gselS σ i.val
  gupd σ i := gupdS σ i.val
  fin := finS
  gad_self := gad_self
  fin_indep := fin_indep
  glen := 106
  ng_le σ := by cases σ <;> simp [ngS]
  amax := 2
  ar_le σ := by cases σ <;> simp [alphabet, SSh.ar]

theorem steaneKit_gadAt (σ : SSh u) (p : σ.P) : (steaneKit u).gadAt σ p = gadProg σ p :=
  rfl

end SteaneKit

end HilbertMB
