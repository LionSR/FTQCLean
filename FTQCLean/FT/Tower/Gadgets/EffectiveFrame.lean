/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Rectangles
import FTQCLean.FT.Tower.Gadgets.FrameGadget

/-!
# The effective frame of the encoded circuit

The decoder `Gadgets.decode` of `compile C` tracks a Pauli frame per block. With faults `F₁`
the record of the encoded circuit is `s + flip F₁` instead of `s`, and the decoder tracks a
different frame. The *effective frame* of a block is the physical error on the block plus the
difference of the two tracked frames. This file shows that, under conditions on the classical
rules (`Gadgets.IsTracked`) and on the ideal records (`Gadgets.RecordsIdeal`), the effective
frames evolve, rectangle by rectangle, as the frame gadgets of
`FTQCLean.FT.Tower.Gadgets.FrameGadget`: the gate gadget of the location and then the
error-correction gadget on every block it leaves (`Gadgets.effAfter`), independently of the record
`s`. The decoded outcome of a measurement changes by the outcome of the measurement gadget on the
effective frame of its block (`Gadgets.decode_add_flip`).

This is the Pauli-frame form of the statement that the decoder of an extended rectangle sees
the effective errors of its blocks (Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman,
Section 10.2, the ideal decoder of Definition 10.8 applied block by block).

## The classical rules

`Gadgets.IsTracked R Rec` states, for each fragment separately:

* the tracked frame after a gate fragment, from a tracked frame `f` before it, is `f` propagated
  through the fragment plus the frame tracked from `0` with the record corrected by the flip that
  `f` causes (`track_frame`); the same for error correction (`ecTrack_frame`) and for the
  readout of a measurement (`readout_frame`);
* tracking from `0` is additive at every record of `R k` (gate fragments) or `Rec` (error
  correction): `τ (s₀ + δ) = τ s₀ + τ δ` (`track_add`, `ecTrack_add`, `readout_add`). For a
  decoder that is linear in the record up to a function of the syndrome vanishing at the zero
  syndrome, `R k` and `Rec` are the records with trivial syndrome.

`Gadgets.RecordsIdeal R Rec C s` is the circuit-level input: along the decoder run on the record
`s`, the record of every fragment corrected by the flip of the tracked frame before it lies in
`R k` or `Rec`. For a record `s` of the fault-free encoded circuit this is the statement that a
fragment fed with a code state carrying the tracked Pauli frame records the record of the code
state plus the flip of the frame, and that the records of code-space inputs with fresh ancillas
lie in `R k` and `Rec`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Sections 10.1.3 and 10.2.

## Main definitions

* `FTQCLean.Tower.Gadgets.IsTracked`: the conditions on the classical rules.
* `FTQCLean.Tower.Gadgets.RecordsIdeal`: the condition on a record of the encoded circuit.
* `FTQCLean.Tower.Gadgets.effAfter`: the effective frames of the blocks after a list of
  rectangles, by the frame gadgets.

## Main statements

* `FTQCLean.Tower.Gadgets.decFrames_add`: tracked frames plus physical errors are the effective
  frames.
* `FTQCLean.Tower.Gadgets.decode_add_flip`: the change of the decoded record.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Linear algebra of frames -/

section Linear

variable {κ X : Type}

theorem extendInl_add (v w : Symp κ F2) :
    extendInl (X := X) (v + w) = extendInl v + extendInl w := by
  funext s
  rcases s with (a | a) | (a | a)
  · rfl
  · exact (add_zero 0).symm
  · rfl
  · exact (add_zero 0).symm

theorem restrictInl_add (v w : Symp (κ ⊕ X) F2) :
    restrictInl (v + w) = restrictInl v + restrictInl w := by
  funext s; rcases s with a | a <;> rfl

theorem gatherFrame_add {n : ℕ} {B : Type} (f g : Fin n → Symp B F2) :
    gatherFrame (f + g) = gatherFrame f + gatherFrame g := by
  funext s; rcases s with ⟨j, b⟩ | ⟨j, b⟩ <;> rfl

theorem blockFrame_add {n : ℕ} {B : Type} (v w : Symp (Fin n × B) F2) (j : Fin n) :
    blockFrame (v + w) j = blockFrame v j + blockFrame w j := by
  funext s; rcases s with b | b <;> rfl

@[simp] theorem blockFrame_gatherFrame {n : ℕ} {B : Type} (f : Fin n → Symp B F2) (j : Fin n) :
    blockFrame (gatherFrame f) j = f j := by
  funext s; rcases s with b | b <;> rfl

@[simp] theorem gatherFrame_blockFrame {n : ℕ} {B : Type} (v : Symp (Fin n × B) F2) :
    gatherFrame (blockFrame v) = v := by
  funext s; rcases s with ⟨j, b⟩ | ⟨j, b⟩ <;> rfl

theorem extend_add_extend {α β M : Type*} [Add M] {f : α → β} (hf : Function.Injective f)
    (g g' : α → M) (e e' : β → M) :
    Function.extend f g e + Function.extend f g' e' = Function.extend f (g + g') (e + e') := by
  funext b
  by_cases h : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := h
    simp only [Pi.add_apply, hf.extend_apply]
  · simp only [Pi.add_apply, Function.extend_apply' _ _ _ h]

end Linear

/-! ### The frame-aware rule on one fragment -/

namespace Frag

variable {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq κ] [DecidableEq X]
  (P : Frag (κ ⊕ X)) {M : Type*} [AddCommGroup M] [Module F2 M]

/-- **The tracked records of the noisy and the ideal run differ by the flip of the effective
frame**: if `τ` is additive at the ideal record `s` corrected by the flip of the ideal tracked
frame `fI`, the corrected record of the noisy run, with tracked frame `fN`, physical input `p`
and faults `φ`, contributes `τ` of the flip of `fN + fI + p` and the faults. -/
theorem tau_add_tau (τ : (P.Loc → F2) → M) (s : P.Loc → F2) (fN fI p : Symp κ F2)
    (φ : P.Loc → Symp (κ ⊕ X) F2)
    (hadd : ∀ δ, τ (s + P.flipIn (extendInl fI) 0 + δ) =
      τ (s + P.flipIn (extendInl fI) 0) + τ δ) :
    τ (s + P.flipIn (extendInl p) φ + P.flipIn (extendInl fN) 0) +
        τ (s + P.flipIn (extendInl fI) 0) =
      τ (P.flipIn (extendInl (fN + fI + p)) φ) := by
  have h1 : P.flipIn (extendInl (fN + fI + p)) φ = P.flipIn (extendInl fN) 0 +
      P.flipIn (extendInl fI) 0 + P.flipIn (extendInl p) φ := by
    rw [extendInl_add, extendInl_add, ← P.flipIn_add, ← P.flipIn_add, zero_add, zero_add]
  have h2 : s + P.flipIn (extendInl p) φ + P.flipIn (extendInl fN) 0 =
      s + P.flipIn (extendInl fI) 0 + P.flipIn (extendInl (fN + fI + p)) φ := by
    rw [h1]; f2_abel
  rw [h2, hadd]
  f2_abel

/-- **The frame-aware rule on the effective frame**: if the tracked frame after the fragment,
from a tracked frame `f`, is `f` propagated through the fragment plus the frame tracked from
`0` with the record corrected by the flip of `f`, then the sum of the noisy tracked frame, the
ideal tracked frame and the physical error after the fragment is the output of the frame gadget
of the fragment on the effective frame `fN + fI + p`. -/
theorem tr_add_tr (Tr : Symp κ F2 → (P.Loc → F2) → Symp κ F2)
    (hT : ∀ f r, Tr f r = restrictInl (P.outFrame (extendInl f) 0) +
      Tr 0 (r + P.flipIn (extendInl f) 0))
    (s : P.Loc → F2) (fN fI p : Symp κ F2) (φ : P.Loc → Symp (κ ⊕ X) F2)
    (hadd : ∀ δ, Tr 0 (s + P.flipIn (extendInl fI) 0 + δ) =
      Tr 0 (s + P.flipIn (extendInl fI) 0) + Tr 0 δ) :
    Tr fN (s + P.flipIn (extendInl p) φ) + Tr fI s + restrictInl (P.outFrame (extendInl p) φ) =
      restrictInl (P.outFrame (extendInl (fN + fI + p)) φ) +
        Tr 0 (P.flipIn (extendInl (fN + fI + p)) φ) := by
  have hτ := P.tau_add_tau (Tr 0) s fN fI p φ hadd
  have hout : P.outFrame (extendInl (fN + fI + p)) φ = P.outFrame (extendInl fN) 0 +
      P.outFrame (extendInl fI) 0 + P.outFrame (extendInl p) φ := by
    rw [extendInl_add, extendInl_add, ← P.outFrame_add, ← P.outFrame_add, zero_add, zero_add]
  rw [hT fN, hT fI, ← hτ, hout, restrictInl_add, restrictInl_add]
  f2_abel

end Frag

namespace Gadgets

variable (G : Gadgets)

/-! ### The conditions on the classical rules and on the ideal records -/

/-- **The classical rules track Pauli frames.** For sets `R k` of records of the gate fragments
and `Rec` of records of error correction (the records with trivial syndrome, for a decoder
linear up to a function of the syndrome): the tracked frame from a frame `f` is `f` propagated
through the fragment plus the frame tracked from `0` with the record corrected by the flip of
`f`; tracking from `0` is additive at the records of `R k` and `Rec`. Each condition concerns one
fragment and its rule (Gottesman, Section 10.2, the frame of the ideal decoder, Definition 10.8;
Aliferis–Gottesman–Preskill, quant-ph/0504218, §3). -/
structure IsTracked (R : (k : Kind) → Set ((G.gate k).Loc → F2)) (Rec : Set (G.ec.Loc → F2)) :
    Prop where
  /-- The gate rule is frame-aware. -/
  track_frame : ∀ k f r, G.track k f r = restrictInl ((G.gate k).outFrame (extendInl f) 0) +
    G.track k 0 (r + (G.gate k).flipIn (extendInl f) 0)
  /-- The gate rule from `0` is additive at the records of `R k`. -/
  track_add : ∀ k, ∀ s₀ ∈ R k, ∀ δ, G.track k 0 (s₀ + δ) = G.track k 0 s₀ + G.track k 0 δ
  /-- The error-correction rule is frame-aware. -/
  ecTrack_frame : ∀ f r, G.ecTrack f r = restrictInl (G.ec.outFrame (extendInl f) 0) +
    G.ecTrack 0 (r + G.ec.flipIn (extendInl f) 0)
  /-- The error-correction rule from `0` is additive at the records of `Rec`. -/
  ecTrack_add : ∀ s₀ ∈ Rec, ∀ δ, G.ecTrack 0 (s₀ + δ) = G.ecTrack 0 s₀ + G.ecTrack 0 δ
  /-- The readout of a measurement is frame-aware. -/
  readout_frame : ∀ k, k.IsMeas → ∀ f r, G.readout k f r =
    G.readout k 0 (r + (G.gate k).flipIn (extendInl f) 0)
  /-- The readout from `0` is additive at the records of `R k`. -/
  readout_add : ∀ k, k.IsMeas → ∀ s₀ ∈ R k, ∀ δ,
    G.readout k 0 (s₀ + δ) = G.readout k 0 s₀ + G.readout k 0 δ

variable {G} {Out : Type} {C : Circ Out}

/-- The state of the decoder after the rectangles of the locations `pre`, in this order. -/
noncomputable def decState (s : G.EncLoc C → F2) (pre : List C.Loc) :
    (C.Q → Symp G.B F2) × (C.Loc → F2) :=
  pre.foldl (G.decodeStep C s) (fun _ => 0, fun _ => 0)

/-- The flip of the record of the encoded circuit by the faults `F₁`. -/
noncomputable def encFlip (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) : G.EncLoc C → F2 :=
  (G.encFrag C).flip F₁

/-- The locations of `C` before `L`. -/
abbrev preLoc (L : C.Loc) : List C.Loc := C.frag.order.takeWhile fun x => decide (x ≠ L)

/-- The tracked frame of the blocks of `L` when the decoder reaches the rectangle of `L`. -/
noncomputable def decFin (s : G.EncLoc C → F2) (L : C.Loc) :
    Symp (Fin (C.frag.op L).kind.arity × G.B) F2 :=
  gatherFrame fun j => (decState s (preLoc L)).1 ((C.frag.op L).qubit j)

/-- The record of the gate fragment of `L`. -/
def gateRec (s : G.EncLoc C → F2) (L : C.Loc) : (G.gate (C.frag.op L).kind).Loc → F2 :=
  fun x => s ⟨L, .inl x⟩

/-- The record of the `j`-th error correction of `L`. -/
def ecRec (s : G.EncLoc C → F2) (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    G.ec.Loc → F2 :=
  fun e => s ⟨L, .inr (j, e)⟩

variable (G) in
/-- **The ideal records are code-space records** (the circuit-level input of the frame
argument). Along the decoder run on the record `s`, the record of every gate fragment corrected
by the flip of the tracked frame of its blocks lies in `R k`, and the record of every error
correction corrected by the flip of the tracked frame of its block lies in `Rec`. For a record
of the fault-free encoded circuit, the input of every fragment is a code state carrying the
tracked frame and fresh ancillas, so this holds when `R k` and `Rec` contain the records of the
fault-free fragments on code-space inputs (Aliferis–Gottesman–Preskill, quant-ph/0504218, §3:
the ideal decoder sees the code space). -/
def RecordsIdeal (R : (k : Kind) → Set ((G.gate k).Loc → F2)) (Rec : Set (G.ec.Loc → F2))
    (C : Circ Out) (s : G.EncLoc C → F2) : Prop :=
  ∀ L : C.Loc, gateRec s L + (G.gate _).flipIn (extendInl (decFin s L)) 0 ∈ R _ ∧
    ∀ j, ecRec s L j + G.ec.flipIn (extendInl (blockFrame (G.track _ (decFin s L) (gateRec s L))
      (Fin.castLE (Kind.outArity_le_arity _) j))) 0 ∈ Rec

/-! ### The effective frames -/

variable (G) in
/-- The output of the gate gadget of kind `k` on the effective frame `ε` with faults `φ`
(`Gadgets.gateGadget`). -/
def gateEff (k : Kind) (ε : Symp (Fin k.arity × G.B) F2)
    (φ : (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2) : Symp (Fin k.arity × G.B) F2 :=
  restrictInl ((G.gate k).outFrame (extendInl ε) φ) +
    G.track k 0 ((G.gate k).flipIn (extendInl ε) φ)

variable (G) in
/-- The output of the error-correction gadget on the effective frame `e` with faults `φ`
(`Gadgets.ecGadget`). -/
def ecEff (e : Symp G.B F2) (φ : G.ec.Loc → Symp (G.B ⊕ G.EAnc) F2) : Symp G.B F2 :=
  restrictInl (G.ec.outFrame (extendInl e) φ) + G.ecTrack 0 (G.ec.flipIn (extendInl e) φ)

variable (G) in
/-- The effective frames of the blocks after a rectangle of kind `k`: the gate gadget, then the
error-correction gadget on every block it leaves. -/
def rectEff (k : Kind) (ε : Symp (Fin k.arity × G.B) F2)
    (φ : (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2)
    (φe : Fin k.outArity → G.ec.Loc → Symp (G.B ⊕ G.EAnc) F2) (j : Fin k.arity) :
    Symp G.B F2 :=
  if h : j.val < k.outArity then G.ecEff (blockFrame (G.gateEff k ε φ) j) (φe ⟨j, h⟩)
  else blockFrame (G.gateEff k ε φ) j

/-- One rectangle of effective frames. -/
noncomputable def effStep (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (E : C.Q → Symp G.B F2)
    (L : C.Loc) : C.Q → Symp G.B F2 :=
  Function.extend (C.frag.op L).qubit
    (G.rectEff _ (gatherFrame fun j => E ((C.frag.op L).qubit j)) (gateFaults F₁ L)
      (ecFaults F₁ L)) E

/-- **The effective frames of the blocks** after the rectangles of the locations `pre`, by the
frame gadgets, from error-free blocks. -/
noncomputable def effAfter (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (pre : List C.Loc) :
    C.Q → Symp G.B F2 :=
  pre.foldl (effStep F₁) fun _ => 0

/-- The effective frame of the blocks of `L` before its rectangle. -/
noncomputable def effIn (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) (L : C.Loc) :
    Symp (Fin (C.frag.op L).kind.arity × G.B) F2 :=
  gatherFrame fun j => effAfter F₁ (preLoc L) ((C.frag.op L).qubit j)

/-! ### The decoder, rectangle by rectangle -/

theorem decode_eq (s : G.EncLoc C → F2) (L : C.Loc) :
    G.decode C s L = if (C.frag.op L).kind.IsMeas then
      G.readout _ (decFin s L) (gateRec s L) else 0 := by
  obtain ⟨A, B, hAB, hA⟩ : ∃ A B, C.frag.order = A ++ L :: B ∧ preLoc L = A :=
    ⟨_, _, (List.eq_takeWhile_append_cons (C.frag.mem_order L)).choose_spec, rfl⟩
  have hnd : (A ++ L :: B).Nodup := hAB ▸ C.frag.nodup
  rw [decFin, hA, decode, hAB]
  exact List.foldl_update_apply (G.decodeStep C s) Prod.snd
    (fun st L => if (C.frag.op L).kind.IsMeas then G.readout _
      (gatherFrame fun j => st.1 ((C.frag.op L).qubit j)) (gateRec s L) else 0)
    (fun _ _ => rfl) hnd _

theorem _root_.List.takeWhile_ne_getElem {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {n : ℕ} (hn : n < l.length) : l.takeWhile (fun x => decide (x ≠ l[n])) = l.take n := by
  have hl' : l = l.take n ++ l[n] :: l.drop (n + 1) := by
    rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
  refine List.takeWhile_ne_of_eq_append hl' fun hm => ?_
  rw [hl'] at hl
  exact (List.nodup_append.1 hl).2.2 _ hm _ List.mem_cons_self rfl

theorem take_succ_order {n : ℕ} (hn : n < C.frag.order.length) :
    C.frag.order.take (n + 1) = C.frag.order.take n ++ [C.frag.order[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]

variable {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
  {F₁ : G.EncLoc C → Symp (G.EncQ C) F2}

theorem decState_append (s : G.EncLoc C → F2) (pre : List C.Loc) (L : C.Loc) :
    decState s (pre ++ [L]) = G.decodeStep C s (decState s pre) L := by
  simp [decState]

theorem effAfter_append (pre : List C.Loc) (L : C.Loc) :
    effAfter F₁ (pre ++ [L]) = effStep F₁ (effAfter F₁ pre) L := by
  simp [effAfter]

/-- **Tracked frames plus physical errors are the effective frames**: after every prefix of
rectangles, the tracked frame of the decoder on the noisy record `s + flip F₁`, plus the tracked
frame on the ideal record `s`, plus the physical error on the block, is the effective frame of
the block computed by the frame gadgets. -/
theorem decFrames_add (hT : G.IsTracked R Rec) (hF : ∀ x, Symp.support (F₁ x) ⊆
    (G.encOp C x).support) {s : G.EncLoc C → F2} (hR : G.RecordsIdeal R Rec C s) (n : ℕ) :
    (decState (s + encFlip F₁) (C.frag.order.take n)).1 +
        (decState s (C.frag.order.take n)).1 + G.encBlock C (encAfter F₁ (C.frag.order.take n)) =
      effAfter F₁ (C.frag.order.take n) := by
  induction n with
  | zero =>
    funext q
    simp [decState, effAfter, encAfter, encBlock]
  | succ n ih =>
    by_cases hn : n < C.frag.order.length
    swap
    · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (l := C.frag.order)
        (by omega : C.frag.order.length ≤ n)]
    obtain ⟨L, hLn⟩ : ∃ L, C.frag.order[n] = L := ⟨_, rfl⟩
    have htw : preLoc L = C.frag.order.take n := hLn ▸ List.takeWhile_ne_getElem C.frag.nodup hn
    have hL : L ∉ preLoc L := List.not_mem_takeWhile_ne _ _
    rw [take_succ_order hn, hLn, ← htw]
    rw [← htw] at ih
    rw [encBlock_encAfter_append hF hL, decState_append, decState_append, effAfter_append]
    simp only [decodeStep, effStep]
    rw [extend_add_extend (C.frag.op L).qubit.injective,
      extend_add_extend (C.frag.op L).qubit.injective, ← ih]
    congr 1
    -- the blocks of `L`
    have hin : (gatherFrame fun j => ((decState (s + encFlip F₁) (preLoc L)).1 +
        (decState s (preLoc L)).1 + G.encBlock C (encAfter F₁ (preLoc L)))
          ((C.frag.op L).qubit j)) =
        decFin (s + encFlip F₁) L + decFin s L + blocksBefore F₁ (preLoc L) L := by
      rw [decFin, decFin, ← gatherFrame_add, ← gatherFrame_add]; rfl
    rw [hin]
    change (fun j => _) + (fun j => _) + _ = G.rectEff _ _ _ _
    -- the gate fragment
    have hg : (fun x => s ⟨L, .inl x⟩ + encFlip F₁ ⟨L, .inl x⟩) = gateRec s L +
        (G.gate _).flipIn (extendInl (blocksBefore F₁ (preLoc L) L)) (gateFaults F₁ L) := by
      funext x; exact congrArg (s ⟨L, .inl x⟩ + ·) (flip_inl hF L x)
    have hmid : G.track _ (decFin (s + encFlip F₁) L)
          (fun x => s ⟨L, .inl x⟩ + encFlip F₁ ⟨L, .inl x⟩) +
          G.track _ (decFin s L) (gateRec s L) +
        G.gateMid _ (blocksBefore F₁ (preLoc L) L) (gateFaults F₁ L) =
        G.gateEff _ (decFin (s + encFlip F₁) L + decFin s L + blocksBefore F₁ (preLoc L) L)
          (gateFaults F₁ L) := by
      rw [hg]
      exact (G.gate _).tr_add_tr (G.track _) (hT.track_frame _) _ _ _ _ _
        (hT.track_add _ _ (hR L).1)
    funext j
    simp only [Pi.add_apply, rectOut, rectEff]
    split_ifs with hj
    · have he : (fun e => s ⟨L, .inr (⟨j, hj⟩, e)⟩ + encFlip F₁ ⟨L, .inr (⟨j, hj⟩, e)⟩) =
          ecRec s L ⟨j, hj⟩ + G.ec.flipIn (extendInl (blockFrame (G.gateMid _
            (blocksBefore F₁ (preLoc L) L) (gateFaults F₁ L)) j)) (ecFaults F₁ L ⟨j, hj⟩) := by
        funext e; exact congrArg (s ⟨L, .inr (⟨j, hj⟩, e)⟩ + ·) (flip_inr hF L ⟨j, hj⟩ e)
      rw [he, ← hmid, blockFrame_add, blockFrame_add]
      exact G.ec.tr_add_tr G.ecTrack hT.ecTrack_frame _ _ _ _ _
        (hT.ecTrack_add _ ((hR L).2 ⟨j, hj⟩))
    · rw [← hmid, blockFrame_add, blockFrame_add]
      rfl

/-- **The change of the decoded record**: with faults `F₁`, the decoded record of a
measurement changes by the outcome of the measurement gadget, on the ideal record `0`, applied
to the effective frame of its blocks; the decoded record of the other locations is `0`. -/
theorem decode_add_flip (hT : G.IsTracked R Rec) (hF : ∀ x, Symp.support (F₁ x) ⊆
    (G.encOp C x).support) {s : G.EncLoc C → F2} (hR : G.RecordsIdeal R Rec C s) (L : C.Loc) :
    G.decode C (s + encFlip F₁) L = G.decode C s L +
      if (C.frag.op L).kind.IsMeas then
        G.readout _ 0 ((G.gate _).flipIn (extendInl (effIn F₁ L)) (gateFaults F₁ L))
      else 0 := by
  rw [decode_eq, decode_eq]
  split_ifs with hm
  swap
  · rfl
  have hin : effIn F₁ L = decFin (s + encFlip F₁) L + decFin s L +
      blocksBefore F₁ (preLoc L) L := by
    have h := decFrames_add hT hF hR (C.frag.order.idxOf L)
    rw [← List.takeWhile_ne_eq_take_idxOf (C.frag.mem_order L)] at h
    rw [effIn, ← h, decFin, decFin, ← gatherFrame_add, ← gatherFrame_add]
    rfl
  have hg : gateRec (s + encFlip F₁) L = gateRec s L +
      (G.gate _).flipIn (extendInl (blocksBefore F₁ (preLoc L) L)) (gateFaults F₁ L) := by
    funext x; exact congrArg (s ⟨L, .inl x⟩ + ·) (flip_inl hF L x)
  rw [hT.readout_frame _ hm (decFin (s + encFlip F₁) L), hT.readout_frame _ hm (decFin s L), hg,
    hin]
  have := (G.gate _).tau_add_tau (G.readout _ 0) (gateRec s L) (decFin (s + encFlip F₁) L)
    (decFin s L) (blocksBefore F₁ (preLoc L) L) (gateFaults F₁ L)
    (hT.readout_add _ hm _ (hR L).1)
  rw [← this]
  f2_abel

end Gadgets

end FTQCLean.Tower
