/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Reduction

/-!
# One level of encoding

A `Gadgets` value fixes, for a code on the block of qubits `B`, the circuit fragments of one level
of encoding:

* for every kind of location a *gate fragment* acting on the blocks of the location and on
  ancillas `GAnc`: the encoded preparation, wait, gate or measurement;
* an *error-correction fragment* acting on one block and on ancillas `EAnc`;
* the classical processing: how the Pauli frame of the blocks tracked by the classical decoder
  is updated by the record of a gate fragment (`track`) and of an error correction (`ecTrack`),
  and how the logical outcome of an encoded measurement is read off its record (`readout`).

`Gadgets.compile` replaces every location `L` of a circuit `C` by its *rectangle*: the gate
fragment of its kind on the blocks of its qubits, with fresh ancillas, followed by error
correction on every block it leaves (none for a measurement). The qubits of `compile C` are the
blocks `C.Q × B` and the ancillas of all rectangles; its locations are the pairs of a location
of `C` and a location of its rectangle, in the time order of `C` and then of the rectangle; its
classical output is the output of `C` after the decoder `Gadgets.decode`, which processes the
rectangles in time order, tracking one Pauli frame per block. So `compile C` is again a circuit
with the output type of `C`, and the encoding can be iterated.

The *extended rectangle* (exRec) of `L` (`Gadgets.exRec`) is its rectangle together with the
error corrections, at the end of the previous rectangles, of the blocks of its qubits. Its size
is at most `Gadgets.exRecBound`, the size of the largest rectangle plus two error corrections,
independently of `C`. `Gadgets.levelReduces_compile_of_frame` is the level reduction of
`compile C` to `C` with the rate `exRecBound.choose (t + 1) * q ^ (t + 1)`, under noiseless
simulation and frame covariance of the decoder for the bad truncated exRecs.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3
(Definitions 10.4 and 10.5: rectangles and extended rectangles), Section 14.3 (Procedure 14.1,
Theorem 14.6); Aliferis–Gottesman–Preskill, quant-ph/0504218, §§3–5.

**Scope restriction:** every logical qubit is encoded in one block of the same code, the
gadgets are fixed fragments that do not depend on the circuit, and corrections are not applied
but tracked in the classical decoder (Pauli-frame tracking).

## Main definitions

* `FTQCLean.Tower.Gadgets`: the fragments and classical processing of one level of encoding.
* `FTQCLean.Tower.Gadgets.compile`: the encoded circuit.
* `FTQCLean.Tower.Gadgets.decode`: the classical decoder of the encoded record.
* `FTQCLean.Tower.Gadgets.exRec`, `FTQCLean.Tower.Gadgets.exRecBound`: extended rectangles and
  their size bound.

## Main statements

* `FTQCLean.Tower.Gadgets.card_exRec_le`: every exRec has at most `exRecBound` locations.
* `FTQCLean.Tower.Gadgets.card_compile_loc_le`: one level of encoding multiplies the number of
  locations by at most `rectBound`.
* `FTQCLean.Tower.Gadgets.levelReduces_compile_of_frame`: level reduction from frame covariance.
-/

open Finset

namespace FTQCLean.Tower

/-- The fragments and the classical processing of one level of encoding, for a code on the block
`B` (Gottesman, Section 10.1.3). -/
structure Gadgets where
  /-- The qubits of one code block. -/
  B : Type
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  /-- The ancillas of a gate fragment. -/
  GAnc : Type
  [fintypeGAnc : Fintype GAnc]
  [decEqGAnc : DecidableEq GAnc]
  /-- The ancillas of an error-correction fragment. -/
  EAnc : Type
  [fintypeEAnc : Fintype EAnc]
  [decEqEAnc : DecidableEq EAnc]
  /-- The gate fragment of every kind of location, on the blocks of the location and ancillas. -/
  gate : (k : Kind) → Frag (Fin k.arity × B ⊕ GAnc)
  /-- The error-correction fragment, on one block and ancillas. -/
  ec : Frag (B ⊕ EAnc)
  /-- The tracked Pauli frame of the blocks after a gate fragment, from the tracked frame
  before it and its record. -/
  track : (k : Kind) → Symp (Fin k.arity × B) F2 → ((gate k).Loc → F2) →
    Symp (Fin k.arity × B) F2
  /-- The tracked Pauli frame of a block after error correction, from the tracked frame before
  it and its record. -/
  ecTrack : Symp B F2 → (ec.Loc → F2) → Symp B F2
  /-- The logical outcome of an encoded measurement, from the tracked frame of its block and the
  record of its fragment. -/
  readout : (k : Kind) → Symp (Fin k.arity × B) F2 → ((gate k).Loc → F2) → F2

namespace Gadgets

attribute [instance] fintypeB decEqB fintypeGAnc decEqGAnc fintypeEAnc decEqEAnc

variable (G : Gadgets)

/-! ### Frames of several blocks -/

/-- The Pauli frame of `n` blocks assembled from the frames of the blocks. -/
def _root_.FTQCLean.Tower.gatherFrame {n : ℕ} {B : Type} (f : Fin n → Symp B F2) :
    Symp (Fin n × B) F2 :=
  Symp.mk (fun p => Symp.x (f p.1) p.2) (fun p => Symp.z (f p.1) p.2)

/-- The Pauli frame of the block `j` of a frame of `n` blocks. -/
def _root_.FTQCLean.Tower.blockFrame {n : ℕ} {B : Type} (v : Symp (Fin n × B) F2) (j : Fin n) :
    Symp B F2 :=
  Symp.mk (fun b => Symp.x v (j, b)) (fun b => Symp.z v (j, b))

/-! ### Rectangles -/

/-- The locations of the rectangle of a location of kind `k`: the gate fragment and the error
correction of every block it leaves. -/
abbrev RectLoc (k : Kind) : Type := (G.gate k).Loc ⊕ Fin k.outArity × G.ec.Loc

/-- The locations of a rectangle in time order. -/
def rectOrder (k : Kind) : List (G.RectLoc k) :=
  (G.gate k).order.map Sum.inl ++ (List.finRange k.outArity ×ˢ G.ec.order).map Sum.inr

theorem nodup_rectOrder (k : Kind) : (G.rectOrder k).Nodup := by
  refine List.nodup_append.2 ⟨(G.gate k).nodup.map Sum.inl_injective,
    ((List.nodup_finRange _).product G.ec.nodup).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
  exact Sum.inl_ne_inr

theorem mem_rectOrder {k : Kind} (x : G.RectLoc k) : x ∈ G.rectOrder k := by
  rcases x with g | ⟨j, e⟩
  · exact List.mem_append_left _ (List.mem_map_of_mem ((G.gate k).mem_order g))
  · exact List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_product.2 ⟨List.mem_finRange j, G.ec.mem_order e⟩))

/-! ### The encoded circuit -/

variable {Out : Type} (C : Circ Out)

/-- The qubits of the encoded circuit: the blocks of the qubits of `C`, and for every location of
`C` the ancillas of its gate fragment and of up to two error corrections. -/
abbrev EncQ : Type := C.Q × G.B ⊕ C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)

/-- The locations of the encoded circuit: a location of `C` and a location of its rectangle. -/
abbrev EncLoc : Type := Σ L : C.Loc, G.RectLoc (C.frag.op L).kind

/-- The qubits of the gate fragment of `L` in the encoded circuit. -/
def embGate (L : C.Loc) : Fin (C.frag.op L).kind.arity × G.B ⊕ G.GAnc ↪ G.EncQ C where
  toFun
    | .inl (j, b) => .inl ((C.frag.op L).qubit j, b)
    | .inr a => .inr (L, .inl a)
  inj' := by
    rintro (⟨j, b⟩ | a) (⟨j', b'⟩ | a') h <;> simp only [Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at h ⊢
    · exact ⟨(C.frag.op L).qubit.injective h.1, h.2⟩
    · exact h.2

/-- The qubits of the `j`-th error correction of `L` in the encoded circuit. -/
def embEC (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) : G.B ⊕ G.EAnc ↪ G.EncQ C where
  toFun
    | .inl b => .inl ((C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j), b)
    | .inr e => .inr (L, .inr (Fin.castLE
        ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) j, e))
  inj' := by
    rintro (b | e) (b' | e') h <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq] at h ⊢
    · exact h.2
    · exact h.2.2

/-- The operation of a location of the encoded circuit. -/
def encOp : G.EncLoc C → Op (G.EncQ C)
  | ⟨L, .inl g⟩ => ((G.gate _).op g).map (G.embGate C L)
  | ⟨L, .inr (j, e)⟩ => (G.ec.op e).map (G.embEC C L j)

/-- The locations of the encoded circuit and their operations, in time order. -/
def encFrag : Frag (G.EncQ C) where
  Loc := G.EncLoc C
  op := G.encOp C
  order := C.frag.order.sigma fun L => G.rectOrder (C.frag.op L).kind
  nodup := C.frag.nodup.sigma fun _ => G.nodup_rectOrder _
  mem_order := fun ⟨L, x⟩ => List.mem_sigma.2 ⟨C.frag.mem_order L, G.mem_rectOrder x⟩

/-- One step of the decoder: process the rectangle of `L` with the record `s` of the encoded
circuit, updating the tracked frames of the blocks and the decoded record. -/
noncomputable def decodeStep (s : G.EncLoc C → F2) (st : (C.Q → Symp G.B F2) × (C.Loc → F2))
    (L : C.Loc) : (C.Q → Symp G.B F2) × (C.Loc → F2) :=
  let o := C.frag.op L
  let fin : Symp (Fin o.kind.arity × G.B) F2 := gatherFrame fun j => st.1 (o.qubit j)
  let g : (G.gate o.kind).Loc → F2 := fun x => s ⟨L, .inl x⟩
  let mid := G.track o.kind fin g
  let fout : Fin o.kind.arity → Symp G.B F2 := fun j =>
    if h : j.val < o.kind.outArity then
      G.ecTrack (blockFrame mid j) fun e => s ⟨L, .inr (⟨j.val, h⟩, e)⟩
    else blockFrame mid j
  (Function.extend o.qubit fout st.1,
    Function.update st.2 L (if o.kind.IsMeas then G.readout o.kind fin g else 0))

/-- The classical decoder: the decoded record of `C` computed from the record of the encoded
circuit, processing the rectangles in time order from untracked frames. -/
noncomputable def decode (s : G.EncLoc C → F2) : C.Loc → F2 :=
  (C.frag.order.foldl (G.decodeStep C s) (fun _ => 0, fun _ => 0)).2

/-- **One level of encoding**: every location of `C` replaced by its rectangle, and the classical
output of `C` composed with the decoder (Gottesman, Section 10.1.3). -/
noncomputable def compile : Circ Out where
  Q := G.EncQ C
  frag := G.encFrag C
  post s := C.post (G.decode C s)

@[simp] theorem compile_post (s : (G.compile C).Loc → F2) :
    (G.compile C).post s = C.post (G.decode C s) := rfl

/-! ### Extended rectangles -/

/-- The location acting on the qubit `q` most recently before `L`, if any. -/
def _root_.FTQCLean.Tower.Frag.prev {Q : Type} [DecidableEq Q] (P : Frag Q) (L : P.Loc) (q : Q) :
    Option P.Loc :=
  ((P.order.takeWhile (· ≠ L)).filter fun L' => q ∈ (P.op L').support).getLast?

/-- The error corrections of the rectangle of `L'` on the block of the qubit `q`. -/
def ecOn (L' : C.Loc) (q : C.Q) : Finset (G.EncLoc C) :=
  ((univ : Finset (Fin (C.frag.op L').kind.outArity × G.ec.Loc)).filter fun p =>
    (C.frag.op L').qubit (Fin.castLE (Kind.outArity_le_arity _) p.1) = q).image
      fun p => ⟨L', .inr p⟩

/-- The leading error correction of the block of `q` before `L`: the error correction of that
block at the end of the previous rectangle acting on `q`. -/
def lead (L : C.Loc) (q : C.Q) : Finset (G.EncLoc C) :=
  match C.frag.prev L q with
  | none => ∅
  | some L' => G.ecOn C L' q

/-- The extended rectangle of `L`: its rectangle and the leading error corrections of the blocks
of its qubits (Gottesman, Definition 10.5). -/
def exRec (L : C.Loc) : Finset (G.EncLoc C) :=
  univ.image (Sigma.mk L) ∪ univ.biUnion fun j => G.lead C L ((C.frag.op L).qubit j)

/-- A bound on the size of every extended rectangle: the largest rectangle and two error
corrections. -/
def exRecBound : ℕ :=
  (univ.sup fun k => Fintype.card (G.RectLoc k)) + 2 * Fintype.card G.ec.Loc

theorem card_ecOn_le (L' : C.Loc) (q : C.Q) : #(G.ecOn C L' q) ≤ Fintype.card G.ec.Loc := by
  refine card_image_le.trans ?_
  rw [← card_univ]
  refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  rintro ⟨j, e⟩ hp ⟨j', e'⟩ hp' (h : e = e')
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
  have := (C.frag.op L').qubit.injective (hp.trans hp'.symm)
  rw [Fin.castLE_inj] at this
  rw [this, h]

theorem card_lead_le (L : C.Loc) (q : C.Q) : #(G.lead C L q) ≤ Fintype.card G.ec.Loc := by
  unfold lead
  split
  · simp
  · exact G.card_ecOn_le C _ q

/-- **Every extended rectangle has at most `exRecBound` locations**, whatever the circuit. -/
theorem card_exRec_le (L : C.Loc) : #(G.exRec C L) ≤ G.exRecBound := by
  unfold exRec exRecBound
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_image_le.trans ?_
    rw [card_univ]
    exact le_sup (f := fun k => Fintype.card (G.RectLoc k)) (mem_univ (C.frag.op L).kind)
  · refine card_biUnion_le.trans ?_
    calc ∑ j, #(G.lead C L ((C.frag.op L).qubit j))
        ≤ ∑ _j : Fin (C.frag.op L).kind.arity, Fintype.card G.ec.Loc :=
          sum_le_sum fun j _ => G.card_lead_le C L _
      _ = (C.frag.op L).kind.arity * Fintype.card G.ec.Loc := by simp
      _ ≤ 2 * Fintype.card G.ec.Loc := Nat.mul_le_mul_right _ (Kind.arity_le_two _)

/-- A bound on the size of every rectangle: the largest rectangle. -/
def rectBound : ℕ :=
  univ.sup fun k => Fintype.card (G.RectLoc k)

/-- **One level of encoding multiplies the number of locations by at most `rectBound`**, the
size of the largest rectangle (Gottesman, Definition 10.6 and Section 14.3.2, p. 272). -/
theorem card_compile_loc_le :
    Fintype.card (G.compile C).Loc ≤ G.rectBound * Fintype.card C.Loc := by
  change Fintype.card (G.EncLoc C) ≤ _
  rw [Fintype.card_sigma]
  calc ∑ L, Fintype.card (G.RectLoc (C.frag.op L).kind)
      ≤ ∑ _L : C.frag.Loc, G.rectBound :=
        sum_le_sum fun L _ => le_sup (f := fun k => Fintype.card (G.RectLoc k)) (mem_univ _)
    _ = G.rectBound * Fintype.card C.Loc := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-! ### Level reduction -/

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction of one level of encoding from frame covariance** (Gottesman, Theorem 14.6
with eq. (14.49); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5 and §9). Suppose the
decoder pushes the ideal record law of `compile C` to that of `C` (noiseless simulation), and
every admissible fault of `compile C` on a fault path `Φ` has an admissible fault of `C` on the
locations whose truncated exRec contains `t + 1` faults, whose flip it decodes to on the ideal
records (frame covariance). Then adversarial noise of rate `q` on `pauliModel (compile C)` is
simulated by adversarial noise of rate `exRecBound.choose (t + 1) * q ^ (t + 1)` on
`pauliModel C`, with a constant independent of `C`. -/
theorem levelReduces_compile_of_frame (t : ℕ) {I : Type*} [Fintype I]
    (hlaw : ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀, (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hframe : ∀ Φ F₁, (G.compile C).frag.Adm Φ F₁ →
      ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
        ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
          G.decode C (s₁ + (G.compile C).frag.flip F₁) = G.decode C s₁ + C.frag.flipIn v F₀)
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel (G.compile C)) (pauliModel C) q
      (G.exRecBound.choose (t + 1) * q ^ (t + 1)) :=
  levelReduces_of_frame t (C₁ := G.compile C) (G.decode C) (fun _ => rfl) hlaw (G.exRec C)
    hframe (G.card_exRec_le C) hq

end Gadgets

end FTQCLean.Tower
