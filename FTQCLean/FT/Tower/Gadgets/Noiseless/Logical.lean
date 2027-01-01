/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.Noiseless.Rect
import FTQCLean.FT.Tower.Gadgets.Noiseless.State

/-!
# Logical gadgets

`Gadgets.IsLogical` collects the properties of the fixed fragments of one level of encoding that
make the encoded circuit simulate the original one without noise. Each field is an identity of
matrices on the qubits of a single fragment, so that a concrete set of gadgets can discharge it by
a finite computation. They are stated with an *encoder* `enc f` of one block for every Pauli frame
`f` (an isometry from one qubit to the block; the intended choice is `P_f V` for the encoding
isometry `V` of the code and the Pauli operator `P_f` of the frame):

* a gate fragment of a kind that neither prepares nor measures maps the blocks encoded with frames
  `g j` to the blocks encoded with the frames tracked by `track`, with its ancillas discarded in a
  state `gateJunk`, and acts on the logical qubits as the gate;
* a preparation fragment does the same from blocks and logical qubits in `|0…0⟩`;
* a measurement fragment maps the encoded block to the junk state `measJunk` on all its qubits,
  and acts on the logical qubit as the projection onto the outcome read off by `readout`; the
  block is then described by the encoder `measEnc k m` of a measured block;
* error correction maps the block encoded with frame `f` to the block encoded with the frame
  tracked by `ecTrack`, with its ancillas discarded in a state `ecJunk`;
* the junk states of the records decoded to each outcome have total squared norm `1`.

**Shape of the measurement field.** A measured block is entangled with the ancillas of its
measurement fragment, so the junk state of a measurement is a state of all the qubits of the
fragment (`measJunk`), not of its ancillas only; the block is then discarded with the ancillas.

`Gadgets.IsLogical.rect_step` transfers these identities to the rectangle of every location of
every circuit, as a step between encoded states with discarded qubits (`Noiseless.EncState`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of gadgets: properties
of the preparation, gate, measurement and error-correction gadgets in the absence of faults);
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.1.3 and
Section 14.3.

## Main definitions

* `FTQCLean.Tower.Gadgets.IsLogical`: logical gadgets.

## Main statements

* `FTQCLean.Tower.Gadgets.IsLogical.rect_step`: the step of a rectangle on encoded states.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

namespace Noiseless

/-- The encoder of a block that is not yet prepared: `|0…0⟩⟨0|`. -/
noncomputable def freshEnc (B : Type) [Fintype B] [DecidableEq B] : Matrix (B → F2) F2 ℂ :=
  fun z w => if z = 0 ∧ w = 0 then 1 else 0

/-- The projection `|0⟩⟨0|` of one qubit. -/
noncomputable def freshProj : Matrix F2 F2 ℂ := fun w w' => if w = 0 ∧ w' = 0 then 1 else 0

theorem freshEnc_ne_zero {B : Type} [Fintype B] [DecidableEq B] {z : B → F2} {w : F2}
    (h : freshEnc B z w ≠ 0) : z = 0 := by
  by_contra hz
  exact h (by simp [freshEnc, hz])

theorem conjTranspose_freshEnc_mul {B : Type} [Fintype B] [DecidableEq B] :
    (freshEnc B)ᴴ * freshEnc B = freshProj := by
  ext w w'
  simp only [Matrix.mul_apply, conjTranspose_apply, freshEnc, freshProj]
  rw [Finset.sum_eq_single 0 (fun z _ hz => by simp [hz]) (by simp)]
  by_cases hw : w = 0 <;> by_cases hw' : w' = 0 <;> simp [hw, hw']

end Noiseless

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The branch operator of an operation is the branch operator of its kind placed on its
qubits. -/
theorem locMat_eq_placeAlong (o : Op Q) (b : F2) :
    o.locMat b = ManyBody.placeAlong (X := fun _ : Q => F2) o.qubit
      ((⟨o.kind, .refl _⟩ : Op (Fin o.kind.arity)).locMat b) := by
  have h := locMat_map o.qubit (⟨o.kind, .refl _⟩ : Op (Fin o.kind.arity)) b
  rw [← h]
  rfl

/-- An operation that is not a measurement has the branch operator `0` for the outcome `1`. -/
theorem locMat_one_of_not_isMeas {k : Kind} (hk : ¬k.IsMeas) (q : Fin k.arity ↪ Q) :
    (⟨k, q⟩ : Op Q).locMat 1 = 0 := by
  cases k <;> first | exact absurd trivial hk |
    simp [locMat, instrMat, Op.instr]

end Op

namespace Gadgets

variable (G : Gadgets)

/-- The data qubits of a gate fragment of kind `k`, block by block. -/
def gateBlk (k : Kind) : Fin k.arity → G.B → Fin k.arity × G.B ⊕ G.GAnc :=
  fun j b => .inl (j, b)

/-- The data qubits of the error-correction fragment. -/
def ecBlk : Unit → G.B → G.B ⊕ G.EAnc := fun _ b => .inl b

/-- **Logical gadgets**: properties of the fixed fragments of one level of encoding, each an
identity of matrices on the qubits of one fragment (Aliferis–Gottesman–Preskill, §3). -/
structure IsLogical where
  /-- The encoder of one block with a Pauli frame. -/
  enc : Symp G.B F2 → Matrix (G.B → F2) F2 ℂ
  /-- The encoders are isometries. -/
  enc_isometry : ∀ f, (enc f)ᴴ * enc f = 1
  /-- The encoder of a block measured with outcome `m`. -/
  measEnc : Kind → F2 → Matrix (G.B → F2) F2 ℂ
  /-- A measured block is in `|0…0⟩` (its state is part of the junk of the measurement). -/
  measEnc_zero : ∀ k m z w, measEnc k m z w ≠ 0 → z = 0
  /-- The encoder of a measured block fixes the outcome of the measurement. -/
  measEnc_proj : ∀ k, k.IsMeas → ∀ m (j : Fin k.arity),
    ManyBody.placeAt (X := fun _ : Fin k.arity => F2) j ((measEnc k m)ᴴ * measEnc k m) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m =
      (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat m
  /-- The junk state of the ancillas of a gate fragment. -/
  gateJunk : ∀ k, Symp (Fin k.arity × G.B) F2 → ((G.gate k).Loc → F2) → (G.GAnc → F2) → ℂ
  /-- **Gates**: the gate fragment of a kind that neither prepares nor measures acts on encoded
  blocks as the gate, with the tracked frames. -/
  gate_unitary : ∀ k, ¬k.IsPrep → ¬k.IsMeas → ∀ (g : Fin k.arity → Symp G.B F2) t,
    (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun j => enc (g j)) =
      junkMat Function.Embedding.inr (gateJunk k (gatherFrame g) t)
        (encLoc (G.gateBlk k) Sum.inr
          fun j => enc (blockFrame (G.track k (gatherFrame g) t) j)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0
  /-- **Preparations**: the gate fragment of a preparation maps the blocks and logical qubits in
  `|0…0⟩` to the prepared encoded blocks, with the tracked frames. A preparation acts on fresh
  blocks, which no earlier location touched, so its tracked input frame is the initial frame `0`
  (in a well-formed circuit; see `Gadgets.IsLogical.Inv`). -/
  gate_prep : ∀ k, k.IsPrep → ∀ t,
    (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun _ => freshEnc G.B) =
      junkMat Function.Embedding.inr (gateJunk k 0 t)
        (encLoc (G.gateBlk k) Sum.inr
          fun j => enc (blockFrame (G.track k 0 t) j)) *
        ((⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 *
          ManyBody.placeAt (X := fun _ : Fin k.arity => F2) ⟨0, k.arity_pos⟩ freshProj)
  /-- The junk states of a gate fragment that is not a measurement have total squared norm `1`. -/
  sum_gateJunk : ∀ k, ¬k.IsMeas → ∀ fin, ∑ t, vecNormSq (gateJunk k fin t) = 1
  /-- The junk state of all the qubits of a measurement fragment. -/
  measJunk : ∀ k, Symp (Fin k.arity × G.B) F2 → ((G.gate k).Loc → F2) →
    (Fin k.arity × G.B ⊕ G.GAnc → F2) → ℂ
  /-- **Measurements**: the gate fragment of a measurement maps the encoded block to its junk
  state and acts on the logical qubit as the projection onto the outcome read off. -/
  gate_meas : ∀ k, k.IsMeas → ∀ (g : Fin k.arity → Symp G.B F2) t,
    (G.gate k).locOp t * encLoc (G.gateBlk k) Sum.inr (fun j => enc (g j)) =
      junkMat (Function.Embedding.refl _) (measJunk k (gatherFrame g) t)
        (encLoc (G.gateBlk k) Sum.inr
          fun _ => measEnc k (G.readout k (gatherFrame g) t)) *
        (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat (G.readout k (gatherFrame g) t)
  /-- The junk states of the records of a measurement read off as `b` have total squared norm
  `1`. -/
  sum_measJunk : ∀ k, k.IsMeas → ∀ fin b,
    ∑ t with G.readout k fin t = b, vecNormSq (measJunk k fin t) = 1
  /-- The junk state of the ancillas of error correction. -/
  ecJunk : Symp G.B F2 → (G.ec.Loc → F2) → (G.EAnc → F2) → ℂ
  /-- **Error correction** maps the block encoded with a frame to the block encoded with the
  tracked frame. -/
  ec_correct : ∀ f t, G.ec.locOp t * encLoc G.ecBlk Sum.inr (fun _ => enc f) =
    junkMat Function.Embedding.inr (ecJunk f t)
      (encLoc G.ecBlk Sum.inr fun _ => enc (G.ecTrack f t))
  /-- The junk states of error correction have total squared norm `1`. -/
  sum_ecJunk : ∀ f, ∑ t, vecNormSq (ecJunk f t) = 1

variable {Out : Type} (C : Circ Out)

/-- The ancillas of the gate fragment of `L`. -/
def gateAnc (L : C.Loc) : G.GAnc ↪ C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc) :=
  ⟨fun a => (L, .inl a), fun _ _ h => Sum.inl_injective (Prod.ext_iff.1 h).2⟩

/-- The local register of the gate fragment of `L`. -/
def gateReg (L : C.Loc) : LocReg C.Q G.B (C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc))
    (Fin (C.frag.op L).kind.arity) (Fin (C.frag.op L).kind.arity × G.B ⊕ G.GAnc) G.GAnc where
  e := G.embGate C L
  ι := (C.frag.op L).qubit
  anc := G.gateAnc C L
  blkL := G.gateBlk _
  ancL := Sum.inr
  e_blkL _ _ := rfl
  e_ancL _ := rfl
  cover s := by
    rcases s with ⟨j, b⟩ | a
    · exact .inl ⟨j, b, rfl⟩
    · exact .inr ⟨a, rfl⟩

/-- The ancillas of the `j`-th error correction of `L`. -/
def ecAnc (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    G.EAnc ↪ C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc) :=
  ⟨fun e => (L, .inr (Fin.castLE ((Kind.outArity_le_arity _).trans (Kind.arity_le_two _)) j, e)),
    fun _ _ h => (Prod.ext_iff.1 (Sum.inr_injective (Prod.ext_iff.1 h).2)).2⟩

/-- The logical qubit of the `j`-th error correction of `L`. -/
def ecQubit (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) : C.Q :=
  (C.frag.op L).qubit (Fin.castLE (Kind.outArity_le_arity _) j)

/-- The local register of the `j`-th error correction of `L`. -/
def ecReg (L : C.Loc) (j : Fin (C.frag.op L).kind.outArity) :
    LocReg C.Q G.B (C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc)) Unit (G.B ⊕ G.EAnc) G.EAnc where
  e := G.embEC C L j
  ι := Function.Embedding.punit (ecQubit C L j)
  anc := G.ecAnc C L j
  blkL := G.ecBlk
  ancL := Sum.inr
  e_blkL _ _ := rfl
  e_ancL _ := rfl
  cover s := by
    rcases s with b | a
    · exact .inl ⟨(), b, rfl⟩
    · exact .inr ⟨a, rfl⟩

theorem extend_punit {α β : Type} [DecidableEq α] (q : α) (M : β) (ω : α → β) :
    Function.extend (Function.Embedding.punit q : PUnit ↪ α) (fun _ => M) ω =
      Function.update ω q M := by
  funext q'
  by_cases h : q' = q
  · subst h
    rw [Function.update_self]
    exact (Function.Embedding.punit q').injective.extend_apply _ _ PUnit.unit
  · rw [Function.update_of_ne h, Function.extend_apply']
    rintro ⟨u, hu⟩
    exact h hu.symm

end Gadgets

end FTQCLean.Tower
