/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Embed
import FTQCLean.FT.Generic.Compiled.CompileProtocol
/-!
# Theorem 14.7 for a kit of fault-tolerant gadgets

A fault-tolerant kit of gadgets over a gate alphabet is a protocol compiled from gadgets on the
circuits over the alphabet: the simulation of a circuit is the compiled circuit, again a
circuit over the alphabet. Every tower of compiled circuits tolerates block-local CP noise of
every rate below a threshold given by the sizes of the gadgets.

## Main definitions and statements

* `Kit.KSpec`: a circuit over the alphabet with its blocks and classical memory.
* `Kit.protocol`: **the protocol of a fault-tolerant kit**.
* `Kit.toleratesRate`: **Theorem 14.7 for a kit of gadgets fault tolerant in the sense of
  Definition 10.5**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, Theorem 14.7, eq. (14.61).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **A circuit over the alphabet `A`** with its number of locations, blocks and classical
memory. -/
structure KSpec (A : Alphabet Lb) (Out : Type) where
  /-- The number of locations is `n + 2`. -/
  n : ℕ
  /-- The blocks. -/
  B : Type
  /-- The classical memory. -/
  M : Type
  [fB : Fintype B]
  [dB : DecidableEq B]
  [neB : Nonempty B]
  [fM : Fintype M]
  [dM : DecidableEq M]
  /-- The circuit. -/
  circ : ACircuit A n B M Out

attribute [instance] KSpec.fB KSpec.dB KSpec.neB KSpec.fM KSpec.dM

section Simulation

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Nonempty W]
  [Fintype Sc] [DecidableEq Sc] {Out : Type}

/-- **The simulation of a circuit over the alphabet `A'`** of a kit: the circuit compiled from the
kit, over the alphabet `A` of the gadgets. -/
noncomputable def ftSpec (K : Kit A' A W Sc Rb) (s : KSpec A' Out) : KSpec A Out where
  n := K.nc s.circ
  B := s.B × W
  M := s.M × (s.B → Sc)
  circ := K.compile s.circ

end Simulation

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  (K : Kit A A W Sc Rb) {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

/-- **The protocol of a fault-tolerant kit** (Gottesman, Definitions 10.5, 10.6): the circuits
over the alphabet, each simulated by the circuit compiled from the kit, which is a level
compiled from fault-tolerant gadgets. -/
noncomputable def protocol (hK : K.IsFT t) : SegProtocol Out t where
  Spec := KSpec A Out
  n s := s.n
  B s := s.B
  Lb _ := Lb
  M s := s.M
  Lk s := Layout.ULink s.circ.blk
  Le _ := Fin (K.ne + 2)
  Lg _ := Fin K.glen
  W _ := W
  Rb _ := Rb
  circuit s := s.circ.cm
  layout s := s.circ.layout
  ft := K.ftSpec
  lvl s := K.level s.circ
  ne _ := inferInstanceAs (Nonempty (_ × W))
  isFT s := K.level_isFT s.circ hK

/-- **Theorem 14.7 for a kit of gadgets fault tolerant in the sense of Definition 10.5**
(Gottesman, Theorem 14.7, p. 274): for a kit of gadgets over a gate alphabet, fault tolerant
for a code correcting `t ≥ 1` errors, with gadgets of at most `glen` locations on at most
`amax` blocks and an EC gadget of `ne + 2` locations, every tower of compiled circuits
tolerates block-local CP noise of every rate below the threshold of eq. (14.61) for
`A = 2 * amax * (ne + 2) + glen`. -/
theorem toleratesRate (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out) (I : Type*) [Fintype I]
    {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold
      (fun r => ((2 * K.amax * (K.ne + 2) + K.glen).choose r : ℝ)) t
      (2 * K.amax * (K.ne + 2) + K.glen)) :
    ToleratesRate I
      (fun k => ((K.protocol hK).toConcatProtocol.circuit
          ((K.protocol hK).toConcatProtocol.level s k)).noisyViewAny
        ((K.protocol hK).toConcatProtocol.layout
          ((K.protocol hK).toConcatProtocol.level s k)).blk) p := by
  refine (K.protocol hK).toleratesRate ht ?_ s I hp0 hp
  intro (s' : KSpec A Out) j
  have hm : ∀ j, #(s'.circ.layout.blk j) ≤ K.amax := fun j => by
    change #(univ.map (s'.circ.prog.pos j)) ≤ _
    rw [card_map, card_univ, Fintype.card_fin]
    exact K.ar_le _
  have h := s'.circ.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2))
    (Lg := Fin K.glen) hm j fun _ => false
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact h

end Kit

end HilbertMB
