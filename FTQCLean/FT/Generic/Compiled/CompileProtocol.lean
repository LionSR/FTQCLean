/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Compiled.CompileRect
import FTQCLean.FT.Generic.Compiled.ConcatProtocol

/-!
# Theorem 14.7 for a protocol compiled from fault-tolerant gadgets

A protocol whose every circuit is simulated by a level compiled from gadgets that are fault
tolerant for a code correcting `t` errors (`SegLevel.IsFT`) is a concatenated protocol in the
sense of `HilbertMB.ConcatProtocol`: its decoded simulation is `SegLevel.decSim` and Theorem 14.1
is `SegLevel.decSim_correctBy`. The numbers of minimal malignant sets are bounded by binomial
coefficients of a bound `A` on the size of the exRecs, so the threshold theorem holds below the
threshold of eq. (14.61) for these numbers, with no hypothesis on the malignant sets. A level
whose gadgets are fault tolerant outside fragile locations (`SegLevel.IsFTF`) is a level of a
tower with fragile locations (`HilbertMB.CMLevelF`), to which the two-rate flow of
`MalignantEnumerator.exists_advNoise_zero_multiStep` applies through `CMLevelF.profileReduces`.

## Main definitions

* `SegProtocol`: a protocol compiled from fault-tolerant gadgets.
* `SegProtocol.toConcatProtocol`: it is a concatenated protocol.
* `SegLevel.cmLevelF`: a compiled level with fragile gadget locations.

## Main statements

* `SegProtocol.toleratesRate`: **Theorem 14.7** for a protocol compiled from gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Theorem 14.1, Lemma 14.5, eq. (14.61), Theorem 14.7,
Sections 13.5, 14.3.
-/

open Finset

universe u

namespace HilbertMB

open HilbertStrip

/-- **A protocol compiled from fault-tolerant gadgets** (Gottesman, Definition 10.5): a family of
circuits on blocks, each simulated by a circuit of the family that is a level compiled from
gadgets for a code correcting `t` errors (`SegLevel` with `SegLevel.IsFT`), on at least one
physical system. -/
structure SegProtocol (Out : Type) [Fintype Out] [DecidableEq Out] (t : ℕ) where
  /-- The circuits of the protocol. -/
  Spec : Type u
  /-- The number of locations. -/
  n : Spec → ℕ
  /-- The blocks. -/
  B : Spec → Type
  /-- The basis of a block. -/
  Lb : Spec → Type
  /-- The classical memory. -/
  M : Spec → Type
  /-- The wires. -/
  Lk : Spec → Type
  /-- The locations of an error correction gadget. -/
  Le : Spec → Type
  /-- The locations of a gate gadget. -/
  Lg : Spec → Type
  /-- The physical systems of a block of the simulation. -/
  W : Spec → Type
  /-- The syndromes of a block of the simulation. -/
  Rb : Spec → Type
  [fB : ∀ s, Fintype (B s)]
  [dB : ∀ s, DecidableEq (B s)]
  [fLb : ∀ s, Fintype (Lb s)]
  [dLb : ∀ s, DecidableEq (Lb s)]
  [fM : ∀ s, Fintype (M s)]
  [dM : ∀ s, DecidableEq (M s)]
  [fLk : ∀ s, Fintype (Lk s)]
  [dLk : ∀ s, DecidableEq (Lk s)]
  [fLe : ∀ s, Fintype (Le s)]
  [dLe : ∀ s, DecidableEq (Le s)]
  [fLg : ∀ s, Fintype (Lg s)]
  [dLg : ∀ s, DecidableEq (Lg s)]
  [fW : ∀ s, Fintype (W s)]
  [dW : ∀ s, DecidableEq (W s)]
  [fRb : ∀ s, Fintype (Rb s)]
  [dRb : ∀ s, DecidableEq (Rb s)]
  /-- The circuit. -/
  circuit : ∀ s, CMCircuit (n s) (B s → Lb s) (M s) Out
  /-- Its layout in blocks. -/
  layout : ∀ s, Layout (n s) (B s) (Lk s)
  /-- The fault-tolerant simulation. -/
  ft : Spec → Spec
  /-- The simulation is compiled from gadgets. -/
  lvl : ∀ s, SegLevel (circuit s) (layout s) (circuit (ft s)) (layout (ft s)).blk (W s) (Le s)
    (Lg s) (Rb s)
  ne : ∀ s, Nonempty (B (ft s))
  /-- The gadgets are fault tolerant for a code correcting `t` errors. -/
  isFT : ∀ s, (lvl s).IsFT t

namespace SegProtocol

attribute [instance] fB dB fLb dLb fM dM fLk dLk fLe dLe fLg dLg fW dW fRb dRb

variable {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ} (P : SegProtocol.{u} Out t)

/-- **A protocol compiled from fault-tolerant gadgets is a concatenated protocol** (Gottesman,
Theorem 14.1 and Lemma 14.5 for every level). -/
noncomputable def toConcatProtocol : ConcatProtocol.{u} Out t where
  Spec := P.Spec
  n := P.n
  B := P.B
  Lb := P.Lb
  M := P.M
  Lk := P.Lk
  Le := P.Le
  Lg := P.Lg
  circuit := P.circuit
  layout := P.layout
  ft := P.ft
  sim s :=
    haveI := P.ne s
    (P.lvl s).decSim
  correct s :=
    haveI := P.ne s
    (P.lvl s).decSim_correctBy (P.isFT s)

/-- **Theorem 14.7 for a protocol compiled from fault-tolerant gadgets** (Gottesman,
Theorem 14.7, p. 274, with Definition 10.5): if every exRec of the protocol has at most `A`
locations, every tower of the protocol tolerates block-local CP noise of every rate below the
threshold of eq. (14.61) for the numbers `A.choose r`, which bound the numbers of minimal
malignant sets of `r` locations. -/
theorem toleratesRate (ht : 1 ≤ t) {A : ℕ}
    (hA : ∀ s j, #((P.layout s).W.exRec (Le := P.Le s) (Lg := fun _ => P.Lg s) j
      fun _ => false) ≤ A)
    (s : P.Spec) (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => (A.choose r : ℝ)) t A) :
    ToleratesRate I
      (fun k => (P.toConcatProtocol.circuit (P.toConcatProtocol.level s k)).noisyViewAny
        (P.toConcatProtocol.layout (P.toConcatProtocol.level s k)).blk) p := by
  refine P.toConcatProtocol.toleratesRate ht (ι := Unit) (fun _ r => (A.choose r : ℝ))
    (fun _ r => Nat.cast_nonneg _) hA (fun s j => ⟨(), fun r => ?_⟩) s I hp0 fun _ => hp
  exact_mod_cast ((P.toConcatProtocol.sim s).card_minMal_filter_le
    (P.toConcatProtocol.correct s) j r).1.trans (Nat.choose_le_choose r (hA s j))

end SegProtocol

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

/-- **A level compiled from gadgets that are fault tolerant outside fragile locations is a level
of a tower with fragile locations** (Gottesman, Sections 13.5, 14.3, Lemma 14.5): every
realization of the compiled circuit is simulated by a realization of `C` whose faults are
confined to the bad locations of Procedure 14.1 and the locations one of whose fragile gadget
locations is faulty. -/
noncomputable def cmLevelF [Nonempty B'] {t : ℕ} {frag : Fin (n + 2) → Finset Lg}
    (hft : H.IsFTF t frag) :
    CMLevelF (C'.noisyViewAny blk') (C.noisyViewAny Λ.blk) Λ.W t Le Lg where
  e := H.e
  frag := frag
  sim {F'} (r : C'.AnyViewRealization blk' F') :=
    (H.decWitness r.real (fun _ => Classical.choice (Compile.nonempty_of_trace_pi
      r.real.env_trace)) (H.bad t F')).exists_view _ fun _ hj =>
      H.correctAt r.real _ hft (fun h => hj (mem_union_left _ h))
        fun h => hj (mem_union_right _ h)

end SegLevel

end HilbertMB
