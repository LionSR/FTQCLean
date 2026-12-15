/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcSource
import FTQCLean.FT.SurfaceFactory

/-!
# A node of a factory: three candidate rounds, the first accepted one delivered

A distillation round (Protocols 13.2 and 17.7) takes `|J|` patch states, the inputs, and either
accepts and delivers one patch state or rejects. `RoundMap` records what a physical round must
satisfy: for every fault set, its outputs over the records have total squared norm the product of
the squared norms of the inputs (the discarded patches are read out completely); outside a
witnessed failure event of weight `δ`,

* (accept) if the round accepts and at most two inputs are not multiples of their targets, the
  output is a multiple of the target `vout` (the code detects two arbitrary input errors);
* (reject) if the round rejects although every input is a multiple of its target, the output
  vanishes (perfect inputs are never rejected, as in Protocol 13.2).

`RoundMap.node` runs three candidates, each on its own inputs from its own children, and
delivers the output of the first accepted candidate (of the last one if none accepts), the
other outputs being read out. It is a `PatchSource` with the weight of one step of the factory
recursion: `3 (δ + C(|J|, 3) u³) + (δ + |J| u)³`, the first term for a candidate with a failed
round or three bad inputs, the second for three candidates each with a failed round or one bad
input (`SurfaceFactory`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7) and Section 13.3 (Protocols 13.2 and 13.4).
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery

open Classical in
/-- **A physical distillation round** on patches of `surfaceCode m`, with inputs `J` of targets
`vin`, the target `vout` of the output, under faults of strength `p` with failure weight `δ`. -/
structure RoundMap (m : ℕ) (J : Type) [Fintype J] (vin : J → F2 → ℂ) (vout : F2 → ℂ)
    (p δ : ℝ) where
  /-- The fault slots of the round. -/
  Slot : Type
  /-- The records of the round. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The output for the faulty slots `F`, the record `r` and the input states `χ`. -/
  out : Finset Slot → Rec → (J → (SurfaceQubit m → F2) → ℂ) → (SurfaceQubit m → F2) → ℂ
  /-- Whether the round accepts. -/
  accept : Rec → Bool
  /-- For every fault set the outputs on code-state inputs have total squared norm that of the
  inputs. -/
  complete : ∀ (F : Finset Slot) (χ : J → (SurfaceQubit m → F2) → ℂ),
    (∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) →
    ∑ r, vecNormSq (out F r χ) = ∏ j, vecNormSq (χ j)
  /-- The outputs on code-state inputs are code states. -/
  mem : ∀ F r (χ : J → (SurfaceQubit m → F2) → ℂ),
    (∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) →
    out F r χ ∈ (surfaceCode m).toStabCode.codeSpace
  /-- The failure event of the round. -/
  fails : Finset Slot × Rec → Prop
  /-- The failure event is witnessed by sets of faulty slots of weight at most `δ`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ fails δ
  /-- An accepting round with at most two bad code-state inputs delivers the target. -/
  good : ∀ F r (χ : J → (SurfaceQubit m → F2) → ℂ), ¬ fails (F, r) → accept r = true →
    (∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) →
    #{j | ¬ ∃ c : ℂ, χ j = c • patchState m (vin j)} ≤ 2 →
    ∃ c : ℂ, out F r χ = c • patchState m vout
  /-- A rejecting round with inputs that are all multiples of their targets delivers zero. -/
  reject : ∀ F r (χ : J → (SurfaceQubit m → F2) → ℂ), ¬ fails (F, r) → accept r = false →
    (∀ j, ∃ c : ℂ, χ j = c • patchState m (vin j)) → out F r χ = 0

attribute [instance] RoundMap.fintypeSlot RoundMap.decEqSlot RoundMap.fintypeRec
  RoundMap.decEqRec

/-- The candidate delivered by a node: the first accepted one, the last one if none is. -/
def selCand (acc : Fin 3 → Bool) : Fin 3 := if acc 0 then 0 else if acc 1 then 1 else 2

namespace RoundMap

variable {m : ℕ} {J : Type} [Fintype J] [DecidableEq J] {vin : J → F2 → ℂ} {vout : F2 → ℂ}
  {p δ u : ℝ} (R : RoundMap m J vin vout p δ) (ch : Fin 3 → (j : J) → PatchSource m (vin j) p u)

/-- The fault slots of a node: for every candidate, those of its round and of its children. -/
abbrev NodeSlot : Type := Σ c : Fin 3, R.Slot ⊕ Σ j : J, (ch c j).Slot

/-- The records of a node: for every candidate a record of its round and of its children, and
the readout words of the discarded outputs. -/
abbrev NodeRec : Type :=
  ((c : Fin 3) → R.Rec × ((j : J) → (ch c j).Rec)) × (Fin 3 → SurfaceQubit m → F2)

/-- The faulty slots of the round of candidate `c`. -/
def roundSlots (F : Finset (NodeSlot R ch)) (c : Fin 3) : Finset R.Slot :=
  univ.filter fun s => (⟨c, Sum.inl s⟩ : NodeSlot R ch) ∈ F

/-- The faulty slots of the child `j` of candidate `c`. -/
def childSlots (F : Finset (NodeSlot R ch)) (c : Fin 3) (j : J) : Finset (ch c j).Slot :=
  univ.filter fun s => (⟨c, Sum.inr ⟨j, s⟩⟩ : NodeSlot R ch) ∈ F

/-- The output of candidate `c`: its round applied to the states delivered by its children. -/
noncomputable def cand (F : Finset (NodeSlot R ch)) (r : NodeRec R ch) (c : Fin 3) :
    (SurfaceQubit m → F2) → ℂ :=
  R.out (roundSlots R ch F c) (r.1 c).1 fun j => (ch c j).out (childSlots R ch F c j) ((r.1 c).2 j)

/-- The candidate selected on the record `r`. -/
def sel (r : NodeRec R ch) : Fin 3 := selCand fun c => R.accept (r.1 c).1

/-- **The output of a node**: the output of the selected candidate, times the amplitudes of the
readout words of the other outputs, normalized by the number of words of one patch. -/
noncomputable def nodeOut (F : Finset (NodeSlot R ch)) (r : NodeRec R ch) :
    (SurfaceQubit m → F2) → ℂ :=
  ((∏ c ∈ univ.erase (sel R ch r), cand R ch F r c (r.2 c)) *
      ((Real.sqrt (Fintype.card (SurfaceQubit m → F2)) : ℝ) : ℂ)⁻¹) • cand R ch F r (sel R ch r)

open Classical in
/-- Candidate `c` is bad: its round fails or at least three of its children fail. -/
def BadCand (θ : Finset (NodeSlot R ch) × NodeRec R ch) (c : Fin 3) : Prop :=
  R.fails (roundSlots R ch θ.1 c, (θ.2.1 c).1) ∨
    3 ≤ #{j | (ch c j).fails (childSlots R ch θ.1 c j, (θ.2.1 c).2 j)}

/-- Candidate `c` is weak: its round fails or one of its children fails. -/
def WeakCand (θ : Finset (NodeSlot R ch) × NodeRec R ch) (c : Fin 3) : Prop :=
  R.fails (roundSlots R ch θ.1 c, (θ.2.1 c).1) ∨
    ∃ j, (ch c j).fails (childSlots R ch θ.1 c j, (θ.2.1 c).2 j)

/-- The failure event of a node: some candidate is bad, or every candidate is weak. -/
def NodeFails (θ : Finset (NodeSlot R ch) × NodeRec R ch) : Prop :=
  (∃ c, BadCand R ch θ c) ∨ ∀ c, WeakCand R ch θ c

-- SKEL unit=g17.src_node size=M route=sum the discarded words, R.complete, children complete
/-- **A node is complete**: for every fault set its outputs have total squared norm one. -/
theorem nodeOut_complete (F : Finset (NodeSlot R ch)) :
    ∑ r, vecNormSq (nodeOut R ch F r) = 1 := by
  sorry

-- SKEL unit=g17.src_node size=M route=accepted sel: R.good; none accepted: R.reject kills a factor
/-- **The law of a node**: unless the node fails, it delivers a multiple of the target. -/
theorem nodeOut_law (F : Finset (NodeSlot R ch)) (r : NodeRec R ch)
    (h : ¬ NodeFails R ch (F, r)) : ∃ c : ℂ, nodeOut R ch F r = c • patchState m vout := by
  sorry

-- SKEL unit=g17.src_node size=M route=Witnessed.atLeast, biUnion over c, biInter (round_witnessed)
/-- **The failure of a node is witnessed** with the weight of one step of the factory
recursion. -/
theorem nodeFails_witnessed (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    Witnessed (fun θ : Finset (NodeSlot R ch) × NodeRec R ch => θ.1) (fun _ => p) Finset.univ
      (NodeFails R ch)
      (3 * (δ + (Fintype.card J).choose 3 * u ^ 3) + (δ + Fintype.card J * u) ^ 3) := by
  sorry

/-- **The node of three candidates** as a source of the target `vout`. -/
noncomputable def node (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hu : 0 ≤ u) :
    PatchSource m vout p
      (3 * (δ + (Fintype.card J).choose 3 * u ^ 3) + (δ + Fintype.card J * u) ^ 3) where
  Slot := NodeSlot R ch
  Rec := NodeRec R ch
  decEqRec := Classical.decEq _
  out := nodeOut R ch
  complete := nodeOut_complete R ch
  mem _ _ := Submodule.smul_mem _ _ (R.mem _ _ _ fun _ => PatchSource.mem _ _ _)
  fails := NodeFails R ch
  witnessed := nodeFails_witnessed R ch hp hδ hu
  law := nodeOut_law R ch

end RoundMap

end SurfaceComputation
