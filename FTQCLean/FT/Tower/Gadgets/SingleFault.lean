/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.FaultSets

/-!
# The single-fault reduction

The final error and the flip of the record of a fragment are additive in the input frame and in
the faults (`Frag.outFrame_add`, `Frag.flipIn_add`). Hence, for `t = 1`, the fault-tolerance
properties of the gadgets of `Gadgets.IsFT` follow from two kinds of instances:

* no fault and an arbitrary input frame, where the fragment acts by an additive map that is
  determined by its values on the basis frames (`Frag.outFrame_of_basis`,
  `Frag.flipIn_of_basis`), and
* one faulty location carrying one Pauli operator on the qubits of that location, and the
  trivial input (`Frag.eq_zero_or_single_of_nFaults_le_one`).

For gates this gives block-wise GPP and GCP (`Gadgets.isBlockGPP_GCP_of_single`) from the
logical action of the fault-free fragment, its behaviour on the stabilizer space and the
normalizer of one block, and one weight bound per single fault; for preparations it gives PPP
and PCP (`Gadgets.isPPP_PCP_of_single`) from one filter and one decoding condition per single
fault.

For general `t` (with `FTQCLean.FT.Tower.Certificates.FaultSets`): a gate whose rule is additive
satisfies block-wise GPP and GCP for every `t` from the same single-fault bounds
(`Gadgets.isBlockGPP_GCP_of_additive`), and a preparation satisfies PPP and PCP for `t` errors
from its fault sets of at most `t` locations (`Gadgets.isPPP_PCP_of_faultSets`), of which
`Gadgets.isPPP_PCP_of_single` is the case `t = 1`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2
(Definitions 10.10–10.14); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3 and §9.

## Main statements

* `FTQCLean.Tower.Frag.eq_zero_or_single_of_nFaults_le_one`: at most one fault is no fault or a
  single fault.
* `FTQCLean.Tower.Frag.outFrame_of_basis`, `FTQCLean.Tower.Frag.flipIn_of_basis`: the fault-free
  action of a fragment from the basis frames.
* `FTQCLean.Tower.isBlockGPP_GCP_of_out`: block-wise GPP and GCP for an output that is a
  logical action plus an error of the faults.
* `FTQCLean.Tower.Gadgets.isBlockGPP_GCP_of_single`: block-wise GPP and GCP from single faults.
* `FTQCLean.Tower.Gadgets.isPPP_PCP_of_single`: PPP and PCP from single faults.
* `FTQCLean.Tower.Gadgets.isBlockGPP_GCP_of_additive`: block-wise GPP and GCP for every `t`.
* `FTQCLean.Tower.Gadgets.isPPP_PCP_of_faultSets`: PPP and PCP from fault sets.
* `FTQCLean.Tower.passesFilter_blockHat_one`, `FTQCLean.Tower.decodes_blockHat_one`: filters and
  decoding of one block.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Frames on blocks and ancillas -/

section Frames

variable {κ X : Type}

@[simp] theorem extendInl_zero : (extendInl (0 : Symp κ F2) : Symp (κ ⊕ X) F2) = 0 := by
  funext i
  rcases i with (a | a) | (a | a) <;> simp [extendInl]

@[simp] theorem restrictInl_zero : restrictInl (0 : Symp (κ ⊕ X) F2) = 0 := by
  funext i; rcases i <;> rfl

theorem symp_add_self {ι : Type} (v : Symp ι F2) : v + v = 0 := by
  funext i; exact CharTwo.add_self_eq_zero (v i)

@[simp] theorem blockFrame_zero {n : ℕ} {B : Type} (j : Fin n) :
    blockFrame (0 : Symp (Fin n × B) F2) j = 0 := by
  funext s; rcases s <;> rfl

theorem frame_ext_block {n : ℕ} {B : Type} {v w : Symp (Fin n × B) F2}
    (h : ∀ j, blockFrame v j = blockFrame w j) : v = w := by
  rw [← gatherFrame_blockFrame v, ← gatherFrame_blockFrame w]
  exact congrArg gatherFrame (funext h)

/-- The extension of a frame of the blocks by the identity on the ancillas, as an additive
map. -/
def extendHom : Symp κ F2 →+ Symp (κ ⊕ X) F2 where
  toFun := extendInl
  map_zero' := extendInl_zero
  map_add' := extendInl_add

end Frames

/-! ### The fault-free action of a fragment -/

namespace Frag

section Linear

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

@[simp] theorem outFrame_zero_zero : P.outFrame 0 0 = 0 := by
  have h := P.outFrame_add 0 0 0 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.mp h.symm

@[simp] theorem flipIn_zero_zero : P.flipIn 0 0 = 0 := by
  have h := P.flipIn_add 0 0 0 0
  rw [add_zero, add_zero] at h
  exact add_eq_left.mp h.symm

/-- The final error and the flip split into the parts of the input and of the faults. -/
theorem outFrame_split (v : Symp Q F2) (F : P.Loc → Symp Q F2) :
    P.outFrame v F = P.outFrame v 0 + P.outFrame 0 F := by
  have h := P.outFrame_add v 0 0 F
  rwa [add_zero, zero_add] at h

theorem flipIn_split (v : Symp Q F2) (F : P.Loc → Symp Q F2) :
    P.flipIn v F = P.flipIn v 0 + P.flipIn 0 F := by
  have h := P.flipIn_add v 0 0 F
  rwa [add_zero, zero_add] at h

/-- The final error of the faults alone, as an additive map of the faults. -/
def faultFrameHom : (P.Loc → Symp Q F2) →+ Symp Q F2 where
  toFun F := P.outFrame 0 F
  map_zero' := P.outFrame_zero_zero
  map_add' F F' := by
    have h := P.outFrame_add 0 0 F F'
    rwa [add_zero] at h

/-- The flip of the record by the faults alone, as an additive map of the faults. -/
def faultFlipHom : (P.Loc → Symp Q F2) →+ (P.Loc → F2) where
  toFun F := P.flipIn 0 F
  map_zero' := P.flipIn_zero_zero
  map_add' F F' := by
    have h := P.flipIn_add 0 0 F F'
    rwa [add_zero] at h

@[simp] theorem faultFrameHom_apply (F : P.Loc → Symp Q F2) : P.faultFrameHom F = P.outFrame 0 F :=
  rfl

@[simp] theorem faultFlipHom_apply (F : P.Loc → Symp Q F2) : P.faultFlipHom F = P.flipIn 0 F :=
  rfl

end Linear

section Blocks

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] (P : Frag (κ ⊕ X))

/-- The propagation of an input frame on the blocks through the fault-free fragment. -/
def outHom : Symp κ F2 →+ Symp (κ ⊕ X) F2 where
  toFun e := P.outFrame (extendInl e) 0
  map_zero' := by rw [extendInl_zero, outFrame_zero_zero]
  map_add' a b := by
    have h := P.outFrame_add (extendInl a) (extendInl b) 0 0
    rw [add_zero] at h
    rw [extendInl_add, h]

/-- The flip of the record by an input frame on the blocks. -/
def flipHom : Symp κ F2 →+ (P.Loc → F2) where
  toFun e := P.flipIn (extendInl e) 0
  map_zero' := by rw [extendInl_zero, flipIn_zero_zero]
  map_add' a b := by
    have h := P.flipIn_add (extendInl a) (extendInl b) 0 0
    rw [add_zero] at h
    rw [extendInl_add, h]

end Blocks

end Frag

theorem addHom_ext_F2 {ι M : Type} [Finite ι] [DecidableEq ι] [AddCommMonoid M]
    {A B : (ι → F2) →+ M} (h : ∀ i, A (Pi.single i 1) = B (Pi.single i 1)) : A = B :=
  AddMonoidHom.functions_ext _ _ _ fun i x => by
    rcases F2.eq_zero_or_eq_one x with rfl | rfl
    · simp only [Pi.single_zero, map_zero]
    · exact h i

namespace Frag

variable {κ X : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] (P : Frag (κ ⊕ X))

/-- **The fault-free propagation from the basis frames**: an action of the fragment on the input
frames of the blocks checked on the frames with one nonzero coordinate holds for every frame. -/
theorem outFrame_of_basis (w : Symp κ F2 →+ Symp κ F2)
    (hb : ∀ i, P.outFrame (extendInl (Pi.single i 1)) 0 = extendInl (w (Pi.single i 1)))
    (e : Symp κ F2) : P.outFrame (extendInl e) 0 = extendInl (w e) :=
  DFunLike.congr_fun (addHom_ext_F2 (A := P.outHom) (B := extendHom.comp w) hb) e

/-- **The fault-free flip from the basis frames.** -/
theorem flipIn_of_basis (g : Symp κ F2 →+ (P.Loc → F2))
    (hb : ∀ i, P.flipIn (extendInl (Pi.single i 1)) 0 = g (Pi.single i 1))
    (e : Symp κ F2) : P.flipIn (extendInl e) 0 = g e :=
  DFunLike.congr_fun (addHom_ext_F2 (A := P.flipHom) (B := g) hb) e

end Frag

/-! ### At most one fault -/

namespace Frag

variable {Q : Type} [Fintype Q] (P : Frag Q)

/-- **At most one fault is no fault or a single fault.** -/
theorem eq_zero_or_single_of_nFaults_le_one (F : P.Loc → Symp Q F2) (hF : P.nFaults F ≤ 1) :
    F = 0 ∨ ∃ l, F = Pi.single l (F l) ∧ F l ≠ 0 := by
  by_cases h0 : F = 0
  · exact Or.inl h0
  · right
    obtain ⟨l, hl⟩ := Function.ne_iff.mp h0
    refine ⟨l, ?_, hl⟩
    funext l'
    by_cases e : l' = l
    · subst e; simp
    · rw [Pi.single_eq_of_ne e]
      by_contra hne
      have h2 : ({l, l'} : Finset P.Loc) ⊆ Finset.univ.filter (fun l => F l ≠ 0) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simpa
      have := Finset.card_le_card h2
      rw [Finset.card_pair (Ne.symm e)] at this
      unfold Frag.nFaults at hF
      omega

/-- **A property of the admissible faults with at most one fault** holds as soon as it holds for
no fault and for every single fault carrying a nonzero Pauli operator on the qubits of its
location. -/
theorem induction_single [DecidableEq Q] {Pr : (P.Loc → Symp Q F2) → Prop} (h0 : Pr 0)
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ (P.op l).support → Pr (Pi.single l p))
    (F : P.Loc → Symp Q F2) (hAdm : P.Adm univ F) (hF : P.nFaults F ≤ 1) : Pr F :=
  P.forall_nFaults_le_iff (t := 1) (Pr := fun _ F => Pr F) |>.2
    (P.faultSets_le_one (Pr := fun _ F => Pr F) h0 h1) F hAdm hF

end Frag

/-! ### Gates on blocks -/

section BlockWise

variable {B : Type} [Fintype B] {n : ℕ} {Φ : Type*}

theorem add_add_add_self {ι : Type} (a b d : Symp ι F2) : a + d + (b + d) = a + b := by
  rw [show a + d + (b + d) = a + b + (d + d) by abel, symp_add_self, add_zero]

/-- **Block-wise GPP and GCP of a gate gadget whose output is a logical action plus an error of
the faults.** If the logical action `w` is additive, keeps the stabilizer space and the
normalizer of every block and does not increase the weight of a block beyond the total weight,
and the error `D φ` of a branch with `s ≤ t` faults has at most `s` errors on every block, the
gadget satisfies block-wise GPP and GCP (Gottesman, Definitions 10.10 and 10.11). -/
theorem isBlockGPP_GCP_of_out (g : GateGadget (Fin n × B) Φ) (V : Submodule F2 (Symp B F2))
    (t : ℕ) (w : Symp (Fin n × B) F2 →+ Symp (Fin n × B) F2)
    (hwV : ∀ e, (∀ j, blockFrame e j ∈ V) → ∀ j, blockFrame (w e) j ∈ V)
    (hwD : ∀ e, (∀ j, blockFrame e j ∈ Symp.dual V) → ∀ j, blockFrame (w e) j ∈ Symp.dual V)
    (hwt : ∀ f j, Symp.weight (blockFrame (w f) j) ≤ Symp.weight f)
    (D : Φ → Symp (Fin n × B) F2) (hout : ∀ e φ, g.out e φ = w e + D φ)
    (hD : ∀ φ, g.faults φ ≤ t → ∀ j, Symp.weight (blockFrame (D φ) j) ≤ g.faults φ) :
    IsBlockGPP g V t ∧ IsBlockGCP g V t w := by
  have hwF : ∀ f : Fin n → Symp B F2, ∀ r : Fin n → ℕ,
      (∀ j, Symp.weight (f j) ≤ r j) → Symp.weight (gatherFrame f) ≤ ∑ j, r j := by
    intro f r hf
    rw [weight_eq_sum_blockFrame]
    exact sum_le_sum fun j _ => by rw [blockFrame_gatherFrame]; exact hf j
  refine ⟨fun r e φ hp hs j => ?_, fun r e l φ hl hd hs j => ?_⟩
  · choose f hf hfm using hp
    have hs1 : g.faults φ ≤ t := by omega
    refine ⟨blockFrame (w (gatherFrame f)) j + blockFrame (D φ) j,
      (Symp.weight_add_le _ _).trans (add_le_add ((hwt _ j).trans
        (hwF f r hf)) (hD φ hs1 j)), ?_⟩
    rw [hout, blockFrame_add, add_add_add_self, ← blockFrame_add, ← map_add]
    exact hwD _ (fun j' => by rw [blockFrame_add, blockFrame_gatherFrame]; exact hfm j') j
  · choose f hf hfm using hd
    have hs1 : g.faults φ ≤ t := by omega
    refine ⟨blockFrame (w (gatherFrame f)) j + blockFrame (D φ) j,
      ((Symp.weight_add_le _ _).trans (add_le_add ((hwt _ j).trans
        (hwF f r hf)) (hD φ hs1 j))).trans hs, ?_⟩
    rw [hout, blockFrame_add, add_add_add_self, ← blockFrame_add, ← blockFrame_add, ← map_add,
      ← map_add]
    exact hwV _ (fun j' => by
      rw [blockFrame_add, blockFrame_add, blockFrame_gatherFrame]; exact hfm j') j

end BlockWise

/-! ### One block -/

section OneBlock

theorem passesFilter_blockHat_one {n : ℕ} (hn : n = 1) {B : Type} [Fintype B]
    {W : Submodule F2 (Symp B F2)} {r : ℕ} {v : Symp (Fin n × B) F2} (j : Fin n)
    (h : PassesFilter W r (blockFrame v j)) :
    PassesFilter (blockHat n W) r v := by
  subst hn
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨gatherFrame fun _ => f, ?_, mem_dual_blockHat.2 fun j' => ?_⟩
  · rw [weight_eq_sum_blockFrame]; simpa using hf
  · rw [blockFrame_add, blockFrame_gatherFrame, Subsingleton.elim j' j]; exact hm

theorem decodes_blockHat_one {n : ℕ} (hn : n = 1) {B : Type} [Fintype B]
    {W : Submodule F2 (Symp B F2)} {r : ℕ} {v l : Symp (Fin n × B) F2} (j : Fin n)
    (h : Decodes W r (blockFrame v j) (blockFrame l j)) : Decodes (blockHat n W) r v l := by
  subst hn
  have := decodes_gatherFrame (r := fun _ => r) (e := blockFrame v) (l := blockFrame l)
    (fun j' => by rw [Subsingleton.elim j' j]; exact h)
  simpa using this

end OneBlock

/-! ### The induced gadgets -/

namespace Gadgets

variable (G : Gadgets)

/-- The output of the gate gadget of a branch alone: the error on the blocks left by the faults
of the branch plus the frame tracked from their flip. -/
def faultOut (k : Kind) (F : (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2) :
    Symp (Fin k.arity × G.B) F2 :=
  restrictInl ((G.gate k).outFrame 0 F) + G.track k 0 ((G.gate k).flipIn 0 F)

theorem faultOut_zero (k : Kind) (h0 : G.track k 0 0 = 0) : G.faultOut k 0 = 0 := by
  rw [faultOut, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero, h0, add_zero]

/-- The output of a gate gadget is the action of the fault-free fragment on the input plus the
output of the faults alone, when the fault-free fragment does not change the frame tracked from
a flip. -/
theorem gateGadget_out (k : Kind) (w : Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2)
    (hw : ∀ e, restrictInl ((G.gate k).outFrame (extendInl e) 0) = w e)
    (hfl : ∀ e ρ, G.track k 0 ((G.gate k).flipIn (extendInl e) 0 + ρ) = G.track k 0 ρ)
    (e : Symp (Fin k.arity × G.B) F2) (φ : (G.gate k).Branch) :
    (G.gateGadget k).out e φ = w e + G.faultOut k φ.val := by
  change restrictInl ((G.gate k).outFrame (extendInl e) φ.val) +
    G.track k 0 ((G.gate k).flipIn (extendInl e) φ.val) = _
  rw [Frag.outFrame_split, Frag.flipIn_split, restrictInl_add, hw, hfl, faultOut, add_assoc]

/-- **Block-wise GPP and GCP of a gate gadget from single faults** (`t = 1`). The fault-free
fragment acts on the blocks by the additive map `w`, which keeps the stabilizer space and the
normalizer of every block and does not increase the weight of a block beyond the total weight;
it does not change the frame tracked from a flip; and every single fault, a Pauli operator on the
qubits of one location, leaves at most one error on every block. -/
theorem isBlockGPP_GCP_of_single (k : Kind) (V : Submodule F2 (Symp G.B F2))
    (w : Symp (Fin k.arity × G.B) F2 →+ Symp (Fin k.arity × G.B) F2)
    (hwV : ∀ e, (∀ j, blockFrame e j ∈ V) → ∀ j, blockFrame (w e) j ∈ V)
    (hwD : ∀ e, (∀ j, blockFrame e j ∈ Symp.dual V) → ∀ j, blockFrame (w e) j ∈ Symp.dual V)
    (hwt : ∀ f j, Symp.weight (blockFrame (w f) j) ≤ Symp.weight f)
    (hw : ∀ e, restrictInl ((G.gate k).outFrame (extendInl e) 0) = w e)
    (hfl : ∀ e ρ, G.track k 0 ((G.gate k).flipIn (extendInl e) 0 + ρ) = G.track k 0 ρ)
    (h0 : G.track k 0 0 = 0)
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((G.gate k).op l).support →
      ∀ j, Symp.weight (blockFrame (G.faultOut k (Pi.single l p)) j) ≤ 1) :
    IsBlockGPP (G.gateGadget k) V 1 ∧ IsBlockGCP (G.gateGadget k) V 1 w := by
  refine isBlockGPP_GCP_of_out _ V 1 w hwV hwD hwt (fun φ => G.faultOut k φ.val)
    (G.gateGadget_out k w hw hfl) fun φ hφ => ?_
  change (G.gate k).nFaults φ.val ≤ 1 at hφ
  change ∀ j, Symp.weight (blockFrame (G.faultOut k φ.val) j) ≤ (G.gate k).nFaults φ.val
  refine (G.gate k).induction_single
    (Pr := fun F => ∀ j, Symp.weight (blockFrame (G.faultOut k F) j) ≤ (G.gate k).nFaults F)
    (fun j => by rw [G.faultOut_zero k h0, blockFrame_zero, Symp.weight_zero]; exact Nat.zero_le _)
    (fun l p hp hs j => by rw [Frag.nFaults_single _ l p hp]; exact h1 l p hp hs j)
    φ.val φ.property hφ

/-- The output of the faults alone is additive in the faults when the rule is additive. -/
theorem faultOut_add (k : Kind)
    (htr : ∀ ρ ρ', G.track k 0 (ρ + ρ') = G.track k 0 ρ + G.track k 0 ρ')
    (F F' : (G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2) :
    G.faultOut k (F + F') = G.faultOut k F + G.faultOut k F' := by
  have h1 := (G.gate k).outFrame_add 0 0 F F'
  have h2 := (G.gate k).flipIn_add 0 0 F F'
  rw [add_zero] at h1 h2
  rw [faultOut, h1, h2, restrictInl_add, htr, faultOut, faultOut]
  abel

/-- The output of the faults alone, as an additive map, for an additive rule. -/
def faultOutHom (k : Kind)
    (htr : ∀ ρ ρ', G.track k 0 (ρ + ρ') = G.track k 0 ρ + G.track k 0 ρ') :
    ((G.gate k).Loc → Symp (Fin k.arity × G.B ⊕ G.GAnc) F2) →+ Symp (Fin k.arity × G.B) F2 where
  toFun := G.faultOut k
  map_zero' := G.faultOut_zero k (by simpa using htr 0 0)
  map_add' := G.faultOut_add k htr

/-- **Block-wise GPP and GCP of a gate gadget with an additive rule, for every `t`**
(Gottesman, Definitions 10.10 and 10.11; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3
and §9). The hypotheses are those of `Gadgets.isBlockGPP_GCP_of_single` with an additive rule in
place of `track k 0 0 = 0`: the output of the faults is then additive, the weight of a block is
subadditive, and the single-fault bound gives at most `s` errors on every block for `s` faults
(`Frag.additive_of_single`). -/
theorem isBlockGPP_GCP_of_additive (k : Kind) (V : Submodule F2 (Symp G.B F2)) (t : ℕ)
    (w : Symp (Fin k.arity × G.B) F2 →+ Symp (Fin k.arity × G.B) F2)
    (hwV : ∀ e, (∀ j, blockFrame e j ∈ V) → ∀ j, blockFrame (w e) j ∈ V)
    (hwD : ∀ e, (∀ j, blockFrame e j ∈ Symp.dual V) → ∀ j, blockFrame (w e) j ∈ Symp.dual V)
    (hwt : ∀ f j, Symp.weight (blockFrame (w f) j) ≤ Symp.weight f)
    (hw : ∀ e, restrictInl ((G.gate k).outFrame (extendInl e) 0) = w e)
    (hfl : ∀ e ρ, G.track k 0 ((G.gate k).flipIn (extendInl e) 0 + ρ) = G.track k 0 ρ)
    (htr : ∀ ρ ρ', G.track k 0 (ρ + ρ') = G.track k 0 ρ + G.track k 0 ρ')
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((G.gate k).op l).support →
      ∀ j, Symp.weight (blockFrame (G.faultOut k (Pi.single l p)) j) ≤ 1) :
    IsBlockGPP (G.gateGadget k) V t ∧ IsBlockGCP (G.gateGadget k) V t w := by
  refine isBlockGPP_GCP_of_out _ V t w hwV hwD hwt (fun φ => G.faultOut k φ.val)
    (G.gateGadget_out k w hw hfl) fun φ _ => ?_
  exact (G.gate k).additive_of_single (G.faultOutHom k htr)
    (fun r a => ∀ j, Symp.weight (blockFrame a j) ≤ r) (fun j => by simp)
    (fun r s a b ha hb j => by
      rw [blockFrame_add]; exact (Symp.weight_add_le _ _).trans (add_le_add (ha j) (hb j)))
    h1 φ.val φ.property

theorem prepGadget_out (k : Kind) (φ : (G.gate k).Branch) :
    (G.prepGadget k).out φ = G.faultOut k φ.val := by
  change restrictInl ((G.gate k).outFrame (extendInl 0) φ.val) +
    G.track k 0 ((G.gate k).flipIn (extendInl 0) φ.val) = _
  rw [extendInl_zero]; rfl

/-- **PPP and PCP of a preparation gadget from fault sets** (Gottesman, Definitions 10.13 and
10.14, any `t`): the output of every set `S` of at most `t` faulty locations passes the
`#S`-filter of the stabilizer space `W` and decodes with `t` errors to the target stabilizer
space `T`. The rule of a preparation is in general not additive (it decodes the record of the
verification), so the check runs over fault sets, not single faults. -/
theorem isPPP_PCP_of_faultSets (k : Kind) (W T : Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (t : ℕ)
    (h : ∀ S : Finset (G.gate k).Loc, #S ≤ t → ∀ p, (G.gate k).IsFaultSet S p →
      PassesFilter W #S (G.faultOut k ((G.gate k).faultSet S p)) ∧
        Decodes T t (G.faultOut k ((G.gate k).faultSet S p)) 0) :
    (G.prepGadget k).IsPPP W t ∧ (G.prepGadget k).IsPCP T t := by
  have key := (G.gate k).forall_nFaults_le_iff (t := t)
    (Pr := fun n F => PassesFilter W n (G.faultOut k F) ∧ Decodes T t (G.faultOut k F) 0) |>.2 h
  refine ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩
  · rw [prepGadget_out]; exact (key φ.val φ.property hφ).1
  · rw [prepGadget_out]; exact (key φ.val φ.property hφ).2

/-- **PPP and PCP of a preparation gadget from single faults** (`t = 1`): the frame tracked from
the trivial flip vanishes, and the output of every single fault passes the `1`-filter of the
stabilizer space `W` and decodes with one error to the target stabilizer space `T`. This is
`Gadgets.isPPP_PCP_of_faultSets` at `t = 1`. -/
theorem isPPP_PCP_of_single (k : Kind) (W T : Submodule F2 (Symp (Fin k.arity × G.B) F2))
    (h0 : G.track k 0 0 = 0)
    (h1 : ∀ l p, p ≠ 0 → Symp.support p ⊆ ((G.gate k).op l).support →
      PassesFilter W 1 (G.faultOut k (Pi.single l p)) ∧
        Decodes T 1 (G.faultOut k (Pi.single l p)) 0) :
    (G.prepGadget k).IsPPP W 1 ∧ (G.prepGadget k).IsPCP T 1 :=
  G.isPPP_PCP_of_faultSets k W T 1 ((G.gate k).faultSets_le_one
    (Pr := fun n F => PassesFilter W n (G.faultOut k F) ∧ Decodes T 1 (G.faultOut k F) 0)
    (by rw [G.faultOut_zero k h0]; exact ⟨passesFilter_zero 0, decodes_zero_zero 1⟩) h1)

end Gadgets

end FTQCLean.Tower
