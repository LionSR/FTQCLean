/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146EnvLevel
import FTQCLean.FT.Generic.KitCut

/-!
# The gadgets of a kit inside a compiled circuit with a shared environment

The circuit compiled from a kit of gadgets (`HilbertMB.Kit.compile`) is given extra idle
systems `Y`, the physical systems of environment blocks (`CMCircuit.addEnv`). In a realization
whose locations act on their systems and reach systems of `Y` through their environments only
(`CMCircuit.EnvRealization`), the Kraus operators of the locations of one gadget are operators
on the systems of the gadget, their environments, and the environments of the systems of `Y`
they reach, placed. They form a realization of the gadget alone, whose environment is that of
its systems together with the shared one. An EC gadget reaches no system of `Y` and is a
realization of the EC gadget alone with the environments of its block.

## Main definitions and statements

* `Kit.placeEnv`: an operator on systems, their environments and a shared environment, placed.
* `Kit.exists_alone_gad_env`, `Kit.exists_alone_ec_env`: the gadget of a location and the EC
  gadget of a link inside the compiled circuit with a shared environment.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section PlaceEnv

variable {V Z V' E : Type} [Fintype V] [Fintype Z] [Fintype V'] [DecidableEq V'] [DecidableEq E]

/-- **An operator on the systems `V`, their environments and the environments of the systems
`Z`, placed** on the systems `ι V` of `V'`, their environments and the environments of the
systems `κ Z` of `V'`: the identity on the registers outside `ι V` and on the environments
outside `ι V` and `κ Z`. -/
def placeEnv (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ :=
  Matrix.of fun p q =>
    if (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
        (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) then
      N (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) (q.1 ∘ ι, (q.2 ∘ ι, q.2 ∘ κ))
    else 0

omit [Fintype Lb] in
theorem placeEnv_apply (ι : V ↪ V') (κ : Z ↪ V')
    (N : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ)
    (p q : (V' → Lb) × (V' → E)) :
    placeEnv ι κ N p q =
      if (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
          (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) then
        N (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) (q.1 ∘ ι, (q.2 ∘ ι, q.2 ∘ κ))
      else 0 :=
  rfl

-- SKEL unit=g14.s6_kcut size=S route=entrywise, placeEnv_apply; funext on the systems
omit [Fintype Lb] in
/-- Placement with a shared environment preserves the identity. -/
theorem placeEnv_one (ι : V ↪ V') (κ : Z ↪ V') :
    placeEnv ι κ (1 : Matrix ((V → Lb) × ((V → E) × (Z → E))) _ ℂ) = 1 := by
  sorry

variable [DecidableEq V] [DecidableEq Z] [Fintype E]

-- SKEL unit=g14.s6_kcut size=M route=sum over the configurations with given values off ι V, κ Z
/-- Placement with a shared environment is multiplicative, the systems `ι V` and `κ Z` being
distinct. -/
theorem placeEnv_mul (ι : V ↪ V') (κ : Z ↪ V') (h : ∀ a z, ι a ≠ κ z)
    (N N' : Matrix ((V → Lb) × ((V → E) × (Z → E))) ((V → Lb) × ((V → E) × (Z → E))) ℂ) :
    placeEnv ι κ (N * N') = placeEnv ι κ N * placeEnv ι κ N' := by
  sorry

end PlaceEnv

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb) [Inhabited Lb]
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Y : Type} [Fintype Y] [DecidableEq Y] {φ : (Y → Lb) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  {blk₁ : Fin (K.nc C + 2) → Finset (B × W ⊕ Y)}

/-- The systems of the gadget of `j` among the systems of the compiled circuit with the idle
systems `Y`. -/
def gadEmb (j : Fin (n + 2)) : Fin (A.ar (C.prog.sh j)) × W ↪ B × W ⊕ Y :=
  ((C.prog.pos j).prodMap (Function.Embedding.refl W)).trans Function.Embedding.inl

/-- The systems of the block of the link `k` among the systems of the compiled circuit with
the idle systems `Y`. -/
def ecEmb (k : Layout.ULink C.blk) : W ↪ B × W ⊕ Y :=
  (⟨fun w => (k.val.2, w), Prod.mk_right_injective _⟩ : W ↪ B × W).trans
    Function.Embedding.inl

/-- The idle systems of a set `S`, among the systems of the compiled circuit with the idle
systems `Y`. -/
def idleEmb (S : Finset Y) : {y // y ∈ S} ↪ B × W ⊕ Y :=
  (Function.Embedding.subtype _).trans Function.Embedding.inr

-- SKEL unit=g14.s6_kcut size=L route=as Kit.exists_alone_gad, the environments of S kept in the cut
/-- **The gadget of `j` inside a realization of the compiled circuit with a shared environment
is the gadget alone, placed** (Gottesman, Definitions 10.2, 10.5, 14.1): if the locations of
the gadget of `j` act on their systems and on idle systems of `S`, and the realization reaches
the idle systems of `S` through their environments only, there is a realization of the gadget
of the shape of `j` alone, for the parameter selected by the memory, whose environment is that
of its systems and of the idle systems of `S`, with as many faulty locations, locations acting
on their systems, whose Kraus operators and outcomes along the gadget are those of the
realization of the compiled circuit, and whose visible outcome is that of the decoded outcome
of the gadget. -/
theorem exists_alone_gad_env {En : Finset (B × W ⊕ Y)}
    (r : ((K.compile C).cm.addEnv Y φ hφ).EnvRealization blk₁ En Eb F') (j : Fin (n + 2))
    (S : Finset Y)
    (hblk : ∀ x ∈ gadList (K.ce C) j, blk₁ x ⊆
      ((K.compile C).blk x).map Function.Embedding.inl ∪ S.map Function.Embedding.inr)
    (hS : S.map Function.Embedding.inr ⊆ En) (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ng (C.prog.sh j) + 2)))
      (rs : (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).ViewRealization
        ((Fin (A.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb)) F)
      (f : r.toViewRealization.PIdx (gadList (K.ce C) j) ≃
        rs.PIdx (List.finRange (K.ng (C.prog.sh j) + 2)))
      (ψ : ((K.compile C).cm.addEnv Y φ hφ).OPath (gadList (K.ce C) j) ≃
        (K.gadC (C.prog.sh j) (C.prog.sel j m.1)).OPath
          (List.finRange (K.ng (C.prog.sh j) + 2))),
      #F = nFaults F' (gadList (K.ce C) j) ∧
      (∀ i m' k, RegLocal (rs.op i ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).gate i m') k)
        ((K.gadAt (C.prog.sh j) (C.prog.sel j m.1)).blk i)) ∧
      (∀ pth, r.toViewRealization.pOp (gadList (K.ce C) j) m pth =
        placeEnv (gadEmb C j) (idleEmb S)
          (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c))
            (f pth))) ∧
      (∀ pth, rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2))
          (fun c => m.2 (C.prog.pos j c)) (f pth) =
        ψ (r.toViewRealization.pOut (gadList (K.ce C) j) m pth)) ∧
      ∀ o, K.fin (C.prog.sh j) ((K.gadC (C.prog.sh j) (C.prog.sel j m.1)).runMem
          (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) (ψ o)) =
        A.vis (C.prog.sh j) (K.dlab C j ((K.compile C).cm.opathOfEnv _ o)) := by
  sorry

-- SKEL unit=g14.s6_kcut size=L route=as Kit.exists_alone_ec, with ecEmb
/-- **The EC gadget of a link inside a realization of the compiled circuit with idle systems is
the EC gadget alone, placed on the block of the link**, when the locations of the EC gadget
act on their systems only: its environment is that of the systems of its block. -/
theorem exists_alone_ec_env
    (r : ((K.compile C).cm.addEnv Y φ hφ).ViewLocalRealization blk₁ Eb F')
    (k : Layout.ULink C.blk)
    (hblk : ∀ x ∈ ecList (K.ce C) k, blk₁ x ⊆ ((K.compile C).blk x).map Function.Embedding.inl)
    (m : M × (B → Sc)) :
    ∃ (F : Finset (Fin (K.ne + 2))) (rs : K.ecC.ViewRealization (W → Eb) F)
      (f : r.toViewRealization.PIdx (ecList (K.ce C) k) ≃
        rs.PIdx (List.finRange (K.ne + 2))),
      #F = nFaults F' (ecList (K.ce C) k) ∧
      (∀ i m' k', RegLocal (rs.op i (K.ecC.gate i m') k') (K.ec.blk i)) ∧
      ∀ pth, r.toViewRealization.pOp (ecList (K.ce C) k) m pth =
        place (ecEmb (Y := Y) C k)
          (rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (f pth)) := by
  sorry

end Kit

end HilbertMB
