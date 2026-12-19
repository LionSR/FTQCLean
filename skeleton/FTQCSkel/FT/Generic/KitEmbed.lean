/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitCut

/-!
# A fault-tolerant kit compiles circuits into levels with fault-tolerant gadgets

The fault-tolerance properties of the gadgets of a kit alone give the properties of the gadgets
inside every realization of the compiled circuit, in the form `HilbertMB.SegLevel.IsFTF` asks.

## Main statements

* `Kit.level_ec`, `Kit.level_gad`: the EC gadgets and the gadgets of the compiled circuit.
* `Kit.level_isFT`: **a fault-tolerant kit compiles every circuit into a level with
  fault-tolerant gadgets**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb)
  [Inhabited Lb]
variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

-- SKEL unit=g14.tk_embed size=L route=exists_alone_ec and ECFT with the environment W → Eb and
--   the reference e₀; dconj of an operator placed on one block is the decoded operator of the
--   block placed (BlockCode.piKron_place1_conj, wd is the product of the decoders with
--   environments), so ecrp and eccp of IsECb give the two clauses
/-- The EC gadgets of the level compiled from a fault-tolerant kit satisfy the ECRP and ECCP
inside every realization. -/
theorem level_ec {t : ℕ} (hK : K.ECFT t) (e₀ : W → Eb) (k : Layout.ULink C.blk)
    (m : M × (B → Sc)) (p : r.toViewRealization.PIdx (ecList (K.ce C) k)) :
    (nFaults F' (ecList (K.ce C) k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
          ((K.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList (K.ce C) k)))) *
        dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (ecList (K.ce C) k) m p)) ∧
    ∀ r₀, r₀ + nFaults F' (ecList (K.ce C) k) ≤ t →
      ∃ X : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
            ((K.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ X := by
  sorry

open scoped Classical in
-- SKEL unit=g14.tk_embed size=L route=exists_alone_gad and GadFTAt with the filters ρ ∘ pos j;
--   dconj of a placed operator is gdec of the operator placed on the blocks of j (the
--   syndromes and environments of the blocks of j regrouped); the ideal family of GadIdeal
--   placed is an ideal family of the instrument of j, block-local; the branches correspond by
--   φ and ψ; the identity on Hermitian filtered inputs extends from the blocks of j to all
--   blocks by linearity (an operator X with Fi X Fi = X is a combination of two Hermitian
--   ones); the clause on upd from the last clause of exists_alone_gad
/-- The gadgets of the level compiled from a fault-tolerant kit act as ideal locations on
filtered inputs inside every realization. -/
theorem level_gad {t : ℕ} (hK : ∀ σ p, K.GadFTAt t σ p) (e₀ : W → Eb) (j : Fin (n + 2))
    (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  sorry

variable [DecidableEq Out]

/-- **A fault-tolerant kit compiles every circuit into a level with fault-tolerant gadgets**
(Gottesman, Definitions 10.5, 10.6): the gadget properties of Definitions 10.10–10.18 for the
gadgets alone give them inside every realization of the compiled circuit. -/
theorem level_isFT {t : ℕ} (hK : K.IsFT t) : (K.level C).IsFT t where
  ec r e₀ k m p := K.level_ec C r hK.ec e₀ k m p
  gad r e₀ j m ρ _ hρ := K.level_gad C r hK.gad e₀ j m ρ hρ

end Kit

end HilbertMB
