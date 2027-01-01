/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Base
/-!
# Fault-tolerant kits: the gadgets alone

Definition 10.5 asks the fault-tolerance properties of each gadget by itself. For a kit this
file states them for the circuit of each gadget alone, with a persistent environment: in every
realization whose faulty locations act on the systems of their location and the environment,
the Kraus operators of the EC gadget satisfy the ECRP and ECCP, and those of the gadget of a
shape act on filtered inputs as the instrument of the shape, branch by branch of the outcomes,
the number of faults being the number of faulty locations.

## Main definitions

* `Kit.RegLocal`: an operator on a register and an environment acting on given systems of the
  register.
* `Kit.GadIdeal`: a family of operators acting on filtered inputs as an ideal instrument, as a
  channel per branch of outcomes.
* `Kit.gdec`: an operator of a gadget in decoded coordinates of its blocks.
* `Kit.ECFT`, `Kit.GadFTAt`, `Kit.IsFT`: **the kit is fault tolerant for a code correcting `t`
  errors** (Definitions 10.10–10.18 for the gadgets alone).
* `Kit.place`: an operator on systems and their environments placed along an embedding.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **The operator `X` on a register and an environment acts on the systems `S` of the
register**: every slice of `X` between two states of the environment is supported on `S`. -/
def RegLocal {V R : Type} (X : Matrix ((V → Lb) × R) ((V → Lb) × R) ℂ) (S : Finset V) : Prop :=
  ∀ u u' : R, Matrix.IsSupportedOn (X := fun _ : V => Lb) (EnvSlice.esl u u' X) S

/-- **A family of operators acting as an ideal instrument on filtered inputs** (Gottesman,
Definitions 10.10, 10.11, 10.13–10.15 in decoded coordinates, as a channel): the operators
`G i` on a logical register `L` and a register `S` of syndromes and environment, sorted into
branches `gbr i` with visible outcomes `lab`, send the inputs passing the filter `Fi` to states
passing `Fo`, and there is an ideal family of the instrument `g` with the same property whose
operators are sorted into the same branches or vanish on the inputs passing `Fi`, report an
outcome with the visible part of their branch, and on every Hermitian input passing `Fi` agree
with the family branch by branch. -/
def GadIdeal {L S O Ov I X : Type} [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [Fintype O] [Fintype I] [DecidableEq X] (g : O → Matrix L L ℂ) (vis : O → Ov)
    (Fi Fo : Matrix S S ℂ) (G : I → Matrix (L × S) (L × S) ℂ) (gbr : I → X) (lab : X → Ov) :
    Prop :=
  (∀ i, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
    G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) ∧
  ∃ (Ik : Type) (_ : Fintype Ik) (_ : DecidableEq Ik) (Kk : Ik → Matrix (L × S) (L × S) ℂ)
    (outc : Ik → O) (kbr : Ik → Option X),
    IdealCM (KFam.mk O g) ⟨Ik, Kk⟩ outc ∧
    (∀ k, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (Kk k * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
      Kk k * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) ∧
    (∀ k, kbr k = none → Kk k * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = 0) ∧
    (∀ k x, kbr k = some x → vis (outc k) = lab x) ∧
    ∀ (x : X) (σ : Matrix (L × S) (L × S) ℂ),
      ((1 : Matrix L L ℂ) ⊗ₖ Fi) * σ = σ → σ.IsHermitian →
      ∑ k with kbr k = some x, Kk k * σ * (Kk k)ᴴ = ∑ i with gbr i = x, G i * σ * (G i)ᴴ

section Place

variable {V V' E : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V'] [Fintype E]
  [DecidableEq E]

/-- **An operator on the systems `V` and their environments placed on the systems `ι V` of
`V'` and their environments.** -/
def place (ι : V ↪ V') (N : Matrix ((V → Lb) × (V → E)) ((V → Lb) × (V → E)) ℂ) :
    Matrix ((V' → Lb) × (V' → E)) ((V' → Lb) × (V' → E)) ℂ :=
  (lift (X := Lb × E) ι
    (N.submatrix (BlockCode.pairEquiv V Lb E) (BlockCode.pairEquiv V Lb E))).submatrix
    (BlockCode.pairEquiv V' Lb E).symm (BlockCode.pairEquiv V' Lb E).symm

end Place

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  (K : Kit A' A W Sc Rb)

/-- **An operator of a gadget on `a` blocks with an environment `R`, in decoded coordinates**:
conjugated by the \*-decoder of the blocks, the environment carried next to the syndromes. -/
noncomputable def gdec {a : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (N : Matrix ((Fin a × W → Lb) × R) ((Fin a × W → Lb) × R) ℂ) :
    Matrix ((Fin a → Lb') × ((Fin a → Rb) × R)) ((Fin a → Lb') × ((Fin a → Rb) × R)) ℂ :=
  ((gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ)) * N *
      (gd K.code (Equiv.refl (Fin a × W)) ⊗ₖ (1 : Matrix R R ℂ))ᴴ).submatrix
    (Equiv.prodAssoc (Fin a → Lb') (Fin a → Rb) R).symm
    (Equiv.prodAssoc (Fin a → Lb') (Fin a → Rb) R).symm

variable [Inhabited Lb]

/-- **The EC gadget of the kit is fault tolerant for a code correcting `t` errors** (Gottesman,
Definitions 10.16–10.18 for the gadget alone, with Definitions 10.2, 10.3): in every
realization of the EC gadget with an environment whose locations act on their systems and the
environment, every Kraus operator of the gadget satisfies the ECRP and the ECCP of the code, the
environment in the syndrome register, with as many faults as faulty locations. -/
def ECFT (t : ℕ) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ne + 2))}
    (r : K.ecC.ViewRealization R F),
    (∀ i m k, RegLocal (r.op i (K.ecC.gate i m) k) (K.ec.blk i)) →
    ∀ (e₀ : R) (s : Sc) (p : r.PIdx (List.finRange (K.ne + 2))),
      (K.code.envExt R e₀).IsECb t (r.pOp (List.finRange (K.ne + 2)) s p) #F

open scoped Classical in
/-- **The gadget of the shape `σ` for the parameter `p` is fault tolerant for a code correcting
`t` errors** (Gottesman, Definitions 10.10, 10.11, 10.13–10.15 for the gadget alone): in every
realization of the gadget with an environment whose locations act on their systems and the
environment, with `s` faulty locations, the Kraus operators of the gadget on the inputs passing
the filters `ρ c` of its blocks, `∑ c, ρ c + s ≤ t`, act as the instrument of the shape with
outputs passing the `(∑ c, ρ c + s)`-filters, branch by branch of the outcomes of the gadget,
the visible outcome being read by `fin` (`Kit.GadIdeal`). -/
def GadFTAt (t : ℕ) (σ : A'.Sh) (p : A'.P σ) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
    (r : (K.gadC σ p).ViewRealization R F),
    (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
    ∀ (s : Fin (A'.ar σ) → Sc) (ρ : Fin (A'.ar σ) → ℕ), ∑ c, ρ c + #F ≤ t →
      GadIdeal (A'.gate σ p) (A'.vis σ)
        (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))
        (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ))
        (fun pth => K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth))
        (fun pth => r.pOut (List.finRange (K.ng σ + 2)) s pth)
        (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o))

/-- **The kit is fault tolerant for a code correcting `t` errors** (Gottesman,
Definition 10.5): its EC gadget and the gadgets of all shapes and parameters are. -/
structure IsFT (t : ℕ) : Prop where
  ec : K.ECFT t
  gad : ∀ σ p, K.GadFTAt t σ p

end Kit

end HilbertMB
