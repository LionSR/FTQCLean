/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitFT
import FTQCLean.FT.ExRec.HilbertProtocolSim

/-!
# Fault-tolerant kits from the gadget properties of Definition 10.5

The fault-tolerance properties of a kit are stated in decoded coordinates of a block code. When
the block code is a \*-decoder of an ideal decoder of a code, they follow from the properties
of Chapter 10 for the Kraus operators of the gadgets: the ECRP and ECCP of every Kraus operator
of the EC gadget, and the GPP and GCP on the blocks of every Kraus operator of the gadget of a
shape whose instrument is one unitary.

## Main statements

* `Kit.ecFT_of_isFTEC`: the EC gadget, from `QCode.IdealDecoder.IsFTEC`.
* `Kit.gadIdeal_of_kraus`: a trace-preserving family whose operators act on filtered inputs as
  the Kraus operator of the outcome of their branch acts as an ideal instrument.
* `Kit.gadFTAt_of_isFTBlockGate`: the gadget of a gate, from
  `QCode.IdealDecoder.IsFTBlockGate`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10, 10.11, 10.17, 10.18, eqs. (10.12), (10.14),
Theorem 10.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

-- SKEL unit=g14.tk_bridge size=M route=as Compile.chanIdeal_of_kraus without the locality
--   clauses: G i (1 ⊗ Fi) = g (lab (gbr i)) ⊗ (A i Fi); the ideal family is indexed by I ⊕ O
--   with the operators g (lab (gbr i)) ⊗ (A i Fi) in the branch of i and g o ⊗ (1 - Fi) in no
--   branch; the fibre sums of (A i Fi)ᴴ (A i Fi) are Fi by htp and orthogonality of the g o
/-- **The gadget hypothesis from correctness of every Kraus operator** (Gottesman,
Definitions 10.10–10.15 at the level of Kraus operators): a trace-preserving family whose
operators act, on the inputs passing a filter `Fi`, as the Kraus operator of the outcome of
their branch times a syndrome operator, with outputs passing `Fo`, acts as an ideal instrument
in the sense of `Kit.GadIdeal`. -/
theorem gadIdeal_of_kraus {L S O Ov I X : Type} [Fintype L] [DecidableEq L] [Fintype S]
    [DecidableEq S] [Fintype O] [Fintype I] [DecidableEq X]
    {g : O → Matrix L L ℂ} (hg : (KFam.mk O g).IsProj) (vis : O → Ov) {Fi Fo : Matrix S S ℂ}
    (hFi : Fi.IsHermitian) (hFF : Fi * Fi = Fi) {G : I → Matrix (L × S) (L × S) ℂ}
    {gbr : I → X} {lab : X → O} (htp : ∑ i, (G i)ᴴ * G i = 1) (A : I → Matrix S S ℂ)
    (hA : ∀ i, G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi) = g (lab (gbr i)) ⊗ₖ A i)
    (hout : ∀ i, ((1 : Matrix L L ℂ) ⊗ₖ Fo) * (G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) =
      G i * ((1 : Matrix L L ℂ) ⊗ₖ Fi)) :
    GadIdeal g vis Fi Fo G gbr fun x => vis (lab x) := by
  sorry

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)
  [Inhabited Lb] {Cq : QCode (W → Lb)} {t : ℕ} {D : QCode.IdealDecoder Cq t Lb}

/-- **The EC gadget of a kit is fault tolerant when its Kraus operators satisfy the ECRP and
ECCP** (Gottesman, Definitions 10.17, 10.18, Theorem 10.1): if the block code of the kit is a
\*-decoder of the ideal decoder `D` and, in every realization of the EC gadget alone with
locations acting on their systems and the environment, every environment slice of every Kraus
operator of the gadget satisfies the ECRP and ECCP with as many faults as faulty locations,
the EC gadget is fault tolerant. -/
theorem ecFT_of_isFTEC (hQ : K.code.IsStarDecoderOf D)
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ne + 2))}
      (r : K.ecC.ViewRealization R F),
      (∀ i m k, RegLocal (r.op i (K.ecC.gate i m) k) (K.ec.blk i)) →
      ∀ (u u' : R) (s : Sc) (p : r.PIdx (List.finRange (K.ne + 2))),
        D.IsFTEC (EnvSlice.esl u u' (r.pOp (List.finRange (K.ne + 2)) s p)) #F) :
    K.ECFT t :=
  fun r hr e₀ s p => BlockCode.isECb_envExt K.code e₀ fun u u' =>
    hQ.isECb_of_isFTEC (h r hr u u' s p)

-- SKEL unit=g14.tk_bridge size=L route=IsStarDecoderOf.isGaMB_of_isFTBlockGate for every
--   slice; gd of Equiv.refl is gDec reindexed by Equiv.curry, so gdec N (1 ⊗ (gFilt ρ ⊗ 1)) is
--   U ⊗ X with the slices of X those of the slices (as BlockCode.isGaMB_envExt), and the
--   outputs pass the filter; the operators of the paths are trace preserving (the path
--   machinery of g14.tc_rect, by induction on the list with ViewRealization.tp), and gdec is
--   a unitary conjugation; gadIdeal_of_kraus with lab constant; Ov σ is a subsingleton by
--   vis_rep, which gives the visible outcome read by fin
/-- **The gadget of a gate is fault tolerant when its Kraus operators satisfy the GPP and GCP
on its blocks** (Gottesman, Definitions 10.10, 10.11 with eqs. (10.12), (10.14),
Theorem 10.1): for a shape with one outcome, if the block code of the kit is a \*-decoder of
the ideal decoder `D` and, in every realization of the gadget alone with locations acting on
their systems and the environment, every environment slice of every Kraus operator of the
gadget satisfies the GPP and GCP for the unitary of the shape with as many faults as faulty
locations, the gadget is fault tolerant. -/
theorem gadFTAt_of_isFTBlockGate (hQ : K.code.IsStarDecoderOf D) (σ : A.Sh) (p : A.P σ)
    [Unique (A.O σ)]
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (u u' : R) (s : Fin (A.ar σ) → Sc) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
        D.IsFTBlockGate (A.gate σ p default)
          ((EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
            (Equiv.curry (Fin (A.ar σ)) W Lb).symm (Equiv.curry (Fin (A.ar σ)) W Lb).symm)
          #F) :
    K.GadFTAt t σ p := by
  sorry

end Kit

end HilbertMB
