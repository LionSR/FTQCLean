/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitBridge

/-!
# Gadget fault tolerance of a kit from properties of Kraus operators, for a block code

`Kit.gadFTAt_of_isFTBlockGate` asks the block code of the kit to be a \*-decoder of an ideal
decoder of a code on the whole block. The code of a block with a workspace (the Steane kit) is
not of this form; the two statements here use the GPP and GCP of the block code itself, or the
decoded form of the Kraus operators of the paths.

## Main statements

* `Kit.gadFTAt_of_isGaMB`: the gadget of a shape with one outcome is fault tolerant when the
  environment slices of its Kraus operators satisfy the GPP and GCP of the block code.
* `Kit.gadFTAt_of_kraus`: the gadget of a shape is fault tolerant when its Kraus operators
  act on filtered inputs as the Kraus operator of an outcome of the shape, read by `fin`.
* `Kit.sum_gdec_pOp_conjTranspose_mul`: the decoded Kraus operators of the paths are trace
  preserving.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.15, Theorem 10.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)
  [Inhabited Lb] {t : ℕ}

-- SKEL unit=g14.ks_bridge size=S route=induction on the list with ViewRealization.tp (the
--   statement of Compile.sum_pOp_conjTranspose_mul of FTQCLean/FT/Generic/CompileRect.lean,
--   which may be used directly if its hypotheses are those here), then gdec is a conjugation
--   by a unitary (gd_mul_conjTranspose and its transpose) and a relabelling
/-- **The decoded Kraus operators of the paths of a gadget are trace preserving.** -/
theorem sum_gdec_pOp_conjTranspose_mul (σ : A.Sh) (p : A.P σ) {R : Type} [Fintype R]
    [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))} (r : (K.gadC σ p).ViewRealization R F)
    (s : Fin (A.ar σ) → Sc) :
    ∑ pth, (K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth))ᴴ *
      K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) = 1 := by
  sorry

open scoped Classical in
-- SKEL unit=g14.ks_bridge size=M route=unfold GadFTAt; gadIdeal_of_kraus with hg the
--   projectivity A.gate_proj, Fi the product of the filters with the identity of the
--   environment (Hermitian and idempotent: BlockCode.gFilt is a projector), htp from
--   sum_gdec_pOp_conjTranspose_mul; the label of GadIdeal is vis ∘ lab, equal to the label of
--   GadFTAt by hfin (funext)
/-- **The gadget of a shape is fault tolerant when its Kraus operators act as Kraus operators
of the shape** (Gottesman, Definitions 10.10–10.15 at the level of Kraus operators): if, in
every realization of the gadget alone with locations acting on their systems and the
environment, the decoded Kraus operator of every path acts on the inputs passing the filters
as the Kraus operator of an outcome `lab` of its branch times a syndrome operator, with
outputs passing the filters, and `fin` reads the visible part of `lab`, the gadget is fault
tolerant. -/
theorem gadFTAt_of_kraus (σ : A.Sh) (p : A.P σ)
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (s : Fin (A.ar σ) → Sc) (ρ : Fin (A.ar σ) → ℕ), ∑ c, ρ c + #F ≤ t →
      ∃ (lab : (K.gadC σ p).OPath (List.finRange (K.ng σ + 2)) → A.O σ)
        (X : r.PIdx (List.finRange (K.ng σ + 2)) →
          Matrix ((Fin (A.ar σ) → Rb) × R) ((Fin (A.ar σ) → Rb) × R) ℂ),
        (∀ pth, K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) *
            ((1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
              (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) =
          A.gate σ p (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)) ⊗ₖ X pth) ∧
        (∀ pth, ((1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
              (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ))) *
            (K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) *
              ((1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
                (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)))) =
          K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) *
            ((1 : Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) ⊗ₖ
              (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)))) ∧
        ∀ o, A.vis σ (lab o) =
          K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) :
    K.GadFTAt t σ p := by
  sorry

-- SKEL unit=g14.ks_bridge size=L route=gadFTAt_of_kraus with lab constant (Unique (A.O σ);
--   Ov σ is a subsingleton by vis_rep, which gives the clause on fin). gd of Equiv.refl is
--   gDec reindexed by Equiv.curry, so by BlockCode.isGaMB_envExt (or directly from gpp and gcp
--   slice by slice, as in its proof) gdec N (1 ⊗ (gFilt ρ ⊗ 1)) is U ⊗ X with the slices of X
--   those given by the GCP of the slices, and the GPP gives the output filter; this is the
--   proof of gadFTAt_of_isFTBlockGate without its first step IsStarDecoderOf.isGaMB_of_...
/-- **The gadget of a gate is fault tolerant when its Kraus operators satisfy the GPP and GCP
of the block code** (Gottesman, Definitions 10.10, 10.11 with eqs. (10.12), (10.14)): for a
shape with one outcome, if, in every realization of the gadget alone with locations acting on
their systems and the environment, every environment slice of every Kraus operator of the
gadget satisfies the GPP and GCP of the code of the blocks for the unitary of the shape with
as many faults as faulty locations, the gadget is fault tolerant. -/
theorem gadFTAt_of_isGaMB (σ : A.Sh) (p : A.P σ) [Unique (A.O σ)]
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (u u' : R) (s : Fin (A.ar σ) → Sc) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
        K.code.IsGaMB t univ (A.gate σ p default)
          ((EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
            (Equiv.curry (Fin (A.ar σ)) W Lb).symm (Equiv.curry (Fin (A.ar σ)) W Lb).symm)
          #F) :
    K.GadFTAt t σ p := by
  sorry

end Kit

end HilbertMB
