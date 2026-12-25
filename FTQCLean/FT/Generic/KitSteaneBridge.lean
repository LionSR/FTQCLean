/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitBridge
/-!
# Gadget fault tolerance of a kit from properties of Kraus operators, for a block code

The fault tolerance of the gadget of a shape follows from the decoded form of the Kraus operators
of its paths, and from the GPP and GCP of their environment slices, with an outcome of the shape
read off the outcomes of the gadget. For a shape with one outcome this is the GPP and GCP of the
block code itself, which a block with a workspace also has (the Steane kit), or that of an ideal
decoder of a code on the whole block, when the block code of the kit is a \*-decoder of it.

## Main statements

* `Kit.gadFTAt_of_slices`: the gadget of a shape, with any outcomes, is fault tolerant when the
  environment slices of its Kraus operators satisfy the GPP and GCP for the Kraus operator of an
  outcome of the shape with the visible part read by `fin`.
* `Kit.gadFTAt_of_isGaMB`: the same for a shape with one outcome.
* `Kit.gadFTAt_of_isFTBlockGate`: the gadget of a gate, from
  `QCode.IdealDecoder.IsFTBlockGate`.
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

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  [Inhabited Lb] {t : ℕ}

/-- **The decoded Kraus operators of the paths of a gadget are trace preserving.** -/
theorem sum_gdec_pOp_conjTranspose_mul (σ : A'.Sh) (p : A'.P σ) {R : Type} [Fintype R]
    [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))} (r : (K.gadC σ p).ViewRealization R F)
    (s : Fin (A'.ar σ) → Sc) :
    ∑ pth, (K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth))ᴴ *
      K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) = 1 :=
  K.sum_conjTranspose_gdec_mul _ (sum_pOp_conjTranspose_mul_pOp r _ s)

open scoped Classical in
/-- **The gadget of a shape is fault tolerant when its Kraus operators act as Kraus operators
of the shape** (Gottesman, Definitions 10.10–10.15 at the level of Kraus operators): if, in
every realization of the gadget alone with locations acting on their systems and the
environment, the decoded Kraus operator of every path acts on the inputs passing the filters
as the Kraus operator of an outcome `lab` of its branch times a syndrome operator, with
outputs passing the filters, and `fin` reads the visible part of `lab`, the gadget is fault
tolerant. -/
theorem gadFTAt_of_kraus (σ : A'.Sh) (p : A'.P σ)
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (s : Fin (A'.ar σ) → Sc) (ρ : Fin (A'.ar σ) → ℕ), ∑ c, ρ c + #F ≤ t →
      ∃ (lab : (K.gadC σ p).OPath (List.finRange (K.ng σ + 2)) → A'.O σ)
        (X : r.PIdx (List.finRange (K.ng σ + 2)) →
          Matrix ((Fin (A'.ar σ) → Rb) × R) ((Fin (A'.ar σ) → Rb) × R) ℂ),
        (∀ pth, K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) *
            ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
              (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))) =
          A'.gate σ p (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)) ⊗ₖ X pth) ∧
        (∀ pth, ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
              (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ))) *
            (K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) *
              ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
                (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)))) =
          K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth) *
            ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
              (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)))) ∧
        ∀ o, A'.vis σ (lab o) =
          K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) :
    K.GadFTAt t σ p := by
  intro R _ _ F r hloc s ρ hρ
  obtain ⟨lab, X, hA, hout, hfin⟩ := h r hloc s ρ hρ
  rw [show (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) =
      fun o => A'.vis σ (lab o) from funext fun o => (hfin o).symm]
  refine gadIdeal_of_kraus (A'.gate_proj σ p) (A'.vis σ) ?_ ?_
    (K.sum_gdec_pOp_conjTranspose_mul σ p r s) X hA hout
  · rw [IsHermitian, conjTranspose_kronecker, (K.code.gFilt_isHermitian _ _).eq,
      conjTranspose_one]
  · rw [← mul_kronecker_mul, K.code.gFilt_mul_self, Matrix.one_mul]

/-- **The gadget of a shape with outcomes is fault tolerant when its Kraus operators satisfy the
GPP and GCP** (Gottesman, Definitions 10.10, 10.11, 10.13–10.15 with eqs. (10.12), (10.14)):
suppose that in every realization of the gadget alone with locations acting on their systems and
the environment, and for every scratch memory and filters `ρ c` of the blocks with
`∑ c, ρ c + s ≤ t` for `s` faulty locations, the outcomes of the gadget determine an outcome `lab`
of the shape whose visible part is read by `fin`, and every environment slice of every Kraus
operator of the gadget acts on the inputs passing the filters as the Kraus operator of `lab`
times a syndrome operator, with outputs passing the `(∑ c, ρ c + s)`-filters. Then the gadget is
fault tolerant. -/
theorem gadFTAt_of_slices (σ : A'.Sh) (p : A'.P σ)
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (s : Fin (A'.ar σ) → Sc) (ρ : Fin (A'.ar σ) → ℕ), ∑ c, ρ c + #F ≤ t →
      ∃ lab : (K.gadC σ p).OPath (List.finRange (K.ng σ + 2)) → A'.O σ,
        (∀ o, A'.vis σ (lab o) = K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o)) ∧
        ∀ (u u' : R) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
          ∃ Y, (K.code.gFilt univ fun _ => ∑ c, ρ c + #F) * Y = Y ∧
            K.code.gDec (Fin (A'.ar σ)) *
              (EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
                (Equiv.curry (Fin (A'.ar σ)) W Lb).symm (Equiv.curry (Fin (A'.ar σ)) W Lb).symm *
              (K.code.gDec (Fin (A'.ar σ)))ᴴ *
                ((1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
                  K.code.gFilt univ ρ) =
            A'.gate σ p (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)) ⊗ₖ Y) :
    K.GadFTAt t σ p := by
  classical
  refine K.gadFTAt_of_kraus σ p fun {R} _ _ {F} r hloc s ρ hρ => ?_
  obtain ⟨lab, hfin, hG⟩ := h r hloc s ρ hρ
  set α := (Equiv.prodAssoc (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Rb) R).symm
  set V := gd K.code (Equiv.refl (Fin (A'.ar σ) × W)) ⊗ₖ (1 : Matrix R R ℂ)
  set N := fun pth => r.pOp (List.finRange (K.ng σ + 2)) s pth
  set Pin := (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
    K.code.gFilt (univ : Finset (Fin (A'.ar σ))) ρ
  set Pout := (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
    K.code.gFilt (univ : Finset (Fin (A'.ar σ))) (fun _ => ∑ c, ρ c + #F)
  have hgdec : ∀ pth, K.gdec (N pth) = (V * N pth * Vᴴ).submatrix α α := fun _ => rfl
  have hPin : (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
      (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ)) =
      (Pin ⊗ₖ (1 : Matrix R R ℂ)).submatrix α α :=
    (kronecker_assoc' _ _ _).symm
  have hPout : (1 : Matrix (Fin (A'.ar σ) → Lb') (Fin (A'.ar σ) → Lb') ℂ) ⊗ₖ
      (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ)) =
      (Pout ⊗ₖ (1 : Matrix R R ℂ)).submatrix α α :=
    (kronecker_assoc' _ _ _).symm
  have hc : ∀ pth (u u' : R), ∃ Y, (K.code.gFilt univ fun _ => ∑ c, ρ c + #F) * Y = Y ∧
      EnvSlice.esl u u' (V * N pth * Vᴴ * (Pin ⊗ₖ 1)) =
        A'.gate σ p (lab (r.pOut (List.finRange (K.ng σ + 2)) s pth)) ⊗ₖ Y := fun pth u u' => by
    rw [EnvSlice.esl_mul_kron_one, esl_gd_conj]
    exact hG u u' pth
  choose Y hF hY using hc
  refine ⟨lab, fun pth => Matrix.of fun x y => Y pth x.2 y.2 x.1 y.1, fun pth => ?_,
    fun pth => ?_, hfin⟩
  · rw [hgdec, hPin, submatrix_mul_equiv]
    exact submatrix_prodAssoc_eq_kronecker (hY pth)
  · rw [hgdec, hPin, hPout, submatrix_mul_equiv, submatrix_mul_equiv]
    refine congrArg (fun M => M.submatrix α α) (EnvSlice.esl_ext fun u u' => ?_)
    rw [EnvSlice.esl_kron_one_mul, hY, ← mul_kronecker_mul, Matrix.one_mul, hF]

/-- **The gadget of a gate is fault tolerant when its Kraus operators satisfy the GPP and GCP
of the block code** (Gottesman, Definitions 10.10, 10.11 with eqs. (10.12), (10.14)): for a
shape with one outcome, if, in every realization of the gadget alone with locations acting on
their systems and the environment, every environment slice of every Kraus operator of the
gadget satisfies the GPP and GCP of the code of the blocks for the unitary of the shape with
as many faults as faulty locations, the gadget is fault tolerant. -/
theorem gadFTAt_of_isGaMB (σ : A'.Sh) (p : A'.P σ) [Unique (A'.O σ)]
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (u u' : R) (s : Fin (A'.ar σ) → Sc) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
        K.code.IsGaMB t univ (A'.gate σ p default)
          ((EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
            (Equiv.curry (Fin (A'.ar σ)) W Lb).symm (Equiv.curry (Fin (A'.ar σ)) W Lb).symm)
          #F) :
    K.GadFTAt t σ p := by
  have : Subsingleton (A'.Ov σ) := ⟨fun v v' => by
    rw [← A'.vis_rep σ v, ← A'.vis_rep σ v', Subsingleton.elim (A'.rep σ v) (A'.rep σ v')]⟩
  apply K.gadFTAt_of_slices σ p
  intro R _ _ F r hloc s ρ hρ
  refine ⟨fun _ => default, fun _ => Subsingleton.elim _ _, fun u u' pth => ?_⟩
  obtain ⟨Y, hY⟩ := (h r hloc u u' s pth).gcp ρ hρ
  refine ⟨(K.code.gFilt univ fun _ => ∑ c, ρ c + #F) * Y, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, K.code.gFilt_mul_self]
  · rw [← (h r hloc u u' s pth).gpp ρ hρ, Matrix.mul_assoc, hY, ← mul_kronecker_mul,
      Matrix.one_mul]

/-- **The gadget of a gate is fault tolerant when its Kraus operators satisfy the GPP and GCP
on its blocks** (Gottesman, Definitions 10.10, 10.11 with eqs. (10.12), (10.14),
Theorem 10.1): for a shape with one outcome, if the block code of the kit is a \*-decoder of
the ideal decoder `D` and, in every realization of the gadget alone with locations acting on
their systems and the environment, every environment slice of every Kraus operator of the
gadget satisfies the GPP and GCP for the unitary of the shape with as many faults as faulty
locations, the gadget is fault tolerant. -/
theorem gadFTAt_of_isFTBlockGate {Cq : QCode (W → Lb)} {D : QCode.IdealDecoder Cq t Lb'}
    (hQ : K.code.IsStarDecoderOf D) (σ : A'.Sh) (p : A'.P σ) [Unique (A'.O σ)]
    (h : ∀ {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (K.ng σ + 2))}
      (r : (K.gadC σ p).ViewRealization R F),
      (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
      ∀ (u u' : R) (s : Fin (A'.ar σ) → Sc) (pth : r.PIdx (List.finRange (K.ng σ + 2))),
        D.IsFTBlockGate (A'.gate σ p default)
          ((EnvSlice.esl u u' (r.pOp (List.finRange (K.ng σ + 2)) s pth)).submatrix
            (Equiv.curry (Fin (A'.ar σ)) W Lb).symm (Equiv.curry (Fin (A'.ar σ)) W Lb).symm)
          #F) :
    K.GadFTAt t σ p :=
  K.gadFTAt_of_isGaMB σ p fun r hloc u u' s pth =>
    hQ.isGaMB_of_isFTBlockGate (h r hloc u u' s pth)

end Kit

end HilbertMB
