/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.DecSim
import FTQCLean.FT.ExRec.HilbertMemoryLevelEC

/-!
# Theorem 14.1 in decoded coordinates, for any block code

`FTQCSkel.FT.Generic.DecSim` asks one level of a protocol for the correctness of its good
rectangles (`DecWitness.CorrectAt`). This file proves it from the gadget properties of
Definition 10.5 in decoded coordinates, for any code with a unitary \*-decoder and error filters
(`HilbertMB.BlockCode`, any number of corrected errors), at the locations whose rectangle is
correct Kraus operator by Kraus operator (gates and measurements; a preparation is correct only
as a channel and is handled through `CMCircuit.GoodLoc` directly):

* `kron_of_gcp_eccp` (eqs. (14.9)–(14.14)): a gadget satisfying the GCP and the GPP followed by
  an EC gadget satisfying the ECCP acts on the filtered inputs as the ideal gate times a syndrome
  operator.
* `DecWitness.mul_state_of_lead` (**the filter invariant**, from the ECRP): if every block of
  `j` is fresh with an initial state passing its filter, or was last acted on by a rectangle all
  of whose Kraus operators land in the range of its filter (the rectangle ends with the leading
  EC gadget of the block), the decoded state before `j` passes the filters of the blocks of `j`.
* `DecWitness.correctAt_of_kraus`, `DecWitness.correctAt_of_blockCode` (**Theorem 14.1**): with
  the filter invariant, a rectangle acting on the filtered inputs as the ideal Kraus operator of
  its outcome times a syndrome operator is correct.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.10, 10.11, 10.17, 10.18, 14.5, 14.6, Theorem 14.1
(eqs. (14.9)–(14.14)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

/-- **A gadget followed by an EC gadget** (Gottesman, eqs. (14.9)–(14.14)): if `K` acts on the
inputs passing `P` as `U ⊗ A₀` (GCP) with outputs passing `P'` (GPP), and `E` acts on the inputs
passing `P'` as `1 ⊗ A₁` (ECCP), then `E * K` acts on the inputs passing `P` as
`U ⊗ (A₁ * A₀)`. -/
theorem kron_of_gcp_eccp {L R : Type} [Fintype L] [DecidableEq L] [Fintype R]
    {K E : Matrix (L × R) (L × R) ℂ} {U : Matrix L L ℂ} {A₀ A₁ P P' : Matrix R R ℂ}
    (hgcp : K * ((1 : Matrix L L ℂ) ⊗ₖ P) = U ⊗ₖ A₀)
    (hgpp : ((1 : Matrix L L ℂ) ⊗ₖ P') * (K * ((1 : Matrix L L ℂ) ⊗ₖ P)) =
      K * ((1 : Matrix L L ℂ) ⊗ₖ P))
    (heccp : E * ((1 : Matrix L L ℂ) ⊗ₖ P') = (1 : Matrix L L ℂ) ⊗ₖ A₁) :
    E * K * ((1 : Matrix L L ℂ) ⊗ₖ P) = U ⊗ₖ (A₁ * A₀) := by
  rw [Matrix.mul_assoc, ← hgpp, ← Matrix.mul_assoc, heccp, hgcp, ← mul_kronecker_mul,
    Matrix.one_mul]

namespace DecWitness

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M] [DecidableEq Out] {C : CMCircuit n (B → Lb) M Out}
  {blk : Fin (n + 2) → Finset B} {out : Out → ℝ}

/-- **Theorem 14.1 from Kraus-level correctness**: if every Kraus operator of the rectangle of
`j` acts on the inputs filtered by `1 ⊗ P` as the ideal Kraus operator of its outcome times a
syndrome operator, and the decoded state before `j` passes `1 ⊗ P`, the rectangle of `j` is
correct. -/
theorem correctAt_of_kraus (w : DecWitness C blk out) (hgate : C.GateLocal blk)
    (j : Fin (n + 2)) {P : Matrix (B → w.S) (B → w.S) ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hPl : Matrix.IsSupportedOn (X := fun _ : B => w.S) P (blk j))
    (A : M → w.R.P j → Matrix (B → w.S) (B → w.S) ℂ)
    (hA : ∀ m p, w.R.op j m p * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) =
      C.gate j m (w.R.lab j p) ⊗ₖ A m p)
    (hinv : ∀ m, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ P) *
        w.R.state (C.inState ⊗ₖ w.env0) j.val m = w.R.state (C.inState ⊗ₖ w.env0) j.val m) :
    w.CorrectAt j :=
  ⟨goodLoc_ofKraus hgate hP hPP hPl hA, hinv⟩

variable {Y : Type} [Fintype Y] [DecidableEq Y]

-- SKEL unit=g14.tg_decsim size=M route=gFilt_mul_eq, DecRect.mul_state_eq, commute_of_isBlockLocal
/-- **The filter invariant** (Gottesman, proof of Theorem 14.1, from the ECRP of the leading EC
gadgets): let every block `b` of the location `j` either be acted on by no earlier location, the
initial state passing its `s b`-filter, or be last acted on by an earlier location `j₀` all of
whose rectangle's Kraus operators land in the range of its `s b`-filter. Then the decoded state
before `j` passes the filters of all the blocks of `j`. -/
theorem mul_state_of_lead (w : DecWitness C blk out) (Q : HilbertMB.BlockCode Y Lb w.S)
    (j : Fin (n + 2)) (s : B → ℕ)
    (hlead : ∀ b ∈ blk j,
      ((∀ j₀ : Fin (n + 2), j₀ < j → b ∉ blk j₀) ∧
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))) *
          (C.inState ⊗ₖ w.env0) = C.inState ⊗ₖ w.env0) ∨
      ∃ j₀ : Fin (n + 2), j₀ < j ∧ (∀ j₁ : Fin (n + 2), j₀ < j₁ → j₁ < j → b ∉ blk j₁) ∧
        ∀ m p, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))) *
          w.R.op j₀ m p = w.R.op j₀ m p)
    (m : M) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt (blk j) s) *
        w.R.state (C.inState ⊗ₖ w.env0) j.val m = w.R.state (C.inState ⊗ₖ w.env0) j.val m := by
  sorry

-- SKEL unit=g14.tg_decsim size=S route=correctAt_of_kraus with P = gFilt, mul_state_of_lead
/-- **Theorem 14.1 in decoded coordinates, for any block code** (Gottesman, Theorem 14.1 with
Definitions 10.7, 14.5, 14.6): if the blocks of `j` enter its rectangle through the filters
`s b` (as in `mul_state_of_lead`) and every Kraus operator of the rectangle acts on the inputs
passing these filters as the ideal Kraus operator of its outcome times a syndrome operator, the
rectangle of `j` is correct. -/
theorem correctAt_of_blockCode (w : DecWitness C blk out) (hgate : C.GateLocal blk)
    (Q : HilbertMB.BlockCode Y Lb w.S) (j : Fin (n + 2)) (s : B → ℕ)
    (hlead : ∀ b ∈ blk j,
      ((∀ j₀ : Fin (n + 2), j₀ < j → b ∉ blk j₀) ∧
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))) *
          (C.inState ⊗ₖ w.env0) = C.inState ⊗ₖ w.env0) ∨
      ∃ j₀ : Fin (n + 2), j₀ < j ∧ (∀ j₁ : Fin (n + 2), j₀ < j₁ → j₁ < j → b ∉ blk j₁) ∧
        ∀ m p, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ HilbertMB.BlockCode.place1 b (Q.filt (s b))) *
          w.R.op j₀ m p = w.R.op j₀ m p)
    (A : M → w.R.P j → Matrix (B → w.S) (B → w.S) ℂ)
    (hA : ∀ m p, w.R.op j m p * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt (blk j) s) =
      C.gate j m (w.R.lab j p) ⊗ₖ A m p) :
    w.CorrectAt j := by
  sorry

end DecWitness

end CMCircuit

end HilbertStrip
