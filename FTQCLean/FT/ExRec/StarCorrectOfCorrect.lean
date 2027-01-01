/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.BlockCode
import FTQCLean.FT.ExRec.StarPurification

/-!
# Proposition 14.3 for one code block: correct implies correct for \*-decoding

`FTQCLean.FT.ExRec.StarPurification` proves Gottesman's Proposition 14.3 for abstract Kraus
families (`HilbertExRec.exists_starIsometry_of_partialTraceRight_eq`) and uses it for *good*
exRecs (`Gadget.exRec_exists_starIsometry_of_good`, Corollary 14.4). This file states the
proposition itself for the rectangles, exRecs and truncated exRecs of one block of a stabilizer
code, with the book's hypothesis: correctness, read as an equality of completely positive maps
(Definitions 14.5 and 14.6), and no hypothesis on faults.

* For a gate location (eqs. (14.1), (14.5) and (14.21)): the rectangle is a CP map with Kraus
  operators `rect b`, and it follows a CP map with Kraus operators `lead c` (the leading EC
  gadget of an exRec, or the identity, `lead = fun _ : Unit => 1`, for a bare rectangle; a
  truncated exRec is the case where `rect` is the gate gadget alone).
* For a preparation location (eqs. (14.3), (14.8) and (14.22)): the prepared state is a CP map
  from the trivial system, with Kraus operators the vectors `φ b`, and correctness says that the
  ideal decoder after it gives the logical state `V V†`. Correctness for \*-decoding says that
  every branch, after the \*-decoder, is `V` tensored with a syndrome vector `a b`, the output of
  `|0⟩` under an isometry `ℰ` of the syndrome register with the adversary's register.
* For a measurement location (eqs. (14.4) and (14.23)) the two notions coincide because the
  syndrome register is discarded; the identity behind this, the ideal decoder is the \*-decoder
  followed by discarding the syndrome (eq. (14.20)), is `Gadget.sum_norm_decodeKraus_eq`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.5, 14.6 and 14.8 (eqs. (14.1)–(14.8), (14.20)–(14.23)),
Proposition 14.3 (eqs. (14.24)–(14.25)).

## Main statements

* `Gadget.exists_starIsometry_of_correct` (**Proposition 14.3, gate rectangles, exRecs and
  truncated exRecs**) and its converse `Gadget.correct_of_starIsometry`.
* `Gadget.prep_exists_starIsometry_of_correct` (**Proposition 14.3, preparation rectangles**).
* `Gadget.sum_norm_decodeKraus_eq` (**eq. (14.20) for measurements**).
* `HilbertMB.BlockCode.exRec_exists_starIsometry_of_good` (**Corollary 14.4 for a gate on several
  blocks**, for exRecs and truncated exRecs).
-/

open Finset Matrix
open scoped Kronecker

namespace Gadget

open HilbertExRec

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- **Proposition 14.3 for a one-block gate rectangle, exRec or truncated exRec** (Gottesman,
Proposition 14.3, proved as in the book through eqs. (14.24)–(14.25)). Let the rectangle be the
CP map with Kraus operators `rect b`, following a CP map with Kraus operators `lead c` (for an
exRec the leading EC gadget; for a bare rectangle the identity). Suppose it is correct
(Definitions 14.5 and 14.6, eqs. (14.1) and (14.5)): for every input `ρ`, the ideal decoder (the
\*-decoder followed by the trace over the syndrome) after the rectangle equals the ideal gate
`U_L` after the ideal decoder. Then it is correct for \*-decoding (Definition 14.8, eq. (14.21)):
there is an isometry `ℰ` of the syndrome register together with the adversary's register (blocks
`W p c` and `Y c`), such that every Kraus operator of the \*-decoded left-hand side is `U_L ⊗ ℰ`
applied to the \*-decoded right-hand side. -/
theorem exists_starIsometry_of_correct {B C Z : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    [Fintype Z] (U_L : Matrix (lam → F2) (lam → F2) ℂ) (rect : B → Matrix (ι → F2) (ι → F2) ℂ)
    (lead : C → Matrix (ι → F2) Z ℂ)
    (hcorr : ∀ ρ : Matrix Z Z ℂ,
      partialTraceRight (∑ c, ∑ b, ((F.embed z)ᴴ * rect b * lead c) * ρ *
        ((F.embed z)ᴴ * rect b * lead c)ᴴ) =
      U_L * partialTraceRight (∑ c, ((F.embed z)ᴴ * lead c) * ρ * ((F.embed z)ᴴ * lead c)ᴴ) *
        U_Lᴴ) :
    ∃ (W : C × B → C → Matrix (κ → F2) (κ → F2) ℂ) (Y : C → Matrix ((κ → F2) × C) (κ → F2) ℂ),
      (∀ c c', ∑ p, (W p c)ᴴ * W p c' + (Y c)ᴴ * Y c' = if c = c' then 1 else 0) ∧
      (∀ p : C × B, (F.embed z)ᴴ * rect p.2 * lead p.1 =
        ∑ c, (U_L ⊗ₖ W p c) * ((F.embed z)ᴴ * lead c)) ∧
      ∑ c, (U_L ⊗ₖ Y c) * ((F.embed z)ᴴ * lead c) = 0 := by
  have hcp : ∀ ρ : Matrix Z Z ℂ,
      partialTraceRight (∑ p : C × B, ((F.embed z)ᴴ * rect p.2 * lead p.1) * ρ *
        ((F.embed z)ᴴ * rect p.2 * lead p.1)ᴴ) =
      U_L * partialTraceRight (∑ c, ((F.embed z)ᴴ * lead c) * ρ * ((F.embed z)ᴴ * lead c)ᴴ) *
        U_Lᴴ := fun ρ => by
    rw [Fintype.sum_prod_type]
    exact hcorr ρ
  exact exists_starIsometry_of_partialTraceRight_eq
    (fun p : C × B => (F.embed z)ᴴ * rect p.2 * lead p.1) (fun c => (F.embed z)ᴴ * lead c) U_L hcp

/-- **Converse of Proposition 14.3 for a one-block rectangle** (Gottesman, Section 14.4.2: "we can
simply discard the syndrome information on both sides"): correctness for \*-decoding, in the form
produced by `exists_starIsometry_of_correct`, gives correctness as CP maps. -/
theorem correct_of_starIsometry {B C Z : Type*} [Fintype B] [Fintype C] [DecidableEq C]
    [Fintype Z] (U_L : Matrix (lam → F2) (lam → F2) ℂ) (rect : B → Matrix (ι → F2) (ι → F2) ℂ)
    (lead : C → Matrix (ι → F2) Z ℂ) (W : C × B → C → Matrix (κ → F2) (κ → F2) ℂ)
    (Y : C → Matrix ((κ → F2) × C) (κ → F2) ℂ)
    (hWY : ∀ c c', ∑ p, (W p c)ᴴ * W p c' + (Y c)ᴴ * Y c' = if c = c' then 1 else 0)
    (hK : ∀ p : C × B, (F.embed z)ᴴ * rect p.2 * lead p.1 =
      ∑ c, (U_L ⊗ₖ W p c) * ((F.embed z)ᴴ * lead c))
    (hY : ∑ c, (U_L ⊗ₖ Y c) * ((F.embed z)ᴴ * lead c) = 0) (ρ : Matrix Z Z ℂ) :
    partialTraceRight (∑ c, ∑ b, ((F.embed z)ᴴ * rect b * lead c) * ρ *
        ((F.embed z)ᴴ * rect b * lead c)ᴴ) =
      U_L * partialTraceRight (∑ c, ((F.embed z)ᴴ * lead c) * ρ * ((F.embed z)ᴴ * lead c)ᴴ) *
        U_Lᴴ := by
  have h := partialTraceRight_eq_of_starIsometry
    (fun p : C × B => (F.embed z)ᴴ * rect p.2 * lead p.1) (fun c => (F.embed z)ᴴ * lead c) U_L
    W Y hWY hK hY ρ
  rwa [Fintype.sum_prod_type] at h

/-- The trivial input of a preparation, as the Kraus operator of the identity on the decoded
coordinates `Unit × Unit` of the trivial system. -/
def unitInput : Matrix (Unit × Unit) Unit ℂ := Matrix.of fun _ _ => 1

omit [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ] in
/-- Applied to the trivial input, the tensor product of two column vectors `V ⊗ A` has entries
`V l · A r`. -/
theorem kronecker_mul_unitInput {L R : Type*} (V : Matrix L Unit ℂ) (A : Matrix R Unit ℂ)
    (l : L) (r : R) (u : Unit) : ((V ⊗ₖ A) * unitInput) (l, r) u = V l () * A r () := by
  simp [unitInput, Matrix.mul_apply, Fintype.sum_prod_type]

/-- **Proposition 14.3 for a preparation rectangle** (Gottesman, Proposition 14.3 with
Definitions 14.5, 14.6 and 14.8, eqs. (14.3), (14.8) and (14.22)). Let a preparation gadget
(followed by its trailing EC gadget, or not) be the CP map from the trivial system with Kraus
operators the vectors `φ b`, and suppose it is correct: the ideal decoder after it gives the
logical state `V V†`, the ideal preparation. Then it is correct for \*-decoding: there are
syndrome vectors `a b` (the image of `|0⟩` under an isometry `ℰ` of the syndrome register with
the adversary's register, which holds `b`) such that every branch, after the \*-decoder, is
`V ⊗ a b`; the isometry has one more branch `y`, which is zero unless `V = 0`. -/
theorem prep_exists_starIsometry_of_correct {B : Type*} [Fintype B]
    (V : Matrix (lam → F2) Unit ℂ) (φ : B → Matrix (ι → F2) Unit ℂ)
    (hcorr : partialTraceRight (∑ b, ((F.embed z)ᴴ * φ b) * ((F.embed z)ᴴ * φ b)ᴴ) = V * Vᴴ) :
    ∃ (a : B → (κ → F2) → ℂ) (y : ℂ),
      ∑ b, ∑ s, star (a b s) * a b s + star y * y = 1 ∧ y • V = 0 ∧
      ∀ b l s, ((F.embed z)ᴴ * φ b) (l, s) () = V l () * a b s := by
  have hcp : ∀ ρ : Matrix Unit Unit ℂ,
      partialTraceRight (∑ b, ((F.embed z)ᴴ * φ b) * ρ * ((F.embed z)ᴴ * φ b)ᴴ) =
        V * partialTraceRight (∑ c : Unit, unitInput * ρ * unitInputᴴ) * Vᴴ := fun ρ => by
    have h1 : ∀ b, ((F.embed z)ᴴ * φ b) * ρ * ((F.embed z)ᴴ * φ b)ᴴ =
        ρ () () • (((F.embed z)ᴴ * φ b) * ((F.embed z)ᴴ * φ b)ᴴ) := fun b => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.univ_punit,
        Finset.sum_singleton]
      ring
    have h2 : partialTraceRight (∑ c : Unit, unitInput * ρ * unitInputᴴ) = ρ := by
      ext u u'
      simp [partialTraceRight_apply, unitInput, Matrix.mul_apply]
    simp only [h1, ← Finset.smul_sum, h2]
    rw [show partialTraceRight (ρ () () • ∑ b, ((F.embed z)ᴴ * φ b) * ((F.embed z)ᴴ * φ b)ᴴ) =
      ρ () () • partialTraceRight (∑ b, ((F.embed z)ᴴ * φ b) * ((F.embed z)ᴴ * φ b)ᴴ) from
        map_smul (partialTraceRightLM (α := lam → F2) (β := κ → F2)) _ _, hcorr]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.univ_punit,
      Finset.sum_singleton, conjTranspose_apply]
    ring
  obtain ⟨W, Y, hWY, hK, hY⟩ := exists_starIsometry_of_partialTraceRight_eq
    (fun b => (F.embed z)ᴴ * φ b) (fun _ : Unit => unitInput) V hcp
  refine ⟨fun b s => W b () s (), Y () ((), ()) (), ?_, ?_, fun b l s => ?_⟩
  · have h := congrFun (congrFun (hWY () ()) ()) ()
    simp only [ite_true, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      conjTranspose_apply, Matrix.one_apply_eq, Fintype.sum_prod_type, Fintype.univ_punit,
      Finset.sum_singleton] at h
    exact h
  · ext l u
    have h := congrFun (congrFun hY (l, ((), ()))) ()
    simp only [Fintype.univ_punit, Finset.sum_singleton, kronecker_mul_unitInput,
      Matrix.zero_apply] at h
    simp [h, mul_comm]
  · have h := congrFun (congrFun (hK b) (l, s)) ()
    simpa only [Fintype.univ_punit, Finset.sum_singleton, kronecker_mul_unitInput] using h

/-- **Eq. (14.20) for a measurement location** (Gottesman, Definition 14.8, eq. (14.23)): the
ideal decoder is the \*-decoder followed by discarding the syndrome register. For a logical
operator `Pl` (the projector of an ideal measurement outcome) and an input `ψ`, the probability
of the outcome after the ideal decoder, summed over the syndrome branches, equals its probability
after the \*-decoder with the syndrome register kept, `‖(Pl ⊗ 1) D ψ‖²`. So a measurement
rectangle is correct exactly when it is correct for \*-decoding. -/
theorem sum_norm_decodeKraus_eq (Pl : Matrix (lam → F2) (lam → F2) ℂ) (ψ : (ι → F2) → ℂ) :
    ∑ s : κ → F2, star (Pl *ᵥ (F.decodeKraus z s *ᵥ ψ)) ⬝ᵥ (Pl *ᵥ (F.decodeKraus z s *ᵥ ψ)) =
      star ((Pl ⊗ₖ (1 : Matrix (κ → F2) (κ → F2) ℂ)) *ᵥ ((F.embed z)ᴴ *ᵥ ψ)) ⬝ᵥ
        ((Pl ⊗ₖ (1 : Matrix (κ → F2) (κ → F2) ℂ)) *ᵥ ((F.embed z)ᴴ *ᵥ ψ)) := by
  classical
  have h : ∀ (l : lam → F2) (s : κ → F2),
      ((Pl ⊗ₖ (1 : Matrix (κ → F2) (κ → F2) ℂ)) *ᵥ ((F.embed z)ᴴ *ᵥ ψ)) (l, s) =
        (Pl *ᵥ (F.decodeKraus z s *ᵥ ψ)) l := by
    intro l s
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_eq_single s (fun s' _ hs' => by simp [Ne.symm hs']) (by simp)]
    have := starDecode_mulVec_apply F z ψ l' s
    simp only [Matrix.mulVec, dotProduct] at this
    simp only [↓reduceIte, mul_one, this]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, h]
  exact Finset.sum_comm

end Gadget

namespace HilbertMB.BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

/-- **Corollary 14.4 for a gate location on several blocks** (Gottesman, Corollary 14.4 with
Definition 14.8, for multiple-block gates): a good exRec or truncated exRec is correct for
\*-decoding. The leading EC gadgets on the blocks of `S` have the Kraus operators
`⨂ b, Kin c b` with `sIn b` faults, the gate gadget and the trailing EC gadgets have the Kraus
operators `(⨂ b, Kout a b) * G a` with `s a` and `sOut a b` faults, and the trailing EC gadget is
absent on the blocks with `Kout a b = 1` (truncated exRec). If there are at most `t` faults
altogether, an isometry of the syndrome register and the adversary's register, with blocks `W p c`
and `Z c`, turns the \*-decoded leading EC gadgets into the \*-decoded exRec: each Kraus operator
of the exRec is `U ⊗ W p c` applied to that of the leading EC gadgets, summed over the
adversary's register `c`. -/
theorem exRec_exists_starIsometry_of_good {B : Type} [Fintype B] [DecidableEq B] [Nonempty Lb]
    {t : ℕ} {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ} (hU : Uᴴ * U = 1) {I₁ I₂ : Type}
    [Fintype I₁] [Fintype I₂] [DecidableEq I₂] (G : I₁ → Matrix (B → Y) (B → Y) ℂ)
    (Kout : I₁ → B → Matrix Y Y ℂ)
    (hTP : ∑ a, (piKron (Kout a) * G a)ᴴ * (piKron (Kout a) * G a) = 1) (s : I₁ → ℕ)
    (hG : ∀ a, Q.IsGaMB t S U (G a) (s a)) (sOut : I₁ → B → ℕ)
    (hout : ∀ a b, Kout a b = 1 ∨ (b ∈ S ∧ Q.IsECb t (Kout a b) (sOut a b)))
    (Kin : I₂ → B → Matrix Y Y ℂ) (sIn : B → ℕ)
    (hin : ∀ c b, (b ∈ S → Q.IsECb t (Kin c b) (sIn b)) ∧ (b ∉ S → Kin c b = 1))
    (hgood : ∀ a, ∑ b ∈ S, sIn b + s a + ∑ b ∈ S, sOut a b ≤ t) :
    ∃ (W : I₂ × I₁ → I₂ → Matrix (B → Rb) (B → Rb) ℂ)
      (Z : I₂ → Matrix ((B → Rb) × I₂) (B → Rb) ℂ),
      (∀ c c', ∑ p, (W p c)ᴴ * W p c' + (Z c)ᴴ * Z c' = if c = c' then 1 else 0) ∧
      (∀ p : I₂ × I₁, Q.gDec B * (piKron (Kout p.2) * G p.2) * piKron (Kin p.1) =
        ∑ c, (U ⊗ₖ W p c) * (Q.gDec B * piKron (Kin c))) ∧
      ∑ c, (U ⊗ₖ Z c) * (Q.gDec B * piKron (Kin c)) = 0 := by
  have hrect : ∀ a, ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * (piKron (Kout a) * G a) *
      (Q.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S sIn) = U ⊗ₖ A := fun a =>
    Q.rect_correct (hG a) (by have := hgood a; omega) (Kout a) fun b =>
      (hout a b).imp_right fun h => ⟨h.1, sOut a b, by
        have := Finset.single_le_sum (fun b _ => Nat.zero_le (sOut a b)) h.1
        have := hgood a
        omega, h.2⟩
  have hlead : ∀ c, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S sIn) *
      (Q.gDec B * piKron (Kin c)) = Q.gDec B * piKron (Kin c) := by
    intro c
    rcases isEmpty_or_nonempty I₁ with hI | ⟨⟨a₀⟩⟩
    · rw [Finset.univ_eq_empty, Finset.sum_empty] at hTP
      rw [← Matrix.mul_one (piKron (Kin c)), ← hTP]
      simp only [Matrix.mul_zero]
    have hle : ∀ b ∈ S, sIn b ≤ t := fun b hb => by
      have := Finset.single_le_sum (fun b _ => Nat.zero_le (sIn b)) hb
      have := hgood a₀
      omega
    have h := congrArg (· * Q.gDec B) (Q.ecLayer_filter (Kin c) sIn fun b =>
      ⟨fun hb => ⟨hle b hb, (hin c b).1 hb⟩, (hin c b).2⟩)
    simpa only [Matrix.mul_assoc, Q.gDec_isometry, Matrix.mul_one] using h
  refine HilbertExRec.exists_starIsometry_of_partialTraceRight_eq
    (fun p : I₂ × I₁ => Q.gDec B * (piKron (Kout p.2) * G p.2) * piKron (Kin p.1))
    (fun c => Q.gDec B * piKron (Kin c)) U fun ρ => ?_
  rw [Fintype.sum_prod_type]
  exact Q.exRec_partialTraceRight_eq hU (fun a => piKron (Kout a) * G a) hTP hrect
    (fun c => piKron (Kin c)) hlead ρ

end HilbertMB.BlockCode
