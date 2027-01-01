/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.CodeBlocks

/-!
# Multi-block code simulations in Hilbert space: Theorem 14.1 for exRecs of several blocks

`FTQCLean.FT.ExRec.Hilbert.MultiBlock` proves Lemma 14.5, Theorem 14.2 and Theorem 14.6 for
multi-block circuits in Hilbert space, assuming the correctness of the good exRecs
(`HilbertMB.MBSim.Correct`, the conclusion of Theorem 14.1); the only instance there is the bare
simulation (`t = 0`). This file proves Theorem 14.1 for exRecs of several blocks from the
multi-block gadget properties, and so discharges `MBSim.Correct` for the simulation of a circuit
by a code, block by block, for every `t`.

## The model

* **A block code** (`HilbertMB.BlockCode`): one block of a code with physical register `Y`, a
  unitary \*-decoder `D` to a logical register `Lb` times a syndrome register `Rb`
  (Section 14.4.2), and the `r`-filters `filt r` in decoded coordinates (Definition 10.7):
  increasing Hermitian projectors passing a trivial syndrome. Every stabilizer code with a frame
  is one (`HilbertMB.Stab.blockCode`), with any number of logical qubits per block.
* **Several blocks** `B`: the \*-decoder of all blocks is the product of the decoders
  (`BlockCode.gDec`), regrouped as the logical register `B → Lb` and the syndrome register
  `B → Rb`; the filters of the blocks of `S` are `gFilt S r = ⨂_{b ∈ S} filt (r b)`.
* **Gadget properties in decoded coordinates**: `IsGab` (GPP and GCP on one block,
  Definitions 10.10, 10.11), `IsECb` (ECRP and ECCP, Definitions 10.17, 10.18) and `IsGaMB`
  (GPP and GCP of a gadget on the blocks `S`, eqs. (10.12), (10.14): the input filters `r b`
  with `∑_{b ∈ S} r b + s ≤ t`, every output block of `S` passing the filter
  `∑_{b ∈ S} r b + s`).
* **The simulation** (`BlockCode.mbSim`): the multi-block `FT(C)` of `HilbertMB.MBSim` whose EC
  gadgets are the trace-preserving maps whose Kraus operators act on the block of their link and
  satisfy `IsECb`, and whose gadgets are the trace-preserving maps whose Kraus operators satisfy
  `IsGaMB` for the gate of their location. The class is defined by the properties; concrete noisy
  circuits with arbitrary CP faults belong to it (`FTQCLean.FT.ExRec.Hilbert.Steane.MB`).

## The argument

Operators on single blocks and on sets of blocks are product operators (`place1`, `placeOn`);
in decoded coordinates they remain so (`piKron_place1_conj`, `piKron_placeOn_conj`), and a
product of Kronecker products is a Kronecker product of products
(`piKron_kronecker_submatrix`). A gadget property of one block or of a set of blocks transfers to
all blocks (`IsGab.isGaMB_place1`, `IsGaMB.place`), and the properties do not depend on the
labels of the blocks (`IsGaMB.relabel`). The EC gadgets of the output links of a location act on
distinct blocks, so they compose to one product operator (`listComp_op_eq_piKron`), which is ideal
on filtered inputs (`ecLayer_correct`). The book's chain (14.9)–(14.14) then reads
`rect_correct`: GPP of the gadget, ECCP of the trailing EC gadgets, GCP of the gadget.

## Main statements

* `HilbertMB.BlockCode.rect_correct`, `HilbertMB.BlockCode.exRec_correct` (**Theorem 14.1 for
  exRecs of several blocks**, Definition 14.5 in operator form) and
  `HilbertMB.BlockCode.exRec_partialTraceRight_eq` (**Corollary 14.4 for several blocks**, as an
  equality of CP maps).
* `HilbertMB.BlockCode.mbSim_correct`: **`MBSim.Correct` holds for the multi-block simulation by a
  code** for the criterion of Definition 14.4 (at most `t` faults), whenever every block of a
  location after the preparation is fed by a link (`HilbertMB.Layout.Fed`, true for
  `Layout.ofBlocks` when the preparation acts on all blocks: `HilbertMB.Layout.ofBlocks_fed`).
* `HilbertMB.BlockCode.mbSim_simReal_out` (Lemma 14.5), `mbSim_out_eq_ideal` (Theorem 14.2),
  `mbSim_levelReduces` (Theorem 14.6, eqs. (14.42), (14.49)), `mbSim_statDist_le` (eq. (14.59)).
* `HilbertMB.Layout.card_exRec_le`: an exRec has at most `2 |B|` EC gadgets.

## Explicit hypotheses and restrictions

* No persistent environment: `R` holds the syndromes only (the per-block environments allowed by
  `MBSim` are not used); faults are arbitrary CP maps at the faulty locations of each gadget.
* `Layout.Fed`: every block of a location `j ≠ 0` has a link entering `j`. The leading EC gadget
  of a block filters its input; a block entering a gadget without one is unfiltered and the GCP
  cannot hold for it.
* The preparation of `HilbertStrip.StripCircuit` is a single location acting on all blocks, and
  so is the final measurement; their exRecs contain the EC gadgets of all blocks, and the bound
  `A` on the sizes of exRecs in `mbSim_levelReduces` grows with the number of blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.10, 10.11 (eqs. (10.12), (10.14)), 10.17, 10.18,
Definitions 14.2–14.8, Theorem 14.1 (eqs. (14.9)–(14.14)), Corollary 14.4, Section 14.4.2,
Lemma 14.5, Theorems 14.2 and 14.6, eqs. (14.42), (14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

/-! ### The decoder and the filters of several blocks -/

section Blocks

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The \*-decoder of the blocks `B`**: the product of the decoders of the blocks, regrouped
as the logical register `B → Lb` and the syndrome register `B → Rb`. -/
def gDec (B : Type) [Fintype B] : Matrix ((B → Lb) × (B → Rb)) (B → Y) ℂ :=
  (piKron fun _ : B => Q.D).submatrix (pairEquiv B Lb Rb).symm id

theorem gDec_conj (M : Matrix (B → Y) (B → Y) ℂ) :
    Q.gDec B * M * (Q.gDec B)ᴴ =
      (piKron (fun _ : B => Q.D) * M * (piKron fun _ : B => Q.D)ᴴ).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm :=
  fDec_conj (fun _ => Q) M

theorem gDec_isometry : (Q.gDec B)ᴴ * Q.gDec B = 1 :=
  fDec_isometry fun _ => Q

theorem gDec_unitary : Q.gDec B * (Q.gDec B)ᴴ = 1 :=
  fDec_unitary fun _ => Q

/-- **The filters of several blocks**: the `r b`-filter on each block `b ∈ S`, no filter on the
other blocks. -/
def gFilt (S : Finset B) (r : B → ℕ) : Matrix (B → Rb) (B → Rb) ℂ :=
  piKron fun b => if b ∈ S then Q.filt (r b) else 1

theorem one_kronecker_gFilt (S : Finset B) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r =
      (piKron fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ (if b ∈ S then Q.filt (r b) else 1)).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm :=
  one_kronecker_piKron _

theorem gFilt_isHermitian (S : Finset B) (r : B → ℕ) : (Q.gFilt S r).IsHermitian :=
  fFilt_isHermitian (fun _ => Q) S r

theorem gFilt_mono {S : Finset B} {r r' : B → ℕ} (h : ∀ b ∈ S, r b ≤ r' b) :
    Q.gFilt S r' * Q.gFilt S r = Q.gFilt S r :=
  fFilt_mono (fun _ => Q) h

theorem gFilt_mul_self (S : Finset B) (r : B → ℕ) :
    Q.gFilt S r * Q.gFilt S r = Q.gFilt S r :=
  Q.gFilt_mono fun _ _ => le_rfl

/-- The trivial syndrome on every block passes the filters. -/
theorem gFilt_mulVec_single (S : Finset B) (r : B → ℕ) :
    Q.gFilt S r *ᵥ Pi.single (fun _ => Q.zero) 1 = Pi.single (fun _ => Q.zero) 1 := by
  funext s
  rw [gFilt, mulVec, dotProduct]
  simp only [piKron_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases hs : s = fun _ => Q.zero
  · subst hs
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun b _ => ?_
    split_ifs
    · have := congrFun (Q.filt_zero (r b)) Q.zero
      simpa [mulVec, dotProduct, Pi.single_apply] using this
    · exact one_apply_eq _
  · rw [ite_eq_right hs]
    obtain ⟨b, hb⟩ : ∃ b, s b ≠ Q.zero := by
      by_contra h
      push Not at h
      exact hs (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    split_ifs
    · have := congrFun (Q.filt_zero (r b)) (s b)
      simpa [mulVec, dotProduct, Pi.single_apply, hb] using this
    · exact one_apply_ne hb

end Blocks

/-! ### Gate gadgets on several blocks -/

section MBGadget

variable {B : Type} [Fintype B] [DecidableEq B] (t : ℕ)

/-- **GPP and GCP of a gate gadget on the blocks `S`** (Gottesman, Definitions 10.10 and 10.11,
eqs. (10.12) and (10.14) for two blocks), in decoded coordinates of all the blocks `B`. The
Kraus operator `op` with `s` faults acts on the blocks of `S` only; for all input filters `r b`
on the blocks `b ∈ S` with `∑_{b ∈ S} r b + s ≤ t` (no filter on the other blocks),
* **GPP**: every block of `S` passes the filter `∑_{b ∈ S} r b + s` after `op`;
* **GCP**: `op` acts on the filtered states as the logical gate `U` (on the logical register
  `B → Lb`) times an operator on the syndrome register. -/
structure IsGaMB (S : Finset B) (U : Matrix (B → Lb) (B → Lb) ℂ) (op : Matrix (B → Y) (B → Y) ℂ)
    (s : ℕ) : Prop where
  supp : Matrix.IsSupportedOn (X := fun _ : B => Y) op S
  gpp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t →
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => ∑ b ∈ S, r b + s) *
        (Q.gDec B * op * (Q.gDec B)ᴴ) * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) =
      Q.gDec B * op * (Q.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r)
  gcp : ∀ r : B → ℕ, ∑ b ∈ S, r b + s ≤ t → ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
    Q.gDec B * op * (Q.gDec B)ᴴ * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A

variable {Q t}

theorem IsGaMB.smul {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : Q.IsGaMB t S U op s) (c : ℂ) :
    Q.IsGaMB t S U (c • op) s := by
  refine ⟨h.supp.smul c, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h.gpp r hr]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

theorem IsGaMB.mono {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op : Matrix (B → Y) (B → Y) ℂ} {s s' : ℕ} (h : Q.IsGaMB t S U op s) (hs : s ≤ s') :
    Q.IsGaMB t S U op s' := by
  refine ⟨h.supp, fun r hr => ?_, fun r hr => h.gcp r (by omega)⟩
  rw [Matrix.mul_assoc]
  refine one_kronecker_fFilt_absorb (fun _ => Q) (fun _ _ => ?_)
    ((Matrix.mul_assoc _ _ _).symm.trans (h.gpp r (by omega)))
  exact Nat.add_le_add_left hs _

/-- **A one-block gadget placed on the block `b`** (Gottesman, Definitions 10.10 and 10.11):
the one-block GPP and GCP give the multi-block properties on `{b}` for the gate `U` on `b`. -/
theorem IsGab.isGaMB_place1 {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ}
    (h : Q.IsGab t U N s) (b : B) : Q.IsGaMB t {b} (place1 b U) (place1 b N) s := by
  refine ⟨isSupportedOn_place1 b N, fun r hr => ?_, fun r hr => ?_⟩
  · rw [Finset.sum_singleton] at hr ⊢
    rw [gDec_conj, one_kronecker_gFilt, one_kronecker_gFilt,
      piKron_place1_conj fun _ => Q.D_unitary]
    simp only [submatrix_mul_equiv]
    rw [piKron_place1_piKron, place1_mul_piKron]
    congr 2
    funext c
    by_cases hc : c = b
    · subst hc
      simp only [Function.update_self, Finset.mem_singleton, ↓reduceIte]
      exact h.prop (r c) hr
    · simp [hc]
  · rw [Finset.sum_singleton] at hr
    obtain ⟨A, hA⟩ := h.correct (r b) hr
    refine ⟨piKron (Function.update (fun c => if c ∈ ({b} : Finset B) then Q.filt (r c) else 1)
      b A), ?_⟩
    rw [gDec_conj, one_kronecker_gFilt, piKron_place1_conj fun _ => Q.D_unitary,
      submatrix_mul_equiv, place1_mul_piKron, place1, ← piKron_kronecker_submatrix]
    congr 2
    funext c
    by_cases hc : c = b
    · subst hc
      simpa using hA
    · simp [hc]

/-- **The fault-free wait gadget on the blocks `S`** satisfies the multi-block properties. -/
theorem isGaMB_one (S : Finset B) (s : ℕ) :
    Q.IsGaMB t S (1 : Matrix (B → Lb) (B → Lb) ℂ) (1 : Matrix (B → Y) (B → Y) ℂ) s := by
  refine ⟨Matrix.isSupportedOn_one S, fun r hr => ?_, fun r _ => ⟨Q.gFilt S r, ?_⟩⟩
  · rw [Matrix.mul_one, Q.gDec_unitary, Matrix.mul_one, Matrix.one_mul, ← mul_kronecker_mul,
      Matrix.one_mul]
    congr 1
    refine Q.gFilt_mono fun b hb => ?_
    have := Finset.single_le_sum (fun c _ => Nat.zero_le (r c)) hb
    omega
  · rw [Matrix.mul_one, Q.gDec_unitary, Matrix.one_mul]

/-- **A gadget on the blocks `S`, placed in a larger set of blocks** (Gottesman, the remark
before Definition 10.10: a gadget acts on its blocks only). The multi-block properties of an
operator `M` on the blocks of `S` (with all of `S` as its support) give those of `M ⊗ 1` on `S`
inside `B`, for the logical gate `U ⊗ 1`. -/
theorem IsGaMB.place {S : Finset B} {U : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ}
    {M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ} {s : ℕ}
    (h : Q.IsGaMB t univ U M s) :
    Q.IsGaMB t S (Matrix.placeOn (X := fun _ => Lb) S U) (Matrix.placeOn (X := fun _ => Y) S M)
      s := by
  have hsum : ∀ r : B → ℕ, ∑ c : {c // c ∈ S}, r c = ∑ b ∈ S, r b :=
    fun r => Finset.sum_coe_sort S r
  have hD : Q.gDec B * placeOn (X := fun _ => Y) S M * (Q.gDec B)ᴴ =
      placeDec S (Q.gDec {c // c ∈ S} * M * (Q.gDec {c // c ∈ S})ᴴ) :=
    fDec_conj_placeOn (fun _ => Q) S M
  have hF : ∀ r : B → ℕ, (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r =
      placeDec S (1 ⊗ₖ Q.gFilt univ fun c : {c // c ∈ S} => r c) :=
    one_kronecker_fFilt_eq_placeDec (fun _ => Q) S
  refine ⟨Matrix.isSupportedOn_placeOn (X := fun _ => Y) S M, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := congrArg (placeDec S) (h.gpp (fun c => r c) (by rwa [hsum]))
    simp only [placeDec_mul, hsum] at h1
    rw [hD, hF, hF]
    exact h1
  · obtain ⟨A, hA⟩ := h.gcp (fun c => r c) (by rwa [hsum])
    have h1 := congrArg (placeDec S) hA
    rw [placeDec_mul, placeDec_kronecker S U A] at h1
    refine ⟨placeOn (X := fun _ => Rb) S A, ?_⟩
    rw [hD, hF]
    exact h1

/-! ### Relabelling the blocks -/

section Relabel

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] (e : J ≃ J')

/-- Configurations of the blocks `J'` read on the blocks `J` through `e`. -/
def blkEquiv (X : Type) : (J' → X) ≃ (J → X) where
  toFun f := f ∘ e
  invFun g := g ∘ e.symm
  left_inv f := by
    funext x
    simp
  right_inv g := by
    funext x
    simp

omit [DecidableEq J] [DecidableEq J'] in
theorem piKron_relabel {X Z : Type} (K : J' → Matrix X Z ℂ) :
    piKron K = (piKron fun j => K (e j)).submatrix (blkEquiv e X) (blkEquiv e Z) := by
  ext x y
  simp only [submatrix_apply, piKron_apply]
  exact (Equiv.prod_comp e fun j' => K j' (x j') (y j')).symm

/-- The regrouped decoded registers of `J'` and `J`. -/
def pairRelabel (Lb Rb : Type) : (J' → Lb) × (J' → Rb) ≃ (J → Lb) × (J → Rb) :=
  Equiv.prodCongr (blkEquiv e Lb) (blkEquiv e Rb)

theorem gDec_conj_relabel (M : Matrix (J → Y) (J → Y) ℂ) :
    Q.gDec J' * M.submatrix (blkEquiv e Y) (blkEquiv e Y) * (Q.gDec J')ᴴ =
      (Q.gDec J * M * (Q.gDec J)ᴴ).submatrix (pairRelabel e Lb Rb) (pairRelabel e Lb Rb) := by
  rw [gDec_conj, gDec_conj, piKron_relabel e (fun _ : J' => Q.D), conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, submatrix_submatrix, submatrix_submatrix]
  rfl

omit [Fintype Lb] [Fintype Rb] [DecidableEq Rb] [DecidableEq J] [DecidableEq J'] in
theorem one_kronecker_piKron_relabel (φ : J' → Matrix Rb Rb ℂ) :
    (1 : Matrix (J' → Lb) (J' → Lb) ℂ) ⊗ₖ piKron φ =
      ((1 : Matrix (J → Lb) (J → Lb) ℂ) ⊗ₖ piKron fun j => φ (e j)).submatrix
        (pairRelabel e Lb Rb) (pairRelabel e Lb Rb) := by
  have hpm : ⇑(pairRelabel e Lb Rb) = Prod.map ⇑(blkEquiv e Lb) ⇑(blkEquiv e Rb) := rfl
  rw [hpm, ← kroneckerMap_submatrix_submatrix, submatrix_one_equiv, ← piKron_relabel]

/-- **The multi-block properties are independent of the labels of the blocks**: relabelling the
blocks of a gadget with the properties on all its blocks gives a gadget with the properties on
all the relabelled blocks, for the relabelled logical gate. -/
theorem IsGaMB.relabel {t : ℕ} {U : Matrix (J → Lb) (J → Lb) ℂ} {M : Matrix (J → Y) (J → Y) ℂ}
    {s : ℕ} (h : Q.IsGaMB t univ U M s) :
    Q.IsGaMB t univ (U.submatrix (blkEquiv e Lb) (blkEquiv e Lb))
      (M.submatrix (blkEquiv e Y) (blkEquiv e Y)) s := by
  have hsum : ∀ r' : J' → ℕ, ∑ j, r' (e j) = ∑ j', r' j' := fun r' => Equiv.sum_comp e r'
  have hF : ∀ r' : J' → ℕ, (1 : Matrix (J' → Lb) (J' → Lb) ℂ) ⊗ₖ Q.gFilt univ r' =
      ((1 : Matrix (J → Lb) (J → Lb) ℂ) ⊗ₖ Q.gFilt univ fun j => r' (e j)).submatrix
        (pairRelabel e Lb Rb) (pairRelabel e Lb Rb) := by
    intro r'
    simp only [gFilt, Finset.mem_univ, ↓reduceIte]
    rw [one_kronecker_piKron_relabel e]
  refine ⟨Matrix.isSupportedOn_univ _, fun r' hr => ?_, fun r' hr => ?_⟩
  · have h1 := h.gpp (fun j => r' (e j)) (by rw [hsum]; exact hr)
    rw [hsum] at h1
    rw [gDec_conj_relabel, hF, hF]
    simp only [submatrix_mul_equiv]
    rw [h1]
  · obtain ⟨A, hA⟩ := h.gcp (fun j => r' (e j)) (by rw [hsum]; exact hr)
    refine ⟨A.submatrix (blkEquiv e Rb) (blkEquiv e Rb), ?_⟩
    have hpm : ⇑(pairRelabel e Lb Rb) = Prod.map ⇑(blkEquiv e Lb) ⇑(blkEquiv e Rb) := rfl
    rw [gDec_conj_relabel, hF, submatrix_mul_equiv, hA, hpm, ← kroneckerMap_submatrix_submatrix]

end Relabel

end MBGadget

/-! ### Extended rectangles of several blocks: Theorem 14.1 -/

section ExRec

variable {B : Type} [Fintype B] [DecidableEq B] {t : ℕ}

/-- Conjugation by the decoder is multiplicative. -/
theorem gDec_conj_mul (M N : Matrix (B → Y) (B → Y) ℂ) :
    Q.gDec B * (M * N) * (Q.gDec B)ᴴ =
      (Q.gDec B * M * (Q.gDec B)ᴴ) * (Q.gDec B * N * (Q.gDec B)ᴴ) :=
  fDec_conj_mul (fun _ => Q) M N

/-- **A layer of EC gadgets on distinct blocks is ideal on filtered inputs** (Definition 10.18 for
several blocks): if every factor of `⨂ c, K c` is the identity or an EC gadget on a block of `S`
with `s'` faults and `m + s' ≤ t`, then on the states passing the filter `m` on every block of `S`
the layer acts as the logical identity times an operator on the syndrome register. -/
theorem ecLayer_correct {S : Finset B} {m : ℕ} (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', m + s' ≤ t ∧ Q.IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * piKron K * (Q.gDec B)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S fun _ => m) = 1 ⊗ₖ A :=
  ecLayerF_correct (fun _ => Q) K hK

/-- **Theorem 14.1 for an exRec of several blocks, in decoded coordinates** (Gottesman,
Theorem 14.1, eqs. (14.9)–(14.14), and Definitions 14.5, 14.8): let the gadget `G` on the blocks
`S` satisfy the multi-block GPP and GCP for the gate `U` with `s` faults, and let the trailing
EC layer `⨂ c, K c` consist of EC gadgets on distinct blocks of `S`, each with `s'` faults where
`∑_{b ∈ S} r b + s + s' ≤ t`. Then on the inputs passing the filters `r b` on the blocks of `S`
(the outputs of the leading EC gadgets) the rectangle acts as `U` times an operator on the
syndrome register. -/
theorem rect_correct {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {G : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : Q.IsGaMB t S U G s) {r : B → ℕ}
    (hr : ∑ b ∈ S, r b + s ≤ t) (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', ∑ b ∈ S, r b + s + s' ≤ t ∧ Q.IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * (piKron K * G) * (Q.gDec B)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A := by
  obtain ⟨A, hA⟩ := hG.gcp r hr
  obtain ⟨A', hA'⟩ := Q.ecLayer_correct (S := S) (m := ∑ b ∈ S, r b + s) K hK
  refine ⟨A' * A, ?_⟩
  rw [gDec_conj_mul, Matrix.mul_assoc, ← hG.gpp r hr, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hA', Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.one_mul]

/-- A layer of EC gadgets outputs filtered states (ECRP on several blocks). -/
theorem ecLayer_filter {S : Finset B} (K : B → Matrix Y Y ℂ) (sK : B → ℕ)
    (hK : ∀ c, (c ∈ S → sK c ≤ t ∧ Q.IsECb t (K c) (sK c)) ∧ (c ∉ S → K c = 1)) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S sK) * (Q.gDec B * piKron K * (Q.gDec B)ᴴ) =
      Q.gDec B * piKron K * (Q.gDec B)ᴴ := by
  rw [gDec_conj, one_kronecker_gFilt, submatrix_mul_equiv, piKron_conjTranspose, piKron_mul,
    piKron_mul, piKron_mul]
  congr 2
  funext c
  by_cases hc : c ∈ S
  · rw [ite_eq_left hc]
    have h := ((hK c).1 hc).2.ecrp ((hK c).1 hc).1
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  · rw [ite_eq_right hc, (hK c).2 hc, one_kronecker_one, Matrix.one_mul]

/-- **Theorem 14.1 for an exRec of several blocks** (Gottesman, Theorem 14.1 and Definition 14.5,
operator form): an exRec made of leading EC gadgets on the blocks of `S` (`sIn c` faults on the
block `c`), a gadget on `S` satisfying the multi-block GPP and GCP for the gate `U` (`s` faults)
and trailing EC gadgets on the blocks of `S` (`sOut c` faults), with at most `t` faults in all, is
correct: after the \*-decoder the rectangle acts on the output of the leading EC gadgets as `U`
times an operator on the syndrome register. -/
theorem exRec_correct {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {G : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (hG : Q.IsGaMB t S U G s)
    (Kin Kout : B → Matrix Y Y ℂ) (sIn sOut : B → ℕ)
    (hin : ∀ c, (c ∈ S → Q.IsECb t (Kin c) (sIn c)) ∧ (c ∉ S → Kin c = 1))
    (hout : ∀ c, (c ∈ S → Q.IsECb t (Kout c) (sOut c)) ∧ (c ∉ S → Kout c = 1))
    (hgood : ∑ c ∈ S, sIn c + s + ∑ c ∈ S, sOut c ≤ t) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      Q.gDec B * (piKron Kout * G * piKron Kin) * (Q.gDec B)ᴴ =
        (U ⊗ₖ A) * (Q.gDec B * piKron Kin * (Q.gDec B)ᴴ) := by
  have hle : ∀ c ∈ S, sIn c ≤ t := fun c hc => by
    have := Finset.single_le_sum (fun c _ => Nat.zero_le (sIn c)) hc
    omega
  obtain ⟨A, hA⟩ := Q.rect_correct hG (r := sIn) (by omega) Kout fun c => by
    by_cases hc : c ∈ S
    · refine Or.inr ⟨hc, sOut c, ?_, (hout c).1 hc⟩
      have := Finset.single_le_sum (fun c _ => Nat.zero_le (sOut c)) hc
      omega
    · exact Or.inl ((hout c).2 hc)
  have hfilt := Q.ecLayer_filter Kin sIn fun c =>
    ⟨fun hc => ⟨hle c hc, (hin c).1 hc⟩, (hin c).2⟩
  refine ⟨A, ?_⟩
  rw [gDec_conj_mul]
  calc Q.gDec B * (piKron Kout * G) * (Q.gDec B)ᴴ * (Q.gDec B * piKron Kin * (Q.gDec B)ᴴ)
      = Q.gDec B * (piKron Kout * G) * (Q.gDec B)ᴴ * (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          Q.gFilt S sIn) * (Q.gDec B * piKron Kin * (Q.gDec B)ᴴ)) := by rw [hfilt]
    _ = (U ⊗ₖ A) * (Q.gDec B * piKron Kin * (Q.gDec B)ᴴ) := by rw [← Matrix.mul_assoc, hA]

/-- **Corollary 14.4 for an exRec of several blocks, as an equality of CP maps** (Gottesman,
Corollary 14.4 and Definition 14.5 read as CP maps, for a fixed fault path): let the rectangle be
a trace-preserving CP map with Kraus operators `rect b`, each acting in decoded coordinates as the
isometry `U` times an operator on the syndrome register on the states passing the filters `r` of
the blocks of `S` (the conclusion of `rect_correct`), and let the leading CP map (Kraus operators
`lead c`) produce such states (`ecLayer_filter`). Then for every input `ρ` the ideal decoder of
all blocks after the exRec is `U` after the ideal decoder after the leading EC gadgets. -/
theorem exRec_partialTraceRight_eq [Nonempty Lb] {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    (hU : Uᴴ * U = 1) {I₁ I₂ : Type} [Fintype I₁] [Fintype I₂]
    (rect : I₁ → Matrix (B → Y) (B → Y) ℂ) (hTP : ∑ b, (rect b)ᴴ * rect b = 1) {r : B → ℕ}
    (hrect : ∀ b, ∃ A : Matrix (B → Rb) (B → Rb) ℂ, Q.gDec B * rect b * (Q.gDec B)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) = U ⊗ₖ A)
    (lead : I₂ → Matrix (B → Y) (B → Y) ℂ)
    (hlead : ∀ c, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S r) * (Q.gDec B * lead c) =
      Q.gDec B * lead c) (ρ : Matrix (B → Y) (B → Y) ℂ) :
    partialTraceRight (∑ c, ∑ b, (Q.gDec B * rect b * lead c) * ρ *
        (Q.gDec B * rect b * lead c)ᴴ) =
      U * partialTraceRight (∑ c, (Q.gDec B * lead c) * ρ * (Q.gDec B * lead c)ᴴ) * Uᴴ :=
  HilbertExRec.partialTraceRight_eq_of_starCorrect Q.gDec_isometry Q.gDec_unitary
    Q.gDec_isometry hU (Q.gFilt_isHermitian S r) rect hTP hrect lead hlead ρ

end ExRec

/-! ### The multi-block simulation `FT(C)` and correctness of its good exRecs -/

section Sim

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The trivial syndrome state of all blocks. -/
def synZeroG (B : Type) [Fintype B] [DecidableEq B] : Matrix (B → Rb) (B → Rb) ℂ :=
  vecMulVec (Pi.single (fun _ => Q.zero) 1) (star (Pi.single (fun _ => Q.zero) 1))

theorem synZeroG_trace : (Q.synZeroG B).trace = 1 := by
  simp [synZeroG, trace, vecMulVec_apply, Pi.single_apply]

/-- **The multi-block simulation `FT(C)` of a circuit by a code** (Gottesman, Definitions 10.5,
10.6 for several blocks, with the \*-decoder of Section 14.4.2). Every block of `B` is a block of
the code (physical register `Y`); the decoder is the product of the decoders of the blocks, the
initial state the input of `C` encoded with the trivial syndrome. The EC gadget of a link with the
faulty locations `Fs` may be any trace-preserving map whose Kraus operators act on the block of
the link only and satisfy the ECRP and ECCP with `#Fs` faults (`IsECb`); the gadget of a
location `j` any trace-preserving map whose Kraus operators satisfy the multi-block GPP and GCP
for `C.gate j` on the blocks of `j` with `#Fs` faults (`IsGaMB`). -/
noncomputable def mbSim {n : ℕ} {Out : Type} (C : HilbertStrip.StripCircuit n (B → Lb) Out)
    {Lk : Type} (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) :
    MBSim C Λ (fun _ : B => Y) (B → Rb) Le Lg where
  dec := Q.gDec B
  dec_isometry := Q.gDec_isometry
  dec_unitary := Q.gDec_unitary
  initState := (Q.gDec B)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ Q.synZeroG B) * Q.gDec B
  initEnv := Q.synZeroG B
  initEnv_psd := posSemidef_vecMulVec_self_star _
  initEnv_trace := Q.synZeroG_trace
  dec_initState := by
    simp only [← Matrix.mul_assoc, Q.gDec_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Q.gDec_unitary, Matrix.mul_one]
  admEC k Fs K := K.IsTP ∧ ∀ a, ∃ N, K.op a = place1 (Λ.lblk k) N ∧ Q.IsECb t N Fs.card
  admGad j Fs K := K.IsTP ∧ ∀ a, Q.IsGaMB t (Λ.blk j) (C.gate j) (K.op a) Fs.card
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC k _ _ h a := by
    obtain ⟨N, hN, -⟩ := h.2 a
    rw [hN]
    exact isSupportedOn_place1 _ _
  supp_of_admGad _ _ _ h a := (h.2 a).supp

end Sim

end BlockCode

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

section Correct

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk] [DecidableEq Lk] (Λ : Layout n B Lk)
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

omit [Fintype Lk] [DecidableEq Lk] in
/-- **Maps on distinct blocks compose to a product operator.** Let `φ` embed the operators on the
blocks (into the operators on the blocks and an environment, say), and let every Kraus operator of
`ec k` be the identity or the image of an operator `N` on one block `b`, with `P k b N`. If each
block has at most one such `k ∈ s`, a Kraus operator of the composition over `s` is the image of
`⨂ c, K c`, where `K c` is the identity or one of these operators. -/
theorem exists_listComp_op_eq {X : Type} [Fintype X] [DecidableEq X]
    (φ : Matrix (B → Y) (B → Y) ℂ →* Matrix X X ℂ) {ec : Lk → KFam X}
    {P : Lk → B → Matrix Y Y ℂ → Prop}
    (hec : ∀ k a, (ec k).op a = 1 ∨ ∃ b N, (ec k).op a = φ (place1 b N) ∧ P k b N) {s : Finset Lk}
    (hs : ∀ k ∈ s, ∀ k' ∈ s, ∀ b N N', P k b N → P k' b N' → k = k')
    (a : (KFam.listComp (s.toList.map ec)).idx) :
    ∃ K : B → Matrix Y Y ℂ, (KFam.listComp (s.toList.map ec)).op a = φ (piKron K) ∧
      ∀ c, K c = 1 ∨ ∃ k ∈ s, P k c (K c) := by
  have key : ∀ l : List Lk, l.Nodup → (∀ k ∈ l, k ∈ s) → ∀ a : (KFam.listComp (l.map ec)).idx,
      ∃ K : B → Matrix Y Y ℂ, (KFam.listComp (l.map ec)).op a = φ (piKron K) ∧
        ∀ c, K c = 1 ∨ ∃ k ∈ l, P k c (K c) := by
    intro l
    induction l with
    | nil => exact fun _ _ a => ⟨fun _ => 1, by rw [piKron_one, map_one]; rfl, fun _ => Or.inl rfl⟩
    | cons k₀ l ih =>
      intro hnd hsub a
      obtain ⟨hk₀, hnd⟩ := List.nodup_cons.1 hnd
      obtain ⟨K, hK, hKc⟩ := ih hnd (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) a.1
      have hop : (KFam.listComp ((k₀ :: l).map ec)).op a =
          (ec k₀).op a.2 * (KFam.listComp (l.map ec)).op a.1 := rfl
      rw [hop, hK]
      rcases hec k₀ a.2 with h1 | ⟨b, N, hN, hP⟩
      · exact ⟨K, by rw [h1, Matrix.one_mul], fun c =>
          (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, List.mem_cons_of_mem _ hk, h⟩⟩
      have hK0 : K b = 1 := (hKc b).resolve_right fun ⟨k, hk, h⟩ => hk₀
        (hs k (hsub k (List.mem_cons_of_mem _ hk)) k₀ (hsub k₀ List.mem_cons_self) _ _ _ h hP ▸ hk)
      refine ⟨Function.update K b N, ?_, fun c => ?_⟩
      · rw [hN, ← map_mul, place1_mul_piKron, hK0, Matrix.mul_one]
      · rcases eq_or_ne c b with rfl | hc
        · exact Or.inr ⟨k₀, List.mem_cons_self, by rwa [Function.update_self]⟩
        · rw [Function.update_of_ne hc]
          exact (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, List.mem_cons_of_mem _ hk, h⟩
  obtain ⟨K, hK, hKc⟩ := key s.toList (Finset.nodup_toList s) (fun k => Finset.mem_toList.1) a
  exact ⟨K, hK, fun c => (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_toList.1 hk, h⟩⟩

omit [Fintype Lk] in
variable {Q C Λ} in
/-- **The EC gadgets of links on distinct blocks compose to a product operator**: a Kraus
operator of the composition of the EC gadgets of the links of `s` is `⨂ c, K c`, where `K c` is
the identity or the Kraus operator of the EC gadget of a link of `s` on the block `c`. -/
theorem listK_op_eq {Φ : Finset (Site n Lk Le Lg)} (r : (Q.mbSim C Λ t Le Lg).Realization Φ)
    (s : Finset Lk) (hs : ∀ k ∈ s, ∀ k' ∈ s, Λ.lblk k = Λ.lblk k' → k = k')
    (a : (r.listK s).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.listK s).op a = piKron K ∧
      ∀ c, K c = 1 ∨ ∃ k ∈ s, Λ.lblk k = c ∧ Q.IsECb t (K c) (ecFaults Φ k).card :=
  exists_listComp_op_eq (MonoidHom.id _)
    (P := fun k b N => Λ.lblk k = b ∧ Q.IsECb t N (ecFaults Φ k).card)
    (fun k a => Or.inr <| let ⟨N, hN, h⟩ := (r.ec_adm k).2 a; ⟨_, N, hN, rfl, h⟩)
    (fun k hk k' hk' _ _ _ h h' => hs k hk k' hk' (h.1.trans h'.1.symm)) a

/-- An operator on one block that is Hermitian in decoded coordinates is Hermitian. -/
theorem isHermitian_place1_conj (b : B) {M : Matrix (Lb × Rb) (Lb × Rb) ℂ} (hM : M.IsHermitian) :
    (place1 b (Q.Dᴴ * M * Q.D)).IsHermitian := by
  rw [IsHermitian, place1_conjTranspose, (isHermitian_conjTranspose_mul_mul Q.D hM).eq]

/-- The filter `1 ⊗ filt m` of the logical and the syndrome register is Hermitian. -/
theorem isHermitian_one_kronecker_filt (m : ℕ) :
    ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, (Q.filt_isHermitian _).eq]

variable {Q} in
/-- **An EC gadget with `m ≤ t` faults outputs filtered states** (the ECRP), in the coordinates of
the physical qubits. -/
theorem IsECb.filter_mul {N : Matrix Y Y ℂ} {m : ℕ} (h : Q.IsECb t N m) (hm : m ≤ t) :
    Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D * N = N := by
  calc Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D * N
      = Q.Dᴴ * (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * (Q.D * N * Q.Dᴴ)) * Q.D := by
        simp only [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
    _ = N := by
        rw [h.ecrp hm]
        simp only [← Matrix.mul_assoc, Q.D_isometry, Matrix.one_mul]
        rw [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]

/-- The filter of one block in decoded coordinates of all blocks. -/
theorem gDec_conj_place1_filter (b : B) (m : ℕ) :
    Q.gDec B * place1 b (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D) * (Q.gDec B)ᴴ =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        piKron (Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (Q.filt m)) := by
  rw [gDec_conj, piKron_place1_conj (fun _ => Q.D_unitary), ← piKron_one (X := fun _ : B => Lb),
    ← piKron_kronecker_submatrix, place1]
  have hD : Q.D * (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m) * Q.D) * Q.Dᴴ =
      (1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt m := by
    simp only [← Matrix.mul_assoc, Q.D_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Q.D_unitary, Matrix.mul_one]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp [hD]
  · simp [hc]

/-- Filters on the blocks of a set combine. -/
theorem one_kronecker_gFilt_mul_eq {S : Finset B} (φ : B → Matrix Rb Rb ℂ)
    {X : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ}
    (h : ∀ b ∈ S, ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
      piKron (Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (φ b))) * X = X) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKron fun b => if b ∈ S then φ b else 1) * X = X := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, piKron_one, one_kronecker_one, Matrix.one_mul]
  | insert b S hb ih =>
    have hsplit : (piKron fun c => if c ∈ insert b S then φ c else 1) =
        piKron (Function.update (fun _ => (1 : Matrix Rb Rb ℂ)) b (φ b)) *
          piKron (fun c => if c ∈ S then φ c else 1) := by
      rw [piKron_mul]
      congr 1
      funext c
      by_cases hc : c = b
      · subst hc
        simp [hb]
      · simp [hc, Finset.mem_insert]
    rw [hsplit, ← Matrix.one_mul (1 : Matrix (B → Lb) (B → Lb) ℂ), mul_kronecker_mul,
      Matrix.mul_assoc, ih fun c hc => h c (Finset.mem_insert_of_mem hc),
      h b (Finset.mem_insert_self b S)]

/-- **Theorem 14.1 for the multi-block simulation by a code, for every badness criterion** under
which the exRecs that are not bad have few faults block by block (`Layout.FewFaults`): every such
exRec of `mbSim` is correct for \*-decoding. The filter of a good exRec is the product of the
filters of its input blocks, at the numbers of faults of their leading EC gadgets. -/
theorem mbSim_correct_of_fewFaults (hfed : Λ.Fed)
    {Bad : Fin (n + 2) → (Lk → Bool) → Finset (Site n Lk Le Lg) → Prop}
    (hBad : ∀ Φ j cut, ¬ Bad j cut (Λ.W.faultsIn Φ j cut) → Λ.FewFaults Φ t j cut) :
    (Q.mbSim C Λ t Le Lg).Correct Bad := by
  intro Φ r j cut hgood
  have hc := hBad Φ j cut hgood
  have hEC := fun k => (r.ec_adm k).2
  refine ⟨Q.gFilt (Λ.blk j) (Λ.leadFaults Φ j),
    fun k => physFilt (fun _ => Q) (Λ.lblk k) 1 (ecFaults Φ k).card, Q.gFilt_isHermitian _ _,
    Q.gFilt_mul_self _ _, fun _ => ?_, fun k hk => physFilt_lead _ fun a => ?_,
    fun hj0 σ hσ => ?_, fun a => ?_⟩
  · -- the trivial syndrome of the preparation passes the filter
    change Q.gFilt _ _ * Q.synZeroG B = Q.synZeroG B
    rw [synZeroG, Matrix.mul_vecMulVec, gFilt_mulVec_single]
  · -- the leading EC gadgets output filtered states (ECRP)
    obtain ⟨N, hN, h⟩ := hEC k a
    exact ⟨N, hN, h.ecrp (hc.card_ecFaults_le hk)⟩
  · -- the inputs passing the leading filters decode into the filter of the exRec
    have hQ : StripSim.inProj C j = 1 := by simp [StripSim.inProj, hj0]
    rw [hQ]
    exact location_one_kronecker_fFilt_mul_eq (fun _ => Q) (fun b hb => Or.inl (hfed j hj0 b hb))
      hσ fun b hb hfr => by
        obtain ⟨k, hk, rfl⟩ := hfed j hj0 b hb
        exact absurd hfr (Λ.not_fresh_lblk hk)
  · -- the rectangle is correct
    obtain ⟨K, hK, hKc⟩ := r.rectK_op_eq (p := fun _ N s => Q.IsECb t N s) hEC hc a
    obtain ⟨A, hA⟩ := Q.rect_correct ((r.gad_adm j).2 a.1) hc.1 K hKc
    refine ⟨A, ?_⟩
    rw [hK]
    change Q.gDec B * _ * (Q.gDec B)ᴴ * _ = _
    rw [← Matrix.one_mul (StripSim.inProj C j), ← Matrix.mul_one (Q.gFilt _ _),
      mul_kronecker_mul, ← Matrix.mul_assoc, hA, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]

/-- **Theorem 14.1 for the multi-block simulation by a code** (Gottesman, Theorem 14.1,
eqs. (14.9)–(14.14), Corollary 14.4, for exRecs of several blocks, in Hilbert space with arbitrary
gates): if every block of a location after the preparation is fed by a link (`Layout.Fed`), every
exRec of `mbSim` with at most `t` faults is correct for \*-decoding, that is, the hypothesis
`MBSim.Correct` of the multi-block level reduction (`MBSim.levelReduces_count`) holds for the
criterion of Definition 14.4. The filter of a good exRec is the product of the filters of its
input blocks, at the numbers of faults of their leading EC gadgets. -/
theorem mbSim_correct (hfed : Λ.Fed) :
    (Q.mbSim C Λ t Le Lg).Correct (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
  Q.mbSim_correct_of_fewFaults C Λ hfed fun _ _ _ => Layout.fewFaults_of_not_countBad

end Correct

/-! ### Lemma 14.5, Theorem 14.2 and Theorem 14.6 for the multi-block simulation -/

section LevelReduction

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}
  {C : StripCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk] [DecidableEq Lk] {Λ : Layout n B Lk}
  {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

/-- **Lemma 14.5 for the multi-block simulation by a code** (Gottesman, p. 266): every
realization of the noisy multi-block `FT(C)` confined to a fault path has the outcome distribution
of a realization of `C` confined to the bad locations of Procedure 14.1 (Definition 14.4,
`t` faults). -/
theorem mbSim_simReal_out [DecidableEq Out] (hfed : Λ.Fed) {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSim C Λ t Le Lg).Realization Φ) :
    (r.simReal _ (Q.mbSim_correct C Λ hfed)).out = r.out :=
  r.simReal_out _

/-- **Theorem 14.2 for the multi-block simulation by a code** (Gottesman, p. 253): with no bad
exRec, the output of `FT(C)` is the ideal outcome distribution of `C`. -/
theorem mbSim_out_eq_ideal [DecidableEq Out] (hfed : Λ.Fed) {Φ : Finset (Site n Lk Le Lg)}
    (r : (Q.mbSim C Λ t Le Lg).Realization Φ)
    (h : Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) Φ = ∅) :
    r.out = C.ideal :=
  r.out_eq_ideal (Q.mbSim_correct C Λ hfed) h

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 14.6 for the multi-block simulation by a code** (Gottesman, p. 267, eqs. (14.42)
and (14.49)): adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated, with
the same outcome distribution, by adversarial local stochastic noise of rate at most
`A.choose (t + 1) * q ^ (t + 1)` on `C`, where `A` bounds the sizes of the exRecs. -/
theorem mbSim_levelReduces (hfed : Λ.Fed) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Q.mbSim C Λ t Le Lg).ftNoisy _ (Q.mbSim_correct C Λ hfed)
      MBSim.not_countBad_empty) (C.noisy (B → Rb)) q (A.choose (t + 1) * q ^ (t + 1)) :=
  MBSim.levelReduces_count (Q.mbSim_correct C Λ hfed) hA I hq

/-- **One level of the threshold theorem for the multi-block simulation by a code** (Gottesman,
Theorem 10.4 and eq. (14.59), one level). -/
theorem mbSim_statDist_le (hfed : Λ.Fed) {A : ℕ}
    (hA : ∀ j, (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j fun _ => false).card ≤ A)
    {I : Type*} [Fintype I] (ν : AdvNoise ((Q.mbSim C Λ t Le Lg).ftNoisy _
      (Q.mbSim_correct C Λ hfed) MBSim.not_countBad_empty) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out C.ideal ≤ (n + 2) * (A.choose (t + 1) * q ^ (t + 1)) :=
  MBSim.statDist_out_le (Q.mbSim_correct C Λ hfed) hA ν hq hν

end LevelReduction

end BlockCode

namespace BlockCode

section Fam

variable {B : Type} [Fintype B] [DecidableEq B] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- `place1` as an additive map. -/
def place1Hom (b : B) : Matrix Y Y ℂ →+ Matrix (B → Y) (B → Y) ℂ where
  toFun := place1 b
  map_zero' := by simpa using place1_smul (B := B) b 0 (1 : Matrix Y Y ℂ)
  map_add' M N := piKron_update_add (X := fun _ => Y) (Y := fun _ => Y) _ b M N

/-- **A map on one block**: the Kraus operators `K a` on the block `b`. -/
def placeFam1 (b : B) (K : HilbertStrip.KFam Y) : HilbertStrip.KFam (B → Y) :=
  ⟨K.idx, fun a => place1 b (K.op a)⟩

theorem placeFam1_isTP (b : B) {K : HilbertStrip.KFam Y} (hK : K.IsTP) :
    (placeFam1 b K).IsTP := by
  change ∑ a, (place1 b (K.op a))ᴴ * place1 b (K.op a) = 1
  have h : ∑ a, (K.op a)ᴴ * K.op a = 1 := hK
  simp only [place1_conjTranspose, place1_mul]
  rw [← place1_one (B := B) b, ← h]
  exact (map_sum (place1Hom (B := B) b) _ _).symm

/-- **A map on a set of blocks**: the Kraus operators `K a ⊗ 1`. -/
def placeFamOn (S : Finset B) (K : HilbertStrip.KFam ({c // c ∈ S} → Y)) :
    HilbertStrip.KFam (B → Y) :=
  ⟨K.idx, fun a => placeOn (X := fun _ => Y) S (K.op a)⟩

theorem placeFamOn_isTP (S : Finset B) {K : HilbertStrip.KFam ({c // c ∈ S} → Y)}
    (hK : K.IsTP) : (placeFamOn S K).IsTP := by
  change ∑ a, (placeOn (X := fun _ => Y) S (K.op a))ᴴ * placeOn (X := fun _ => Y) S (K.op a) = 1
  have h : ∑ a, (K.op a)ᴴ * K.op a = 1 := hK
  simp only [placeOn_conjTranspose, ← placeOn_mul]
  rw [← placeOn_one (X := fun _ => Y) S, ← h]
  exact (map_sum (AddMonoidHom.mk' (placeOn (X := fun _ => Y) S)
    (placeOn_add (X := fun _ => Y) S)) _ _).symm

end Fam

end BlockCode

namespace Layout

variable {n : ℕ} {B : Type} [DecidableEq B] (blk : Fin (n + 2) → Finset B)
  (hlast : ∀ b, b ∈ blk (Fin.last (n + 1)))

/-- **The layout from the blocks of the locations is fed** when the preparation acts on every
block: a block of a later location is entered by the link leaving the last earlier location
acting on it. -/
theorem ofBlocks_fed (hfirst : ∀ b, b ∈ blk 0) : (ofBlocks blk hlast).Fed := by
  intro j hj0 b hb
  set T := univ.filter fun u : Fin (n + 2) => u.val < j.val ∧ b ∈ blk u with hT
  have hne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    change 0 < j.val
    omega, hfirst b⟩⟩
  set u := T.max' hne with hu
  have huT : u ∈ T := T.max'_mem hne
  obtain ⟨huj, hub⟩ := (Finset.mem_filter.1 huT).2
  have hun : u.val < n + 1 := by have := j.isLt; omega
  have hcs : (Fin.castSucc ⟨u.val, hun⟩ : Fin (n + 2)) = u := Fin.ext rfl
  refine ⟨⟨(⟨u.val, hun⟩, b), by
    change b ∈ blk (Fin.castSucc ⟨u.val, hun⟩)
    rw [hcs]
    exact hub⟩, Fin.ext ?_, rfl⟩
  change nextTime blk hlast u.val (by omega) b = j.val
  refine le_antisymm (Nat.find_min' (p := fun v => u.val < v ∧ ∃ h : v < n + 2,
    b ∈ blk ⟨v, h⟩) _ ⟨huj, j.isLt, hb⟩) ?_
  obtain ⟨h1, h2, h3⟩ := nextTime_spec blk hlast u.val (by omega) b
  by_contra hlt
  push Not at hlt
  have hmem : (⟨nextTime blk hlast u.val (by omega) b, h2⟩ : Fin (n + 2)) ∈ T :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, h3⟩
  have h4 : (⟨nextTime blk hlast u.val (by omega) b, h2⟩ : Fin (n + 2)) ≤ u :=
    T.le_max' _ hmem
  have h5 : nextTime blk hlast u.val (by omega) b ≤ u.val := h4
  omega

section Deg

variable {n : ℕ} {B Lk : Type} [Fintype B] [Fintype Lk] (Λ : Layout n B Lk)

/-- **A location has at most two links per block**: one entering and one leaving each block. -/
theorem deg_le (j : Fin (n + 2)) : Λ.W.deg j ≤ 2 * Fintype.card B := by
  classical
  have hin : (univ.filter fun k => Λ.W.cons k = j).card ≤ Fintype.card B :=
    Finset.card_le_card_of_injOn Λ.lblk (fun _ _ => Finset.mem_univ _) fun k hk k' hk' h => by
      by_contra hne
      exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (Finset.mem_filter.1 hk).2)
        (Λ.live_of_cons_eq (Finset.mem_filter.1 hk').2) hne h
  have hout : (univ.filter fun k => Λ.W.prod k = j).card ≤ Fintype.card B :=
    Finset.card_le_card_of_injOn Λ.lblk (fun _ _ => Finset.mem_univ _) fun k hk k' hk' h =>
      Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.trans (Finset.mem_filter.1 hk').2.symm) h
  rw [DagExRec.Wiring.deg, Finset.filter_or]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- **The size of an exRec of a multi-block circuit**: at most `2 |B|` EC gadgets and one gadget. -/
theorem card_exRec_le {Le Lg : Type} [Fintype Le] [Fintype Lg] (j : Fin (n + 2))
    (cut : Lk → Bool) :
    (Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j cut).card ≤
      2 * Fintype.card B * Fintype.card Le + Fintype.card Lg :=
  (Λ.W.card_exRec_le j cut).trans (by
    have := Λ.deg_le j
    have := Nat.mul_le_mul_right (Fintype.card Le) this
    omega)

end Deg

end Layout

end HilbertMB
