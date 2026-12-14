/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Decoder
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Stabilizer.CSS
import FTQCLean.FT.Transversal
import FTQCLean.FT.GateTeleportation
import FTQCLean.FT.Location.Basic
import FTQCLean.FT.Threshold.StarCorrect
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.FT.CatState
import FTQCLean.Codes.Quantum.GHZ

/-!
# Fault-tolerant error-correction gadgets and extended-rectangle composition

This file formalizes Gottesman's `r`-filter / ideal-decoder theory of fault-tolerant gadgets and
extended rectangles (Chapters 10 and 12), together with the three canonical fault-tolerant error
correction schemes (Chapter 11):

1. **Gadget properties and extended-rectangle (`exRec`) composition (Definitions 10.7–10.10,
   Section 10.4, Lemmas 10.1–10.2, Section 12.1)**:
   Using the `r`-filter projector `(S.errorSpace r).projMatrix` and the ideal decoder Kraus
   operators `F.decodeKraus z s` from `FTQCLean.Stabilizer.Hilbert.Decoder`, we define:
   - `Gadget.MapsErrorSpace S r s op`: `op` maps `S.errorSpace r` into `S.errorSpace s`, proved
     equivalent both to the projector identity `Π_s * op * Π_r = op * Π_r` and to `starPasses` in
     decoded coordinates.
   - `Gadget.IdealDecodeCorrect F z r U_L op`: on `S.errorSpace r`, every output syndrome branch of
     the ideal decoder after `op` agrees with `U_L` after the ideal decoder before `op` (up to a
     syndrome transition matrix), proved equivalent to `starCorrect` in decoded coordinates.
   - `Gadget.IsEC` (ECP + ECCP, Definition 10.9) and `Gadget.IsGa` (gate propagation + gate
     correctness, Definition 10.10), with concrete instances for ideal EC branches and arbitrary
     single-block transversal unitaries `FT.transversal1 u` (both Clifford and non-Clifford) with
     `s`-qubit faults.
   - `Gadget.exRec_correct` and `Gadget.exRec_locCircuit_satisfies`: composing `EC₁` (`s₁` faults),
     `Ga` (`s₂` faults), and `EC₂` (`s₃` faults) when `s₁ + s₂ + s₃ ≤ t` preserves the `r`-filter
     bound and implements `U_L` under the ideal decoder.
2. **Steane fault-tolerant error correction for arbitrary CSS codes (Section 11.2, pp. 188–190)**:
   - `X`-error (`Z`-syndrome) extraction via an encoded `|+̄⟩_C` ancilla (`steanePlusCSS`,
     `steanePlusState`) and transversal CNOT (`data → anc`) followed by `Z`-basis measurement.
   - `Z`-error (`X`-syndrome) extraction via an encoded `|0̄⟩_C` ancilla (`steaneZeroCSS`,
     `steaneZeroState`) and transversal CNOT (`anc → data`) followed by `X`-basis measurement.
   - Exact Pauli propagation, non-disturbance of arbitrary CSS codewords, exact syndrome extraction
     `z ⬝ᵥ (e_x + a_x)` / `x ⬝ᵥ (e_z + a_z)`, and zero-spread fault tolerance.
3. **Knill teleportation error correction for arbitrary stabilizer codes (Section 11.3,
   pp. 191–193)**:
   - Encoded logical Bell pair stabilizer `knillBellStab S L` on `(anc1, anc2)` with `rank = 2 n`,
     `numLogical = 0`, and `finrank_codeSpace = 1`.
   - Transversal Bell measurement (`X_i ⊗ X_i`, `Z_i ⊗ Z_i`) on `(data, anc1)`: simultaneous exact
     stabilizer syndrome extraction for every `M ∈ S` and logical teleportation to `anc2` with an
     explicit classical Pauli frame update computed solely from the Bell measurement outcomes.
4. **Shor cat-state syndrome extraction and hook-error suppression (Section 11.1, pp. 180–185)**:
   - The `w`-qubit cat state stabilizer `catStab w` (with `rank = w`, `numLogical = 0`,
     `finrank_codeSpace = 1`) and unique state `catState w = (|0…0⟩ + |1…1⟩) / √2`.
   - Transversal coupling (`CNOT` for `X`-checks, `CZ` and `CNOT` on `H^{⊗ w}|cat⟩` for
     `Z`-checks) extracting the exact syndrome bit `Symp.form E.toSymp M.toSymp` while guaranteeing
     that any `s` ancilla faults or `s` coupling-gate faults propagate to at most weight `s` on the
     data block (no hook errors).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapters 10–12 (Definitions 10.7–10.10, Section 10.4, Sections 11.1–11.3, Section 12.1).

## Main definitions

* `Gadget.MapsErrorSpace`, `Gadget.IdealDecodeCorrect`, `Gadget.IsEC`, `Gadget.IsGa`: `r`-filter
  and ideal-decoder fault-tolerance properties.
* `Gadget.idealECBranch`: single-syndrome ideal recovery branch.
* `Gadget.twoBlockPauli`, `Gadget.steanePlusCSS`, `Gadget.steanePlusState`,
  `Gadget.steaneZeroCSS`, `Gadget.steaneZeroState`: Steane EC ancilla states and operators.
* `Gadget.blockEmbed`, `Gadget.knillBellStab`, `Gadget.bellMeasProj`, `Gadget.bellOutcomeBit`:
  Knill teleportation EC stabilizers and Bell measurements.
* `Gadget.catStab`, `Gadget.catState`, `Gadget.shorXAut`, `Gadget.shorXMatrix`,
  `Gadget.shorZAut`, `Gadget.shorZMatrix`, `Gadget.shorZCNOTAut`, `Gadget.shorZCNOTMatrix`:
  Shor cat-state EC gadgets.

## Main statements

* `Gadget.mapsErrorSpace_iff_projMatrix`, `Gadget.mapsErrorSpace_iff_starPasses`,
  `Gadget.idealDecodeCorrect_iff_starCorrect`: equivalence with `r`-filter projectors and
  `starPasses` / `starCorrect`.
* `Gadget.transversal1_mapsErrorSpace`, `Gadget.toMatrix_mul_transversal1_mapsErrorSpace`,
  `Gadget.siteErrors_mul_transversal1_isGa`, `Gadget.toMatrix_mul_transversal1_isGa`: fault
  tolerance of single-block transversal unitaries.
* `Gadget.exRec_mapsErrorSpace`, `Gadget.exRec_correct`, `Gadget.exRec_locCircuit_satisfies`:
  extended-rectangle composition theorems.
* `Gadget.steaneEC_X_propagation`, `Gadget.steaneEC_X_outcome_mem`,
  `Gadget.steaneEC_X_syndrome_extraction`, `Gadget.steaneEC_Z_propagation`,
  `Gadget.steaneEC_Z_outcome_mem`, `Gadget.steaneEC_Z_syndrome_extraction`: Steane EC correctness
  and fault tolerance.
* `Gadget.rank_knillBellStab`, `Gadget.knillEC_syndrome_extraction`,
  `Gadget.knillEC_logical_teleportation`, `Gadget.knillEC_frame_update_correct`: Knill EC
  syndrome extraction and logical teleportation.
* `Gadget.rank_catStab`, `Gadget.catState_mem_codeSpace`, `Gadget.shorXCheck_syndrome_readout`,
  `Gadget.shorXCheck_no_hook_error`, `Gadget.shorXCheck_gate_faults_no_hook`,
  `Gadget.shorZCheck_syndrome_readout`, `Gadget.shorZCNOT_syndrome_readout`: Shor cat-state
  syndrome extraction and hook-error suppression.
-/

open Finset Matrix Module
open scoped Kronecker

namespace Gadget

/-! ### Part 1: `r`-filter, ideal-decoder gadget properties, and `exRec` composition -/

section FilterAndDecoder

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι]

/-- An operator `op` maps the `r`-error subspace `S.errorSpace r` into the `s`-error subspace
`S.errorSpace s` (Gottesman, Definitions 10.7, 10.9, 10.10, pp. 166–170). -/
def MapsErrorSpace (S : StabCode ι) (r s : ℕ) (op : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ ψ ∈ S.errorSpace r, op *ᵥ ψ ∈ S.errorSpace s

/-- Mapping `S.errorSpace r` into `S.errorSpace s` is equivalent to the `r`-filter projector
identity `Π_s * op * Π_r = op * Π_r` (Gottesman, Definitions 10.7 and 10.9). -/
theorem mapsErrorSpace_iff_projMatrix {S : StabCode ι} {r s : ℕ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} :
    MapsErrorSpace S r s op ↔
      (S.errorSpace s).projMatrix * op * (S.errorSpace r).projMatrix =
        op * (S.errorSpace r).projMatrix := by
  constructor
  · intro h
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun φ => ?_
    simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    exact (S.errorSpace s).projMatrix_mulVec_of_mem
      (h _ ((S.errorSpace r).projMatrix_mulVec_mem φ))
  · intro h ψ hψ
    have h1 : op *ᵥ ψ = ((S.errorSpace s).projMatrix * op * (S.errorSpace r).projMatrix) *ᵥ ψ := by
      rw [h, ← Matrix.mulVec_mulVec, (S.errorSpace r).projMatrix_mulVec_of_mem hψ]
    rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (S.errorSpace s).projMatrix_mulVec_mem _

theorem MapsErrorSpace.mono {S : StabCode ι} {r r' s s' : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : MapsErrorSpace S r s op) (hr : r' ≤ r) (hs : s ≤ s') :
    MapsErrorSpace S r' s' op :=
  fun ψ hψ => S.errorSpace_mono hs (h ψ (S.errorSpace_mono hr hψ))

theorem MapsErrorSpace.comp {S : StabCode ι} {r₁ r₂ r₃ : ℕ} {op₁ op₂ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₁ : MapsErrorSpace S r₁ r₂ op₁) (h₂ : MapsErrorSpace S r₂ r₃ op₂) :
    MapsErrorSpace S r₁ r₃ (op₂ * op₁) := by
  intro ψ hψ
  rw [← Matrix.mulVec_mulVec]
  exact h₂ _ (h₁ ψ hψ)

/-- A Pauli operator of weight at most `w` maps `S.errorSpace r` into `S.errorSpace (r + w)`. -/
theorem toMatrix_mulVec_mem_errorSpace_add {S : StabCode ι} {E : Pauli ι} {r w : ℕ}
    (hE : E.weight ≤ w) {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.errorSpace r) :
    Pauli.toMatrix E *ᵥ ψ ∈ S.errorSpace (r + w) := by
  rw [StabCode.errorSpace] at hψ
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    rcases hφ with ⟨E', hE', χ, hχ, rfl⟩
    rw [Matrix.mulVec_mulVec, ← map_mul]
    have hw : (E * E').weight ≤ r + w := by
      have h1 := GenPauli.weight_mul_le E E'
      omega
    exact StabCode.toMatrix_mulVec_mem_errorSpace hw hχ
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add φ₁ φ₂ _ _ h₁ h₂ =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c φ _ hφ =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ hφ

/-- Any `w`-qubit error operator `A ∈ ManyBody.weightAtMostOperators _ w` maps
`S.errorSpace r` into
`S.errorSpace (r + w)`. -/
theorem siteErrors_mulVec_mem_errorSpace_add {S : StabCode ι} {A : Matrix (ι → F2) (ι → F2) ℂ}
    {r w : ℕ} (hA : A ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) w) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ S.errorSpace r) : A *ᵥ ψ ∈ S.errorSpace (r + w) := by
  rw [← Pauli.span_toMatrix_weight_le] at hA
  induction hA using Submodule.span_induction with
  | mem B hB =>
    rcases hB with ⟨E, hE, rfl⟩
    exact toMatrix_mulVec_mem_errorSpace_add hE hψ
  | zero =>
    rw [Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  | add B₁ B₂ _ _ h₁ h₂ =>
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem _ h₁ h₂
  | smul c B _ hB =>
    rw [Matrix.smul_mulVec]
    exact Submodule.smul_mem _ _ hB

/-- Any `w`-qubit error operator satisfies `MapsErrorSpace S r (r + w)`. -/
theorem mapsErrorSpace_siteErrors {S : StabCode ι} {A : Matrix (ι → F2) (ι → F2) ℂ} {r w : ℕ}
    (hA : A ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) w) : MapsErrorSpace S r (r + w) A :=
  fun _ hψ => siteErrors_mulVec_mem_errorSpace_add hA hψ

/-- Any Pauli operator of weight at most `w` satisfies `MapsErrorSpace S r (r + w)`. -/
theorem mapsErrorSpace_toMatrix {S : StabCode ι} {E : Pauli ι} {r w : ℕ} (hE : E.weight ≤ w) :
    MapsErrorSpace S r (r + w) (Pauli.toMatrix E) :=
  fun _ hψ => toMatrix_mulVec_mem_errorSpace_add hE hψ

/-- **Transversal 1-block gate error propagation (Gottesman, Definitions 10.4 and 10.10)**:
if a single-block transversal unitary `U = FT.transversal1 u` preserves `S.codeSpace`, then for
every `r : ℕ`, `U` maps `S.errorSpace r` into `S.errorSpace r` (zero error spread). -/
theorem transversal1_mapsErrorSpace {S : StabCode ι} {u : ι → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    (hcode : ∀ φ ∈ S.codeSpace, FT.transversal1 u *ᵥ φ ∈ S.codeSpace) (r : ℕ) :
    MapsErrorSpace S r r (FT.transversal1 u) := by
  intro ψ hψ
  rw [StabCode.errorSpace] at hψ
  induction hψ using Submodule.span_induction with
  | mem φ hφ =>
    rcases hφ with ⟨E, hE, χ, hχ, rfl⟩
    have hconj : FT.transversal1 u * Pauli.toMatrix E =
        (FT.transversal1 u * Pauli.toMatrix E * (FT.transversal1 u)ᴴ) * FT.transversal1 u := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem (FT.transversal1_mem_unitaryGroup hu), Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec]
    have hsite : FT.transversal1 u * Pauli.toMatrix E * (FT.transversal1 u)ᴴ ∈
        ManyBody.weightAtMostOperators (fun _ : ι => F2) r :=
      FT.conj_transversal1_mem_siteErrors hu (Pauli.toMatrix_mem_siteErrors hE)
    have h0 : FT.transversal1 u *ᵥ χ ∈ S.errorSpace 0 := by
      have h1 : Pauli.toMatrix (1 : Pauli ι) *ᵥ (FT.transversal1 u *ᵥ χ) ∈ S.errorSpace 0 :=
        StabCode.toMatrix_mulVec_mem_errorSpace (by simp) (hcode χ hχ)
      simpa using h1
    simpa [zero_add] using siteErrors_mulVec_mem_errorSpace_add hsite h0
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add φ₁ φ₂ _ _ h₁ h₂ =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul c φ _ hφ =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ hφ

/-- Corollary of `transversal1_mapsErrorSpace` when preservation of `S.codeSpace` is given as
`S.codeSpace.map (FT.transversal1 u).mulVecLin = S.codeSpace`. -/
theorem transversal1_mapsErrorSpace_of_map_eq {S : StabCode ι} {u : ι → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    (hcode : S.codeSpace.map (FT.transversal1 u).mulVecLin = S.codeSpace) (r : ℕ) :
    MapsErrorSpace S r r (FT.transversal1 u) :=
  transversal1_mapsErrorSpace hu (fun _ hφ => hcode ▸ Submodule.mem_map_of_mem hφ) r

/-- A single-block transversal unitary preserving `S.codeSpace` followed by a Pauli fault `E_fault`
of weight at most `s` maps `S.errorSpace r` into `S.errorSpace (r + s)`. -/
theorem toMatrix_mul_transversal1_mapsErrorSpace {S : StabCode ι} {u : ι → Matrix F2 F2 ℂ}
    (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    (hcode : ∀ φ ∈ S.codeSpace, FT.transversal1 u *ᵥ φ ∈ S.codeSpace)
    {E_fault : Pauli ι} {r s : ℕ} (hE : E_fault.weight ≤ s) :
    MapsErrorSpace S r (r + s) (Pauli.toMatrix E_fault * FT.transversal1 u) :=
  (transversal1_mapsErrorSpace hu hcode r).comp (mapsErrorSpace_toMatrix hE)

section IdealDecoder

variable [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]

/-- In logical and syndrome coordinates `F.embed z`, `MapsErrorSpace S r s op` is equivalent to
`starPasses (Pauli.syndromeFilter F.gen r) (Pauli.syndromeFilter F.gen s)`. -/
theorem mapsErrorSpace_iff_starPasses {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {r s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ} :
    MapsErrorSpace S r s op ↔
      (F.embed z)ᴴ * op * F.embed z ∈
        starPasses (Pauli.syndromeFilter F.gen r) (Pauli.syndromeFilter F.gen s) := by
  have hE1 : (F.embed z)ᴴ * F.embed z = 1 := F.conjTranspose_embed_mul_embed z
  have hE2 : F.embed z * (F.embed z)ᴴ = 1 := F.embed_mul_conjTranspose z
  have hPr := F.projMatrix_errorSpace z r
  have hPs := F.projMatrix_errorSpace z s
  rw [mapsErrorSpace_iff_projMatrix]
  change (S.errorSpace s).projMatrix * op * (S.errorSpace r).projMatrix =
      op * (S.errorSpace r).projMatrix ↔
    ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen s) *
        ((F.embed z)ᴴ * op * F.embed z) *
        ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) =
      ((F.embed z)ᴴ * op * F.embed z) *
        ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r)
  constructor
  · intro h
    calc ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen s) *
            ((F.embed z)ᴴ * op * F.embed z) *
            ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r)
        = (F.embed z)ᴴ * ((S.errorSpace s).projMatrix * op * (S.errorSpace r).projMatrix) *
            F.embed z := by
            rw [hPr, hPs]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (F.embed z)ᴴ (F.embed z), hE1, Matrix.one_mul, Matrix.mul_one]
      _ = (F.embed z)ᴴ * (op * (S.errorSpace r).projMatrix) * F.embed z := by rw [h]
      _ = ((F.embed z)ᴴ * op * F.embed z) *
            ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) := by
            rw [hPr]
            simp only [Matrix.mul_assoc, hE1, Matrix.mul_one]
  · intro h
    have hmul := congrArg (fun M => F.embed z * M * (F.embed z)ᴴ) h
    rw [hPr, hPs]
    calc F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen s) *
            (F.embed z)ᴴ * op *
            (F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
              (F.embed z)ᴴ)
        = F.embed z *
            (((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen s) *
              ((F.embed z)ᴴ * op * F.embed z) *
              ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r)) *
            (F.embed z)ᴴ := by simp only [Matrix.mul_assoc]
      _ = F.embed z *
            (((F.embed z)ᴴ * op * F.embed z) *
              ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r)) *
            (F.embed z)ᴴ := hmul
      _ = (F.embed z * (F.embed z)ᴴ) * op *
            (F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
              (F.embed z)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = op *
            (F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
              (F.embed z)ᴴ) := by rw [hE2, Matrix.one_mul]

/-- Ideal-decoder correctness on `S.errorSpace r` (Gottesman, Definitions 10.8–10.10 and
Definition 14.8): for some syndrome-transition matrix `A`, every output syndrome branch `s_out` of
the ideal decoder after `op` on inputs in `S.errorSpace r` equals `∑ s_in, A s_out s_in • (U_L *
F.decodeKraus z s_in)`. Equivalently, `(F.embed z)ᴴ * op * F.embed z` belongs to `starCorrect`
(`idealDecodeCorrect_iff_starCorrect`). -/
def IdealDecodeCorrect {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (r : ℕ) (U_L : Matrix (lam → F2) (lam → F2) ℂ) (op : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∃ A : Matrix (κ → F2) (κ → F2) ℂ,
    ∀ s_out : κ → F2,
      F.decodeKraus z s_out * op * (S.errorSpace r).projMatrix =
        ∑ s_in : κ → F2, A s_out s_in • (U_L * F.decodeKraus z s_in)

/-- Ideal-decoder correctness is equivalent to `starCorrect (Pauli.syndromeFilter F.gen r) U_L`
in decoded coordinates `F.embed z`. -/
theorem idealDecodeCorrect_iff_starCorrect {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {r : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} :
    IdealDecodeCorrect F z r U_L op ↔
      (F.embed z)ᴴ * op * F.embed z ∈ starCorrect (Pauli.syndromeFilter F.gen r) U_L := by
  have hE1 : (F.embed z)ᴴ * F.embed z = 1 := F.conjTranspose_embed_mul_embed z
  have hE2 : F.embed z * (F.embed z)ᴴ = 1 := F.embed_mul_conjTranspose z
  have hPr := F.projMatrix_errorSpace z r
  rw [IdealDecodeCorrect, mem_starCorrect]
  refine exists_congr fun A => ?_
  have hentry : ∀ (s_out : κ → F2) (y : lam → F2) (c : ι → F2),
      ((F.embed z)ᴴ * op * (S.errorSpace r).projMatrix) (y, s_out) c =
        (F.decodeKraus z s_out * op * (S.errorSpace r).projMatrix) y c := by
    intro s_out y c
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [F.decodeKraus_eq_submatrix z s_out, Matrix.submatrix_apply, id_eq]
  have hkr : ∀ (s_out : κ → F2) (y : lam → F2) (c : ι → F2),
      ((U_L ⊗ₖ A) * (F.embed z)ᴴ) (y, s_out) c =
        (∑ s_in : κ → F2, A s_out s_in • (U_L * F.decodeKraus z s_in)) y c := by
    intro s_out y c
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.mul_sum, Matrix.kroneckerMap_apply, F.decodeKraus_eq_submatrix z,
      Matrix.submatrix_apply, id_eq]
    refine Finset.sum_congr rfl fun s_in _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  have hmat_iff :
      (∀ s_out : κ → F2,
        F.decodeKraus z s_out * op * (S.errorSpace r).projMatrix =
          ∑ s_in : κ → F2, A s_out s_in • (U_L * F.decodeKraus z s_in)) ↔
      (F.embed z)ᴴ * op * (S.errorSpace r).projMatrix = (U_L ⊗ₖ A) * (F.embed z)ᴴ := by
    constructor
    · intro h
      ext ⟨y, s_out⟩ c
      rw [hentry, hkr, h s_out]
    · intro h s_out
      ext y c
      have h1 := congrFun (congrFun h (y, s_out)) c
      rwa [hentry, hkr] at h1
  rw [hmat_iff]
  constructor
  · intro h
    calc (F.embed z)ᴴ * op * F.embed z *
            ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r)
        = (F.embed z)ᴴ * op *
            (F.embed z * ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
              (F.embed z)ᴴ) * F.embed z := by
            simp only [Matrix.mul_assoc, hE1, Matrix.mul_one]
      _ = (F.embed z)ᴴ * op * (S.errorSpace r).projMatrix * F.embed z := by rw [← hPr]
      _ = (U_L ⊗ₖ A) * (F.embed z)ᴴ * F.embed z := by rw [h]
      _ = U_L ⊗ₖ A := by rw [Matrix.mul_assoc, hE1, Matrix.mul_one]
  · intro h
    calc (F.embed z)ᴴ * op * (S.errorSpace r).projMatrix
        = (F.embed z)ᴴ * op * F.embed z *
            ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
            (F.embed z)ᴴ := by
            rw [hPr]; simp only [Matrix.mul_assoc]
      _ = (U_L ⊗ₖ A) * (F.embed z)ᴴ := by rw [h]

/-- On every vector `ψ ∈ S.errorSpace r`, an ideal-decoder-correct operator acts as `U_L` on the
decoded logical state (up to the syndrome transition matrix `A`). -/
theorem IdealDecodeCorrect.mulVec {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {r : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} (h : IdealDecodeCorrect F z r U_L op) :
    ∃ A : Matrix (κ → F2) (κ → F2) ℂ, ∀ ψ ∈ S.errorSpace r, ∀ s_out : κ → F2,
      F.decodeKraus z s_out *ᵥ (op *ᵥ ψ) =
        ∑ s_in : κ → F2, A s_out s_in • (U_L *ᵥ (F.decodeKraus z s_in *ᵥ ψ)) := by
  rcases h with ⟨A, hA⟩
  refine ⟨A, fun ψ hψ s_out => ?_⟩
  calc F.decodeKraus z s_out *ᵥ (op *ᵥ ψ)
      = (F.decodeKraus z s_out * op * (S.errorSpace r).projMatrix) *ᵥ ψ := by
          rw [← Matrix.mulVec_mulVec, (S.errorSpace r).projMatrix_mulVec_of_mem hψ,
            ← Matrix.mulVec_mulVec]
    _ = (∑ s_in : κ → F2, A s_out s_in • (U_L * F.decodeKraus z s_in)) *ᵥ ψ := by rw [hA s_out]
    _ = ∑ s_in : κ → F2, A s_out s_in • (U_L *ᵥ (F.decodeKraus z s_in *ᵥ ψ)) := by
          rw [Matrix.sum_mulVec]
          refine Finset.sum_congr rfl fun s_in _ => ?_
          rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Composition of ideal-decoder correctness across an intermediate `r₂`-filter. -/
theorem IdealDecodeCorrect.comp {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {r₁ r₂ : ℕ}
    {U₁ U₂ : Matrix (lam → F2) (lam → F2) ℂ} {op₁ op₂ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₁ : IdealDecodeCorrect F z r₁ U₁ op₁) (hp : MapsErrorSpace S r₁ r₂ op₁)
    (h₂ : IdealDecodeCorrect F z r₂ U₂ op₂) :
    IdealDecodeCorrect F z r₁ (U₂ * U₁) (op₂ * op₁) := by
  rw [idealDecodeCorrect_iff_starCorrect] at h₁ h₂ ⊢
  rw [mapsErrorSpace_iff_starPasses F z] at hp
  have hmul : (F.embed z)ᴴ * (op₂ * op₁) * F.embed z =
      ((F.embed z)ᴴ * op₂ * F.embed z) * ((F.embed z)ᴴ * op₁ * F.embed z) := by
    calc (F.embed z)ᴴ * (op₂ * op₁) * F.embed z
        = (F.embed z)ᴴ * op₂ * (F.embed z * (F.embed z)ᴴ) * op₁ * F.embed z := by
            rw [F.embed_mul_conjTranspose z, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = ((F.embed z)ᴴ * op₂ * F.embed z) * ((F.embed z)ᴴ * op₁ * F.embed z) := by
            simp only [Matrix.mul_assoc]
  rw [hmul]
  exact mul_mem_starCorrect h₁ hp h₂

/-- **Fault-tolerant error-correction gadget property (Gottesman, Definition 10.9, p. 168)**:
with `s` faults, `op` satisfies both ECP (`MapsErrorSpace S r s op`) and ECCP
(`IdealDecodeCorrect F z r 1 op`) for every input error count `r` with `r + s ≤ t`. -/
structure IsEC {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ)
    (op : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) : Prop where
  /-- Error Correction Property (ECP): maps `S.errorSpace r` into `S.errorSpace s`
  for `r + s ≤ t`. -/
  ecp : ∀ r, r + s ≤ t → MapsErrorSpace S r s op
  /-- Error Correction Correctness Property (ECCP): acts as the logical identity under the ideal
  decoder on `S.errorSpace r` for `r + s ≤ t`. -/
  eccp : ∀ r, r + s ≤ t → IdealDecodeCorrect F z r 1 op

/-- **Fault-tolerant gate gadget property (Gottesman, Definition 10.10, pp. 169–170)**:
with `s` faults, `op` satisfies both Gate Propagation (`MapsErrorSpace S r (r + s) op`) and Gate
Correctness (`IdealDecodeCorrect F z r U_L op`) for every input error count `r` with `r + s ≤ t`. -/
structure IsGa {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ)
    (U_L : Matrix (lam → F2) (lam → F2) ℂ) (op : Matrix (ι → F2) (ι → F2) ℂ) (s : ℕ) : Prop where
  /-- Gate Propagation: maps `S.errorSpace r` into `S.errorSpace (r + s)` for `r + s ≤ t`. -/
  prop : ∀ r, r + s ≤ t → MapsErrorSpace S r (r + s) op
  /-- Gate Correctness: implements `U_L` under the ideal decoder on `S.errorSpace r` for
  `r + s ≤ t`. -/
  correct : ∀ r, r + s ≤ t → IdealDecodeCorrect F z r U_L op

omit [Fintype κ] [DecidableEq κ] in
/-- Helper: on a code of distance at least `2 t + 1` with a minimum-weight frame, any `t`-qubit
error `B ∈ ManyBody.weightAtMostOperators _ t` sandwiched between `F.decodeKraus z s_out` and
`F.encoderMatrix z` is a
scalar multiple of the logical identity. -/
theorem exists_scalar_decodeKraus_mul_of_mem_siteErrors [Finite κ] {S : StabCode ι}
    {F : S.Frame lam κ} (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {B : Matrix (ι → F2) (ι → F2) ℂ}
    (hB : B ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) t) (s_out : κ → F2) :
    ∃ c : ℂ, F.decodeKraus z s_out * B * F.encoderMatrix z = c • 1 := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [← Pauli.span_toMatrix_weight_le] at hB
  induction hB using Submodule.span_induction with
  | mem A hA =>
    rcases hA with ⟨P, hP, rfl⟩
    rw [F.decodeKraus_mul_toMatrix_mul_encoderMatrix z P s_out]
    have hsymp : (F.logicalAction P 0).toSymp = 0 := F.logicalAction_toSymp_eq_zero hMin hd hP
    have hscal : F.logicalAction P 0 = GenPauli.scalar (F.logicalAction P 0).phase :=
      GenPauli.toSymp_eq_zero_iff.1 hsymp
    refine ⟨if s_out = F.syndrome P then Pauli.phaseChar (F.logicalAction P 0).phase else 0, ?_⟩
    split_ifs
    · rw [hscal, Pauli.toMatrix_scalar, Pauli.phaseChar_apply, GenPauli.scalar_phase]
    · simp
  | zero =>
    exact ⟨0, by simp⟩
  | add A₁ A₂ _ _ h₁ h₂ =>
    rcases h₁ with ⟨c₁, hc₁⟩
    rcases h₂ with ⟨c₂, hc₂⟩
    exact ⟨c₁ + c₂, by rw [Matrix.mul_add, Matrix.add_mul, hc₁, hc₂, add_smul]⟩
  | smul a A _ hA =>
    rcases hA with ⟨c, hc⟩
    exact ⟨a * c, by rw [Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul]⟩

/-- The single-syndrome ideal recovery branch `encoder * decodeKraus s_meas`: projects onto
syndrome `s_meas` and applies `(F.dec s_meas)⁻¹` back to the code space. -/
noncomputable def idealECBranch {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (s_meas : κ → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  F.encoderMatrix z * F.decodeKraus z s_meas

/-- A single-syndrome ideal recovery branch followed by an output Pauli error of weight at most `s`
satisfies Gottesman's `IsEC` property (Definition 10.9) on any code of distance `≥ 2 t + 1`. -/
theorem idealECBranch_isEC {S : StabCode ι} {F : S.Frame lam κ} (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t s : ℕ} (hd : S.DistGE (2 * t + 1)) (s_meas : κ → F2)
    {E_out : Pauli ι} (hE : E_out.weight ≤ s) :
    IsEC F z t (Pauli.toMatrix E_out * idealECBranch F z s_meas) s := by
  refine ⟨fun r _ ψ _ => ?_, fun r hrs => ?_⟩
  · rw [idealECBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmem : F.encoderMatrix z *ᵥ (F.decodeKraus z s_meas *ᵥ ψ) ∈ S.codeSpace :=
      F.range_encoderMatrix z ▸ LinearMap.mem_range_self (F.encoderMatrix z).mulVecLin _
    exact StabCode.toMatrix_mulVec_mem_errorSpace hE hmem
  · have hEt : Pauli.toMatrix E_out ∈ ManyBody.weightAtMostOperators (fun _ : ι => F2) t :=
      Pauli.toMatrix_mem_siteErrors (hE.trans (by omega))
    choose c hc using fun s_out =>
      exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd hEt s_out
    have hfilt := F.syndromeFilter_eq_of_isMinWeight hMin r
    have hDkPr : F.decodeKraus z s_meas * (S.errorSpace r).projMatrix =
        (if (F.dec s_meas).weight ≤ r then (1 : ℂ) else 0) • F.decodeKraus z s_meas := by
      ext y d
      have h1 : (F.decodeKraus z s_meas * (S.errorSpace r).projMatrix) y d =
          (((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
            (F.embed z)ᴴ) (y, s_meas) d := by
        have hE1 : (F.embed z)ᴴ * F.embed z = 1 := F.conjTranspose_embed_mul_embed z
        calc (F.decodeKraus z s_meas * (S.errorSpace r).projMatrix) y d
            = ((F.embed z)ᴴ * (S.errorSpace r).projMatrix) (y, s_meas) d := by
                rw [Matrix.mul_apply, Matrix.mul_apply]
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [F.decodeKraus_eq_submatrix z s_meas, Matrix.submatrix_apply, id_eq]
          _ = (((F.embed z)ᴴ * F.embed z) *
                ((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
                (F.embed z)ᴴ) (y, s_meas) d := by
                rw [F.projMatrix_errorSpace z r]; simp only [Matrix.mul_assoc]
          _ = (((1 : Matrix (lam → F2) (lam → F2) ℂ) ⊗ₖ Pauli.syndromeFilter F.gen r) *
                (F.embed z)ᴴ) (y, s_meas) d := by rw [hE1, Matrix.one_mul]
      rw [h1, hfilt, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul, F.decodeKraus_eq_submatrix z s_meas,
        Matrix.submatrix_apply, id_eq]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single s_meas]
        · simp
        · intro t' _ ht'; simp [Ne.symm ht']
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · intro x _ hx
        exact Finset.sum_eq_zero fun t' _ => by simp [Ne.symm hx]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    refine ⟨fun s_out s_in =>
      if s_in = s_meas then c s_out * (if (F.dec s_meas).weight ≤ r then 1 else 0) else 0,
      fun s_out => ?_⟩
    rw [Finset.sum_eq_single s_meas]
    · simp only [↓reduceIte, Matrix.one_mul]
      calc F.decodeKraus z s_out * (Pauli.toMatrix E_out * idealECBranch F z s_meas) *
              (S.errorSpace r).projMatrix
          = (F.decodeKraus z s_out * Pauli.toMatrix E_out * F.encoderMatrix z) *
              (F.decodeKraus z s_meas * (S.errorSpace r).projMatrix) := by
              rw [idealECBranch]; simp only [Matrix.mul_assoc]
        _ = (c s_out • (1 : Matrix (lam → F2) (lam → F2) ℂ)) *
              ((if (F.dec s_meas).weight ≤ r then (1 : ℂ) else 0) • F.decodeKraus z s_meas) := by
              rw [hc s_out, hDkPr]
        _ = (c s_out * (if (F.dec s_meas).weight ≤ r then (1 : ℂ) else 0)) •
              F.decodeKraus z s_meas := by
              rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    · intro s_in _ hne; simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- **Transversal 1-block gate fault tolerance (Gottesman, Definition 10.10 & Section 12.1)**:
any single-block transversal unitary `U = FT.transversal1 u` inducing logical gate `U_L` on
`S.codeSpace`, followed by any `s`-qubit fault `E_fault ∈ ManyBody.weightAtMostOperators _ s`,
satisfies `Gadget.IsGa`
(both gate propagation AND ideal-decoder correctness) on any code of distance `≥ 2 t + 1` with a
minimum-weight frame. This applies equally to transversal Clifford and non-Clifford gates. -/
theorem siteErrors_mul_transversal1_isGa {S : StabCode ι} {F : S.Frame lam κ}
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t s : ℕ} (hd : S.DistGE (2 * t + 1))
    {u : ι → Matrix F2 F2 ℂ} (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : FT.transversal1 u * F.encoderMatrix z = F.encoderMatrix z * U_L)
    {E_fault : Matrix (ι → F2) (ι → F2) ℂ} (hE : E_fault ∈
      ManyBody.weightAtMostOperators (fun _ : ι => F2) s) :
    IsGa F z t U_L (E_fault * FT.transversal1 u) s := by
  have hcode : ∀ φ ∈ S.codeSpace, FT.transversal1 u *ᵥ φ ∈ S.codeSpace := by
    intro φ hφ
    rw [← F.range_encoderMatrix z] at hφ ⊢
    rcases hφ with ⟨v, rfl⟩
    refine ⟨U_L *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hU]
  have hUunit : (FT.transversal1 u)ᴴ * FT.transversal1 u = 1 :=
    Unitary.star_mul_self_of_mem (FT.transversal1_mem_unitaryGroup hu)
  refine ⟨fun r _ => (transversal1_mapsErrorSpace hu hcode r).comp (mapsErrorSpace_siteErrors hE),
    fun r hrs => ?_⟩
  rw [idealDecodeCorrect_iff_starCorrect, mem_starCorrect]
  have hB : ∀ s_in : κ → F2, (F.dec s_in).weight ≤ r →
      E_fault * (FT.transversal1 u * Pauli.toMatrix (F.dec s_in) * (FT.transversal1 u)ᴴ) ∈
        ManyBody.weightAtMostOperators (fun _ : ι => F2) t := fun s_in hs => by
    have hconj : FT.transversal1 u * Pauli.toMatrix (F.dec s_in) * (FT.transversal1 u)ᴴ ∈
        ManyBody.weightAtMostOperators (fun _ : ι => F2) r :=
      FT.conj_transversal1_mem_siteErrors hu (Pauli.toMatrix_mem_siteErrors hs)
    exact ManyBody.weightAtMostOperators_mono (by omega : s + r ≤ t)
        (ManyBody.mul_mem_weightAtMostOperators hE hconj)
  have hex : ∀ (s_out s_in : κ → F2), ∃ c : ℂ,
      (F.dec s_in).weight ≤ r →
        F.decodeKraus z s_out *
          (E_fault * (FT.transversal1 u * Pauli.toMatrix (F.dec s_in) * (FT.transversal1 u)ᴴ)) *
          F.encoderMatrix z = c • 1 := fun s_out s_in => by
    by_cases hs : (F.dec s_in).weight ≤ r
    · obtain ⟨c, hc⟩ :=
        exists_scalar_decodeKraus_mul_of_mem_siteErrors z hMin hd (hB s_in hs) s_out
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose c hc using hex
  let A : Matrix (κ → F2) (κ → F2) ℂ :=
    Matrix.of fun s_out s_in => if (F.dec s_in).weight ≤ r then c s_out s_in else 0
  refine ⟨A, ?_⟩
  rw [F.syndromeFilter_eq_of_isMinWeight hMin r]
  ext ⟨y, s_out⟩ ⟨x, s_in⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single s_in]
    · simp only [↓reduceIte, one_mul, A, Matrix.of_apply]
      by_cases hs : (F.dec s_in).weight ≤ r
      · simp only [hs, ↓reduceIte, mul_one]
        have hcol : ((F.embed z)ᴴ * (E_fault * FT.transversal1 u) * F.embed z)
            (y, s_out) (x, s_in) =
            (F.decodeKraus z s_out * (E_fault * FT.transversal1 u) *
              Pauli.toMatrix (F.dec s_in) * F.encoderMatrix z) y x := by
          calc ((F.embed z)ᴴ * (E_fault * FT.transversal1 u) * F.embed z) (y, s_out) (x, s_in)
              = ∑ d, ((F.embed z)ᴴ * (E_fault * FT.transversal1 u)) (y, s_out) d *
                  F.embed z d (x, s_in) := by rw [Matrix.mul_apply]
            _ = ∑ d, (F.decodeKraus z s_out * (E_fault * FT.transversal1 u)) y d *
                  (Pauli.toMatrix (F.dec s_in) * F.encoderMatrix z) d x := by
                  have hsub : (F.embed z).submatrix id (fun x : lam → F2 => (x, s_in)) =
                      Pauli.toMatrix (F.dec s_in) * F.encoderMatrix z := by
                    ext c x
                    rfl
                  refine Finset.sum_congr rfl fun d _ => congrArg₂ (· * ·) ?_
                    (congrFun (congrFun hsub d) x)
                  rw [Matrix.mul_apply, Matrix.mul_apply]
                  refine Finset.sum_congr rfl fun e _ => ?_
                  rw [F.decodeKraus_eq_submatrix z s_out, Matrix.submatrix_apply, id_eq]
            _ = (F.decodeKraus z s_out * (E_fault * FT.transversal1 u) *
                  Pauli.toMatrix (F.dec s_in) * F.encoderMatrix z) y x := by
                  rw [← Matrix.mul_apply, ← Matrix.mul_assoc]
        have hrew : F.decodeKraus z s_out * (E_fault * FT.transversal1 u) *
              Pauli.toMatrix (F.dec s_in) * F.encoderMatrix z =
            c s_out s_in • U_L := by
          calc F.decodeKraus z s_out * (E_fault * FT.transversal1 u) *
                Pauli.toMatrix (F.dec s_in) * F.encoderMatrix z
              = F.decodeKraus z s_out *
                  (E_fault *
                    (FT.transversal1 u * Pauli.toMatrix (F.dec s_in) * (FT.transversal1 u)ᴴ)) *
                  (FT.transversal1 u * F.encoderMatrix z) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (FT.transversal1 u)ᴴ (FT.transversal1 u), hUunit,
                    Matrix.one_mul]
            _ = (F.decodeKraus z s_out *
                  (E_fault *
                    (FT.transversal1 u * Pauli.toMatrix (F.dec s_in) * (FT.transversal1 u)ᴴ)) *
                  F.encoderMatrix z) * U_L := by
                  rw [hU]; simp only [Matrix.mul_assoc]
            _ = c s_out s_in • U_L := by
                  rw [hc s_out s_in hs, Matrix.smul_mul, Matrix.one_mul]
        rw [hcol, hrew, Matrix.smul_apply, smul_eq_mul, mul_comm]
      · simp [hs]
    · intro t' _ ht'; simp [ht']
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun t' _ => by simp [hx']
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- A single-block transversal unitary inducing `U_L` followed by a Pauli fault `E_fault` of weight
at most `s` satisfies `Gadget.IsGa`. -/
theorem toMatrix_mul_transversal1_isGa {S : StabCode ι} {F : S.Frame lam κ}
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t s : ℕ} (hd : S.DistGE (2 * t + 1))
    {u : ι → Matrix F2 F2 ℂ} (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : FT.transversal1 u * F.encoderMatrix z = F.encoderMatrix z * U_L)
    {E_fault : Pauli ι} (hE : E_fault.weight ≤ s) :
    IsGa F z t U_L (Pauli.toMatrix E_fault * FT.transversal1 u) s :=
  siteErrors_mul_transversal1_isGa z hMin hd hu hU (Pauli.toMatrix_mem_siteErrors hE)

/-- Fault-free single-block transversal unitary satisfies `Gadget.IsGa` with `0` faults. -/
theorem transversal1_isGa {S : StabCode ι} {F : S.Frame lam κ} (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {u : ι → Matrix F2 F2 ℂ} (hu : ∀ i, u i ∈ Matrix.unitaryGroup F2 ℂ)
    {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : FT.transversal1 u * F.encoderMatrix z = F.encoderMatrix z * U_L) :
    IsGa F z t U_L (FT.transversal1 u) 0 := by
  have h := toMatrix_mul_transversal1_isGa (s := 0) z hMin hd hu hU (E_fault := 1) (by simp)
  simpa using h

/-- **Extended-rectangle (`exRec`) error-space propagation (Gottesman, Section 10.4, Lemma 10.1)**:
composing leading `EC₁`, gate gadget `Ga`, and trailing `EC₂` maps `S.errorSpace r` into
`S.errorSpace s₃`. -/
theorem exRec_mapsErrorSpace {S : StabCode ι} {r s₁ s₂ s₃ : ℕ}
    {op₁ op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₁ : MapsErrorSpace S r s₁ op₁) (h₂ : MapsErrorSpace S s₁ (s₁ + s₂) op₂)
    (h₃ : MapsErrorSpace S (s₁ + s₂) s₃ op₃) :
    MapsErrorSpace S r s₃ (op₃ * op₂ * op₁) :=
  h₁.comp (h₂.comp h₃)

/-- **Extended-rectangle (`exRec`) ideal-decoder correctness (Gottesman, Section 10.4,
Lemma 10.2)**: if `EC₁`, `Ga`, and `EC₂` each commute with the ideal decoder on their respective
filtered error spaces, then `op₃ * op₂ * op₁` implements `U_L` under the ideal decoder on
`S.errorSpace r`. -/
theorem exRec_idealDecodeCorrect {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} {r s₁ s₂ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op₁ op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ}
    (hp₁ : MapsErrorSpace S r s₁ op₁) (hc₁ : IdealDecodeCorrect F z r 1 op₁)
    (hp₂ : MapsErrorSpace S s₁ (s₁ + s₂) op₂) (hc₂ : IdealDecodeCorrect F z s₁ U_L op₂)
    (hc₃ : IdealDecodeCorrect F z (s₁ + s₂) 1 op₃) :
    IdealDecodeCorrect F z r U_L (op₃ * op₂ * op₁) := by
  have h12 : IdealDecodeCorrect F z r (U_L * 1) (op₂ * op₁) := hc₁.comp hp₁ hc₂
  rw [Matrix.mul_one] at h12
  have h123 : IdealDecodeCorrect F z r (1 * U_L) (op₃ * (op₂ * op₁)) :=
    h12.comp (hp₁.comp hp₂) hc₃
  rwa [Matrix.one_mul, ← Matrix.mul_assoc] at h123

/-- **Extended-rectangle (`exRec`) Composition Theorem (Gottesman, Section 10.4, Lemmas 10.1–2)**:
if `EC₁` has `s₁` faults, `Ga` has `s₂` faults, `EC₂` has `s₃` faults, `r + s₁ ≤ t`, and
`s₁ + s₂ + s₃ ≤ t`, then the extended rectangle `op₃ * op₂ * op₁` maps `S.errorSpace r` into
`S.errorSpace s₃` and implements `U_L` under the ideal decoder on `S.errorSpace r`. -/
theorem exRec_correct {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t r s₁ s₂ s₃ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op₁ op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₁ : IsEC F z t op₁ s₁) (h₂ : IsGa F z t U_L op₂ s₂) (h₃ : IsEC F z t op₃ s₃)
    (hr : r + s₁ ≤ t) (hs : s₁ + s₂ + s₃ ≤ t) :
    MapsErrorSpace S r s₃ (op₃ * op₂ * op₁) ∧ IdealDecodeCorrect F z r U_L (op₃ * op₂ * op₁) := by
  have h12 : s₁ + s₂ ≤ t := by omega
  have hp₁ := h₁.ecp r hr
  have hc₁ := h₁.eccp r hr
  have hp₂ := h₂.prop s₁ h12
  have hc₂ := h₂.correct s₁ h12
  have hp₃ := h₃.ecp (s₁ + s₂) hs
  have hc₃ := h₃.eccp (s₁ + s₂) hs
  exact ⟨exRec_mapsErrorSpace hp₁ hp₂ hp₃, exRec_idealDecodeCorrect hp₁ hc₁ hp₂ hc₂ hc₃⟩

/-- Extended-rectangle composition on a clean encoded input (`r = 0`), requiring only
`s₁ + s₂ + s₃ ≤ t`. -/
theorem exRec_correct_zero {S : StabCode ι} {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState}
    {t s₁ s₂ s₃ : ℕ} {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {op₁ op₂ op₃ : Matrix (ι → F2) (ι → F2) ℂ}
    (h₁ : IsEC F z t op₁ s₁) (h₂ : IsGa F z t U_L op₂ s₂) (h₃ : IsEC F z t op₃ s₃)
    (hs : s₁ + s₂ + s₃ ≤ t) :
    MapsErrorSpace S 0 s₃ (op₃ * op₂ * op₁) ∧ IdealDecodeCorrect F z 0 U_L (op₃ * op₂ * op₁) :=
  exRec_correct h₁ h₂ h₃ (by omega) hs

omit [DecidableEq ι] in
/-- Extended-rectangle composition at the `LocCircuit` level (`FTQCLean.FT.Location.Basic`):
sequentially composing location circuits for `EC₁`, `Ga`, and `EC₂` in decoded coordinates yields
a location circuit satisfying the combined `starPasses ⊓ starCorrect` specification whenever the
total number of faults across the extended rectangle is at most `t`. -/
theorem exRec_locCircuit_satisfies {S : StabCode ι} (F : S.Frame lam κ) {t r : ℕ}
    {U_L : Matrix (lam → F2) (lam → F2) ℂ}
    {Loc₁ Loc₂ Loc₃ : Type*}
    {Slot : (Loc₁ ⊕ Loc₂) ⊕ Loc₃ → Type*}
    [∀ l, AddCommMonoid (Slot l)] [∀ l, Module ℂ (Slot l)]
    (C₁ : LocCircuit ℂ (fun l : Loc₁ => Slot (.inl (.inl l)))
      (Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ))
    (C₂ : LocCircuit ℂ (fun l : Loc₂ => Slot (.inl (.inr l)))
      (Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ))
    (C₃ : LocCircuit ℂ (fun l : Loc₃ => Slot (.inr l))
      (Matrix ((lam → F2) × (κ → F2)) ((lam → F2) × (κ → F2)) ℂ))
    (hC₁ : C₁.Satisfies fun Φ₁ =>
      if r + Φ₁.card ≤ t then
        starPasses (Pauli.syndromeFilter F.gen r) (Pauli.syndromeFilter F.gen Φ₁.card) ⊓
          starCorrect (Pauli.syndromeFilter F.gen r) 1
      else ⊤)
    (hC₂ : ∀ s₁, C₂.Satisfies fun Φ₂ =>
      if s₁ + Φ₂.card ≤ t then
        starPasses (Pauli.syndromeFilter F.gen s₁)
          (Pauli.syndromeFilter F.gen (s₁ + Φ₂.card)) ⊓
          starCorrect (Pauli.syndromeFilter F.gen s₁) U_L
      else ⊤)
    (hC₃ : ∀ s₁₂, C₃.Satisfies fun Φ₃ =>
      if s₁₂ + Φ₃.card ≤ t then
        starPasses (Pauli.syndromeFilter F.gen s₁₂) (Pauli.syndromeFilter F.gen Φ₃.card) ⊓
          starCorrect (Pauli.syndromeFilter F.gen s₁₂) 1
      else ⊤) :
    (LocCircuit.comp (LinearMap.mul ℂ _) C₃
      (LocCircuit.comp (LinearMap.mul ℂ _) C₂ C₁)).Satisfies fun Φ =>
        if r + Φ.toLeft.toLeft.card ≤ t ∧ Φ.card ≤ t then
          starPasses (Pauli.syndromeFilter F.gen r) (Pauli.syndromeFilter F.gen Φ.toRight.card) ⊓
            starCorrect (Pauli.syndromeFilter F.gen r) U_L
        else ⊤ := by
  classical
  intro Φ N hN
  rw [LocCircuit.supported_comp_iff, LocCircuit.supported_comp_iff] at hN
  rcases hN with ⟨⟨hN₁, hN₂⟩, hN₃⟩
  dsimp only
  split_ifs with hcond
  · rcases hcond with ⟨hr, hcard⟩
    have hsum12 : Φ.toLeft.toLeft.card + Φ.toLeft.toRight.card = Φ.toLeft.card :=
      Finset.card_toLeft_add_card_toRight
    have hsum : Φ.toLeft.card + Φ.toRight.card = Φ.card :=
      Finset.card_toLeft_add_card_toRight
    have hs12 : Φ.toLeft.toLeft.card + Φ.toLeft.toRight.card ≤ t := by omega
    have hs123 : (Φ.toLeft.toLeft.card + Φ.toLeft.toRight.card) + Φ.toRight.card ≤ t := by omega
    have h1 := hC₁ Φ.toLeft.toLeft _ hN₁
    dsimp only at h1
    rw [ite_eq_left hr] at h1
    have h2 := hC₂ Φ.toLeft.toLeft.card Φ.toLeft.toRight _ hN₂
    dsimp only at h2
    rw [ite_eq_left hs12] at h2
    have h3 := hC₃ (Φ.toLeft.toLeft.card + Φ.toLeft.toRight.card) Φ.toRight _ hN₃
    dsimp only at h3
    rw [ite_eq_left hs123] at h3
    simp only [LocCircuit.comp_eval, LinearMap.mul_apply']
    have hp12 := mul_mem_starPasses h1.1 h2.1
    have hp123 := mul_mem_starPasses hp12 h3.1
    have hc12 := mul_mem_starCorrect h1.2 h1.1 h2.2
    rw [Matrix.mul_one] at hc12
    have hc123 := mul_mem_starCorrect hc12 hp12 h3.2
    rw [Matrix.one_mul] at hc123
    exact ⟨hp123, hc123⟩
  · trivial

end IdealDecoder

end FilterAndDecoder

/-! ### Part 2: Steane fault-tolerant error correction for arbitrary CSS codes -/

section SteaneEC

variable {ι : Type*} [Fintype ι]

/-- Tensor product of two Pauli operators on two blocks `Bool × ι` (`false` = data block,
`true` = ancilla block), as a group homomorphism `Pauli ι × Pauli ι →* Pauli (Bool × ι)`. -/
def twoBlockPauli : Pauli ι × Pauli ι →* Pauli (Bool × ι) where
  toFun pq :=
    ⟨fun p => if p.1 then pq.2.x p.2 else pq.1.x p.2,
     fun p => if p.1 then pq.2.z p.2 else pq.1.z p.2,
     pq.1.phase + pq.2.phase⟩
  map_one' := by
    ext ⟨b, i⟩
    · cases b <;> rfl
    · cases b <;> rfl
    · simp
  map_mul' pq rs := by
    ext ⟨b, i⟩
    · cases b <;> rfl
    · cases b <;> rfl
    · change (pq.1.phase + rs.1.phase + F2.toPhase (pq.1.z ⬝ᵥ rs.1.x)) +
          (pq.2.phase + rs.2.phase + F2.toPhase (pq.2.z ⬝ᵥ rs.2.x)) =
        (pq.1.phase + pq.2.phase) + (rs.1.phase + rs.2.phase) +
          F2.toPhase ((fun p : Bool × ι => if p.1 then pq.2.z p.2 else pq.1.z p.2) ⬝ᵥ
            (fun p : Bool × ι => if p.1 then rs.2.x p.2 else rs.1.x p.2))
      have hdot :
          (fun p : Bool × ι => if p.1 then pq.2.z p.2 else pq.1.z p.2) ⬝ᵥ
            (fun p : Bool × ι => if p.1 then rs.2.x p.2 else rs.1.x p.2) =
          pq.2.z ⬝ᵥ rs.2.x + pq.1.z ⬝ᵥ rs.1.x := by
        simp [dotProduct, Fintype.sum_prod_type]
      rw [hdot, map_add]
      abel

@[simp] theorem twoBlockPauli_x (P Q : Pauli ι) (b : Bool) (i : ι) :
    (twoBlockPauli (P, Q)).x (b, i) = if b then Q.x i else P.x i := rfl

@[simp] theorem twoBlockPauli_z (P Q : Pauli ι) (b : Bool) (i : ι) :
    (twoBlockPauli (P, Q)).z (b, i) = if b then Q.z i else P.z i := rfl

@[simp] theorem twoBlockPauli_phase (P Q : Pauli ι) :
    (twoBlockPauli (P, Q)).phase = P.phase + Q.phase := rfl

/-- The action of `twoBlockPauli (E_d, E_a)` on a two-block product state factors blockwise. -/
theorem toMatrix_twoBlockPauli_mulVec_tensorBlock [DecidableEq ι] (E_d E_a : Pauli ι)
    (ψ φ : (ι → F2) → ℂ) :
    Pauli.toMatrix (twoBlockPauli (E_d, E_a)) *ᵥ GateTeleportation.tensorBlock ψ φ =
      GateTeleportation.tensorBlock (Pauli.toMatrix E_d *ᵥ ψ) (Pauli.toMatrix E_a *ᵥ φ) := by
  let e : (Bool × ι → F2) ≃ (ι → F2) × (ι → F2) :=
    { toFun := fun s => (fun i => s (false, i), fun i => s (true, i))
      invFun := fun p q => if q.1 then p.2 q.2 else p.1 q.2
      left_inv := fun s => by ext ⟨b, i⟩; cases b <;> rfl
      right_inv := fun _ => by ext <;> rfl }
  ext t
  simp only [Matrix.mulVec, dotProduct, GateTeleportation.tensorBlock]
  have hL :
      (∑ s : Bool × ι → F2,
        Pauli.toMatrix (twoBlockPauli (E_d, E_a)) t s *
          (ψ (fun i => s (false, i)) * φ (fun i => s (true, i)))) =
      ∑ p : (ι → F2) × (ι → F2),
        (Pauli.toMatrix E_d (fun i => t (false, i)) p.1 * ψ p.1) *
          (Pauli.toMatrix E_a (fun i => t (true, i)) p.2 * φ p.2) := by
    refine Fintype.sum_equiv e _ _ fun s => ?_
    rw [Pauli.toMatrix_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
    have hcond : t = s + (twoBlockPauli (E_d, E_a)).x ↔
        (fun i => t (false, i)) = (fun i => s (false, i)) + E_d.x ∧
          (fun i => t (true, i)) = (fun i => s (true, i)) + E_a.x := by
      constructor
      · intro h
        exact ⟨funext fun i => by simpa using congrFun h (false, i),
          funext fun i => by simpa using congrFun h (true, i)⟩
      · rintro ⟨hf, ht⟩
        ext ⟨b, i⟩
        cases b
        · simpa using congrFun hf i
        · simpa using congrFun ht i
    have hdot : (twoBlockPauli (E_d, E_a)).z ⬝ᵥ s =
        E_d.z ⬝ᵥ (fun i => s (false, i)) + E_a.z ⬝ᵥ (fun i => s (true, i)) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, twoBlockPauli_z,
        ↓reduceIte, Bool.false_eq_true]
      rw [add_comm]
    have hphase : Complex.I ^ (E_d.phase + E_a.phase).val =
        Complex.I ^ E_d.phase.val * Complex.I ^ E_a.phase.val := by
      rw [← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply,
        AddChar.map_add_eq_mul]
    have hsign : (-1 : ℂ) ^ (E_d.z ⬝ᵥ (fun i => s (false, i)) +
        E_a.z ⬝ᵥ (fun i => s (true, i))).val =
        (-1 : ℂ) ^ (E_d.z ⬝ᵥ (fun i => s (false, i))).val *
          (-1 : ℂ) ^ (E_a.z ⬝ᵥ (fun i => s (true, i))).val := by
      rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
        map_add, AddChar.map_add_eq_mul]
    simp only [hcond, twoBlockPauli_phase, hdot]
    by_cases h1 : (fun i => t (false, i)) = (fun i => s (false, i)) + E_d.x <;>
      by_cases h2 : (fun i => t (true, i)) = (fun i => s (true, i)) + E_a.x
    · simp only [h1, h2, and_self, ↓reduceIte, hphase, hsign, e, Equiv.coe_fn_mk]
      ring
    · simp [h1, h2, e]
    · simp [h1, h2, e]
    · simp [h1, h2, e]
  rw [hL, Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]

/-- The maximal CSS stabilizer for the Steane EC `|+̄⟩_C` ancilla state: `X`-stabilizers
`C.C_Z.dual` and `Z`-stabilizers `C.C_Z` (Gottesman, Section 11.2, p. 188). -/
def steanePlusCSS (C : CSSCode ι) : CSSCode ι where
  C_X := C.C_Z.dual
  C_Z := C.C_Z
  orth := le_rfl

/-- Every stabilizer of `C` also stabilizes the Steane `|+̄⟩_C` ancilla state. -/
theorem toStabCode_le_steanePlusCSS (C : CSSCode ι) :
    C.toStabCode ≤ (steanePlusCSS C).toStabCode :=
  fun _ hP => ⟨C.orth hP.1, hP.2.1, hP.2.2⟩

/-- The Steane `|+̄⟩_C` ancilla stabilizer has full rank `n`. -/
theorem rank_steanePlusCSS (C : CSSCode ι) :
    (steanePlusCSS C).toStabCode.rank = Fintype.card ι := by
  rw [CSSCode.rank_toStabCode, steanePlusCSS, LinearCode.finrank_dual_add_finrank]

/-- The Steane `|+̄⟩_C` ancilla stabilizer encodes `0` logical qubits (it is a stabilizer state). -/
theorem numLogical_steanePlusCSS (C : CSSCode ι) :
    (steanePlusCSS C).toStabCode.numLogical = 0 := by
  have h := (steanePlusCSS C).toStabCode.rank_add_numLogical
  rw [rank_steanePlusCSS] at h
  omega

/-- The code space of `steanePlusCSS C` is one-dimensional. -/
theorem finrank_codeSpace_steanePlusCSS [DecidableEq ι] (C : CSSCode ι) :
    Module.finrank ℂ (steanePlusCSS C).toStabCode.codeSpace = 1 :=
  (steanePlusCSS C).toStabCode.finrank_codeSpace_eq_one_iff.2 (numLogical_steanePlusCSS C)

/-- The unnormalized Steane EC ancilla state `|+̄⟩_C = ∑_{y ∈ C_Z^⊥} |y⟩`
(Gottesman, Section 11.2, p. 188). -/
noncomputable def steanePlusState [DecidableEq ι] (C : CSSCode ι) : (ι → F2) → ℂ :=
  (steanePlusCSS C).cosetState 0

theorem steanePlusState_apply [DecidableEq ι] (C : CSSCode ι) (y : ι → F2) :
    steanePlusState C y = @ite _ (y ∈ C.C_Z.dual) (Classical.dec _) 1 0 := by
  classical
  simp [steanePlusState, CSSCode.cosetState, steanePlusCSS]

/-- `|+̄⟩_C` lies in the code space of `steanePlusCSS C`. -/
theorem steanePlusState_mem_plusCodeSpace [DecidableEq ι] (C : CSSCode ι) :
    steanePlusState C ∈ (steanePlusCSS C).toStabCode.codeSpace :=
  CSSCode.cosetState_mem_codeSpace (C := steanePlusCSS C) (steanePlusCSS C).C_Z.dual.zero_mem

/-- `|+̄⟩_C` lies in the code space of `C`. -/
theorem steanePlusState_mem_codeSpace [DecidableEq ι] (C : CSSCode ι) :
    steanePlusState C ∈ C.toStabCode.codeSpace :=
  StabCode.codeSpace_anti (toStabCode_le_steanePlusCSS C) (steanePlusState_mem_plusCodeSpace C)

/-- **Steane EC `X`-error propagation (Gottesman, Section 11.2, pp. 188–189)**:
conjugating data error `X^{e_x} Z^{e_z}` and ancilla error `X^{a_x} Z^{a_z}` by transversal CNOT
(`data → anc`) copies `e_x` onto the ancilla `X` part and `a_z` onto the data `Z` part. -/
theorem steaneEC_X_propagation [DecidableEq ι] (e_x e_z a_x a_z : ι → F2) :
    PauliAut.transversalCNOT ι
        (twoBlockPauli (Pauli.ofX e_x * Pauli.ofZ e_z, Pauli.ofX a_x * Pauli.ofZ a_z)) =
      twoBlockPauli
        (Pauli.ofX e_x * Pauli.ofZ (e_z + a_z), Pauli.ofX (a_x + e_x) * Pauli.ofZ a_z) := by
  ext ⟨b, i⟩
  · cases b <;> simp [Pauli.transversalCNOTFun]
  · cases b <;> simp [Pauli.transversalCNOTFun]
  · simp [Pauli.transversalCNOTFun]

/-- Helper: every codeword of a CSS code `C` is supported on `C.C_Z.dual`. -/
private theorem cssCode_codeSpace_support [DecidableEq ι] {C : CSSCode ι}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.codeSpace) {y : ι → F2}
    (hy : y ∉ C.C_Z.dual) : ψ y = 0 := by
  rw [LinearCode.mem_dual] at hy
  push Not at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have hfix := congrFun (hψ (Pauli.ofZ z) (CSSCode.ofZ_mem_toStabCode hz)) y
  simp only [Matrix.mulVec, dotProduct] at hfix
  rw [Finset.sum_eq_single y] at hfix
  · rw [Pauli.toMatrix_apply, GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, add_zero,
      ite_eq_left rfl, show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul,
      F2.eq_one_of_ne_zero hzy, show (1 : F2).val = 1 from rfl, pow_one, neg_one_mul] at hfix
    exact CharZero.neg_eq_self_iff.1 hfix
  · intro s _ hs
    rw [Pauli.toMatrix_apply, GenPauli.ofZ_x, add_zero, ite_eq_right hs.symm, zero_mul]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Transversal CNOT (`data → anc`) acts as the identity on `ψ ⊗ |+̄⟩_C` for every CSS codeword
`ψ ∈ C.toStabCode.codeSpace`. -/
theorem transversalCNOT_mulVec_tensorBlock_steanePlusState [DecidableEq ι] {C : CSSCode ι}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.codeSpace) :
    Clifford.transversalCNOT ι *ᵥ GateTeleportation.tensorBlock ψ (steanePlusState C) =
      GateTeleportation.tensorBlock ψ (steanePlusState C) := by
  classical
  ext t
  have hmul : (Clifford.transversalCNOT ι *ᵥ
      GateTeleportation.tensorBlock ψ (steanePlusState C)) t =
      GateTeleportation.tensorBlock ψ (steanePlusState C)
        (fun p => if p.1 then t (true, p.2) + t (false, p.2) else t (false, p.2)) := by
    let u : Bool × ι → F2 :=
      fun p => if p.1 then t (true, p.2) + t (false, p.2) else t (false, p.2)
    have hu_eq : ∀ s : Bool × ι → F2,
        t = (fun p => if p.1 then s (true, p.2) + s (false, p.2) else s (false, p.2)) ↔ s = u := by
      intro s
      constructor
      · intro h
        ext ⟨b, i⟩
        cases b
        · simpa [u] using (congrFun h (false, i)).symm
        · have hf := congrFun h (false, i)
          have ht := congrFun h (true, i)
          simp only [↓reduceIte, Bool.false_eq_true] at hf ht
          simp only [u, ↓reduceIte, ht, hf, add_assoc, F2.add_self, add_zero]
      · intro h
        subst h
        ext ⟨b, i⟩
        cases b <;> simp [u, add_assoc, F2.add_self]
    simp only [Matrix.mulVec, dotProduct, Clifford.transversalCNOT, Matrix.of_apply, hu_eq,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hmul, GateTeleportation.tensorBlock, GateTeleportation.tensorBlock]
  simp only [Bool.false_eq_true, ↓reduceIte, steanePlusState, CSSCode.cosetState, steanePlusCSS,
    sub_zero]
  by_cases hd : (fun i => t (false, i)) ∈ C.C_Z.dual
  · have hiff : (fun i => t (true, i) + t (false, i)) ∈ C.C_Z.dual ↔
        (fun i => t (true, i)) ∈ C.C_Z.dual := by
      change (fun i => t (true, i)) + (fun i => t (false, i)) ∈ C.C_Z.dual ↔ _
      constructor
      · intro hsum
        have heq : (fun i => t (true, i)) =
            ((fun i => t (true, i)) + (fun i => t (false, i))) - (fun i => t (false, i)) := by
          abel
        rw [heq]
        exact C.C_Z.dual.sub_mem hsum hd
      · intro ht
        exact C.C_Z.dual.add_mem ht hd
    simp [hiff]
  · rw [cssCode_codeSpace_support hψ hd, zero_mul, zero_mul]

/-- **Exact post-measurement state of Steane `X`-error extraction (Gottesman, Section 11.2)**:
for any codeword `ψ ∈ C.toStabCode.codeSpace`, data error `X^{e_x} Z^{e_z}`, ancilla error
`X^{a_x} Z^{a_z}`, and ancilla `Z`-measurement outcome `m`, the post-measurement state is nonzero
only if `m + e_x + a_x ∈ C.C_Z.dual`, and leaves data error `X^{e_x} Z^{e_z + a_z}`. -/
theorem steaneEC_X_outcome_mem [DecidableEq ι] {C : CSSCode ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) (e_x e_z a_x a_z m : ι → F2) :
    GateTeleportation.ancProj m *ᵥ
        (Clifford.transversalCNOT ι *ᵥ
          GateTeleportation.tensorBlock
            (Pauli.toMatrix (Pauli.ofX e_x * Pauli.ofZ e_z) *ᵥ ψ)
            (Pauli.toMatrix (Pauli.ofX a_x * Pauli.ofZ a_z) *ᵥ steanePlusState C)) =
      @ite _ (m + e_x + a_x ∈ C.C_Z.dual) (Classical.dec _)
        (((-1 : ℂ) ^ (a_z ⬝ᵥ (m + e_x + a_x)).val) •
          GateTeleportation.tensorBlock
            (Pauli.toMatrix (Pauli.ofX e_x * Pauli.ofZ (e_z + a_z)) *ᵥ ψ)
            (Pi.single m 1))
        0 := by
  classical
  rw [← toMatrix_twoBlockPauli_mulVec_tensorBlock,
    Matrix.mulVec_mulVec _ (Clifford.transversalCNOT ι),
    Clifford.transversalCNOT_mul_toMatrix, steaneEC_X_propagation,
    ← Matrix.mulVec_mulVec _ (Pauli.toMatrix _),
    transversalCNOT_mulVec_tensorBlock_steanePlusState hψ,
    toMatrix_twoBlockPauli_mulVec_tensorBlock, GateTeleportation.ancProj_eq_diagonal]
  have hanc : (Pauli.toMatrix (Pauli.ofX (a_x + e_x) * Pauli.ofZ a_z) *ᵥ steanePlusState C) m =
      if m + e_x + a_x ∈ C.C_Z.dual then (-1 : ℂ) ^ (a_z ⬝ᵥ (m + e_x + a_x)).val else 0 := by
    simp only [Matrix.mulVec, dotProduct]
    have hiff : ∀ s : ι → F2, m = s + (a_x + e_x) ↔ s = m + e_x + a_x := by
      intro s
      constructor
      · intro h
        rw [h]
        ext i; simp only [Pi.add_apply]
        have : ∀ a b c : F2, a + (b + c) + c + b = a := by decide
        exact (this _ _ _).symm
      · intro h
        rw [h]
        ext i; simp only [Pi.add_apply]
        have : ∀ a b c : F2, a = a + b + c + (c + b) := by decide
        exact this _ _ _
    simp only [Pauli.toMatrix_apply, GenPauli.mul_x, GenPauli.mul_z, GenPauli.mul_phase,
      GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, GenPauli.ofZ_x, GenPauli.ofZ_z,
      GenPauli.ofZ_phase, add_zero, zero_add, zero_dotProduct, F2.toPhase_zero,
      show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul, hiff, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, steanePlusState, CSSCode.cosetState,
      steanePlusCSS, sub_zero]
    split_ifs <;> simp [dotProduct, mul_add, Finset.sum_add_distrib]
  ext t
  rw [Matrix.mulVec_diagonal]
  by_cases hm : (fun i => t (true, i)) = m
  · simp only [hm, ↓reduceIte, one_mul, GateTeleportation.tensorBlock, hanc]
    split_ifs with hmem
    · simp only [Pi.smul_apply, smul_eq_mul, GateTeleportation.tensorBlock, hm, Pi.single_eq_same,
        mul_one]
      ring
    · simp
  · simp only [hm, ↓reduceIte, zero_mul]
    split_ifs <;> simp [GateTeleportation.tensorBlock, Pi.single_eq_of_ne hm]

/-- **Steane EC exact `X`-error syndrome extraction (Gottesman, Section 11.2, p. 189)**:
whenever the ancilla `Z`-measurement returns `m = y + e_x + a_x` with `y ∈ C.C_Z.dual`, computing
the classical `Z`-check parity `z ⬝ᵥ m` cancels `y` and yields `z ⬝ᵥ (e_x + a_x)` for every
`z ∈ C.C_Z`. -/
theorem steaneEC_X_syndrome_extraction {C : CSSCode ι} {e_x a_x y m : ι → F2}
    (hy : y ∈ C.C_Z.dual) (hm : m = y + e_x + a_x) {z : ι → F2} (hz : z ∈ C.C_Z) :
    z ⬝ᵥ m = z ⬝ᵥ (e_x + a_x) := by
  have hzy : z ⬝ᵥ y = 0 := LinearCode.mem_dual.1 hy z hz
  rw [hm, add_assoc, dotProduct_add, hzy, zero_add]

/-- Every ancilla `Z`-measurement outcome `m` occurring with nonzero amplitude in Steane `X`-error
extraction decomposes as `m = y + e_x + a_x` with `y ∈ C.C_Z.dual`, hence yields the exact
`X`-error syndrome `z ⬝ᵥ (e_x + a_x)` for every `z ∈ C.C_Z`. -/
theorem steaneEC_X_syndrome_of_nonzero [DecidableEq ι] {C : CSSCode ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) {e_x e_z a_x a_z m : ι → F2}
    (hne : GateTeleportation.ancProj m *ᵥ
      (Clifford.transversalCNOT ι *ᵥ
        GateTeleportation.tensorBlock
          (Pauli.toMatrix (Pauli.ofX e_x * Pauli.ofZ e_z) *ᵥ ψ)
          (Pauli.toMatrix (Pauli.ofX a_x * Pauli.ofZ a_z) *ᵥ steanePlusState C)) ≠ 0) :
    (∃ y ∈ C.C_Z.dual, m = y + e_x + a_x) ∧ ∀ z ∈ C.C_Z, z ⬝ᵥ m = z ⬝ᵥ (e_x + a_x) := by
  classical
  rw [steaneEC_X_outcome_mem hψ] at hne
  have hmem : m + e_x + a_x ∈ C.C_Z.dual := by
    by_contra h
    exact hne (ite_eq_right fun h' => absurd h' h)
  have hm : m = (m + e_x + a_x) + e_x + a_x := by
    ext i; simp only [Pi.add_apply]
    have : ∀ a b c : F2, a = a + b + c + b + c := by decide
    exact this _ _ _
  exact ⟨⟨m + e_x + a_x, hmem, hm⟩, fun z hz => steaneEC_X_syndrome_extraction hmem hm hz⟩

/-- **Fault tolerance of Steane `X`-error extraction**: an ancilla `Z`-error `a_z` of Hamming weight
at most `s` adds at most weight `s` error to the data block, and any ancilla `X`-error adds zero
error to the data block. -/
theorem steaneEC_X_fault_tolerance (e_x e_z a_z : ι → F2) {s : ℕ}
    (ha : hammingNorm a_z ≤ s) :
    (Pauli.ofZ a_z : Pauli ι).weight ≤ s ∧
      (Pauli.ofX e_x * Pauli.ofZ (e_z + a_z) : Pauli ι).weight ≤
        (Pauli.ofX e_x * Pauli.ofZ e_z : Pauli ι).weight + s := by
  classical
  have hwz : (Pauli.ofZ a_z : Pauli ι).weight = hammingNorm a_z := by
    rw [GenPauli.weight_def, GenPauli.toSymp_ofZ, Symp.weight, Symp.support_mk, hammingNorm]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  have hfac : (Pauli.ofX e_x * Pauli.ofZ (e_z + a_z) : Pauli ι) =
      (Pauli.ofX e_x * Pauli.ofZ e_z) * Pauli.ofZ a_z := by
    rw [mul_assoc, ← GenPauli.ofZ_add]
  refine ⟨hwz ▸ ha, ?_⟩
  rw [hfac]
  exact (GenPauli.weight_mul_le _ _).trans (Nat.add_le_add_left (hwz ▸ ha) _)

/-! #### Steane `Z`-error (`X`-syndrome) extraction -/

/-- Reversed transversal CNOT action on Pauli operators (`true` = ancilla control, `false` = data
target): `x_false ↦ x_false + x_true` and `z_true ↦ z_true + z_false`. -/
def transversalCNOTRevFun (P : Pauli (Bool × ι)) : Pauli (Bool × ι) :=
  ⟨fun p => if p.1 then P.x (true, p.2) else P.x (false, p.2) + P.x (true, p.2),
   fun p => if p.1 then P.z (true, p.2) + P.z (false, p.2) else P.z (false, p.2),
   P.phase⟩

omit [Fintype ι] in
private theorem transversalCNOTRevFun_invol (P : Pauli (Bool × ι)) :
    transversalCNOTRevFun (transversalCNOTRevFun P) = P := by
  ext ⟨b, i⟩
  · cases b <;> simp [transversalCNOTRevFun, add_assoc, CharTwo.add_self_eq_zero]
  · cases b <;> simp [transversalCNOTRevFun, add_assoc, CharTwo.add_self_eq_zero]
  · rfl

omit [Fintype ι] in
private theorem transversalCNOTRevFun_scalar (k : ZMod 4) :
    transversalCNOTRevFun (Pauli.scalar k : Pauli (Bool × ι)) = Pauli.scalar k := by
  ext ⟨b, i⟩
  · cases b <;> simp [transversalCNOTRevFun]
  · cases b <;> simp [transversalCNOTRevFun]
  · rfl

private theorem transversalCNOTRevFun_mul (P Q : Pauli (Bool × ι)) :
    transversalCNOTRevFun (P * Q) = transversalCNOTRevFun P * transversalCNOTRevFun Q := by
  ext ⟨b, i⟩
  · cases b
    · simp only [transversalCNOTRevFun, GenPauli.mul_x, Pi.add_apply, Bool.false_eq_true,
        ↓reduceIte]
      ring
    · simp [transversalCNOTRevFun]
  · cases b
    · simp [transversalCNOTRevFun]
    · simp only [transversalCNOTRevFun, GenPauli.mul_z, Pi.add_apply, ↓reduceIte]
      ring
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase +
        F2.toPhase ((transversalCNOTRevFun P).z ⬝ᵥ (transversalCNOTRevFun Q).x)
    congr 2
    rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transversalCNOTRevFun, ↓reduceIte, Bool.false_eq_true]
    generalize P.z (true, i) = a
    generalize P.z (false, i) = b
    generalize Q.x (true, i) = c
    generalize Q.x (false, i) = d
    revert a b c d
    decide

/-- Reversed transversal CNOT (`anc → data`) as a Pauli automorphism on `Bool × ι`. -/
def transversalCNOTRevAut (ι : Type*) [Fintype ι] : PauliAut (Bool × ι) :=
  PauliAut.mk
    { toFun := transversalCNOTRevFun
      invFun := transversalCNOTRevFun
      left_inv := transversalCNOTRevFun_invol
      right_inv := transversalCNOTRevFun_invol
      map_mul' := transversalCNOTRevFun_mul }
    transversalCNOTRevFun_scalar

private def tcnotRevMap (s : Bool × ι → F2) : Bool × ι → F2 :=
  fun p => if p.1 then s (true, p.2) else s (false, p.2) + s (true, p.2)

omit [Fintype ι] in
private theorem tcnotRevMap_invol (s : Bool × ι → F2) : tcnotRevMap (tcnotRevMap s) = s := by
  ext ⟨b, i⟩
  cases b <;> simp [tcnotRevMap, add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype ι] in
private theorem tcnotRevMap_add (u v : Bool × ι → F2) :
    tcnotRevMap (u + v) = tcnotRevMap u + tcnotRevMap v := by
  ext ⟨b, i⟩
  cases b
  · simp only [tcnotRevMap, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]; ring
  · simp [tcnotRevMap]

/-- Reversed transversal CNOT matrix (`anc → data`) on `Bool × ι`. -/
def transversalCNOTRev (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Matrix.of fun s' s => if s' = tcnotRevMap s then 1 else 0

theorem transversalCNOTRev_mul_toMatrix [DecidableEq ι] (P : Pauli (Bool × ι)) :
    transversalCNOTRev ι * Pauli.toMatrix P =
      Pauli.toMatrix (transversalCNOTRevAut ι P) * transversalCNOTRev ι := by
  ext t' s
  have hL : (transversalCNOTRev ι * Pauli.toMatrix P) t' s =
      Pauli.toMatrix P (tcnotRevMap t') s := by
    simp only [Matrix.mul_apply, transversalCNOTRev, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (tcnotRevMap t')]
    · simp [tcnotRevMap_invol]
    · intro u _ hu
      have hne : t' ≠ tcnotRevMap u := fun heq => hu (by rw [heq, tcnotRevMap_invol])
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hR : (Pauli.toMatrix (transversalCNOTRevAut ι P) * transversalCNOTRev ι) t' s =
      Pauli.toMatrix (transversalCNOTRevAut ι P) t' (tcnotRevMap s) := by
    simp only [Matrix.mul_apply, transversalCNOTRev, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL, hR, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  have hcond : tcnotRevMap t' = s + P.x ↔
      t' = tcnotRevMap s + (transversalCNOTRevFun P).x := by
    change tcnotRevMap t' = s + P.x ↔ t' = tcnotRevMap s + tcnotRevMap P.x
    rw [← tcnotRevMap_add]
    exact ⟨fun heq => by rw [← tcnotRevMap_invol t', heq],
      fun heq => by rw [heq, tcnotRevMap_invol]⟩
  have hdot : (transversalCNOTRevFun P).z ⬝ᵥ tcnotRevMap s = P.z ⬝ᵥ s := by
    rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transversalCNOTRevFun, tcnotRevMap, ↓reduceIte, Bool.false_eq_true]
    generalize P.z (true, i) = a
    generalize P.z (false, i) = b
    generalize s (true, i) = c
    generalize s (false, i) = d
    revert a b c d
    decide
  change (if tcnotRevMap t' = s + P.x then
      Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ s).val else 0) =
    if t' = tcnotRevMap s + (transversalCNOTRevFun P).x then
      Complex.I ^ (transversalCNOTRevFun P).phase.val *
        (-1) ^ ((transversalCNOTRevFun P).z ⬝ᵥ tcnotRevMap s).val
    else 0
  simp only [hcond, hdot]
  rfl

/-- The maximal CSS stabilizer for the Steane EC `|0̄⟩_C` ancilla state: `X`-stabilizers `C.C_X`
and `Z`-stabilizers `C.C_X.dual` (Gottesman, Section 11.2, p. 189). -/
def steaneZeroCSS (C : CSSCode ι) : CSSCode ι where
  C_X := C.C_X
  C_Z := C.C_X.dual
  orth := by rw [LinearCode.dual_dual]

/-- Every stabilizer of `C` also stabilizes the Steane `|0̄⟩_C` ancilla state. -/
theorem toStabCode_le_steaneZeroCSS (C : CSSCode ι) :
    C.toStabCode ≤ (steaneZeroCSS C).toStabCode :=
  fun _ hP => ⟨hP.1, C.C_Z_le_C_X_dual hP.2.1, hP.2.2⟩

/-- The Steane `|0̄⟩_C` ancilla stabilizer has full rank `n`. -/
theorem rank_steaneZeroCSS (C : CSSCode ι) :
    (steaneZeroCSS C).toStabCode.rank = Fintype.card ι := by
  rw [CSSCode.rank_toStabCode, steaneZeroCSS, add_comm, LinearCode.finrank_dual_add_finrank]

/-- The Steane `|0̄⟩_C` ancilla stabilizer encodes `0` logical qubits. -/
theorem numLogical_steaneZeroCSS (C : CSSCode ι) :
    (steaneZeroCSS C).toStabCode.numLogical = 0 := by
  have h := (steaneZeroCSS C).toStabCode.rank_add_numLogical
  rw [rank_steaneZeroCSS] at h
  omega

/-- The code space of `steaneZeroCSS C` is one-dimensional. -/
theorem finrank_codeSpace_steaneZeroCSS [DecidableEq ι] (C : CSSCode ι) :
    Module.finrank ℂ (steaneZeroCSS C).toStabCode.codeSpace = 1 :=
  (steaneZeroCSS C).toStabCode.finrank_codeSpace_eq_one_iff.2 (numLogical_steaneZeroCSS C)

/-- The unnormalized Steane EC ancilla state `|0̄⟩_C = ∑_{x ∈ C_X} |x⟩`
(Gottesman, Section 11.2, p. 189). -/
noncomputable def steaneZeroState [DecidableEq ι] (C : CSSCode ι) : (ι → F2) → ℂ :=
  C.cosetState 0

/-- `|0̄⟩_C` lies in the code space of `steaneZeroCSS C`. -/
theorem steaneZeroState_mem_zeroCodeSpace [DecidableEq ι] (C : CSSCode ι) :
    steaneZeroState C ∈ (steaneZeroCSS C).toStabCode.codeSpace :=
  CSSCode.cosetState_mem_codeSpace (C := steaneZeroCSS C) (steaneZeroCSS C).C_Z.dual.zero_mem

/-- `|0̄⟩_C` lies in the code space of `C`. -/
theorem steaneZeroState_mem_codeSpace [DecidableEq ι] (C : CSSCode ι) :
    steaneZeroState C ∈ C.toStabCode.codeSpace :=
  StabCode.codeSpace_anti (toStabCode_le_steaneZeroCSS C) (steaneZeroState_mem_zeroCodeSpace C)

/-- **Steane EC `Z`-error propagation (Gottesman, Section 11.2, p. 189)**:
conjugating data error `X^{e_x} Z^{e_z}` and ancilla error `X^{a_x} Z^{a_z}` by reversed
transversal CNOT (`anc → data`) copies `e_z` onto the ancilla `Z` part and `a_x` onto the data
`X` part. -/
theorem steaneEC_Z_propagation (e_x e_z a_x a_z : ι → F2) :
    transversalCNOTRevAut ι
        (twoBlockPauli (Pauli.ofX e_x * Pauli.ofZ e_z, Pauli.ofX a_x * Pauli.ofZ a_z)) =
      twoBlockPauli
        (Pauli.ofX (e_x + a_x) * Pauli.ofZ e_z, Pauli.ofX a_x * Pauli.ofZ (a_z + e_z)) := by
  ext ⟨b, i⟩
  · cases b <;> simp [transversalCNOTRevAut, transversalCNOTRevFun]
  · cases b <;> simp [transversalCNOTRevAut, transversalCNOTRevFun]
  · simp [transversalCNOTRevAut, transversalCNOTRevFun]

/-- Helper: every codeword of a CSS code `C` is invariant under translation by `C.C_X`. -/
private theorem cssCode_codeSpace_shift [DecidableEq ι] {C : CSSCode ι}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.codeSpace) (y : ι → F2) {x : ι → F2}
    (hx : x ∈ C.C_X) : ψ (y + x) = ψ y := by
  have hfix := congrFun (hψ (Pauli.ofX x) (CSSCode.ofX_mem_toStabCode hx)) y
  simp only [Matrix.mulVec, dotProduct] at hfix
  have hiff : ∀ s : ι → F2, y = s + x ↔ s = y + x := fun s =>
    ⟨fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero],
     fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero]⟩
  simp only [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase,
    zero_dotProduct, show (0 : ZMod 4).val = 0 from rfl, show (0 : F2).val = 0 from rfl,
    pow_zero, mul_one, hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hfix
  exact hfix

/-- Reversed transversal CNOT (`anc → data`) acts as the identity on `ψ ⊗ |0̄⟩_C` for every CSS
codeword `ψ ∈ C.toStabCode.codeSpace`. -/
theorem transversalCNOTRev_mulVec_tensorBlock_steaneZeroState [DecidableEq ι] {C : CSSCode ι}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.codeSpace) :
    transversalCNOTRev ι *ᵥ GateTeleportation.tensorBlock ψ (steaneZeroState C) =
      GateTeleportation.tensorBlock ψ (steaneZeroState C) := by
  classical
  ext t
  have hmul : (transversalCNOTRev ι *ᵥ
      GateTeleportation.tensorBlock ψ (steaneZeroState C)) t =
      GateTeleportation.tensorBlock ψ (steaneZeroState C) (tcnotRevMap t) := by
    simp only [Matrix.mulVec, dotProduct, transversalCNOTRev, Matrix.of_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single (tcnotRevMap t)]
    · simp [tcnotRevMap_invol]
    · intro s _ hs
      have hne : t ≠ tcnotRevMap s := fun heq => hs (by rw [heq, tcnotRevMap_invol])
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hmul, GateTeleportation.tensorBlock, GateTeleportation.tensorBlock]
  simp only [tcnotRevMap, Bool.false_eq_true, ↓reduceIte, steaneZeroState, CSSCode.cosetState,
    sub_zero]
  by_cases ha : (fun i => t (true, i)) ∈ C.C_X
  · simp only [ha, ↓reduceIte, mul_one]
    exact cssCode_codeSpace_shift hψ (fun i => t (false, i)) ha
  · simp [ha]

/-- The unnormalized `X`-basis eigenstate `|m_X⟩ = ∑_y (-1)^{m · y} |y⟩`. -/
def xBasisState (m : ι → F2) : (ι → F2) → ℂ :=
  fun y => (-1 : ℂ) ^ (m ⬝ᵥ y).val

omit [Fintype ι] in
private theorem measProj_X_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (j : κ) (b : F2) (t s : κ → F2) :
    Pauli.measProj (Pauli.X j) b t s =
      if ∀ k ≠ j, t k = s k then (1 / 2 : ℂ) * (-1 : ℂ) ^ (b * (t j + s j)).val else 0 := by
  rw [Pauli.measProj, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
  have hxs : Pauli.toMatrix (Pauli.signed b (Pauli.X j)) t s =
      if t = s + Pi.single j 1 then (-1 : ℂ) ^ b.val else 0 := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp [Pauli.toMatrix_X_apply]
    · simp only [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_apply, Pauli.toMatrix_X_apply,
        show (1 : F2).val = 1 from rfl, pow_one]
      split_ifs <;> simp
  rw [hxs]
  by_cases hne : ∀ k ≠ j, t k = s k
  · have h1 : t = s ↔ t j = s j :=
      ⟨fun h => congrFun h j, fun hj => funext fun k => by by_cases hk : k = j <;> simp_all⟩
    have h2 : t = s + Pi.single j 1 ↔ t j ≠ s j := by
      constructor
      · intro h hj
        have h' := congrFun h j
        simp only [Pi.add_apply, Pi.single_eq_same, hj] at h'
        have : ∀ a : F2, a ≠ a + 1 := by decide
        exact this _ h'
      · intro hj
        ext k
        by_cases hk : k = j
        · subst hk
          simp only [Pi.add_apply, Pi.single_eq_same]
          generalize t k = a at hj ⊢; generalize s k = c at hj ⊢
          revert a c hj; decide
        · simp [hne k hk, hk]
    rw [ite_eq_left hne]
    simp only [h1, h2]
    by_cases hj : t j = s j
    · simp [hj, F2.add_self]
    · have hadd : t j + s j = 1 := by
        generalize t j = a at hj ⊢; generalize s j = c at hj ⊢
        revert a c hj; decide
      simp [hj, hadd]
  · have h1 : t ≠ s := fun h => hne (fun k _ => congrFun h k)
    have h2 : t ≠ s + Pi.single j 1 := fun h => hne fun k hk => by
      simpa [Pi.single_eq_of_ne hk] using congrFun h k
    simp [hne, h1, h2]

private theorem pairwise_commute_measProj_X [DecidableEq ι] (m : ι → F2) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (Pauli.measProj (Pauli.X (true, i)) (m i))
        (Pauli.measProj (Pauli.X (true, j)) (m j)) := by
  intro i _ j _ _
  have hX : Commute (Pauli.signed (m i) (Pauli.X (true, i)))
      (Pauli.signed (m j) (Pauli.X (true, j))) := by
    rw [Pauli.commute_iff, Pauli.toSymp_signed, Pauli.toSymp_signed, GenPauli.X_def,
      GenPauli.X_def, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX, Symp.form_mk]
    simp
  have hM : Pauli.toMatrix (Pauli.signed (m i) (Pauli.X (true, i))) *
      Pauli.toMatrix (Pauli.signed (m j) (Pauli.X (true, j))) =
      Pauli.toMatrix (Pauli.signed (m j) (Pauli.X (true, j))) *
        Pauli.toMatrix (Pauli.signed (m i) (Pauli.X (true, i))) :=
    (GenPauli.toMatrix_commute Pauli.phaseChar hX).eq
  change Pauli.measProj (Pauli.X (true, i)) (m i) * Pauli.measProj (Pauli.X (true, j)) (m j) =
    Pauli.measProj (Pauli.X (true, j)) (m j) * Pauli.measProj (Pauli.X (true, i)) (m i)
  simp only [Pauli.measProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, smul_add, hM]
  abel

/-- The joint projector onto `X`-basis measurement outcomes `m : ι → F2` on the ancilla register
`true × ι` (Gottesman, Section 11.2, p. 189). -/
noncomputable def ancXProj [DecidableEq ι] (m : ι → F2) :
    Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Finset.univ.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i))
    (pairwise_commute_measProj_X m)

private theorem noncommProd_measProj_X_apply [DecidableEq ι] (m : ι → F2) (S : Finset ι)
    (hcomm : (S : Set ι).Pairwise fun i j =>
      Commute (Pauli.measProj (Pauli.X (true, i)) (m i))
        (Pauli.measProj (Pauli.X (true, j)) (m j)))
    (t s : Bool × ι → F2) :
    S.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i)) hcomm t s =
      if (∀ i : ι, t (false, i) = s (false, i)) ∧ (∀ i ∉ S, t (true, i) = s (true, i)) then
        (1 / 2 : ℂ) ^ S.card * (-1 : ℂ) ^ (∑ i ∈ S, m i * (t (true, i) + s (true, i))).val
      else 0 := by
  induction S using Finset.induction generalizing t with
  | empty =>
    simp only [Finset.noncommProd_empty, Matrix.one_apply, Finset.notMem_empty, not_false_eq_true,
      forall_const, Finset.card_empty, pow_zero, Finset.sum_empty, ZMod.val_zero, mul_one]
    have hiff : t = s ↔ (∀ i : ι, t (false, i) = s (false, i)) ∧
        (∀ i : ι, t (true, i) = s (true, i)) := by
      constructor
      · intro h; subst h; exact ⟨fun _ => rfl, fun _ => rfl⟩
      · rintro ⟨hf, ht⟩
        ext ⟨b, i⟩
        cases b with
        | false => exact hf i
        | true => exact ht i
    simp [hiff]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a _ hcomm ha, Matrix.mul_apply]
    have hsplit :
        (∑ u : Bool × ι → F2,
          Pauli.measProj (Pauli.X (true, a)) (m a) t u *
          S.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i))
            (hcomm.mono (Finset.subset_insert a S)) u s) =
        ∑ b : F2,
          ((1 / 2 : ℂ) * (-1 : ℂ) ^ (m a * (t (true, a) + b)).val) *
          S.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i))
            (hcomm.mono (Finset.subset_insert a S)) (Function.update t (true, a) b) s := by
      have hterm : ∀ u : Bool × ι → F2,
          Pauli.measProj (Pauli.X (true, a)) (m a) t u *
          S.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i))
            (hcomm.mono (Finset.subset_insert a S)) u s =
          if u = Function.update t (true, a) (u (true, a)) then
            ((1 / 2 : ℂ) * (-1 : ℂ) ^ (m a * (t (true, a) + u (true, a))).val) *
            S.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i))
              (hcomm.mono (Finset.subset_insert a S)) u s
          else 0 := by
        intro u
        rw [measProj_X_apply]
        have hiff : (∀ k ≠ (true, a), t k = u k) ↔
            u = Function.update t (true, a) (u (true, a)) := by
          constructor
          · intro h; ext k; by_cases hk : k = (true, a)
            · subst hk; simp
            · simp [hk, (h k hk).symm]
          · intro h k hk
            have := congrFun h k
            simp [hk] at this
            exact this.symm
        simp only [hiff]; split_ifs <;> simp
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => u (true, a)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u₁ hu₁ u₂ hu₂ hEq
        rw [Finset.mem_filter] at hu₁ hu₂
        rw [hu₁.2, hu₂.2, hEq]
      · intro b _
        refine ⟨Function.update t (true, a) b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
          Function.update_self _ _ _⟩
        simp
      · intro u hu
        rw [Finset.mem_filter] at hu
        conv_lhs => rw [hu.2]
        simp
    rw [hsplit]
    have hih : ∀ b : F2,
        S.noncommProd (fun i => Pauli.measProj (Pauli.X (true, i)) (m i))
          (hcomm.mono (Finset.subset_insert a S)) (Function.update t (true, a) b) s =
        if ((∀ i : ι, t (false, i) = s (false, i)) ∧
            (∀ i ∉ insert a S, t (true, i) = s (true, i))) ∧ b = s (true, a) then
          (1 / 2 : ℂ) ^ S.card * (-1 : ℂ) ^ (∑ i ∈ S, m i * (t (true, i) + s (true, i))).val
        else 0 := by
      intro b
      rw [ih]
      have hcond : ((∀ i : ι, Function.update t (true, a) b (false, i) = s (false, i)) ∧
            (∀ i ∉ S, Function.update t (true, a) b (true, i) = s (true, i))) ↔
          ((∀ i : ι, t (false, i) = s (false, i)) ∧
            (∀ i ∉ insert a S, t (true, i) = s (true, i))) ∧ b = s (true, a) := by
        constructor
        · rintro ⟨hf, ht⟩
          refine ⟨⟨fun i => by simpa using hf i, fun i hi => ?_⟩, by simpa using ht a ha⟩
          have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a S)
          have hiS : i ∉ S := fun h => hi (Finset.mem_insert_of_mem h)
          simpa [hia] using ht i hiS
        · rintro ⟨⟨hf, ht⟩, rfl⟩
          refine ⟨fun i => by simpa using hf i, fun i hiS => ?_⟩
          by_cases hia : i = a
          · subst hia; simp
          · have hi : i ∉ insert a S := by simp [hia, hiS]
            simpa [hia] using ht i hi
      have hsum_eq : ∑ i ∈ S, m i * (Function.update t (true, a) b (true, i) + s (true, i)) =
          ∑ i ∈ S, m i * (t (true, i) + s (true, i)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : (true, i) ≠ (true, a) := fun h => ha ((Prod.mk.inj h).2 ▸ hi)
        simp [Function.update_of_ne hne]
      simp only [hcond, hsum_eq]
    simp_rw [hih]
    rw [Finset.sum_eq_single (s (true, a))]
    · by_cases hok : (∀ i : ι, t (false, i) = s (false, i)) ∧
          (∀ i ∉ insert a S, t (true, i) = s (true, i))
      · rw [ite_eq_left hok, ite_eq_left ⟨hok, rfl⟩, Finset.card_insert_of_notMem ha,
          Finset.sum_insert ha, pow_succ', ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
          ← Pauli.phaseChar_toPhase, map_add, AddChar.map_add_eq_mul]
        ring
      · rw [ite_eq_right fun h => absurd h hok, ite_eq_right fun h => absurd h.1 hok, mul_zero]
    · intro b _ hb
      rw [ite_eq_right fun h => absurd h.2 hb, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Entrywise formula for the ancilla `X`-basis measurement projector `ancXProj m`. -/
theorem ancXProj_apply [DecidableEq ι] (m : ι → F2) (t s : Bool × ι → F2) :
    ancXProj m t s =
      if (fun i => t (false, i)) = (fun i => s (false, i)) then
        (1 / 2 : ℂ) ^ Fintype.card ι *
          (-1 : ℂ) ^ (m ⬝ᵥ ((fun i => t (true, i)) + (fun i => s (true, i)))).val
      else 0 := by
  rw [ancXProj, noncommProd_measProj_X_apply]
  have hiff : ((∀ i : ι, t (false, i) = s (false, i)) ∧
      (∀ i ∉ (Finset.univ : Finset ι), t (true, i) = s (true, i))) ↔
      (fun i => t (false, i)) = (fun i => s (false, i)) := by
    simp [funext_iff]
  simp only [hiff, Finset.card_univ]
  rfl

/-- Applying `ancXProj m` to a product state projects the ancilla onto `|m_X⟩` with amplitude
`2^{-n} ⟨m_X | φ⟩`. -/
theorem ancXProj_mulVec_tensorBlock [DecidableEq ι] (m : ι → F2) (χ φ : (ι → F2) → ℂ) :
    ancXProj m *ᵥ GateTeleportation.tensorBlock χ φ =
      ((1 / 2 : ℂ) ^ Fintype.card ι * (star (xBasisState m) ⬝ᵥ φ)) •
        GateTeleportation.tensorBlock χ (xBasisState m) := by
  let e : (Bool × ι → F2) ≃ (ι → F2) × (ι → F2) :=
    { toFun := fun s => (fun i => s (false, i), fun i => s (true, i))
      invFun := fun p q => if q.1 then p.2 q.2 else p.1 q.2
      left_inv := fun s => by ext ⟨b, i⟩; cases b <;> rfl
      right_inv := fun _ => by ext <;> rfl }
  ext t
  simp only [Matrix.mulVec, dotProduct, ancXProj_apply, GateTeleportation.tensorBlock,
    Pi.smul_apply, smul_eq_mul, xBasisState, Pi.star_apply, star_pow, star_neg, star_one]
  calc (∑ s : Bool × ι → F2,
          (if (fun i => t (false, i)) = (fun i => s (false, i)) then
            (1 / 2 : ℂ) ^ Fintype.card ι *
              (-1 : ℂ) ^ (m ⬝ᵥ ((fun i => t (true, i)) + (fun i => s (true, i)))).val
          else 0) * (χ (fun i => s (false, i)) * φ (fun i => s (true, i))))
      = ∑ p : (ι → F2) × (ι → F2),
          (if (fun i => t (false, i)) = p.1 then
            (1 / 2 : ℂ) ^ Fintype.card ι *
              (-1 : ℂ) ^ (m ⬝ᵥ ((fun i => t (true, i)) + p.2)).val
          else 0) * (χ p.1 * φ p.2) := Fintype.sum_equiv e _ _ fun _ => rfl
    _ = ∑ x : ι → F2, ∑ y : ι → F2,
          (if (fun i => t (false, i)) = x then
            (1 / 2 : ℂ) ^ Fintype.card ι *
              (-1 : ℂ) ^ (m ⬝ᵥ ((fun i => t (true, i)) + y)).val
          else 0) * (χ x * φ y) := Fintype.sum_prod_type _
    _ = ∑ y : ι → F2,
          ((1 / 2 : ℂ) ^ Fintype.card ι *
            (-1 : ℂ) ^ (m ⬝ᵥ ((fun i => t (true, i)) + y)).val) *
          (χ (fun i => t (false, i)) * φ y) := by
          rw [Finset.sum_eq_single (fun i => t (false, i))]
          · simp
          · intro x _ hx; exact Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
          · intro habs; exact absurd (Finset.mem_univ _) habs
    _ = (1 / 2 : ℂ) ^ Fintype.card ι * (∑ y : ι → F2, (-1 : ℂ) ^ (m ⬝ᵥ y).val * φ y) *
          (χ (fun i => t (false, i)) * (-1 : ℂ) ^ (m ⬝ᵥ (fun i => t (true, i))).val) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [dotProduct_add, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
            ← Pauli.phaseChar_toPhase, map_add, AddChar.map_add_eq_mul]
          ring

open Classical in
/-- Character orthogonality over a binary linear code `L`: `∑ u ∈ L, (-1)^{v · u}` equals `|L|`
if `v ∈ L.dual` and `0` otherwise. -/
theorem sum_neg_one_dotProduct_linearCode [DecidableEq ι] (L : LinearCode F2 ι)
    (v : ι → F2) :
    ∑ u ∈ Finset.univ.filter (· ∈ L), (-1 : ℂ) ^ (v ⬝ᵥ u).val =
      if v ∈ L.dual then (Nat.card L : ℂ) else 0 := by
  split_ifs with hv
  · have h1 : ∀ u ∈ Finset.univ.filter (· ∈ L), (-1 : ℂ) ^ (v ⬝ᵥ u).val = 1 := fun u hu => by
      have hdot : v ⬝ᵥ u = 0 := by
        rw [dotProduct_comm]
        exact LinearCode.mem_dual.1 hv u (Finset.mem_filter.1 hu).2
      simp [hdot]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [LinearCode.mem_dual] at hv
    push Not at hv
    obtain ⟨u₀, hu₀, hdot⟩ := hv
    have hdot1 : v ⬝ᵥ u₀ = 1 := by
      rw [dotProduct_comm]
      exact F2.eq_one_of_ne_zero hdot
    have hneg :
        ∑ u ∈ Finset.univ.filter (· ∈ L), (-1 : ℂ) ^ (v ⬝ᵥ u).val =
        -(∑ u ∈ Finset.univ.filter (· ∈ L), (-1 : ℂ) ^ (v ⬝ᵥ u).val) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun u _ => u + u₀) ?_ ?_ ?_ ?_
      · intro u hu
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, L.add_mem (Finset.mem_filter.1 hu).2 hu₀⟩
      · intro u₁ _ u₂ _ h
        exact add_right_cancel h
      · intro u hu
        exact ⟨u + u₀,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, L.add_mem (Finset.mem_filter.1 hu).2 hu₀⟩,
          by rw [add_assoc, F2.vec_add_self, add_zero]⟩
      · intro u _
        rw [dotProduct_add, hdot1, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
          map_add, AddChar.map_add_eq_mul, F2.toPhase_one, Pauli.phaseChar_two, mul_neg_one,
          neg_neg]
    exact CharZero.eq_neg_self_iff.1 hneg

/-- **Exact post-measurement state of Steane `Z`-error extraction (Gottesman, Section 11.2)**:
for any codeword `ψ ∈ C.toStabCode.codeSpace`, data error `X^{e_x} Z^{e_z}`, ancilla error
`X^{a_x} Z^{a_z}`, and ancilla `X`-measurement outcome `m`, the post-measurement state is nonzero
only if `m + e_z + a_z ∈ C.C_X.dual`, and leaves data error `X^{e_x + a_x} Z^{e_z}`. -/
theorem steaneEC_Z_outcome_mem [DecidableEq ι] {C : CSSCode ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) (e_x e_z a_x a_z m : ι → F2) :
    ancXProj m *ᵥ
        (transversalCNOTRev ι *ᵥ
          GateTeleportation.tensorBlock
            (Pauli.toMatrix (Pauli.ofX e_x * Pauli.ofZ e_z) *ᵥ ψ)
            (Pauli.toMatrix (Pauli.ofX a_x * Pauli.ofZ a_z) *ᵥ steaneZeroState C)) =
      @ite _ (m + e_z + a_z ∈ C.C_X.dual) (Classical.dec _)
        (((1 / 2 : ℂ) ^ Fintype.card ι *
            ((-1 : ℂ) ^ (m ⬝ᵥ a_x).val * (Nat.card C.C_X : ℂ))) •
          GateTeleportation.tensorBlock
            (Pauli.toMatrix (Pauli.ofX (e_x + a_x) * Pauli.ofZ e_z) *ᵥ ψ)
            (xBasisState m))
        0 := by
  classical
  rw [← toMatrix_twoBlockPauli_mulVec_tensorBlock,
    Matrix.mulVec_mulVec _ (transversalCNOTRev ι),
    transversalCNOTRev_mul_toMatrix, steaneEC_Z_propagation,
    ← Matrix.mulVec_mulVec _ (Pauli.toMatrix _),
    transversalCNOTRev_mulVec_tensorBlock_steaneZeroState hψ,
    toMatrix_twoBlockPauli_mulVec_tensorBlock, ancXProj_mulVec_tensorBlock]
  have hinner : star (xBasisState m) ⬝ᵥ
      (Pauli.toMatrix (Pauli.ofX a_x * Pauli.ofZ (a_z + e_z)) *ᵥ steaneZeroState C) =
      if m + e_z + a_z ∈ C.C_X.dual then
        (-1 : ℂ) ^ (m ⬝ᵥ a_x).val * (Nat.card C.C_X : ℂ)
      else 0 := by
    have hanc : ∀ y : ι → F2,
        (Pauli.toMatrix (Pauli.ofX a_x * Pauli.ofZ (a_z + e_z)) *ᵥ steaneZeroState C) y =
        if y + a_x ∈ C.C_X then (-1 : ℂ) ^ ((a_z + e_z) ⬝ᵥ (y + a_x)).val else 0 := by
      intro y
      simp only [Matrix.mulVec, dotProduct]
      have hiff : ∀ s : ι → F2, y = s + a_x ↔ s = y + a_x := fun s =>
        ⟨fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero],
         fun h => by rw [h, add_assoc, F2.vec_add_self, add_zero]⟩
      simp only [Pauli.toMatrix_apply, GenPauli.mul_x, GenPauli.mul_z, GenPauli.mul_phase,
        GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, GenPauli.ofZ_x, GenPauli.ofZ_z,
        GenPauli.ofZ_phase, add_zero, zero_add, zero_dotProduct, F2.toPhase_zero,
        show (0 : ZMod 4).val = 0 from rfl, pow_zero, one_mul, hiff, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, steaneZeroState, CSSCode.cosetState,
        sub_zero]
      split_ifs <;> simp [dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
    simp only [dotProduct, Pi.star_apply, xBasisState, star_pow, star_neg, star_one, hanc]
    let e : (ι → F2) ≃ (ι → F2) :=
      { toFun := fun y => y + a_x
        invFun := fun u => u + a_x
        left_inv := fun y => by dsimp only; rw [add_assoc, F2.vec_add_self, add_zero]
        right_inv := fun u => by dsimp only; rw [add_assoc, F2.vec_add_self, add_zero] }
    calc (∑ y : ι → F2,
            (-1 : ℂ) ^ (m ⬝ᵥ y).val *
              (if y + a_x ∈ C.C_X then (-1 : ℂ) ^ ((a_z + e_z) ⬝ᵥ (y + a_x)).val else 0))
        = ∑ u : ι → F2,
            (-1 : ℂ) ^ (m ⬝ᵥ (u + a_x)).val *
              (if u ∈ C.C_X then (-1 : ℂ) ^ ((a_z + e_z) ⬝ᵥ u).val else 0) :=
          Fintype.sum_equiv e _ _ fun y => by simp [e, add_assoc, F2.vec_add_self]
      _ = (-1 : ℂ) ^ (m ⬝ᵥ a_x).val *
            ∑ u ∈ Finset.univ.filter (· ∈ C.C_X), (-1 : ℂ) ^ ((m + e_z + a_z) ⬝ᵥ u).val := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ => ?_
          split_ifs
          · rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
              ← Pauli.phaseChar_toPhase, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
              ← map_add, ← map_add]
            congr 2
            simp only [dotProduct_add, add_dotProduct]
            ring
          · simp
      _ = if m + e_z + a_z ∈ C.C_X.dual then
            (-1 : ℂ) ^ (m ⬝ᵥ a_x).val * (Nat.card C.C_X : ℂ)
          else 0 := by
          rw [sum_neg_one_dotProduct_linearCode]
          split_ifs <;> simp
  rw [hinner]
  split_ifs <;> simp

/-- **Steane EC exact `Z`-error syndrome extraction (Gottesman, Section 11.2, p. 189)**:
whenever the ancilla `X`-measurement returns `m = y + e_z + a_z` with `y ∈ C.C_X.dual`, computing
the classical `X`-check parity `x ⬝ᵥ m` cancels `y` and yields `x ⬝ᵥ (e_z + a_z)` for every
`x ∈ C.C_X`. -/
theorem steaneEC_Z_syndrome_extraction {C : CSSCode ι} {e_z a_z y m : ι → F2}
    (hy : y ∈ C.C_X.dual) (hm : m = y + e_z + a_z) {x : ι → F2} (hx : x ∈ C.C_X) :
    x ⬝ᵥ m = x ⬝ᵥ (e_z + a_z) := by
  have hxy : x ⬝ᵥ y = 0 := LinearCode.mem_dual.1 hy x hx
  rw [hm, add_assoc, dotProduct_add, hxy, zero_add]

/-- Every ancilla `X`-measurement outcome `m` occurring with nonzero amplitude in Steane `Z`-error
extraction decomposes as `m = y + e_z + a_z` with `y ∈ C.C_X.dual`, hence yields the exact
`Z`-error syndrome `x ⬝ᵥ (e_z + a_z)` for every `x ∈ C.C_X`. -/
theorem steaneEC_Z_syndrome_of_nonzero [DecidableEq ι] {C : CSSCode ι} {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.codeSpace) {e_x e_z a_x a_z m : ι → F2}
    (hne : ancXProj m *ᵥ
      (transversalCNOTRev ι *ᵥ
        GateTeleportation.tensorBlock
          (Pauli.toMatrix (Pauli.ofX e_x * Pauli.ofZ e_z) *ᵥ ψ)
          (Pauli.toMatrix (Pauli.ofX a_x * Pauli.ofZ a_z) *ᵥ steaneZeroState C)) ≠ 0) :
    (∃ y ∈ C.C_X.dual, m = y + e_z + a_z) ∧ ∀ x ∈ C.C_X, x ⬝ᵥ m = x ⬝ᵥ (e_z + a_z) := by
  classical
  rw [steaneEC_Z_outcome_mem hψ] at hne
  have hmem : m + e_z + a_z ∈ C.C_X.dual := by
    by_contra h
    exact hne (ite_eq_right fun h' => absurd h' h)
  have hm : m = (m + e_z + a_z) + e_z + a_z := by
    ext i; simp only [Pi.add_apply]
    have : ∀ a b c : F2, a = a + b + c + b + c := by decide
    exact this _ _ _
  exact ⟨⟨m + e_z + a_z, hmem, hm⟩, fun x hx => steaneEC_Z_syndrome_extraction hmem hm hx⟩

/-- **Fault tolerance of Steane `Z`-error extraction**: an ancilla `X`-error `a_x` of Hamming weight
at most `s` adds at most weight `s` error to the data block, and any ancilla `Z`-error adds zero
error to the data block. -/
theorem steaneEC_Z_fault_tolerance (e_x e_z a_x : ι → F2) {s : ℕ}
    (ha : hammingNorm a_x ≤ s) :
    (Pauli.ofX a_x : Pauli ι).weight ≤ s ∧
      (Pauli.ofX (e_x + a_x) * Pauli.ofZ e_z : Pauli ι).weight ≤
        (Pauli.ofX e_x * Pauli.ofZ e_z : Pauli ι).weight + s := by
  classical
  have hwx : (Pauli.ofX a_x : Pauli ι).weight = hammingNorm a_x := by
    rw [GenPauli.weight_def, GenPauli.toSymp_ofX, Symp.weight, Symp.support_mk, hammingNorm]
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  have hfac : (Pauli.ofX (e_x + a_x) * Pauli.ofZ e_z : Pauli ι) =
      Pauli.ofX a_x * (Pauli.ofX e_x * Pauli.ofZ e_z) := by
    rw [← mul_assoc, ← GenPauli.ofX_add, add_comm]
  refine ⟨hwx ▸ ha, ?_⟩
  rw [hfac, add_comm]
  exact (GenPauli.weight_mul_le _ _).trans (Nat.add_le_add_right (hwx ▸ ha) _)

end SteaneEC

/-! ### Reusable commuting joint Pauli measurement projectors -/

section JointMeasProj

variable {α β : Type*} [Fintype α] [DecidableEq α]

private theorem commute_measProj_of_commute {P Q : Pauli α} (h : Commute P Q) (a b : F2) :
    Commute (Pauli.measProj P a) (Pauli.measProj Q b) := by
  have hPQ : Commute (Pauli.signed a P) (Pauli.signed b Q) := by
    rw [Pauli.commute_iff, Pauli.toSymp_signed, Pauli.toSymp_signed]
    exact Pauli.commute_iff.1 h
  have hM : Pauli.toMatrix (Pauli.signed a P) * Pauli.toMatrix (Pauli.signed b Q) =
      Pauli.toMatrix (Pauli.signed b Q) * Pauli.toMatrix (Pauli.signed a P) :=
    (GenPauli.toMatrix_commute Pauli.phaseChar hPQ).eq
  change Pauli.measProj P a * Pauli.measProj Q b = Pauli.measProj Q b * Pauli.measProj P a
  simp only [Pauli.measProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, smul_add, hM]
  abel

private theorem commute_measProj_toMatrix {P Q : Pauli α} (h : Commute P Q) (b : F2) :
    Commute (Pauli.measProj P b) (Pauli.toMatrix Q) := by
  have hPQ : Commute (Pauli.signed b P) Q := by
    rw [Pauli.commute_iff, Pauli.toSymp_signed]
    exact Pauli.commute_iff.1 h
  have hM : Pauli.toMatrix (Pauli.signed b P) * Pauli.toMatrix Q =
      Pauli.toMatrix Q * Pauli.toMatrix (Pauli.signed b P) :=
    (GenPauli.toMatrix_commute Pauli.phaseChar hPQ).eq
  change Pauli.measProj P b * Pauli.toMatrix Q = Pauli.toMatrix Q * Pauli.measProj P b
  simp only [Pauli.measProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Matrix.one_mul, hM]

private theorem toMatrix_signed_eq_smul (b : F2) (P : Pauli α) :
    Pauli.toMatrix (Pauli.signed b P) = ((-1 : ℂ) ^ b.val) • Pauli.toMatrix P := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simp
  · simp [Pauli.toMatrix_neg, show (1 : F2).val = 1 from rfl]

private theorem measProj_mul_toMatrix_self {P : Pauli α} (hP : P.IsHermitian) (b : F2) :
    Pauli.measProj P b * Pauli.toMatrix P = ((-1 : ℂ) ^ b.val) • Pauli.measProj P b := by
  have hsq : Pauli.toMatrix P * Pauli.toMatrix P = 1 := Pauli.toMatrix_mul_self_of_isHermitian hP
  have hsign : (-1 : ℂ) ^ b.val * (-1 : ℂ) ^ b.val = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hcoef : (-1 : ℂ) ^ b.val * ((-1 : ℂ) ^ b.val * (1 / 2)) = 1 / 2 := by
    rw [← mul_assoc, hsign, one_mul]
  simp only [Pauli.measProj, toMatrix_signed_eq_smul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.one_mul, hsq, smul_add, smul_smul, mul_comm (1 / 2 : ℂ), hcoef, add_comm]

private theorem setPairwise_commute_fun {M : Type*} [Mul M] {γ : Type*} {f : γ → M}
    (hc : ∀ i j, Commute (f i) (f j)) (s : Set γ) :
    s.Pairwise (Function.onFun Commute f) :=
  fun i _ j _ _ => hc i j

/-- Joint measurement projector for a pairwise commuting family of Hermitian Pauli operators
`G : β → Pauli α` with binary outcomes `b : β → F2`. -/
noncomputable def jointMeasProj [Fintype β] (G : β → Pauli α)
    (hcomm : ∀ i j, Commute (G i) (G j)) (b : β → F2) : Matrix (α → F2) (α → F2) ℂ :=
  Finset.univ.noncommProd (fun j => Pauli.measProj (G j) (b j))
    (setPairwise_commute_fun (fun i j => commute_measProj_of_commute (hcomm i j) (b i) (b j)) _)

private theorem commute_jointMeasProj_toMatrix [Fintype β] (G : β → Pauli α)
    (hcomm : ∀ i j, Commute (G i) (G j)) (b : β → F2) {Q : Pauli α}
    (hQ : ∀ j, Commute (G j) Q) :
    Commute (jointMeasProj G hcomm b) (Pauli.toMatrix Q) := by
  unfold jointMeasProj
  refine Finset.noncommProd_induction _ _ _ (fun M => Commute M (Pauli.toMatrix Q))
    (fun _ _ hA hB => Commute.mul_left hA hB) (Commute.one_left _) ?_
  intro j _
  exact commute_measProj_toMatrix (hQ j) (b j)

private theorem jointMeasProj_mul_toMatrix_gen [Fintype β] (G : β → Pauli α)
    (hH : ∀ j, (G j).IsHermitian) (hcomm : ∀ i j, Commute (G i) (G j)) (b : β → F2) (j : β) :
    jointMeasProj G hcomm b * Pauli.toMatrix (G j) =
      ((-1 : ℂ) ^ (b j).val) • jointMeasProj G hcomm b := by
  classical
  unfold jointMeasProj
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j)]
  have hcomm_erase : Commute ((Finset.univ.erase j).noncommProd
      (fun k => Pauli.measProj (G k) (b k))
      ((setPairwise_commute_fun
        (fun i k => commute_measProj_of_commute (hcomm i k) (b i) (b k)) _).mono
        (Finset.erase_subset j Finset.univ))) (Pauli.toMatrix (G j)) := by
    refine Finset.noncommProd_induction _ _ _ (fun M => Commute M (Pauli.toMatrix (G j)))
      (fun _ _ hA hB => Commute.mul_left hA hB) (Commute.one_left _) ?_
    intro k _
    exact commute_measProj_toMatrix (hcomm k j) (b k)
  rw [Matrix.mul_assoc, hcomm_erase.eq, ← Matrix.mul_assoc,
    measProj_mul_toMatrix_self (hH j) (b j), Matrix.smul_mul]

private theorem jointMeasProj_mul_toMatrix_prod [Fintype β] (G : β → Pauli α)
    (hH : ∀ j, (G j).IsHermitian) (hcomm : ∀ i j, Commute (G i) (G j)) (b : β → F2)
    (s : Finset β) :
    jointMeasProj G hcomm b *
        Pauli.toMatrix (s.noncommProd G (setPairwise_commute_fun hcomm _)) =
      ((-1 : ℂ) ^ (∑ j ∈ s, b j).val) • jointMeasProj G hcomm b := by
  classical
  induction s using Finset.induction with
  | empty => simp [Finset.noncommProd_empty]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, map_mul, ← Matrix.mul_assoc,
      jointMeasProj_mul_toMatrix_gen G hH hcomm b a, Matrix.smul_mul, ih, smul_smul,
      Finset.sum_insert ha, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
      ← Pauli.phaseChar_toPhase, map_add, AddChar.map_add_eq_mul, mul_comm]

private theorem neg_one_val_eq_of_smul_eq {γ : Type*} {v : γ → ℂ} (hv : v ≠ 0) {a b : F2}
    (h : ((-1 : ℂ) ^ a.val) • v = ((-1 : ℂ) ^ b.val) • v) : a = b := by
  have hne : ∀ c : ℂ, c • v = 0 → c = 0 := fun c hc =>
    (smul_eq_zero.1 hc).resolve_right hv
  have hsub : (((-1 : ℂ) ^ a.val) - ((-1 : ℂ) ^ b.val)) • v = 0 := by
    rw [sub_smul, h, sub_self]
  have heq : (-1 : ℂ) ^ a.val = (-1 : ℂ) ^ b.val := sub_eq_zero.1 (hne _ hsub)
  rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase] at heq
  exact F2.toPhase_injective (Pauli.phaseChar_injective heq)

end JointMeasProj

/-! ### Part 3: Knill teleportation error correction for arbitrary stabilizer codes -/

section KnillEC

variable {ι lam κ : Type*} [Fintype ι]

/-- Embedding a single-block Pauli operator onto block `b : Fin 3` of the three-block register
`Fin 3 × ι` (`0` = data, `1` = `anc1`, `2` = `anc2`). -/
def blockEmbed (b : Fin 3) : Pauli ι →* Pauli (Fin 3 × ι) where
  toFun P :=
    ⟨fun q => if q.1 = b then P.x q.2 else 0,
     fun q => if q.1 = b then P.z q.2 else 0,
     P.phase⟩
  map_one' := by
    ext ⟨c, i⟩ <;> simp
  map_mul' P Q := by
    ext ⟨c, i⟩
    · by_cases h : c = b <;> simp [h]
    · by_cases h : c = b <;> simp [h]
    · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
        P.phase + Q.phase +
          F2.toPhase ((fun q : Fin 3 × ι => if q.1 = b then P.z q.2 else 0) ⬝ᵥ
            (fun q : Fin 3 × ι => if q.1 = b then Q.x q.2 else 0))
      congr 2
      symm
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single b]
      · simp [dotProduct]
      · intro c _ hc; exact Finset.sum_eq_zero fun i _ => by simp [hc]
      · intro habs; exact absurd (Finset.mem_univ _) habs

@[simp] theorem blockEmbed_x (b : Fin 3) (P : Pauli ι) (c : Fin 3) (i : ι) :
    (blockEmbed b P).x (c, i) = if c = b then P.x i else 0 := rfl

@[simp] theorem blockEmbed_z (b : Fin 3) (P : Pauli ι) (c : Fin 3) (i : ι) :
    (blockEmbed b P).z (c, i) = if c = b then P.z i else 0 := rfl

@[simp] theorem blockEmbed_phase (b : Fin 3) (P : Pauli ι) :
    (blockEmbed b P).phase = P.phase := rfl

theorem blockEmbed_scalar (b : Fin 3) (k : ZMod 4) :
    blockEmbed b (Pauli.scalar k : Pauli ι) = Pauli.scalar k := by
  ext ⟨c, i⟩ <;> simp

theorem form_blockEmbed_same (b : Fin 3) (P Q : Pauli ι) :
    Symp.form (blockEmbed b P).toSymp (blockEmbed b Q).toSymp = Symp.form P.toSymp Q.toSymp := by
  have hdot : ∀ (u v : ι → F2),
      (fun q : Fin 3 × ι => if q.1 = b then u q.2 else 0) ⬝ᵥ
        (fun q : Fin 3 × ι => if q.1 = b then v q.2 else 0) = u ⬝ᵥ v := fun u v => by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp [dotProduct]
    · intro c _ hc; exact Finset.sum_eq_zero fun i _ => by simp [hc]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp]
  exact congrArg₂ (· - ·) (hdot P.z Q.x) (hdot P.x Q.z)

theorem form_blockEmbed_of_ne {b₁ b₂ : Fin 3} (h : b₁ ≠ b₂) (P Q : Pauli ι) :
    Symp.form (blockEmbed b₁ P).toSymp (blockEmbed b₂ Q).toSymp = 0 := by
  have hdot : ∀ (u v : ι → F2),
      (fun q : Fin 3 × ι => if q.1 = b₁ then u q.2 else 0) ⬝ᵥ
        (fun q : Fin 3 × ι => if q.1 = b₂ then v q.2 else 0) = 0 := fun u v => by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases hc : c = b₁
    · subst hc; simp [h]
    · simp [hc]
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp]
  change ((fun q : Fin 3 × ι => if q.1 = b₁ then P.z q.2 else 0) ⬝ᵥ
      (fun q : Fin 3 × ι => if q.1 = b₂ then Q.x q.2 else 0)) -
    ((fun q : Fin 3 × ι => if q.1 = b₁ then P.x q.2 else 0) ⬝ᵥ
      (fun q : Fin 3 × ι => if q.1 = b₂ then Q.z q.2 else 0)) = 0
  rw [hdot P.z Q.x, hdot P.x Q.z, sub_self]

theorem commute_blockEmbed_of_ne {b₁ b₂ : Fin 3} (h : b₁ ≠ b₂) (P Q : Pauli ι) :
    Commute (blockEmbed b₁ P) (blockEmbed b₂ Q) :=
  Pauli.commute_iff.2 (form_blockEmbed_of_ne h P Q)

theorem isHermitian_blockEmbed (b : Fin 3) {P : Pauli ι} (hP : P.IsHermitian) :
    (blockEmbed b P).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← map_mul, GenPauli.isHermitian_iff_mul_self.1 hP,
    map_one]

/-- Symplectic form on two-block Pauli operators splits as the sum of blockwise symplectic forms. -/
theorem form_twoBlockPauli (P₁ Q₁ P₂ Q₂ : Pauli ι) :
    Symp.form (twoBlockPauli (P₁, Q₁)).toSymp (twoBlockPauli (P₂, Q₂)).toSymp =
      Symp.form P₁.toSymp P₂.toSymp + Symp.form Q₁.toSymp Q₂.toSymp := by
  simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_bool, twoBlockPauli_x, twoBlockPauli_z, ↓reduceIte,
    Bool.false_eq_true]
  ring

theorem isHermitian_twoBlockPauli {P Q : Pauli ι} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (twoBlockPauli (P, Q)).IsHermitian := by
  rw [GenPauli.isHermitian_iff_mul_self, ← map_mul]
  change twoBlockPauli (P * P, Q * Q) = 1
  rw [GenPauli.isHermitian_iff_mul_self.1 hP, GenPauli.isHermitian_iff_mul_self.1 hQ]
  exact map_one twoBlockPauli

section KnillBellStab

variable [Fintype lam]

/-- The `2 n` stabilizer generators of the encoded logical Bell pair `|Φ̄^+⟩` on two code blocks
`(anc1, anc2) = Bool × ι`, given a stabilizer basis `M` of `S` and a logical frame `L`
(Gottesman, Section 11.3, p. 191): `S ⊗ 1`, `1 ⊗ S`, `X̄_j ⊗ X̄_j`, and `Z̄_j ⊗ Z̄_j`. -/
def knillBellGen {S : StabCode ι} (M : κ → Pauli ι) (L : S.LogicalFrame lam) :
    (κ ⊕ κ) ⊕ (lam ⊕ lam) → Pauli (Bool × ι)
  | .inl (.inl i) => twoBlockPauli (M i, 1)
  | .inl (.inr i) => twoBlockPauli (1, M i)
  | .inr (.inl j) => twoBlockPauli (L.xbar j, L.xbar j)
  | .inr (.inr j) => twoBlockPauli (L.zbar j, L.zbar j)

private theorem knillBellGen_isHermitian {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsBasis M)
    (L : S.LogicalFrame lam) (a : (κ ⊕ κ) ⊕ (lam ⊕ lam)) :
    (knillBellGen M L a).IsHermitian := by
  rcases a with (i | i) | (j | j)
  · exact isHermitian_twoBlockPauli (hM.isGeneratedBy.isHermitian i) GenPauli.isHermitian_one
  · exact isHermitian_twoBlockPauli GenPauli.isHermitian_one (hM.isGeneratedBy.isHermitian i)
  · exact isHermitian_twoBlockPauli (L.isHermitian_xbar j) (L.isHermitian_xbar j)
  · exact isHermitian_twoBlockPauli (L.isHermitian_zbar j) (L.isHermitian_zbar j)

private theorem knillBellGen_commute {S : StabCode ι} {M : κ → Pauli ι} (hM : S.IsBasis M)
    (L : S.LogicalFrame lam) (a b : (κ ⊕ κ) ⊕ (lam ⊕ lam)) :
    Commute (knillBellGen M L a) (knillBellGen M L b) := by
  have hMx : ∀ i j, Symp.form (M i).toSymp (L.xbar j).toSymp = 0 := fun i j =>
    Pauli.commute_iff.1 (L.xbar_mem j (M i) (hM.isGeneratedBy.mem i))
  have hMz : ∀ i j, Symp.form (M i).toSymp (L.zbar j).toSymp = 0 := fun i j =>
    Pauli.commute_iff.1 (L.zbar_mem j (M i) (hM.isGeneratedBy.mem i))
  have hxM : ∀ j i, Symp.form (L.xbar j).toSymp (M i).toSymp = 0 := fun j i => by
    rw [Symp.form_comm]; exact hMx i j
  have hzM : ∀ j i, Symp.form (L.zbar j).toSymp (M i).toSymp = 0 := fun j i => by
    rw [Symp.form_comm]; exact hMz i j
  rw [Pauli.commute_iff]
  rcases a with (i₁ | i₁) | (j₁ | j₁) <;> rcases b with (i₂ | i₂) | (j₂ | j₂) <;>
    simp only [knillBellGen, form_twoBlockPauli]
  · simp [Pauli.commute_iff.1 (hM.isGeneratedBy.commute i₁ i₂)]
  · simp
  · simp [hMx i₁ j₂]
  · simp [hMz i₁ j₂]
  · simp
  · simp [Pauli.commute_iff.1 (hM.isGeneratedBy.commute i₁ i₂)]
  · simp [hMx i₁ j₂]
  · simp [hMz i₁ j₂]
  · simp [hxM j₁ i₂]
  · simp [hxM j₁ i₂]
  · simp [F2.add_self]
  · simp [F2.add_self]
  · simp [hzM j₁ i₂]
  · simp [hzM j₁ i₂]
  · simp [F2.add_self]
  · simp [F2.add_self]

private theorem knillBellGen_isIndependent [Finite κ] {S : StabCode ι} {M : κ → Pauli ι}
    (hM : S.IsBasis M) (L : S.LogicalFrame lam) :
    GenPauli.IsIndependent (knillBellGen M L) := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  rw [GenPauli.isIndependent_iff, linearIndependent_iff']
  intro s f hsum
  let g : (κ ⊕ κ) ⊕ (lam ⊕ lam) → F2 := fun a => if a ∈ s then f a else 0
  have htot : ∑ a : (κ ⊕ κ) ⊕ (lam ⊕ lam), g a • (knillBellGen M L a).toSymp = 0 := by
    rw [← hsum]
    simp [g]
  let vf : Symp ι F2 :=
    (∑ i : κ, g (.inl (.inl i)) • (M i).toSymp) +
      (∑ j : lam, g (.inr (.inl j)) • (L.xbar j).toSymp) +
      (∑ j : lam, g (.inr (.inr j)) • (L.zbar j).toSymp)
  let vt : Symp ι F2 :=
    (∑ i : κ, g (.inl (.inr i)) • (M i).toSymp) +
      (∑ j : lam, g (.inr (.inl j)) • (L.xbar j).toSymp) +
      (∑ j : lam, g (.inr (.inr j)) • (L.zbar j).toSymp)
  have htoSymp_inl : ∀ (P : Pauli (Bool × ι)) (p : Bool × ι), P.toSymp (Sum.inl p) = P.x p :=
    fun _ _ => rfl
  have htoSymp_inr : ∀ (P : Pauli (Bool × ι)) (p : Bool × ι), P.toSymp (Sum.inr p) = P.z p :=
    fun _ _ => rfl
  have htoSymp_inl' : ∀ (P : Pauli ι) (q : ι), P.toSymp (Sum.inl q) = P.x q := fun _ _ => rfl
  have htoSymp_inr' : ∀ (P : Pauli ι) (q : ι), P.toSymp (Sum.inr q) = P.z q := fun _ _ => rfl
  have hvf : vf = 0 := by
    apply Symp.ext_xz
    · ext q
      have hq := congrFun htot (Sum.inl (false, q))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type,
        knillBellGen, htoSymp_inl, twoBlockPauli_x, Bool.false_eq_true, ↓reduceIte,
        GenPauli.one_x, smul_zero, Finset.sum_const_zero, add_zero] at hq
      simpa [vf, map_add, map_sum, map_smul, Finset.sum_apply, htoSymp_inl', add_assoc] using hq
    · ext q
      have hq := congrFun htot (Sum.inr (false, q))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type,
        knillBellGen, htoSymp_inr, twoBlockPauli_z, Bool.false_eq_true, ↓reduceIte,
        GenPauli.one_z, smul_zero, Finset.sum_const_zero, add_zero] at hq
      simpa [vf, map_add, map_sum, map_smul, Finset.sum_apply, htoSymp_inr', add_assoc] using hq
  have hvt : vt = 0 := by
    apply Symp.ext_xz
    · ext q
      have hq := congrFun htot (Sum.inl (true, q))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type,
        knillBellGen, htoSymp_inl, twoBlockPauli_x, ↓reduceIte,
        GenPauli.one_x, smul_zero, Finset.sum_const_zero, zero_add] at hq
      simpa [vt, map_add, map_sum, map_smul, Finset.sum_apply, htoSymp_inl', add_assoc] using hq
    · ext q
      have hq := congrFun htot (Sum.inr (true, q))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Fintype.sum_sum_type,
        knillBellGen, htoSymp_inr, twoBlockPauli_z, ↓reduceIte,
        GenPauli.one_z, smul_zero, Finset.sum_const_zero, zero_add] at hq
      simpa [vt, map_add, map_sum, map_smul, Finset.sum_apply, htoSymp_inr', add_assoc] using hq
  have hgx : ∀ k : lam, g (.inr (.inl k)) = 0 := fun k => by
    have hk := congrArg (fun v : Symp ι F2 => Symp.form v (L.zbar k).toSymp) hvf
    simp only [vf, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, map_zero, smul_eq_mul] at hk
    have h1 : ∀ i : κ, Symp.form (M i).toSymp (L.zbar k).toSymp = 0 := fun i =>
      Pauli.commute_iff.1 (L.zbar_mem k (M i) (hM.isGeneratedBy.mem i))
    have h2 : ∀ j : lam, Symp.form (L.zbar j).toSymp (L.zbar k).toSymp = 0 := fun j =>
      L.isSymplecticFamily.apply_z_z j k
    have h3 : ∀ j : lam, Symp.form (L.xbar j).toSymp (L.zbar k).toSymp =
        if j = k then 1 else 0 := fun j => by
      rw [Symp.form_comm, L.isSymplecticFamily.apply_z_x k j]
      simp [eq_comm]
    simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  have hgz : ∀ k : lam, g (.inr (.inr k)) = 0 := fun k => by
    have hk := congrArg (fun v : Symp ι F2 => Symp.form v (L.xbar k).toSymp) hvf
    simp only [vf, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.zero_apply, map_zero, smul_eq_mul] at hk
    have h1 : ∀ i : κ, Symp.form (M i).toSymp (L.xbar k).toSymp = 0 := fun i =>
      Pauli.commute_iff.1 (L.xbar_mem k (M i) (hM.isGeneratedBy.mem i))
    have h2 : ∀ j : lam, Symp.form (L.xbar j).toSymp (L.xbar k).toSymp = 0 := fun j =>
      L.isSymplecticFamily.apply_x_x j k
    have h3 : ∀ j : lam, Symp.form (L.zbar j).toSymp (L.xbar k).toSymp =
        if j = k then 1 else 0 := fun j => L.isSymplecticFamily.apply_z_x j k
    simp only [h1, h2, h3, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    exact hk
  have hgl : ∀ i : κ, g (.inl (.inl i)) = 0 := by
    simp only [vf, hgx, hgz, zero_smul, Finset.sum_const_zero, add_zero] at hvf
    intro i
    exact linearIndependent_iff'.1 hM.isIndependent Finset.univ (fun k => g (.inl (.inl k)))
      hvf i (Finset.mem_univ i)
  have hgr : ∀ i : κ, g (.inl (.inr i)) = 0 := by
    simp only [vt, hgx, hgz, zero_smul, Finset.sum_const_zero, add_zero] at hvt
    intro i
    exact linearIndependent_iff'.1 hM.isIndependent Finset.univ (fun k => g (.inl (.inr k)))
      hvt i (Finset.mem_univ i)
  intro a ha
  have hga : g a = 0 := by
    rcases a with (i | i) | (j | j)
    · exact hgl i
    · exact hgr i
    · exact hgx j
    · exact hgz j
  simpa [g, ha] using hga

/-- The encoded logical Bell pair stabilizer on two code blocks `(anc1, anc2) = Bool × ι`,
generated by `S ⊗ 1`, `1 ⊗ S`, `X̄_j ⊗ X̄_j`, and `Z̄_j ⊗ Z̄_j`
(Gottesman, Section 11.3, p. 191). -/
noncomputable def knillBellStab (S : StabCode ι) (L : S.LogicalFrame lam) :
    StabCode (Bool × ι) :=
  StabCode.ofGenerators (knillBellGen S.exists_isBasis.choose L)
    (knillBellGen_isHermitian S.exists_isBasis.choose_spec L)
    (knillBellGen_commute S.exists_isBasis.choose_spec L)
    (knillBellGen_isIndependent S.exists_isBasis.choose_spec L)

/-- The encoded logical Bell pair stabilizer has full rank `2 n`. -/
theorem rank_knillBellStab (S : StabCode ι) (L : S.LogicalFrame lam) :
    (knillBellStab S L).rank = 2 * Fintype.card ι := by
  have hB := StabCode.ofGenerators_isBasis (knillBellGen S.exists_isBasis.choose L)
    (knillBellGen_isHermitian S.exists_isBasis.choose_spec L)
    (knillBellGen_commute S.exists_isBasis.choose_spec L)
    (knillBellGen_isIndependent S.exists_isBasis.choose_spec L)
  have hcard := hB.card_eq
  have hrk := S.rank_add_numLogical
  simp only [Fintype.card_sum, Fintype.card_fin, L.card_eq] at hcard
  change (StabCode.ofGenerators _ _ _ _).rank = 2 * Fintype.card ι
  omega

/-- The encoded logical Bell pair stabilizer encodes `0` logical qubits
(a unique stabilizer state). -/
theorem numLogical_knillBellStab (S : StabCode ι) (L : S.LogicalFrame lam) :
    (knillBellStab S L).numLogical = 0 := by
  have h := (knillBellStab S L).rank_add_numLogical
  rw [rank_knillBellStab, Fintype.card_prod, Fintype.card_bool] at h
  omega

/-- The code space of the encoded logical Bell pair is one-dimensional. -/
theorem finrank_codeSpace_knillBellStab [DecidableEq ι] (S : StabCode ι) (L : S.LogicalFrame lam) :
    Module.finrank ℂ (knillBellStab S L).codeSpace = 1 :=
  (knillBellStab S L).finrank_codeSpace_eq_one_iff.2 (numLogical_knillBellStab S L)

/-- Every `P ⊗ 1` with `P ∈ S` lies in `knillBellStab S L`. -/
theorem twoBlockPauli_left_mem_knillBellStab {S : StabCode ι} (L : S.LogicalFrame lam)
    {P : Pauli ι} (hP : P ∈ S) : twoBlockPauli (P, 1) ∈ knillBellStab S L := by
  have hgen := S.exists_isBasis.choose_spec.isGeneratedBy
  rw [← StabCode.mem_toSubgroup, ← hgen] at hP
  induction hP using Subgroup.closure_induction with
  | mem Q hQ =>
    rcases hQ with ⟨i, rfl⟩
    exact Subgroup.subset_closure ⟨.inl (.inl i), rfl⟩
  | one =>
    rw [show (twoBlockPauli (1, 1) : Pauli (Bool × ι)) = 1 from map_one twoBlockPauli]
    exact one_mem _
  | mul Q R _ _ hQ hR =>
    have hmul : twoBlockPauli (Q * R, 1) = twoBlockPauli (Q, 1) * twoBlockPauli (R, 1) := by
      rw [← map_mul]; simp
    rw [hmul]
    exact mul_mem hQ hR
  | inv Q _ hQ =>
    have hinv : twoBlockPauli (Q⁻¹, 1) = (twoBlockPauli (Q, 1))⁻¹ := by
      rw [← map_inv]; simp
    rw [hinv]
    exact inv_mem hQ

/-- Every `1 ⊗ P` with `P ∈ S` lies in `knillBellStab S L`. -/
theorem twoBlockPauli_right_mem_knillBellStab {S : StabCode ι} (L : S.LogicalFrame lam)
    {P : Pauli ι} (hP : P ∈ S) : twoBlockPauli (1, P) ∈ knillBellStab S L := by
  have hgen := S.exists_isBasis.choose_spec.isGeneratedBy
  rw [← StabCode.mem_toSubgroup, ← hgen] at hP
  induction hP using Subgroup.closure_induction with
  | mem Q hQ =>
    rcases hQ with ⟨i, rfl⟩
    exact Subgroup.subset_closure ⟨.inl (.inr i), rfl⟩
  | one =>
    rw [show (twoBlockPauli (1, 1) : Pauli (Bool × ι)) = 1 from map_one twoBlockPauli]
    exact one_mem _
  | mul Q R _ _ hQ hR =>
    have hmul : twoBlockPauli (1, Q * R) = twoBlockPauli (1, Q) * twoBlockPauli (1, R) := by
      rw [← map_mul]; simp
    rw [hmul]
    exact mul_mem hQ hR
  | inv Q _ hQ =>
    have hinv : twoBlockPauli (1, Q⁻¹) = (twoBlockPauli (1, Q))⁻¹ := by
      rw [← map_inv]; simp
    rw [hinv]
    exact inv_mem hQ

/-- Every logical `X̄_j ⊗ X̄_j` lies in `knillBellStab S L`. -/
theorem xbar_pair_mem_knillBellStab {S : StabCode ι} (L : S.LogicalFrame lam) (j : lam) :
    twoBlockPauli (L.xbar j, L.xbar j) ∈ knillBellStab S L :=
  Subgroup.subset_closure ⟨.inr (.inl j), rfl⟩

/-- Every logical `Z̄_j ⊗ Z̄_j` lies in `knillBellStab S L`. -/
theorem zbar_pair_mem_knillBellStab {S : StabCode ι} (L : S.LogicalFrame lam) (j : lam) :
    twoBlockPauli (L.zbar j, L.zbar j) ∈ knillBellStab S L :=
  Subgroup.subset_closure ⟨.inr (.inr j), rfl⟩

end KnillBellStab

/-- Product of a data state `ψ` on block `0` with a two-block Bell state `φ` on blocks `(1, 2)`
of `Fin 3 × ι`. -/
def tensorDataBell (ψ : (ι → F2) → ℂ) (φ : (Bool × ι → F2) → ℂ) : (Fin 3 × ι → F2) → ℂ :=
  fun s => ψ (fun i => s (0, i)) * φ (fun p => if p.1 then s (2, p.2) else s (1, p.2))

private def threeBlockEquiv (ι : Type*) : (Fin 3 × ι → F2) ≃ (ι → F2) × (Bool × ι → F2) where
  toFun s := (fun i => s (0, i), fun p => if p.1 then s (2, p.2) else s (1, p.2))
  invFun p q :=
    match q.1 with
    | ⟨0, _⟩ => p.1 q.2
    | ⟨1, _⟩ => p.2 (false, q.2)
    | ⟨2, _⟩ => p.2 (true, q.2)
  left_inv s := by
    ext ⟨c, i⟩
    fin_cases c <;> rfl
  right_inv p := by
    ext x
    · rfl
    · cases x with
      | mk b i => cases b <;> rfl

/-- Action of `blockEmbed 0 P * (blockEmbed 1 Q * blockEmbed 2 R)` on `tensorDataBell ψ φ`
factors into `P` on the data block and `twoBlockPauli (Q, R)` on blocks `(1, 2)`. -/
theorem toMatrix_threeBlock_mulVec_tensorDataBell [DecidableEq ι] (P Q R : Pauli ι)
    (ψ : (ι → F2) → ℂ) (φ : (Bool × ι → F2) → ℂ) :
    Pauli.toMatrix (blockEmbed 0 P * blockEmbed 1 Q * blockEmbed 2 R) *ᵥ tensorDataBell ψ φ =
      tensorDataBell (Pauli.toMatrix P *ᵥ ψ) (Pauli.toMatrix (twoBlockPauli (Q, R)) *ᵥ φ) := by
  let T : Pauli (Fin 3 × ι) := blockEmbed 0 P * blockEmbed 1 Q * blockEmbed 2 R
  have hTx : ∀ (c : Fin 3) (i : ι), T.x (c, i) =
      match c with
      | ⟨0, _⟩ => P.x i
      | ⟨1, _⟩ => Q.x i
      | ⟨2, _⟩ => R.x i := fun c i => by
    fin_cases c <;> simp [T]
  have hTz : ∀ (c : Fin 3) (i : ι), T.z (c, i) =
      match c with
      | ⟨0, _⟩ => P.z i
      | ⟨1, _⟩ => Q.z i
      | ⟨2, _⟩ => R.z i := fun c i => by
    fin_cases c <;> simp [T]
  have hTp : T.phase = P.phase + (Q.phase + R.phase) := by
    have hdot01 : (blockEmbed 0 P).z ⬝ᵥ (blockEmbed 1 Q).x = 0 := by
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp
    have hdot012 : (blockEmbed 0 P * blockEmbed 1 Q).z ⬝ᵥ (blockEmbed 2 R).x = 0 := by
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
      simp
    simp only [T, GenPauli.mul_phase, blockEmbed_phase, hdot01, hdot012, F2.toPhase_zero, add_zero,
      add_assoc]
  ext t
  simp only [Matrix.mulVec, dotProduct, tensorDataBell]
  have hL :
      (∑ s : Fin 3 × ι → F2, Pauli.toMatrix T t s *
        (ψ (fun i => s (0, i)) * φ (fun p => if p.1 then s (2, p.2) else s (1, p.2)))) =
      ∑ p : (ι → F2) × (Bool × ι → F2),
        (Pauli.toMatrix P (fun i => t (0, i)) p.1 * ψ p.1) *
          (Pauli.toMatrix (twoBlockPauli (Q, R))
            (fun q => if q.1 then t (2, q.2) else t (1, q.2)) p.2 * φ p.2) := by
    refine Fintype.sum_equiv (threeBlockEquiv ι) _ _ fun s => ?_
    rw [Pauli.toMatrix_apply, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
    have hcond : t = s + T.x ↔
        (fun i => t (0, i)) = (fun i => s (0, i)) + P.x ∧
          (fun q : Bool × ι => if q.1 then t (2, q.2) else t (1, q.2)) =
            (fun q : Bool × ι => if q.1 then s (2, q.2) else s (1, q.2)) +
              (twoBlockPauli (Q, R)).x := by
      constructor
      · intro h
        refine ⟨funext fun i => ?_, funext fun ⟨b, i⟩ => ?_⟩
        · simpa [hTx 0 i] using congrFun h (0, i)
        · cases b
          · simpa [hTx 1 i] using congrFun h (1, i)
          · simpa [hTx 2 i] using congrFun h (2, i)
      · rintro ⟨h0, h12⟩
        ext ⟨c, i⟩
        fin_cases c
        · simpa [hTx 0 i] using congrFun h0 i
        · simpa [hTx 1 i] using congrFun h12 (false, i)
        · simpa [hTx 2 i] using congrFun h12 (true, i)
    have hdot : T.z ⬝ᵥ s =
        P.z ⬝ᵥ (fun i => s (0, i)) +
          (twoBlockPauli (Q, R)).z ⬝ᵥ (fun q => if q.1 then s (2, q.2) else s (1, q.2)) := by
      rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [hTz 0, hTz 1, hTz 2, twoBlockPauli_z, ↓reduceIte, Bool.false_eq_true]
      ring
    have hphase : Complex.I ^ (P.phase + (Q.phase + R.phase)).val =
        Complex.I ^ P.phase.val * Complex.I ^ (Q.phase + R.phase).val := by
      rw [← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply,
        AddChar.map_add_eq_mul]
    have hsign : (-1 : ℂ) ^ (P.z ⬝ᵥ (fun i => s (0, i)) +
        (twoBlockPauli (Q, R)).z ⬝ᵥ (fun q => if q.1 then s (2, q.2) else s (1, q.2))).val =
        (-1 : ℂ) ^ (P.z ⬝ᵥ (fun i => s (0, i))).val *
          (-1 : ℂ) ^ ((twoBlockPauli (Q, R)).z ⬝ᵥ
            (fun q => if q.1 then s (2, q.2) else s (1, q.2))).val := by
      rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
        map_add, AddChar.map_add_eq_mul]
    simp only [hcond, hTp, hdot, twoBlockPauli_phase]
    by_cases h1 : (fun i => t (0, i)) = (fun i => s (0, i)) + P.x <;>
      by_cases h2 : (fun q : Bool × ι => if q.1 then t (2, q.2) else t (1, q.2)) =
          (fun q : Bool × ι => if q.1 then s (2, q.2) else s (1, q.2)) + (twoBlockPauli (Q, R)).x
    · simp only [h1, h2, and_self, ↓reduceIte, hphase, hsign, threeBlockEquiv, Equiv.coe_fn_mk]
      ring
    · simp [h1, h2, threeBlockEquiv]
    · simp [h1, h2, threeBlockEquiv]
    · simp [h1, h2, threeBlockEquiv]
  rw [hL, Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]

/-- The transversal Bell measurement observables on blocks `(0, 1)` (`data` and `anc1`):
`X_{(0,i)} X_{(1,i)}` (`false`) and `Z_{(0,i)} Z_{(1,i)}` (`true`)
(Gottesman, Section 11.3, pp. 191–192). -/
def bellOp [DecidableEq ι] : Bool × ι → Pauli (Fin 3 × ι)
  | (false, i) => Pauli.X (0, i) * Pauli.X (1, i)
  | (true, i) => Pauli.Z (0, i) * Pauli.Z (1, i)

theorem bellOp_isHermitian [DecidableEq ι] (p : Bool × ι) : (bellOp p).IsHermitian := by
  rcases p with ⟨b, i⟩
  cases b
  · exact (Pauli.isHermitian_X (0, i)).mul (Pauli.isHermitian_X (1, i))
      (by rw [Pauli.commute_iff, GenPauli.X_def, GenPauli.X_def, GenPauli.toSymp_ofX,
            GenPauli.toSymp_ofX, Symp.form_mk]; simp)
  · exact (Pauli.isHermitian_Z (0, i)).mul (Pauli.isHermitian_Z (1, i))
      (by rw [Pauli.commute_iff, GenPauli.Z_def, GenPauli.Z_def, GenPauli.toSymp_ofZ,
            GenPauli.toSymp_ofZ, Symp.form_mk]; simp)

theorem bellOp_commute [DecidableEq ι] (p q : Bool × ι) : Commute (bellOp p) (bellOp q) := by
  rw [Pauli.commute_iff]
  rcases p with ⟨b₁, i⟩; rcases q with ⟨b₂, j⟩
  cases b₁ <;> cases b₂
  · simp [bellOp, GenPauli.X_def, GenPauli.toSymp_ofX, Symp.form_mk]
  · simp only [bellOp, GenPauli.toSymp_mul, GenPauli.X_def, GenPauli.Z_def, GenPauli.toSymp_ofX,
      GenPauli.toSymp_ofZ, map_add, LinearMap.add_apply, Symp.form_mk, zero_dotProduct, sub_zero,
      dotProduct_single, Pi.single_apply, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, false_and,
      ↓reduceIte, true_and, mul_one, zero_add, add_zero]
    exact F2.add_self _
  · simp only [bellOp, GenPauli.toSymp_mul, GenPauli.X_def, GenPauli.Z_def, GenPauli.toSymp_ofX,
      GenPauli.toSymp_ofZ, map_add, LinearMap.add_apply, Symp.form_mk, zero_dotProduct, zero_sub,
      F2.neg_eq, dotProduct_single, Pi.single_apply, Prod.mk.injEq, Fin.isValue, Fin.reduceEq,
      false_and, ↓reduceIte, true_and, mul_one, zero_add, add_zero]
    exact F2.add_self _
  · simp [bellOp, GenPauli.Z_def, GenPauli.toSymp_ofZ, Symp.form_mk]

/-- The joint projector onto transversal Bell measurement outcomes `(m_x, m_z)` on blocks `(0, 1)`
of `Fin 3 × ι` (Gottesman, Section 11.3, p. 192). -/
noncomputable def bellMeasProj [DecidableEq ι] (m_x m_z : ι → F2) :
    Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ :=
  jointMeasProj bellOp bellOp_commute (fun p => if p.1 then m_z p.2 else m_x p.2)

/-- The classical parity bit of `P ⊗ P` extracted from transversal Bell measurement outcomes
`(m_x, m_z)` for any Hermitian Pauli operator `P`: `P.x · m_x + P.z · m_z + P.x · P.z`
(where `P.x · P.z` accounts for the minus sign in `Y ⊗ Y = -(X ⊗ X)(Z ⊗ Z)`). -/
def bellOutcomeBit (m_x m_z : ι → F2) (P : Pauli ι) : F2 :=
  P.x ⬝ᵥ m_x + P.z ⬝ᵥ m_z + P.x ⬝ᵥ P.z

/-- Transversal Bell measurement on blocks `(0, 1)` commutes with every operator on block `2`. -/
theorem commute_bellMeasProj_blockEmbed_two [DecidableEq ι] (m_x m_z : ι → F2) (Q : Pauli ι) :
    Commute (bellMeasProj m_x m_z) (Pauli.toMatrix (blockEmbed 2 Q)) := by
  refine commute_jointMeasProj_toMatrix bellOp bellOp_commute _ fun p => ?_
  rw [Pauli.commute_iff]
  rcases p with ⟨b, i⟩
  cases b <;>
    simp [bellOp, GenPauli.toSymp_mul, GenPauli.X_def, GenPauli.Z_def, GenPauli.toSymp_ofX,
      GenPauli.toSymp_ofZ, Symp.form_apply, single_dotProduct]

private theorem pair_ofX_eq_noncommProd [DecidableEq ι] (x : ι → F2) :
    blockEmbed 0 (Pauli.ofX x) * blockEmbed 1 (Pauli.ofX x) =
      ((Finset.univ.filter fun i : ι => x i = 1).image (fun i => (false, i))).noncommProd
        bellOp (setPairwise_commute_fun bellOp_commute _) := by
  have hS : ∀ S : Finset ι,
      blockEmbed 0 (Pauli.ofX fun i => if i ∈ S then 1 else 0) *
        blockEmbed 1 (Pauli.ofX fun i => if i ∈ S then 1 else 0) =
      (S.image (fun i => (false, i))).noncommProd
        bellOp (setPairwise_commute_fun bellOp_commute _) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      ext ⟨c, i⟩
      · simp
      · simp
      · simp [dotProduct, Fintype.sum_prod_type]
    | insert a S ha ih =>
      have ha' : (false, a) ∉ S.image (fun i => (false, i)) := by
        simp [ha]
      rw [Finset.image_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ ha', ← ih]
      ext ⟨c, i⟩
      · fin_cases c
        · by_cases hia : i = a
          · subst hia; simp [bellOp, ha]
          · simp [bellOp, hia]
        · by_cases hia : i = a
          · subst hia; simp [bellOp, ha]
          · simp [bellOp, hia]
        · simp [bellOp]
      · fin_cases c <;> simp [bellOp]
      · simp [bellOp, dotProduct, Fintype.sum_prod_type]
  have hx : x = fun i => if i ∈ Finset.univ.filter (fun i : ι => x i = 1) then 1 else 0 := by
    ext i
    rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h]
  conv_lhs => rw [hx]
  exact hS _

private theorem pair_ofZ_eq_noncommProd [DecidableEq ι] (z : ι → F2) :
    blockEmbed 0 (Pauli.ofZ z) * blockEmbed 1 (Pauli.ofZ z) =
      ((Finset.univ.filter fun i : ι => z i = 1).image (fun i => (true, i))).noncommProd
        bellOp (setPairwise_commute_fun bellOp_commute _) := by
  have hS : ∀ S : Finset ι,
      blockEmbed 0 (Pauli.ofZ fun i => if i ∈ S then 1 else 0) *
        blockEmbed 1 (Pauli.ofZ fun i => if i ∈ S then 1 else 0) =
      (S.image (fun i => (true, i))).noncommProd
        bellOp (setPairwise_commute_fun bellOp_commute _) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      ext ⟨c, i⟩
      · simp
      · simp
      · simp [dotProduct, Fintype.sum_prod_type]
    | insert a S ha ih =>
      have ha' : (true, a) ∉ S.image (fun i => (true, i)) := by
        simp [ha]
      rw [Finset.image_insert, Finset.noncommProd_insert_of_notMem _ _ _ _ ha', ← ih]
      ext ⟨c, i⟩
      · fin_cases c <;> simp [bellOp]
      · fin_cases c
        · by_cases hia : i = a
          · subst hia; simp [bellOp, ha]
          · simp [bellOp, hia]
        · by_cases hia : i = a
          · subst hia; simp [bellOp, ha]
          · simp [bellOp, hia]
        · simp [bellOp]
      · simp [bellOp, dotProduct, Fintype.sum_prod_type]
  have hz : z = fun i => if i ∈ Finset.univ.filter (fun i : ι => z i = 1) then 1 else 0 := by
    ext i
    rcases F2.eq_zero_or_eq_one (z i) with h | h <;> simp [h]
  conv_lhs => rw [hz]
  exact hS _

/-- **Key Knill EC algebraic identity**: for every Hermitian Pauli operator `P : Pauli ι`, the
paired operator `P ⊗ P ⊗ 1` on blocks `(0, 1)` is absorbed by `bellMeasProj m_x m_z` with sign
`(-1)^(bellOutcomeBit m_x m_z P)`. -/
theorem bellMeasProj_mul_pair [DecidableEq ι] (m_x m_z : ι → F2) {P : Pauli ι}
    (hP : P.IsHermitian) :
    bellMeasProj m_x m_z * Pauli.toMatrix (blockEmbed 0 P * blockEmbed 1 P) =
      ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z P).val) • bellMeasProj m_x m_z := by
  have hfac : blockEmbed 0 P * blockEmbed 1 P =
      Pauli.scalar (F2.toPhase (P.x ⬝ᵥ P.z)) *
        (blockEmbed 0 (Pauli.ofX P.x) * blockEmbed 1 (Pauli.ofX P.x)) *
        (blockEmbed 0 (Pauli.ofZ P.z) * blockEmbed 1 (Pauli.ofZ P.z)) := by
    have hphase : P.phase + P.phase = F2.toPhase (P.x ⬝ᵥ P.z) := by
      rw [dotProduct_comm]
      exact Pauli.isHermitian_iff_phase.1 hP
    ext ⟨c, i⟩
    · fin_cases c <;> simp
    · fin_cases c <;> simp
    · have hdot0 : (blockEmbed 0 P).z ⬝ᵥ (blockEmbed 1 P).x = 0 := by
        rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; simp
      have hdot1 : (Pauli.scalar (F2.toPhase (P.x ⬝ᵥ P.z)) *
          (blockEmbed 0 (Pauli.ofX P.x) * blockEmbed 1 (Pauli.ofX P.x))).z ⬝ᵥ
          (blockEmbed 0 (Pauli.ofZ P.z) * blockEmbed 1 (Pauli.ofZ P.z)).x = 0 := by
        rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; simp
      have hdot2 : (blockEmbed 0 (Pauli.ofX P.x)).z ⬝ᵥ (blockEmbed 1 (Pauli.ofX P.x)).x = 0 := by
        rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; simp
      have hdot3 : (blockEmbed 0 (Pauli.ofZ P.z)).z ⬝ᵥ (blockEmbed 1 (Pauli.ofZ P.z)).x = 0 := by
        rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]; simp
      simp only [GenPauli.mul_phase, blockEmbed_phase, GenPauli.scalar_phase, GenPauli.ofX_phase,
        GenPauli.ofZ_phase, GenPauli.scalar_z, zero_dotProduct, hdot0, hdot1, hdot2, hdot3,
        F2.toPhase_zero, add_zero]
      exact hphase
  rw [hfac, map_mul, map_mul, Pauli.toMatrix_scalar, ← Pauli.phaseChar_apply,
    Pauli.phaseChar_toPhase, pair_ofX_eq_noncommProd, pair_ofZ_eq_noncommProd, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc (bellMeasProj m_x m_z)]
  unfold bellMeasProj
  rw [jointMeasProj_mul_toMatrix_prod bellOp bellOp_isHermitian bellOp_commute, Matrix.smul_mul,
    jointMeasProj_mul_toMatrix_prod bellOp bellOp_isHermitian bellOp_commute, smul_smul, smul_smul]
  have hsumX : ∑ p ∈ (Finset.univ.filter fun i : ι => P.x i = 1).image (fun i => (false, i)),
      (if p.1 then m_z p.2 else m_x p.2) = P.x ⬝ᵥ m_x := by
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp only [Bool.false_eq_true, ↓reduceIte, dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (P.x i) with h | h <;> simp [h]
  have hsumZ : ∑ p ∈ (Finset.univ.filter fun i : ι => P.z i = 1).image (fun i => (true, i)),
      (if p.1 then m_z p.2 else m_x p.2) = P.z ⬝ᵥ m_z := by
    rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    simp only [↓reduceIte, dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F2.eq_zero_or_eq_one (P.z i) with h | h <;> simp [h]
  rw [hsumX, hsumZ, bellOutcomeBit, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
    ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, map_add F2.toPhase, map_add F2.toPhase,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  congr 1
  ring

section KnillMain

variable [DecidableEq ι] [Fintype lam]

/-- **Knill EC exact stabilizer syndrome extraction (Gottesman, Section 11.3, p. 192)**:
for any stabilizer code `S`, codeword `ψ ∈ S.codeSpace`, logical Bell state
`φ ∈ (knillBellStab S L).codeSpace`, and block Pauli errors `E_0, E_1, E_2`, any transversal Bell
measurement outcome `(m_x, m_z)` occurring with nonzero amplitude extracts the exact stabilizer
syndrome `bellOutcomeBit m_x m_z M = Symp.form M.toSymp (E_0 * E_1).toSymp` for EVERY `M ∈ S`. -/
theorem knillEC_syndrome_extraction {S : StabCode ι} {L : S.LogicalFrame lam}
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    {φ : (Bool × ι → F2) → ℂ} (hφ : φ ∈ (knillBellStab S L).codeSpace)
    (E_0 E_1 E_2 : Pauli ι) (m_x m_z : ι → F2)
    (hne : bellMeasProj m_x m_z *ᵥ
      (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2) *ᵥ
        tensorDataBell ψ φ) ≠ 0)
    {M : Pauli ι} (hM : M ∈ S) :
    bellOutcomeBit m_x m_z M = Symp.form M.toSymp (E_0 * E_1).toSymp := by
  let E : Pauli (Fin 3 × ι) := blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2
  let Φ₀ : (Fin 3 × ι → F2) → ℂ := tensorDataBell ψ φ
  let χ : (Fin 3 × ι → F2) → ℂ := bellMeasProj m_x m_z *ᵥ (Pauli.toMatrix E *ᵥ Φ₀)
  have h1 : bellMeasProj m_x m_z *ᵥ
      (Pauli.toMatrix (blockEmbed 0 M * blockEmbed 1 M) *ᵥ (Pauli.toMatrix E *ᵥ Φ₀)) =
      ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z M).val) • χ := by
    rw [Matrix.mulVec_mulVec _ (bellMeasProj m_x m_z),
      bellMeasProj_mul_pair m_x m_z (S.isHermitian hM), Matrix.smul_mulVec]
  have hform : Symp.form (blockEmbed 0 M * blockEmbed 1 M).toSymp E.toSymp =
      Symp.form M.toSymp (E_0 * E_1).toSymp := by
    simp only [E, GenPauli.toSymp_mul, map_add, LinearMap.add_apply,
      form_blockEmbed_same, form_blockEmbed_of_ne (by decide : (0 : Fin 3) ≠ 1),
      form_blockEmbed_of_ne (by decide : (0 : Fin 3) ≠ 2),
      form_blockEmbed_of_ne (by decide : (1 : Fin 3) ≠ 0),
      form_blockEmbed_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add]
  have hfix : Pauli.toMatrix (blockEmbed 0 M * blockEmbed 1 M) *ᵥ Φ₀ = Φ₀ := by
    have hmul : blockEmbed 0 M * blockEmbed 1 M =
        blockEmbed 0 M * blockEmbed 1 M * blockEmbed 2 1 := by simp
    rw [hmul, toMatrix_threeBlock_mulVec_tensorDataBell, hψ M hM,
      hφ _ (twoBlockPauli_left_mem_knillBellStab L hM)]
  have h2 : bellMeasProj m_x m_z *ᵥ
      (Pauli.toMatrix (blockEmbed 0 M * blockEmbed 1 M) *ᵥ (Pauli.toMatrix E *ᵥ Φ₀)) =
      ((-1 : ℂ) ^ (Symp.form M.toSymp (E_0 * E_1).toSymp).val) • χ := by
    rw [Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 0 M * blockEmbed 1 M)),
      GenPauli.toMatrix_mul_comm, hform, Pauli.phaseChar_toPhase, Matrix.smul_mulVec,
      Matrix.mulVec_smul, ← Matrix.mulVec_mulVec _ (Pauli.toMatrix E), hfix]
  exact neg_one_val_eq_of_smul_eq hne (h1.symm.trans h2)

/-- **Knill EC output stabilizer on `anc2`**: the post-measurement state has stabilizer syndrome
determined SOLELY by `E_2` (completely independent of `E_0` and `E_1`); when `E_2 = 1`, `anc2` is
cleanly in `S.codeSpace`. -/
theorem knillEC_anc2_stabilizer {S : StabCode ι} {L : S.LogicalFrame lam}
    {ψ : (ι → F2) → ℂ} {φ : (Bool × ι → F2) → ℂ} (hφ : φ ∈ (knillBellStab S L).codeSpace)
    (E_0 E_1 E_2 : Pauli ι) (m_x m_z : ι → F2) {M : Pauli ι} (hM : M ∈ S) :
    Pauli.toMatrix (blockEmbed 2 M) *ᵥ
        (bellMeasProj m_x m_z *ᵥ
          (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2) *ᵥ
            tensorDataBell ψ φ)) =
      ((-1 : ℂ) ^ (Symp.form M.toSymp E_2.toSymp).val) •
        (bellMeasProj m_x m_z *ᵥ
          (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2) *ᵥ
            tensorDataBell ψ φ)) := by
  let E : Pauli (Fin 3 × ι) := blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2
  have hform : Symp.form (blockEmbed 2 M).toSymp E.toSymp = Symp.form M.toSymp E_2.toSymp := by
    simp only [E, GenPauli.toSymp_mul, map_add,
      form_blockEmbed_same, form_blockEmbed_of_ne (by decide : (2 : Fin 3) ≠ 0),
      form_blockEmbed_of_ne (by decide : (2 : Fin 3) ≠ 1), zero_add]
  have hfix : Pauli.toMatrix (blockEmbed 2 M) *ᵥ tensorDataBell ψ φ = tensorDataBell ψ φ := by
    have hmul : blockEmbed 2 M = blockEmbed 0 1 * blockEmbed 1 1 * blockEmbed 2 M := by simp
    rw [hmul, toMatrix_threeBlock_mulVec_tensorDataBell, map_one, Matrix.one_mulVec,
      hφ _ (twoBlockPauli_right_mem_knillBellStab L hM)]
  rw [Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 M)),
    ← (commute_bellMeasProj_blockEmbed_two m_x m_z M).eq,
    ← Matrix.mulVec_mulVec _ (bellMeasProj m_x m_z),
    Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 M)),
    GenPauli.toMatrix_mul_comm, hform, Pauli.phaseChar_toPhase, Matrix.smul_mulVec,
    Matrix.mulVec_smul, ← Matrix.mulVec_mulVec _ (Pauli.toMatrix E), hfix]

/-- **Knill EC logical teleportation identity (Gottesman, Section 11.3, p. 192)**:
for any Hermitian operator `Q` whose pair `Q ⊗ Q` stabilizes `|Φ̄^+⟩` (in particular every
`L.xbar j` and `L.zbar j`), acting with `Q` on the output block `anc2` after Bell measurement
equals acting with `Q` on the input state `ψ` on block `0` before teleportation, up to the sign
`(-1)^(bellOutcomeBit m_x m_z Q + Symp.form Q (E_0 * E_1 * E_2))`. -/
theorem knillEC_logical_teleportation {S : StabCode ι} {L : S.LogicalFrame lam}
    {ψ : (ι → F2) → ℂ} {φ : (Bool × ι → F2) → ℂ} (hφ : φ ∈ (knillBellStab S L).codeSpace)
    (E_0 E_1 E_2 : Pauli ι) (m_x m_z : ι → F2) {Q : Pauli ι} (hQh : Q.IsHermitian)
    (hQpair : twoBlockPauli (Q, Q) ∈ knillBellStab S L) :
    Pauli.toMatrix (blockEmbed 2 Q) *ᵥ
        (bellMeasProj m_x m_z *ᵥ
          (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2) *ᵥ
            tensorDataBell ψ φ)) =
      ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q +
          Symp.form Q.toSymp (E_0 * E_1 * E_2).toSymp).val) •
        (bellMeasProj m_x m_z *ᵥ
          (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2) *ᵥ
            tensorDataBell (Pauli.toMatrix Q *ᵥ ψ) φ)) := by
  let E : Pauli (Fin 3 × ι) := blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 E_2
  let Φ₀ : (Fin 3 × ι → F2) → ℂ := tensorDataBell ψ φ
  have hQsq : blockEmbed 1 Q * blockEmbed 1 Q = 1 :=
    GenPauli.isHermitian_iff_mul_self.1 (isHermitian_blockEmbed 1 hQh)
  have hsplit : (blockEmbed 0 Q * blockEmbed 1 Q) * (blockEmbed 1 Q * blockEmbed 2 Q) =
      blockEmbed 0 Q * blockEmbed 2 Q := by
    calc (blockEmbed 0 Q * blockEmbed 1 Q) * (blockEmbed 1 Q * blockEmbed 2 Q)
        = blockEmbed 0 Q * ((blockEmbed 1 Q * blockEmbed 1 Q) * blockEmbed 2 Q) := by group
      _ = blockEmbed 0 Q * blockEmbed 2 Q := by rw [hQsq, one_mul]
  have hcomm12 : Commute (blockEmbed 0 Q * blockEmbed 1 Q) (blockEmbed 2 Q) :=
    Commute.mul_left (commute_blockEmbed_of_ne (by decide) Q Q)
      (commute_blockEmbed_of_ne (by decide) Q Q)
  have habsorb : bellMeasProj m_x m_z * Pauli.toMatrix (blockEmbed 2 Q) =
      ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val) •
        (bellMeasProj m_x m_z *
          Pauli.toMatrix (blockEmbed 0 Q * blockEmbed 1 Q * blockEmbed 2 Q)) := by
    have hsign : (-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val *
        (-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc bellMeasProj m_x m_z * Pauli.toMatrix (blockEmbed 2 Q)
        = (1 : ℂ) • (bellMeasProj m_x m_z * Pauli.toMatrix (blockEmbed 2 Q)) := (one_smul _ _).symm
      _ = ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val) •
            (((-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val) • bellMeasProj m_x m_z *
              Pauli.toMatrix (blockEmbed 2 Q)) := by
            rw [Matrix.smul_mul, smul_smul, hsign]
      _ = ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val) •
            (bellMeasProj m_x m_z * Pauli.toMatrix (blockEmbed 0 Q * blockEmbed 1 Q) *
              Pauli.toMatrix (blockEmbed 2 Q)) := by
            rw [bellMeasProj_mul_pair m_x m_z hQh]
      _ = ((-1 : ℂ) ^ (bellOutcomeBit m_x m_z Q).val) •
            (bellMeasProj m_x m_z *
              Pauli.toMatrix (blockEmbed 0 Q * blockEmbed 1 Q * blockEmbed 2 Q)) := by
            rw [Matrix.mul_assoc, ← map_mul]
  have hform : Symp.form (blockEmbed 0 Q * blockEmbed 1 Q * blockEmbed 2 Q).toSymp E.toSymp =
      Symp.form Q.toSymp (E_0 * E_1 * E_2).toSymp := by
    simp only [E, GenPauli.toSymp_mul, map_add, LinearMap.add_apply,
      form_blockEmbed_same,
      form_blockEmbed_of_ne (by decide : (0 : Fin 3) ≠ 1),
      form_blockEmbed_of_ne (by decide : (0 : Fin 3) ≠ 2),
      form_blockEmbed_of_ne (by decide : (1 : Fin 3) ≠ 0),
      form_blockEmbed_of_ne (by decide : (1 : Fin 3) ≠ 2),
      form_blockEmbed_of_ne (by decide : (2 : Fin 3) ≠ 0),
      form_blockEmbed_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add]
  have hact : Pauli.toMatrix (blockEmbed 0 Q * blockEmbed 1 Q * blockEmbed 2 Q) *ᵥ Φ₀ =
      tensorDataBell (Pauli.toMatrix Q *ᵥ ψ) φ := by
    rw [toMatrix_threeBlock_mulVec_tensorDataBell, hφ _ hQpair]
  rw [Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 Q)),
    ← (commute_bellMeasProj_blockEmbed_two m_x m_z Q).eq, habsorb, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec _ (bellMeasProj m_x m_z),
    Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 0 Q * blockEmbed 1 Q * blockEmbed 2 Q)),
    GenPauli.toMatrix_mul_comm, hform, Pauli.phaseChar_toPhase, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul,
    ← Matrix.mulVec_mulVec _ (Pauli.toMatrix E), hact,
    ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
    map_add, AddChar.map_add_eq_mul]

/-- **Full Knill EC with classical Pauli frame update (Gottesman, Section 11.3, pp. 191–193)**:
given a minimum-weight frame `F` for a code `S` of distance at least `2 t + 1`, if the combined
`(data, anc1)` error satisfies `(E_0 * E_1).weight ≤ t` and `E_2 = 1`, then from the Bell
measurement outcomes `(m_x, m_z)` ALONE one computes the syndrome `s_m` and logical Pauli frame
operator `frameOp` on `anc2` such that after applying `frameOp`:
1. `s_m = F.syndrome (E_0 * E_1)` (exact syndrome),
2. every stabilizer `M ∈ S` fixes `anc2` (clean codeword on `anc2`), and
3. every logical `X̄_j` and `Z̄_j` on `anc2` agrees with `X̄_j` and `Z̄_j` on the original data
   state `ψ` with zero sign discrepancy! -/
theorem knillEC_frame_update_correct [DecidableEq lam] [Finite κ] {S : StabCode ι}
    (F : S.Frame lam κ) (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    {φ : (Bool × ι → F2) → ℂ} (hφ : φ ∈ (knillBellStab S F.toLogicalFrame).codeSpace)
    {E_0 E_1 : Pauli ι} (hE : (E_0 * E_1).weight ≤ t) (m_x m_z : ι → F2)
    (hne : bellMeasProj m_x m_z *ᵥ
      (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 1) *ᵥ
        tensorDataBell ψ φ) ≠ 0) :
    let s_m : κ → F2 := fun k => bellOutcomeBit m_x m_z (F.gen k)
    let xFrame : lam → F2 := fun j =>
      bellOutcomeBit m_x m_z (F.zbar j) + Symp.form (F.zbar j).toSymp (F.dec s_m).toSymp
    let zFrame : lam → F2 := fun j =>
      bellOutcomeBit m_x m_z (F.xbar j) + Symp.form (F.xbar j).toSymp (F.dec s_m).toSymp
    let frameOp : Pauli ι := F.toHom (Pauli.ofX xFrame * Pauli.ofZ zFrame)
    let χ : (Fin 3 × ι → F2) → ℂ :=
      bellMeasProj m_x m_z *ᵥ
        (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 1) *ᵥ
          tensorDataBell ψ φ)
    s_m = F.syndrome (E_0 * E_1) ∧
    (∀ M ∈ S, Pauli.toMatrix (blockEmbed 2 M) *ᵥ (Pauli.toMatrix (blockEmbed 2 frameOp) *ᵥ χ) =
      Pauli.toMatrix (blockEmbed 2 frameOp) *ᵥ χ) ∧
    (∀ j : lam,
      Pauli.toMatrix (blockEmbed 2 (F.xbar j)) *ᵥ (Pauli.toMatrix (blockEmbed 2 frameOp) *ᵥ χ) =
        Pauli.toMatrix (blockEmbed 2 frameOp) *ᵥ
          (bellMeasProj m_x m_z *ᵥ
            (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 1) *ᵥ
              tensorDataBell (Pauli.toMatrix (F.xbar j) *ᵥ ψ) φ))) ∧
    (∀ j : lam,
      Pauli.toMatrix (blockEmbed 2 (F.zbar j)) *ᵥ (Pauli.toMatrix (blockEmbed 2 frameOp) *ᵥ χ) =
        Pauli.toMatrix (blockEmbed 2 frameOp) *ᵥ
          (bellMeasProj m_x m_z *ᵥ
            (Pauli.toMatrix (blockEmbed 0 E_0 * blockEmbed 1 E_1 * blockEmbed 2 1) *ᵥ
              tensorDataBell (Pauli.toMatrix (F.zbar j) *ᵥ ψ) φ))) := by
  have : Fintype κ := Fintype.ofFinite κ
  intro s_m xFrame zFrame frameOp χ
  have hsyn : s_m = F.syndrome (E_0 * E_1) := funext fun k =>
    knillEC_syndrome_extraction hψ hφ E_0 E_1 1 m_x m_z hne (F.isBasis.isGeneratedBy.mem k)
  have hdec_hat : ((F.dec s_m)⁻¹ * (E_0 * E_1)).toSymp ∈ S.hat := by
    rw [hsyn]
    have htr : (F.transition (E_0 * E_1) 0 : Pauli ι) =
        (F.dec (F.syndrome (E_0 * E_1)))⁻¹ * (E_0 * E_1) := by
      simp [StabCode.Frame.transition, F.dec_zero]
    have hact : (F.logicalAction (E_0 * E_1) 0).toSymp = 0 :=
      F.logicalAction_toSymp_eq_zero hMin hd hE
    have hS := StabCode.toSymp_mem_hat (F.toHom_logicalHom_inv_mul_mem (F.transition (E_0 * E_1) 0))
    have hL : (F.toHom (F.logicalAction (E_0 * E_1) 0)).toSymp ∈ S.hat :=
      F.toSymp_toHom_mem_hat_iff.2 hact
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hS
    rw [← htr]
    have heq : (F.transition (E_0 * E_1) 0 : Pauli ι).toSymp =
        (F.toHom (F.logicalAction (E_0 * E_1) 0)).toSymp +
          (-(F.toHom (F.logicalAction (E_0 * E_1) 0)).toSymp +
            (F.transition (E_0 * E_1) 0 : Pauli ι).toSymp) := by abel
    rw [heq]
    exact add_mem hL hS
  have hform_eq : ∀ Q ∈ S.normalizer,
      Symp.form Q.toSymp (E_0 * E_1).toSymp = Symp.form Q.toSymp (F.dec s_m).toSymp := by
    intro Q hQ
    have h0 : Symp.form Q.toSymp ((F.dec s_m)⁻¹ * (E_0 * E_1)).toSymp = 0 := by
      rw [Symp.form_comm]
      exact StabCode.mem_normalizer_iff_toSymp.1 hQ _ hdec_hat
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, map_add, map_neg, F2.neg_eq] at h0
    exact (CharTwo.add_eq_zero.1 h0).symm
  refine ⟨hsyn, fun M hM => ?_, fun j => ?_, fun j => ?_⟩
  · have hcomm : Commute (blockEmbed 2 M) (blockEmbed 2 frameOp) := by
      rw [Pauli.commute_iff, form_blockEmbed_same]
      exact Pauli.commute_iff.1 (F.toHom_mem_normalizer _ M hM)
    have hMχ := knillEC_anc2_stabilizer (ψ := ψ) hφ E_0 E_1 1 m_x m_z hM
    simp only [GenPauli.toSymp_one, map_zero, ZMod.val_zero, pow_zero, one_smul] at hMχ
    rw [Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 M)),
      (GenPauli.toMatrix_commute Pauli.phaseChar hcomm).eq,
      ← Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 frameOp)), hMχ]
  · have hformX : Symp.form (F.xbar j).toSymp frameOp.toSymp = zFrame j := by
      rw [← F.toHom_X j]
      change Symp.form (F.toHom (Pauli.X j)).toSymp
        (F.toHom (Pauli.ofX xFrame * Pauli.ofZ zFrame)).toSymp = zFrame j
      rw [F.form_toHom, GenPauli.X_def, GenPauli.toSymp_ofX, GenPauli.toSymp_mul,
        GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, map_add, Symp.form_mk, Symp.form_mk]
      simp [single_dotProduct]
    have htele := knillEC_logical_teleportation (ψ := ψ) hφ E_0 E_1 1 m_x m_z
      (F.isHermitian_xbar j) (xbar_pair_mem_knillBellStab F.toLogicalFrame j)
    rw [mul_one, hform_eq (F.xbar j) (F.xbar_mem j)] at htele
    rw [Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 (F.xbar j))),
      GenPauli.toMatrix_mul_comm, form_blockEmbed_same, hformX, Pauli.phaseChar_toPhase,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 frameOp)),
      htele, Matrix.mulVec_smul, smul_smul, ← Pauli.phaseChar_toPhase,
      ← AddChar.map_add_eq_mul, ← map_add]
    change Pauli.phaseChar (F2.toPhase (zFrame j + zFrame j)) • _ = _
    rw [F2.add_self, map_zero, AddChar.map_zero_eq_one, one_smul]
  · have hformZ : Symp.form (F.zbar j).toSymp frameOp.toSymp = xFrame j := by
      rw [← F.toHom_Z j]
      change Symp.form (F.toHom (Pauli.Z j)).toSymp
        (F.toHom (Pauli.ofX xFrame * Pauli.ofZ zFrame)).toSymp = xFrame j
      rw [F.form_toHom, GenPauli.Z_def, GenPauli.toSymp_ofZ, GenPauli.toSymp_mul,
        GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, map_add, Symp.form_mk, Symp.form_mk]
      simp [single_dotProduct]
    have htele := knillEC_logical_teleportation (ψ := ψ) hφ E_0 E_1 1 m_x m_z
      (F.isHermitian_zbar j) (zbar_pair_mem_knillBellStab F.toLogicalFrame j)
    rw [mul_one, hform_eq (F.zbar j) (F.zbar_mem j)] at htele
    rw [Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 (F.zbar j))),
      GenPauli.toMatrix_mul_comm, form_blockEmbed_same, hformZ, Pauli.phaseChar_toPhase,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec _ (Pauli.toMatrix (blockEmbed 2 frameOp)),
      htele, Matrix.mulVec_smul, smul_smul, ← Pauli.phaseChar_toPhase,
      ← AddChar.map_add_eq_mul, ← map_add]
    change Pauli.phaseChar (F2.toPhase (xFrame j + xFrame j)) • _ = _
    rw [F2.add_self, map_zero, AddChar.map_zero_eq_one, one_smul]

end KnillMain

end KnillEC

/-! ## Part 4: Shor cat-state syndrome extraction and hook-error suppression

Following Gottesman, Section 11.1 (pp. 180–185), we define the `w`-qubit cat state stabilizer
`catStab w` (with `rank = w`, `numLogical = 0`, `finrank_codeSpace = 1`) and its unique normalized
state `catState w = (|0…0⟩ + |1…1⟩) / √2`, together with the Hadamard-basis even-parity state
`catStateH w`. We then construct the three canonical transversal Shor coupling gadgets on
`ι ⊕ Fin w` (data block `ι`, cat ancilla `Fin w`, interacting along an injection `loc : Fin w ↪ ι`):
1. `X`-check via transversal `CNOT (anc j → data (loc j))` on `|cat⟩` with `X`-basis readout,
2. `Z`-check via transversal `CZ (anc j, data (loc j))` on `|cat⟩` with `X`-basis readout, and
3. `Z`-check via transversal `CNOT (data (loc j) → anc j)` on `H^{⊗ w} |cat⟩` with `Z`-basis
   readout.

In every case we prove exact syndrome extraction `∑ j, m j = Symp.form E_d.toSymp M.toSymp` (when
the ancilla has no syndrome-flipping error) and complete hook-error suppression: any `s` ancilla
faults or `s` two-qubit coupling-gate faults propagate to a data error of weight at most `s`. -/

section ShorEC

/-! ### The `w`-qubit cat state stabilizer and state -/

/-- The `w` canonical stabilizer generators of the `w`-qubit cat state `(|0…0⟩ + |1…1⟩) / √2`:
generator `0` is `X^{⊗ w}` and generator `i` (`i ≠ 0`) is `Z_0 Z_i`
(Gottesman, Section 11.1, p. 181). -/
def catGen (w : ℕ) (i : Fin w) : Pauli (Fin w) :=
  if i.val = 0 then Pauli.ofX (fun _ => 1)
  else Pauli.Z ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ * Pauli.Z i

theorem catGen_zero {w : ℕ} (hw : 0 < w) :
    catGen w ⟨0, hw⟩ = Pauli.ofX (fun _ => 1) := by
  simp [catGen]

theorem catGen_of_ne_zero {w : ℕ} {i : Fin w} (hi : i.val ≠ 0) :
    catGen w i = Pauli.Z ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ * Pauli.Z i := by
  simp [catGen, hi]

private theorem Z_mul_Z_eq_ofZ {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    (Pauli.Z a : Pauli α) * Pauli.Z b = Pauli.ofZ (Pi.single a 1 + Pi.single b 1) := by
  ext i <;> simp [GenPauli.Z_def]

theorem catGen_isHermitian (w : ℕ) (i : Fin w) : (catGen w i).IsHermitian := by
  unfold catGen
  split_ifs
  · exact Pauli.isHermitian_iff_phase.2 (by simp)
  · rw [Z_mul_Z_eq_ofZ]
    exact Pauli.isHermitian_iff_phase.2 (by simp)

theorem catGen_commute (w : ℕ) (i j : Fin w) : Commute (catGen w i) (catGen w j) := by
  rw [Pauli.commute_iff]
  unfold catGen
  split_ifs with hi hj hj
  · simp [GenPauli.toSymp_ofX]
  · rw [Z_mul_Z_eq_ofZ, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk]
    simp [dotProduct_add, dotProduct_single, F2.add_self]
  · rw [Z_mul_Z_eq_ofZ, GenPauli.toSymp_ofX, GenPauli.toSymp_ofZ, Symp.form_mk]
    simp [add_dotProduct, single_dotProduct, F2.add_self]
  · rw [Z_mul_Z_eq_ofZ, Z_mul_Z_eq_ofZ, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ, Symp.form_mk]
    simp

theorem catGen_isIndependent (w : ℕ) : GenPauli.IsIndependent (catGen w) := by
  rw [GenPauli.isIndependent_iff, Fintype.linearIndependent_iff]
  intro c hc i
  have h0lt : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hx := congrFun hc (Sum.inl i)
  have hz := congrFun hc (Sum.inr i)
  have htoSymp_inl : ∀ (P : Pauli (Fin w)) (k : Fin w), P.toSymp (Sum.inl k) = P.x k :=
    fun _ _ => rfl
  have htoSymp_inr : ∀ (P : Pauli (Fin w)) (k : Fin w), P.toSymp (Sum.inr k) = P.z k :=
    fun _ _ => rfl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, htoSymp_inl,
    htoSymp_inr] at hx hz
  have hc0 : c ⟨0, h0lt⟩ = 0 := by
    rw [Finset.sum_eq_single ⟨0, h0lt⟩] at hx
    · simpa [catGen] using hx
    · intro j _ hj
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [catGen, hjv, Z_mul_Z_eq_ofZ]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  by_cases hi0 : i.val = 0
  · exact (Fin.ext hi0 : i = ⟨0, h0lt⟩) ▸ hc0
  · rw [Finset.sum_eq_single i] at hz
    · have hi0' : i ≠ ⟨0, h0lt⟩ := fun h => hi0 (congrArg Fin.val h)
      simpa [catGen, hi0, Z_mul_Z_eq_ofZ, Pi.single_eq_of_ne hi0'] using hz
    · intro j _ hj
      by_cases hj0 : j.val = 0
      · simp [catGen, hj0]
      · have hi0' : i ≠ ⟨0, h0lt⟩ := fun h => hi0 (congrArg Fin.val h)
        simp [catGen, hj0, Z_mul_Z_eq_ofZ, Pi.single_eq_of_ne hi0', Pi.single_eq_of_ne hj.symm]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- The `w`-qubit cat state stabilizer code generated by `X^{⊗ w}` and `Z_0 Z_i` (`i ≠ 0`)
(Gottesman, Section 11.1, p. 181). -/
def catStab (w : ℕ) : StabCode (Fin w) :=
  StabCode.ofGenerators (catGen w) (catGen_isHermitian w) (catGen_commute w)
    (catGen_isIndependent w)

/-- The canonical generators `catGen w` form a basis of `catStab w`. -/
theorem catStab_isBasis (w : ℕ) : (catStab w).IsBasis (catGen w) :=
  StabCode.ofGenerators_isBasis (catGen w) (catGen_isHermitian w) (catGen_commute w)
    (catGen_isIndependent w)

/-- The cat state stabilizer on `w` qubits has rank `w`. -/
theorem rank_catStab (w : ℕ) : (catStab w).rank = w := by
  have h := (catStab_isBasis w).card_eq
  rw [Fintype.card_fin] at h
  exact h.symm

/-- The cat state stabilizer encodes `0` logical qubits (a unique stabilizer state). -/
theorem numLogical_catStab (w : ℕ) : (catStab w).numLogical = 0 := by
  have h := (catStab w).rank_add_numLogical
  rw [rank_catStab, Fintype.card_fin] at h
  omega

/-- The code space of the `w`-qubit cat state stabilizer is one-dimensional. -/
theorem finrank_codeSpace_catStab (w : ℕ) : Module.finrank ℂ (catStab w).codeSpace = 1 :=
  (catStab w).finrank_codeSpace_eq_one_iff.2 (numLogical_catStab w)

/-- `X^{⊗ w}` belongs to `catStab w` for every `w`. -/
theorem ofX_all_mem_catStab (w : ℕ) :
    (Pauli.ofX (fun _ : Fin w => 1) : Pauli (Fin w)) ∈ catStab w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h1 : (Pauli.ofX (fun _ : Fin 0 => (1 : F2)) : Pauli (Fin 0)) = 1 := by
      ext i
      · exact Fin.elim0 i
      · exact Fin.elim0 i
      · rfl
    rw [h1]
    exact one_mem _
  · rw [← catGen_zero hw]
    exact Subgroup.subset_closure ⟨⟨0, hw⟩, rfl⟩

/-- `Z_0 Z_i` belongs to `catStab w` for every `i : Fin w`. -/
theorem Z_zero_mul_Z_mem_catStab {w : ℕ} (i : Fin w) :
    Pauli.Z ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ * Pauli.Z i ∈ catStab w := by
  by_cases hi : i.val = 0
  · have h0 : i = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext hi
    rw [h0, GenPauli.isHermitian_iff_mul_self.1 (Pauli.isHermitian_Z _)]
    exact one_mem _
  · rw [← catGen_of_ne_zero hi]
    exact Subgroup.subset_closure ⟨i, rfl⟩

private theorem pauli_toMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (P : Pauli α) (ψ : (α → F2) → ℂ) (t : α → F2) :
    (Pauli.toMatrix P *ᵥ ψ) t =
      Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.z ⬝ᵥ (t + P.x)).val * ψ (t + P.x) := by
  have hxx : P.x + P.x = 0 := funext fun i => F2.add_self (P.x i)
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (t + P.x)]
  · rw [Pauli.toMatrix_apply, add_assoc, hxx, add_zero, ite_eq_left rfl]
  · intro s _ hs
    rw [Pauli.toMatrix_apply]
    have hne : t ≠ s + P.x := fun h => hs (by rw [h, add_assoc, hxx, add_zero])
    simp [hne]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- The `w`-qubit cat state `|cat_w⟩ = (|0…0⟩ + |1…1⟩) / √2`
(Gottesman, Section 11.1, eq. (11.1), p. 180): the cat state `FT.catState (Fin w) 0` of
`FTQCLean.FT.CatState` on `w` qubits. -/
noncomputable abbrev catState (w : ℕ) : (Fin w → F2) → ℂ :=
  FT.catState (Fin w) 0

/-- The amplitudes of `|cat_w⟩`. -/
theorem catState_apply (w : ℕ) (s : Fin w → F2) :
    catState w s = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      ((if s = 0 then 1 else 0) + (if s = fun _ => 1 then 1 else 0)) := by
  simp only [catState, FT.catState, ZMod.val_zero, pow_zero, one_mul]
  rfl

/-- The cat state `|cat_w⟩` lies in the code space of `catStab w`. -/
theorem catState_mem_codeSpace (w : ℕ) : catState w ∈ (catStab w).codeSpace := by
  rw [(catStab_isBasis w).isGeneratedBy.mem_codeSpace_iff]
  intro i
  unfold catGen
  split_ifs with hi
  · ext s
    rw [pauli_toMatrix_mulVec]
    simp only [GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, ZMod.val_zero, pow_zero,
      zero_dotProduct, one_mul, catState_apply]
    have h0 : s + (fun _ : Fin w => (1 : F2)) = 0 ↔ s = fun _ => 1 := by
      constructor
      · intro h; ext j
        have hj := congrFun h j
        exact CharTwo.add_eq_zero.1 hj
      · rintro rfl; ext j; exact F2.add_self 1
    have h1 : s + (fun _ : Fin w => (1 : F2)) = (fun _ => 1) ↔ s = 0 := by
      constructor
      · intro h; ext j
        have hj : s j + 1 = 1 := congrFun h j
        simpa using congrArg (· + (1 : F2)) hj
      · rintro rfl; simp
    simp only [h0, h1, add_comm]
  · rw [Z_mul_Z_eq_ofZ]
    ext s
    rw [pauli_toMatrix_mulVec]
    simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, ZMod.val_zero, pow_zero,
      one_mul, add_zero, add_dotProduct, single_dotProduct, one_mul]
    by_cases hs0 : s = 0
    · subst hs0; simp [catState_apply]
    · by_cases hs1 : s = fun _ => 1
      · subst hs1; simp [catState_apply, F2.add_self]
      · simp [catState_apply, hs0, hs1]

/-- For `w > 0`, the cat state `|cat_w⟩` is normalized (`⟨cat_w | cat_w⟩ = 1`). -/
theorem star_catState_dotProduct {w : ℕ} (hw : 0 < w) :
    star (catState w) ⬝ᵥ catState w = 1 :=
  haveI : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  FT.star_catState_dotProduct 0

/-- For `w > 0`, every state in `(catStab w).codeSpace` is an explicit scalar multiple of
`catState w`. -/
theorem eq_smul_catState_of_mem_codeSpace {w : ℕ} (hw : 0 < w)
    {φ : (Fin w → F2) → ℂ} (hφ : φ ∈ (catStab w).codeSpace) :
    φ = (((Real.sqrt 2 : ℝ) : ℂ) * φ 0) • catState w := by
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
  have hconst : ∀ s : Fin w → F2, (∃ i : Fin w, s i ≠ s ⟨0, hw⟩) → φ s = 0 := by
    rintro s ⟨i, hi⟩
    have hfix := congrFun (hφ _ (Z_zero_mul_Z_mem_catStab i)) s
    rw [Z_mul_Z_eq_ofZ, pauli_toMatrix_mulVec] at hfix
    simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, ZMod.val_zero, pow_zero,
      one_mul, add_zero, add_dotProduct, single_dotProduct] at hfix
    have hsum : s ⟨0, hw⟩ + s i = 1 := by
      rcases F2.eq_zero_or_eq_one (s ⟨0, hw⟩) with h0 | h0 <;>
        rcases F2.eq_zero_or_eq_one (s i) with h1 | h1 <;>
        simp_all
    rw [hsum] at hfix
    have hval : (1 : F2).val = 1 := rfl
    rw [hval, pow_one, neg_one_mul] at hfix
    have h2 : (2 : ℂ) * φ s = 0 := by linear_combination -hfix
    exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
  have h1eq0 : φ (fun _ => 1) = φ 0 := by
    have hfix := congrFun (hφ _ (ofX_all_mem_catStab w)) 0
    rw [pauli_toMatrix_mulVec] at hfix
    simpa using hfix
  ext s
  by_cases hs0 : s = 0
  · subst hs0
    have hne : (0 : Fin w → F2) ≠ fun _ => 1 := fun h => zero_ne_one (congrFun h ⟨0, hw⟩)
    simp only [Pi.smul_apply, smul_eq_mul, catState_apply, ↓reduceIte, hne, add_zero, mul_one]
    field_simp [hsqrt]
  · by_cases hs1 : s = fun _ => 1
    · subst hs1
      have hne : (fun _ : Fin w => (1 : F2)) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, hw⟩)
      simp only [Pi.smul_apply, smul_eq_mul, catState_apply, hne, ↓reduceIte, zero_add, mul_one,
        h1eq0]
      field_simp [hsqrt]
    · have hex : ∃ i : Fin w, s i ≠ s ⟨0, hw⟩ := by
        by_contra hall
        push Not at hall
        rcases F2.eq_zero_or_eq_one (s ⟨0, hw⟩) with h0 | h0
        · exact hs0 (funext fun i => (hall i).trans h0)
        · exact hs1 (funext fun i => (hall i).trans h0)
      simp [hconst s hex, catState_apply, hs0, hs1]

/-- The cat state is the normalized GHZ state of `FTQCLean.Codes.Quantum.GHZ`. -/
theorem catState_succ_eq_smul_ghzState (m : ℕ) :
    catState (m + 1) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • GHZ.state m := by
  funext s
  simp only [catState_apply, GHZ.state_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The cat-state stabilizer, generated by `X^{⊗ w}` and `Z_0 Z_i`, equals the GHZ stabilizer
of `FTQCLean.Codes.Quantum.GHZ`, generated by `X^{⊗ w}` and `Z_i Z_{i+1}`: both stabilize the
line through the GHZ state, and a stabilizer is determined by its code space. -/
theorem catStab_succ_eq_ghzStab (m : ℕ) : catStab (m + 1) = GHZ.stab m := by
  apply StabCode.codeSpace_injective
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
  rw [GHZ.codeSpace_stab]
  apply le_antisymm
  · intro φ hφ
    rw [eq_smul_catState_of_mem_codeSpace m.succ_pos hφ, catState_succ_eq_smul_ghzState,
      smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    have h : GHZ.state m = ((Real.sqrt 2 : ℝ) : ℂ) • catState (m + 1) := by
      rw [catState_succ_eq_smul_ghzState, smul_smul, mul_inv_cancel₀ hsqrt, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (catState_mem_codeSpace _)

/-- The Hadamard-transformed cat state `H^{⊗ w} |cat_w⟩` (up to positive normalization): the
uniform superposition over all even-parity bitstrings `∑ j, s j = 0`, stabilized by `Z^{⊗ w}` and
all `X_i X_j`. -/
def catStateH (w : ℕ) : (Fin w → F2) → ℂ :=
  fun s => if ∑ j : Fin w, s j = 0 then 1 else 0

/-- `Z^{⊗ w}` stabilizes `catStateH w`. -/
theorem toMatrix_ofZ_all_mulVec_catStateH (w : ℕ) :
    Pauli.toMatrix (Pauli.ofZ (fun _ : Fin w => 1)) *ᵥ catStateH w = catStateH w := by
  ext s
  rw [pauli_toMatrix_mulVec]
  simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, GenPauli.ofZ_phase, ZMod.val_zero, pow_zero, one_mul,
    add_zero, dotProduct, catStateH]
  by_cases h : ∑ j : Fin w, s j = 0
  · simp [h]
  · simp [h]

/-- Every pair `X_i X_j` stabilizes `catStateH w`. -/
theorem toMatrix_X_mul_X_mulVec_catStateH {w : ℕ} (i j : Fin w) :
    Pauli.toMatrix (Pauli.X i * Pauli.X j) *ᵥ catStateH w = catStateH w := by
  have hmul : (Pauli.X i : Pauli (Fin w)) * Pauli.X j =
      Pauli.ofX (Pi.single i 1 + Pi.single j 1) := by
    ext k <;> simp [GenPauli.X_def]
  rw [hmul]
  ext s
  rw [pauli_toMatrix_mulVec]
  simp only [GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase, ZMod.val_zero, pow_zero,
    zero_dotProduct, one_mul, catStateH, Pi.add_apply]
  have hsum : ∑ k : Fin w,
      (s k + ((Pi.single i (1 : F2) : Fin w → F2) k + (Pi.single j (1 : F2) : Fin w → F2) k)) =
      ∑ k : Fin w, s k := by
    simp only [Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte,
      F2.add_self, add_zero]
  simp only [hsum]

/-! ### Data–ancilla coupling helpers on `ι ⊕ Fin w` -/

section ShorHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- Embed a binary vector on the `w`-qubit cat ancilla into the data register `ι` along the
injection `loc : Fin w ↪ ι`, padding with `0` outside the range of `loc`. -/
def liftLoc (loc : Fin w ↪ ι) (v : Fin w → F2) : ι → F2 :=
  fun i => ∑ j : Fin w, if loc j = i then v j else 0

omit [Fintype ι] in
@[simp] theorem liftLoc_apply_loc (loc : Fin w ↪ ι) (v : Fin w → F2) (j : Fin w) :
    liftLoc loc v (loc j) = v j := by
  simp [liftLoc, loc.injective.eq_iff]

omit [Fintype ι] in
theorem liftLoc_apply_of_notMem (loc : Fin w ↪ ι) (v : Fin w → F2) {i : ι}
    (hi : i ∉ Set.range loc) : liftLoc loc v i = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right fun h => absurd ⟨j, h⟩ hi

omit [Fintype ι] in
@[simp] theorem liftLoc_zero (loc : Fin w ↪ ι) : liftLoc loc 0 = 0 := by
  ext i; simp [liftLoc]

omit [Fintype ι] in
theorem liftLoc_add (loc : Fin w ↪ ι) (u v : Fin w → F2) :
    liftLoc loc (u + v) = liftLoc loc u + liftLoc loc v := by
  ext i
  simp only [liftLoc, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem liftLoc_dotProduct (loc : Fin w ↪ ι) (v : Fin w → F2) (u : ι → F2) :
    liftLoc loc v ⬝ᵥ u = v ⬝ᵥ (u ∘ loc) := by
  simp only [dotProduct, liftLoc, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_ite_eq]

theorem dotProduct_liftLoc (loc : Fin w ↪ ι) (u : ι → F2) (v : Fin w → F2) :
    u ⬝ᵥ liftLoc loc v = (u ∘ loc) ⬝ᵥ v := by
  rw [dotProduct_comm, liftLoc_dotProduct, dotProduct_comm]

/-- The weight-`w` `X`-type check operator `∏ j, X_{loc j}` on the data register `ι`. -/
def shorXCheck (loc : Fin w ↪ ι) : Pauli ι :=
  Pauli.ofX (liftLoc loc (fun _ => 1))

/-- The weight-`w` `Z`-type check operator `∏ j, Z_{loc j}` on the data register `ι`. -/
def shorZCheck (loc : Fin w ↪ ι) : Pauli ι :=
  Pauli.ofZ (liftLoc loc (fun _ => 1))

theorem weight_shorXCheck (loc : Fin w ↪ ι) : (shorXCheck loc).weight = w := by
  have hsupp : (shorXCheck loc).support = Finset.univ.image loc := by
    ext i
    simp only [GenPauli.mem_support, shorXCheck, GenPauli.ofX_x, GenPauli.ofX_z, Pi.zero_apply,
      ne_eq, not_true_eq_false, or_false, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hnot
      exact h (liftLoc_apply_of_notMem loc (fun _ => 1) hnot)
    · rintro ⟨j, rfl⟩
      simp
  rw [GenPauli.weight_eq_card_support, hsupp, Finset.card_image_of_injective _ loc.injective,
    Finset.card_univ, Fintype.card_fin]

theorem weight_shorZCheck (loc : Fin w ↪ ι) : (shorZCheck loc).weight = w := by
  have hsupp : (shorZCheck loc).support = Finset.univ.image loc := by
    ext i
    simp only [GenPauli.mem_support, shorZCheck, GenPauli.ofZ_x, GenPauli.ofZ_z, Pi.zero_apply,
      ne_eq, not_true_eq_false, false_or, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hnot
      exact h (liftLoc_apply_of_notMem loc (fun _ => 1) hnot)
    · rintro ⟨j, rfl⟩
      simp
  rw [GenPauli.weight_eq_card_support, hsupp, Finset.card_image_of_injective _ loc.injective,
    Finset.card_univ, Fintype.card_fin]

theorem form_toSymp_shorXCheck (loc : Fin w ↪ ι) (E_d : Pauli ι) :
    Symp.form E_d.toSymp (shorXCheck loc).toSymp = ∑ j : Fin w, E_d.z (loc j) := by
  rw [shorXCheck, GenPauli.toSymp_ofX, Symp.form_apply, GenPauli.z_toSymp]
  simp only [Symp.x_mk, Symp.z_mk, dotProduct_zero, sub_zero, dotProduct_liftLoc]
  simp [dotProduct]

theorem form_toSymp_shorZCheck (loc : Fin w ↪ ι) (E_d : Pauli ι) :
    Symp.form E_d.toSymp (shorZCheck loc).toSymp = ∑ j : Fin w, E_d.x (loc j) := by
  rw [shorZCheck, GenPauli.toSymp_ofZ, Symp.form_apply, GenPauli.x_toSymp]
  simp only [Symp.x_mk, Symp.z_mk, dotProduct_zero, zero_sub, F2.neg_eq, dotProduct_liftLoc]
  simp [dotProduct]

/-- Restrict a Pauli operator on `ι ⊕ Fin w` to the data register `ι`. -/
def dataPart (P : Pauli (ι ⊕ Fin w)) : Pauli ι :=
  ⟨P.x ∘ Sum.inl, P.z ∘ Sum.inl, P.phase⟩

/-- Restrict a Pauli operator on `ι ⊕ Fin w` to the ancilla register `Fin w`. -/
def ancPart (P : Pauli (ι ⊕ Fin w)) : Pauli (Fin w) :=
  ⟨P.x ∘ Sum.inr, P.z ∘ Sum.inr, 0⟩

omit [DecidableEq ι] in
@[simp] theorem dataPart_tensor (P : Pauli ι) (Q : Pauli (Fin w)) :
    (dataPart (GenPauli.tensor (P, Q))).toSymp = P.toSymp := rfl

omit [DecidableEq ι] in
@[simp] theorem weight_dataPart_tensor (P : Pauli ι) (Q : Pauli (Fin w)) :
    (dataPart (GenPauli.tensor (P, Q))).weight = P.weight :=
  GenPauli.weight_congr rfl

/-- The set of qubits touched by the `F`-indexed coupling gates `(data (loc j), anc j)` for
`j ∈ F`. -/
def pairSupport (loc : Fin w ↪ ι) (F : Finset (Fin w)) : Finset (ι ⊕ Fin w) :=
  F.image (Sum.inl ∘ loc) ∪ F.image Sum.inr

theorem weight_ofX_liftLoc_le (loc : Fin w ↪ ι) (E : Pauli (Fin w)) :
    (Pauli.ofX (liftLoc loc E.x) : Pauli ι).weight ≤ E.weight := by
  have hsub : (Pauli.ofX (liftLoc loc E.x) : Pauli ι).support ⊆ E.support.image loc := by
    intro i hi
    rw [GenPauli.mem_support] at hi
    simp only [GenPauli.ofX_x, GenPauli.ofX_z, Pi.zero_apply, ne_eq, not_true_eq_false,
      or_false] at hi
    have hmem : i ∈ Set.range loc := by
      by_contra hnot
      exact hi (liftLoc_apply_of_notMem loc E.x hnot)
    rcases hmem with ⟨j, rfl⟩
    rw [liftLoc_apply_loc] at hi
    exact Finset.mem_image.2 ⟨j, GenPauli.mem_support.2 (Or.inl hi), rfl⟩
  calc (Pauli.ofX (liftLoc loc E.x) : Pauli ι).weight
      = (Pauli.ofX (liftLoc loc E.x) : Pauli ι).support.card := rfl
    _ ≤ (E.support.image loc).card := Finset.card_le_card hsub
    _ ≤ E.support.card := Finset.card_image_le
    _ = E.weight := rfl

theorem weight_ofZ_liftLoc_x_le (loc : Fin w ↪ ι) (E : Pauli (Fin w)) :
    (Pauli.ofZ (liftLoc loc E.x) : Pauli ι).weight ≤ E.weight := by
  have hsub : (Pauli.ofZ (liftLoc loc E.x) : Pauli ι).support ⊆ E.support.image loc := by
    intro i hi
    rw [GenPauli.mem_support] at hi
    simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, Pi.zero_apply, ne_eq, not_true_eq_false,
      false_or] at hi
    have hmem : i ∈ Set.range loc := by
      by_contra hnot
      exact hi (liftLoc_apply_of_notMem loc E.x hnot)
    rcases hmem with ⟨j, rfl⟩
    rw [liftLoc_apply_loc] at hi
    exact Finset.mem_image.2 ⟨j, GenPauli.mem_support.2 (Or.inl hi), rfl⟩
  calc (Pauli.ofZ (liftLoc loc E.x) : Pauli ι).weight
      = (Pauli.ofZ (liftLoc loc E.x) : Pauli ι).support.card := rfl
    _ ≤ (E.support.image loc).card := Finset.card_le_card hsub
    _ ≤ E.support.card := Finset.card_image_le
    _ = E.weight := rfl

theorem weight_ofZ_liftLoc_z_le (loc : Fin w ↪ ι) (E : Pauli (Fin w)) :
    (Pauli.ofZ (liftLoc loc E.z) : Pauli ι).weight ≤ E.weight := by
  have hsub : (Pauli.ofZ (liftLoc loc E.z) : Pauli ι).support ⊆ E.support.image loc := by
    intro i hi
    rw [GenPauli.mem_support] at hi
    simp only [GenPauli.ofZ_x, GenPauli.ofZ_z, Pi.zero_apply, ne_eq, not_true_eq_false,
      false_or] at hi
    have hmem : i ∈ Set.range loc := by
      by_contra hnot
      exact hi (liftLoc_apply_of_notMem loc E.z hnot)
    rcases hmem with ⟨j, rfl⟩
    rw [liftLoc_apply_loc] at hi
    exact Finset.mem_image.2 ⟨j, GenPauli.mem_support.2 (Or.inr hi), rfl⟩
  calc (Pauli.ofZ (liftLoc loc E.z) : Pauli ι).weight
      = (Pauli.ofZ (liftLoc loc E.z) : Pauli ι).support.card := rfl
    _ ≤ (E.support.image loc).card := Finset.card_le_card hsub
    _ ≤ E.support.card := Finset.card_image_le
    _ = E.weight := rfl

theorem weight_dataPart_le_of_mem_pairSupport (loc : Fin w ↪ ι) {F : Finset (Fin w)}
    {P : Pauli (ι ⊕ Fin w)}
    (hP : P ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w))) :
    (dataPart P).weight ≤ F.card := by
  have hsub : (dataPart P).support ⊆ F.image loc := by
    intro i hi
    rw [GenPauli.mem_support] at hi
    by_contra hnot
    have hnotP : (Sum.inl i : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
      simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
        Finset.mem_coe, Function.comp_apply, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false]
      rintro ⟨j, hj, rfl⟩
      exact hnot (Finset.mem_image.2 ⟨j, hj, rfl⟩)
    obtain ⟨hx, hz⟩ := GenPauli.mem_supportedOn.1 hP (Sum.inl i) hnotP
    rcases hi with h | h
    · exact h hx
    · exact h hz
  calc (dataPart P).weight
      = (dataPart P).support.card := rfl
    _ ≤ (F.image loc).card := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le

/-- Tensor product of a data state `ψ` on `ι` and an ancilla state `φ` on `Fin w`, as a vector
on `ι ⊕ Fin w → F2`. -/
def tensorSum (ψ : (ι → F2) → ℂ) (φ : (Fin w → F2) → ℂ) : (ι ⊕ Fin w → F2) → ℂ :=
  fun s => ψ (s ∘ Sum.inl) * φ (s ∘ Sum.inr)

/-- Action of a tensor-product Pauli operator `P ⊗ Q` on `tensorSum ψ φ`. -/
theorem toMatrix_tensor_mulVec_tensorSum (P : Pauli ι) (Q : Pauli (Fin w))
    (ψ : (ι → F2) → ℂ) (φ : (Fin w → F2) → ℂ) :
    Pauli.toMatrix (GenPauli.tensor (P, Q)) *ᵥ tensorSum ψ φ =
      tensorSum (Pauli.toMatrix P *ᵥ ψ) (Pauli.toMatrix Q *ᵥ φ) := by
  ext s
  simp only [tensorSum, pauli_toMatrix_mulVec]
  have hinl : (s + (GenPauli.tensor (P, Q)).x) ∘ Sum.inl = (s ∘ Sum.inl) + P.x := rfl
  have hinr : (s + (GenPauli.tensor (P, Q)).x) ∘ Sum.inr = (s ∘ Sum.inr) + Q.x := rfl
  have hdot : (GenPauli.tensor (P, Q)).z ⬝ᵥ (s + (GenPauli.tensor (P, Q)).x) =
      P.z ⬝ᵥ ((s ∘ Sum.inl) + P.x) + Q.z ⬝ᵥ ((s ∘ Sum.inr) + Q.x) := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hphase : Complex.I ^ (P.phase + Q.phase).val =
      Complex.I ^ P.phase.val * Complex.I ^ Q.phase.val := by
    rw [← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply,
      AddChar.map_add_eq_mul]
  have hsign : (-1 : ℂ) ^ (P.z ⬝ᵥ ((s ∘ Sum.inl) + P.x) + Q.z ⬝ᵥ ((s ∘ Sum.inr) + Q.x)).val =
      (-1 : ℂ) ^ (P.z ⬝ᵥ ((s ∘ Sum.inl) + P.x)).val *
        (-1 : ℂ) ^ (Q.z ⬝ᵥ ((s ∘ Sum.inr) + Q.x)).val := by
    rw [← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
      map_add, AddChar.map_add_eq_mul]
  rw [hdot, hsign, GenPauli.tensor_phase, hphase, hinl, hinr]
  ring

private theorem commute_X_inr (a b : Fin w) :
    Commute (Pauli.X (Sum.inr a) : Pauli (ι ⊕ Fin w)) (Pauli.X (Sum.inr b)) := by
  rw [Pauli.commute_iff, GenPauli.X_def, GenPauli.X_def, GenPauli.toSymp_ofX, GenPauli.toSymp_ofX,
    Symp.form_mk]
  simp

private theorem commute_Z_inr (a b : Fin w) :
    Commute (Pauli.Z (Sum.inr a) : Pauli (ι ⊕ Fin w)) (Pauli.Z (Sum.inr b)) := by
  rw [Pauli.commute_iff, GenPauli.Z_def, GenPauli.Z_def, GenPauli.toSymp_ofZ, GenPauli.toSymp_ofZ,
    Symp.form_mk]
  simp

/-- Projective `X`-basis measurement on all `w` ancilla qubits `Fin w` of `ι ⊕ Fin w` with
outcome bitstring `m : Fin w → F2`. -/
noncomputable def catXMeasProj (m : Fin w → F2) :
    Matrix (ι ⊕ Fin w → F2) (ι ⊕ Fin w → F2) ℂ :=
  jointMeasProj (fun j : Fin w => (Pauli.X (Sum.inr j) : Pauli (ι ⊕ Fin w))) commute_X_inr m

/-- Projective `Z`-basis measurement on all `w` ancilla qubits `Fin w` of `ι ⊕ Fin w` with
outcome bitstring `m : Fin w → F2`. -/
noncomputable def catZMeasProj (m : Fin w → F2) :
    Matrix (ι ⊕ Fin w → F2) (ι ⊕ Fin w → F2) ℂ :=
  jointMeasProj (fun j : Fin w => (Pauli.Z (Sum.inr j) : Pauli (ι ⊕ Fin w))) commute_Z_inr m

private theorem noncommProd_X_inr (S : Finset (Fin w)) :
    S.noncommProd (fun j => (Pauli.X (Sum.inr j) : Pauli (ι ⊕ Fin w)))
        (setPairwise_commute_fun (commute_X_inr (ι := ι)) _) =
      GenPauli.inr (Pauli.ofX fun j => if j ∈ S then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    ext q
    · cases q <;> simp [GenPauli.inr]
    · cases q <;> simp [GenPauli.inr]
    · simp [GenPauli.inr]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]
    ext q
    · cases q with
      | inl i => simp [GenPauli.inr, GenPauli.X_def]
      | inr j =>
        by_cases hja : j = a
        · subst hja; simp [GenPauli.inr, GenPauli.X_def, ha]
        · simp [GenPauli.inr, GenPauli.X_def, hja]
    · cases q <;> simp [GenPauli.inr, GenPauli.X_def]
    · simp [GenPauli.inr, GenPauli.X_def]

private theorem noncommProd_Z_inr (S : Finset (Fin w)) :
    S.noncommProd (fun j => (Pauli.Z (Sum.inr j) : Pauli (ι ⊕ Fin w)))
        (setPairwise_commute_fun (commute_Z_inr (ι := ι)) _) =
      GenPauli.inr (Pauli.ofZ fun j => if j ∈ S then 1 else 0) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    ext q
    · cases q <;> simp [GenPauli.inr]
    · cases q <;> simp [GenPauli.inr]
    · simp [GenPauli.inr]
  | @insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih]
    ext q
    · cases q <;> simp [GenPauli.inr, GenPauli.Z_def]
    · cases q with
      | inl i => simp [GenPauli.inr, GenPauli.Z_def]
      | inr j =>
        by_cases hja : j = a
        · subst hja; simp [GenPauli.inr, GenPauli.Z_def, ha]
        · simp [GenPauli.inr, GenPauli.Z_def, hja]
    · simp [GenPauli.inr, GenPauli.Z_def]

/-- Absorbing the global ancilla observable `X^{⊗ w}` into `catXMeasProj m` extracts the parity
`(-1)^(∑ j, m j)` of the individual `X`-basis measurement outcomes. -/
theorem catXMeasProj_mul_ofX_all (m : Fin w → F2) :
    catXMeasProj m * Pauli.toMatrix (GenPauli.inr (Pauli.ofX (fun _ : Fin w => 1)) :
        Pauli (ι ⊕ Fin w)) =
      ((-1 : ℂ) ^ (∑ j : Fin w, m j).val) • catXMeasProj m := by
  have hprod := noncommProd_X_inr (ι := ι) (Finset.univ : Finset (Fin w))
  simp only [Finset.mem_univ, ↓reduceIte] at hprod
  rw [← hprod, catXMeasProj]
  exact jointMeasProj_mul_toMatrix_prod (fun j => (Pauli.X (Sum.inr j) : Pauli (ι ⊕ Fin w)))
    (fun j => Pauli.isHermitian_X (Sum.inr j)) commute_X_inr m Finset.univ

/-- Absorbing the global ancilla observable `Z^{⊗ w}` into `catZMeasProj m` extracts the parity
`(-1)^(∑ j, m j)` of the individual `Z`-basis measurement outcomes. -/
theorem catZMeasProj_mul_ofZ_all (m : Fin w → F2) :
    catZMeasProj m * Pauli.toMatrix (GenPauli.inr (Pauli.ofZ (fun _ : Fin w => 1)) :
        Pauli (ι ⊕ Fin w)) =
      ((-1 : ℂ) ^ (∑ j : Fin w, m j).val) • catZMeasProj m := by
  have hprod := noncommProd_Z_inr (ι := ι) (Finset.univ : Finset (Fin w))
  simp only [Finset.mem_univ, ↓reduceIte] at hprod
  rw [← hprod, catZMeasProj]
  exact jointMeasProj_mul_toMatrix_prod (fun j => (Pauli.Z (Sum.inr j) : Pauli (ι ⊕ Fin w)))
    (fun j => Pauli.isHermitian_Z (Sum.inr j)) commute_Z_inr m Finset.univ

/-! ### Shor `X`-check gadget (transversal CNOT `anc → data` on `|cat⟩`, `X`-basis readout) -/

/-- Pauli action of transversal CNOT from cat ancilla qubit `j` to data qubit `loc j`
(`X_{anc j} ↦ X_{data (loc j)} X_{anc j}`, `Z_{data (loc j)} ↦ Z_{data (loc j)} Z_{anc j}`). -/
def shorXFun (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) : Pauli (ι ⊕ Fin w) :=
  ⟨Sum.elim (P.x ∘ Sum.inl + liftLoc loc (P.x ∘ Sum.inr)) (P.x ∘ Sum.inr),
   Sum.elim (P.z ∘ Sum.inl) (P.z ∘ Sum.inr + P.z ∘ Sum.inl ∘ loc),
   P.phase⟩

omit [Fintype ι] in
private theorem shorXFun_invol (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorXFun loc (shorXFun loc P) = P := by
  ext q
  · cases q with
    | inl i => simp [shorXFun, add_assoc, F2.add_self]
    | inr j => rfl
  · cases q with
    | inl i => rfl
    | inr j => simp [shorXFun, add_assoc, F2.add_self]
  · rfl

private theorem shorXFun_mul (loc : Fin w ↪ ι) (P Q : Pauli (ι ⊕ Fin w)) :
    shorXFun loc (P * Q) = shorXFun loc P * shorXFun loc Q := by
  ext q
  · cases q with
    | inl i =>
      change P.x (Sum.inl i) + Q.x (Sum.inl i) +
          liftLoc loc ((P.x + Q.x) ∘ Sum.inr) i =
        (P.x (Sum.inl i) + liftLoc loc (P.x ∘ Sum.inr) i) +
          (Q.x (Sum.inl i) + liftLoc loc (Q.x ∘ Sum.inr) i)
      have hcomp : (P.x + Q.x) ∘ Sum.inr = P.x ∘ Sum.inr + Q.x ∘ Sum.inr := rfl
      rw [hcomp, liftLoc_add]
      simp only [Pi.add_apply]; abel
    | inr j => rfl
  · cases q with
    | inl i => rfl
    | inr j =>
      simp only [shorXFun, GenPauli.mul_z, Sum.elim_inr, Pi.add_apply, Function.comp_apply]
      abel
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase + F2.toPhase ((shorXFun loc P).z ⬝ᵥ (shorXFun loc Q).x)
    congr 2
    have hdot : (shorXFun loc P).z ⬝ᵥ (shorXFun loc Q).x = P.z ⬝ᵥ Q.x := by
      simp only [shorXFun, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Function.comp_apply, mul_add, add_mul, Finset.sum_add_distrib]
      have hcross : ∑ i : ι, P.z (Sum.inl i) * liftLoc loc (Q.x ∘ Sum.inr) i =
          ∑ j : Fin w, P.z (Sum.inl (loc j)) * Q.x (Sum.inr j) :=
        dotProduct_liftLoc loc (P.z ∘ Sum.inl) (Q.x ∘ Sum.inr)
      rw [hcross]
      calc ∑ i : ι, P.z (Sum.inl i) * Q.x (Sum.inl i) +
              ∑ j : Fin w, P.z (Sum.inl (loc j)) * Q.x (Sum.inr j) +
              (∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inr j) +
                ∑ j : Fin w, P.z (Sum.inl (loc j)) * Q.x (Sum.inr j))
          = ∑ i : ι, P.z (Sum.inl i) * Q.x (Sum.inl i) +
              ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inr j) +
              ((∑ j : Fin w, P.z (Sum.inl (loc j)) * Q.x (Sum.inr j)) +
                (∑ j : Fin w, P.z (Sum.inl (loc j)) * Q.x (Sum.inr j))) := by abel
        _ = ∑ i : ι, P.z (Sum.inl i) * Q.x (Sum.inl i) +
              ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inr j) := by
              rw [F2.add_self, add_zero]
    rw [hdot]

/-- The transversal CNOT (`anc j → data (loc j)`) Pauli automorphism for Shor `X`-check
extraction (Gottesman, Section 11.1, pp. 180–185). -/
def shorXAut (loc : Fin w ↪ ι) : PauliAut (ι ⊕ Fin w) :=
  PauliAut.mk
    { toFun := shorXFun loc
      invFun := shorXFun loc
      left_inv := shorXFun_invol loc
      right_inv := shorXFun_invol loc
      map_mul' := shorXFun_mul loc }
    (fun k => by
      ext q
      · cases q <;> simp [shorXFun]
      · cases q <;> simp [shorXFun]
      · rfl)

@[simp] theorem shorXAut_apply (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorXAut loc P = shorXFun loc P := rfl

private theorem commute_cnot_shorX (loc : Fin w ↪ ι) (a b : Fin w) :
    Commute (PauliAut.cnot (Sum.inr a) (Sum.inl (loc a)) (by simp))
      (PauliAut.cnot (Sum.inr b) (Sum.inl (loc b)) (by simp)) := by
  by_cases hab : a = b
  · subst hab; exact Commute.refl _
  · ext P q
    · cases q with
      | inl i =>
        by_cases ha : i = loc a <;> by_cases hb : i = loc b
        · exact absurd (loc.injective (ha.symm.trans hb)) hab
        · subst ha; simp [Pauli.cnotFun, loc.injective.ne hab]
        · subst hb; simp [Pauli.cnotFun, loc.injective.ne (Ne.symm hab)]
        · simp [Pauli.cnotFun, ha, hb]
      | inr j => simp [Pauli.cnotFun]
    · cases q with
      | inl i => simp [Pauli.cnotFun]
      | inr j =>
        by_cases ha : j = a <;> by_cases hb : j = b
        · exact absurd (ha.symm.trans hb) hab
        · subst ha; simp [Pauli.cnotFun, hab]
        · subst hb; simp [Pauli.cnotFun, Ne.symm hab]
        · simp [Pauli.cnotFun, ha, hb]
    · rfl

/-- `shorXAut loc` is the product of the `w` commuting elementary two-qubit CNOT gates
`CNOT (anc j, data (loc j))`. -/
theorem shorXAut_eq_noncommProd (loc : Fin w ↪ ι) :
    shorXAut loc =
      (Finset.univ : Finset (Fin w)).noncommProd
        (fun j => PauliAut.cnot (Sum.inr j) (Sum.inl (loc j)) (by simp))
        (setPairwise_commute_fun (commute_cnot_shorX loc) _) := by
  have hS : ∀ (S : Finset (Fin w)) (P : Pauli (ι ⊕ Fin w)),
      S.noncommProd (fun j => PauliAut.cnot (Sum.inr j) (Sum.inl (loc j)) (by simp))
          (setPairwise_commute_fun (commute_cnot_shorX loc) _) P =
        ⟨Sum.elim (fun i => P.x (Sum.inl i) + ∑ j ∈ S, if loc j = i then P.x (Sum.inr j) else 0)
            (P.x ∘ Sum.inr),
         Sum.elim (P.z ∘ Sum.inl)
            (fun j => P.z (Sum.inr j) + if j ∈ S then P.z (Sum.inl (loc j)) else 0),
         P.phase⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro P
      rw [Finset.noncommProd_empty]
      ext q
      · cases q <;> simp
      · cases q <;> simp
      · rfl
    | @insert a s ha ih =>
      intro P
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, PauliAut.mul_apply, ih]
      ext q
      · cases q with
        | inl i =>
          by_cases hia : i = loc a
          · subst hia
            have hzero : ∑ j ∈ s, (if loc j = loc a then P.x (Sum.inr j) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj =>
                ite_eq_right fun h => absurd (loc.injective h ▸ hj) ha
            simp only [PauliAut.cnot_apply, Pauli.cnotFun, Sum.elim_inl, Sum.elim_inr,
              Function.update_self, Function.comp_apply, Finset.sum_insert ha, ↓reduceIte,
              hzero, add_zero]
          · simp only [PauliAut.cnot_apply, Pauli.cnotFun,
              Function.update_of_ne (show (Sum.inl i : ι ⊕ Fin w) ≠ Sum.inl (loc a) by simp [hia]),
              Sum.elim_inl, Finset.sum_insert ha,
              ite_eq_right (fun h : loc a = i => hia h.symm), zero_add]
        | inr j =>
          simp only [PauliAut.cnot_apply, Pauli.cnotFun,
            Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inl (loc a) by simp),
            Sum.elim_inr]
      · cases q with
        | inl i =>
          simp only [PauliAut.cnot_apply, Pauli.cnotFun,
            Function.update_of_ne (show (Sum.inl i : ι ⊕ Fin w) ≠ Sum.inr a by simp), Sum.elim_inl]
        | inr j =>
          by_cases hja : j = a
          · subst hja
            simp only [PauliAut.cnot_apply, Pauli.cnotFun, Function.update_self, Sum.elim_inl,
              Sum.elim_inr, Function.comp_apply, Finset.mem_insert, true_or, ↓reduceIte, ha,
              add_zero]
          · simp only [PauliAut.cnot_apply, Pauli.cnotFun,
              Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inr a by simp [hja]),
              Sum.elim_inr, Finset.mem_insert, hja, false_or]
      · rfl
  ext P q
  · rw [hS Finset.univ P]
    cases q <;> simp [shorXFun, liftLoc]
  · rw [hS Finset.univ P]
    cases q <;> simp [shorXFun]
  · rw [hS Finset.univ P]
    rfl

private def shorXMap (loc : Fin w ↪ ι) (s : ι ⊕ Fin w → F2) : ι ⊕ Fin w → F2 :=
  Sum.elim (s ∘ Sum.inl + liftLoc loc (s ∘ Sum.inr)) (s ∘ Sum.inr)

omit [Fintype ι] in
private theorem shorXMap_invol (loc : Fin w ↪ ι) (s : ι ⊕ Fin w → F2) :
    shorXMap loc (shorXMap loc s) = s := by
  ext q
  cases q with
  | inl i => simp [shorXMap, add_assoc, F2.add_self]
  | inr j => rfl

omit [Fintype ι] in
private theorem shorXMap_add (loc : Fin w ↪ ι) (s t : ι ⊕ Fin w → F2) :
    shorXMap loc (s + t) = shorXMap loc s + shorXMap loc t := by
  ext q
  cases q with
  | inl i =>
    change s (Sum.inl i) + t (Sum.inl i) + liftLoc loc (s ∘ Sum.inr + t ∘ Sum.inr) i =
      (s (Sum.inl i) + liftLoc loc (s ∘ Sum.inr) i) +
        (t (Sum.inl i) + liftLoc loc (t ∘ Sum.inr) i)
    rw [liftLoc_add]
    simp only [Pi.add_apply]; abel
  | inr j => rfl

/-- The unitary matrix of transversal CNOT (`anc j → data (loc j)`) on `ι ⊕ Fin w`. -/
def shorXMatrix (loc : Fin w ↪ ι) : Matrix (ι ⊕ Fin w → F2) (ι ⊕ Fin w → F2) ℂ :=
  Matrix.of fun t s => if t = shorXMap loc s then 1 else 0

theorem shorXMatrix_mem_unitaryGroup (loc : Fin w ↪ ι) :
    shorXMatrix loc ∈ Matrix.unitaryGroup (ι ⊕ Fin w → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hH : (shorXMatrix loc)ᴴ = shorXMatrix loc := by
    ext t s
    simp only [Matrix.conjTranspose_apply, shorXMatrix, Matrix.of_apply]
    have hiff : s = shorXMap loc t ↔ t = shorXMap loc s :=
      ⟨fun h => by rw [h, shorXMap_invol], fun h => by rw [h, shorXMap_invol]⟩
    simp only [hiff]
    split_ifs <;> simp
  rw [hH]
  ext t s
  simp only [Matrix.mul_apply, shorXMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, shorXMap_invol]

/-- Conjugation by `shorXMatrix loc` implements `shorXAut loc` on all Pauli matrices. -/
theorem shorXMatrix_mul_toMatrix (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorXMatrix loc * Pauli.toMatrix P = Pauli.toMatrix (shorXAut loc P) * shorXMatrix loc := by
  ext t s
  have hL : (shorXMatrix loc * Pauli.toMatrix P) t s = Pauli.toMatrix P (shorXMap loc t) s := by
    simp only [Matrix.mul_apply, shorXMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (shorXMap loc t)]
    · simp [shorXMap_invol]
    · intro u _ hu
      have hne : t ≠ shorXMap loc u := fun h => hu (by rw [h, shorXMap_invol])
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hR : (Pauli.toMatrix (shorXAut loc P) * shorXMatrix loc) t s =
      Pauli.toMatrix (shorXAut loc P) t (shorXMap loc s) := by
    simp only [Matrix.mul_apply, shorXMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL, hR, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  have hcond : shorXMap loc t = s + P.x ↔ t = shorXMap loc s + (shorXAut loc P).x := by
    have hx : (shorXAut loc P).x = shorXMap loc P.x := rfl
    rw [hx, ← shorXMap_add]
    exact ⟨fun h => by rw [← shorXMap_invol loc t, h], fun h => by rw [h, shorXMap_invol]⟩
  have hdot : (shorXAut loc P).z ⬝ᵥ shorXMap loc s = P.z ⬝ᵥ s := by
    simp only [shorXAut_apply, shorXFun, shorXMap, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Function.comp_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    have hcross : ∑ i : ι, P.z (Sum.inl i) * liftLoc loc (s ∘ Sum.inr) i =
        ∑ j : Fin w, P.z (Sum.inl (loc j)) * s (Sum.inr j) :=
      dotProduct_liftLoc loc (P.z ∘ Sum.inl) (s ∘ Sum.inr)
    rw [hcross]
    calc ∑ i : ι, P.z (Sum.inl i) * s (Sum.inl i) +
            ∑ j : Fin w, P.z (Sum.inl (loc j)) * s (Sum.inr j) +
            (∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inr j) +
              ∑ j : Fin w, P.z (Sum.inl (loc j)) * s (Sum.inr j))
        = ∑ i : ι, P.z (Sum.inl i) * s (Sum.inl i) +
            ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inr j) +
            ((∑ j : Fin w, P.z (Sum.inl (loc j)) * s (Sum.inr j)) +
              (∑ j : Fin w, P.z (Sum.inl (loc j)) * s (Sum.inr j))) := by abel
      _ = ∑ i : ι, P.z (Sum.inl i) * s (Sum.inl i) +
            ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inr j) := by
            rw [F2.add_self, add_zero]
  simp only [hcond, hdot]
  rfl

/-- **Shor `X`-check Pauli propagation (Gottesman, Section 11.1, p. 182)**:
transversal CNOT from cat ancilla to data copies ancilla `X`-errors onto `data (loc j)` and
copies data `Z`-errors onto `anc j`, with exact phase equality. -/
theorem shorXCheck_propagation (loc : Fin w ↪ ι) (E_d : Pauli ι) (E_a : Pauli (Fin w)) :
    shorXAut loc (GenPauli.tensor (E_d, E_a)) =
      GenPauli.tensor (Pauli.ofX (liftLoc loc E_a.x) * E_d, E_a * Pauli.ofZ (E_d.z ∘ loc)) := by
  ext q
  · cases q with
    | inl i => simp [shorXFun, add_comm]
    | inr j => simp [shorXFun]
  · cases q with
    | inl i => simp [shorXFun]
    | inr j => simp [shorXFun]
  · simp [shorXFun]

/-- **Shor `X`-check exact syndrome readout (Gottesman, Section 11.1, pp. 181–182)**:
for any state `ψ` fixed by `shorXCheck loc` and any cat state `φ ∈ (catStab w).codeSpace`, after
transversal CNOT (`anc → data`) and `X`-basis measurement `m`, every outcome with nonzero amplitude
satisfies `∑ j, m j = Symp.form E_d.toSymp (shorXCheck loc).toSymp + ∑ j, E_a.z j`. -/
theorem shorXCheck_syndrome_readout (loc : Fin w ↪ ι)
    {ψ : (ι → F2) → ℂ} (hψ : Pauli.toMatrix (shorXCheck loc) *ᵥ ψ = ψ)
    {φ : (Fin w → F2) → ℂ} (hφ : φ ∈ (catStab w).codeSpace)
    (E_d : Pauli ι) (E_a : Pauli (Fin w)) (m : Fin w → F2)
    (hne : catXMeasProj m *ᵥ
      (shorXMatrix loc *ᵥ
        (Pauli.toMatrix (GenPauli.tensor (E_d, E_a)) *ᵥ tensorSum ψ φ)) ≠ 0) :
    ∑ j : Fin w, m j = Symp.form E_d.toSymp (shorXCheck loc).toSymp + ∑ j : Fin w, E_a.z j := by
  let Xall : Pauli (Fin w) := Pauli.ofX (fun _ => 1)
  let Q : Pauli (ι ⊕ Fin w) := GenPauli.tensor (shorXCheck loc, Xall)
  let E : Pauli (ι ⊕ Fin w) := GenPauli.tensor (E_d, E_a)
  have hshorQ : shorXAut loc Q = GenPauli.inr Xall := by
    ext q
    · cases q with
      | inl i => simp [Q, Xall, shorXCheck, shorXFun, GenPauli.inr, F2.add_self]
      | inr j => simp [Q, Xall, shorXFun, GenPauli.inr]
    · cases q with
      | inl i => simp [Q, shorXCheck, shorXFun, GenPauli.inr]
      | inr j => simp [Q, Xall, shorXCheck, shorXFun, GenPauli.inr]
    · simp [Q, Xall, shorXCheck, shorXFun, GenPauli.inr]
  have hQfix : Pauli.toMatrix Q *ᵥ tensorSum ψ φ = tensorSum ψ φ := by
    rw [toMatrix_tensor_mulVec_tensorSum, hψ, hφ _ (ofX_all_mem_catStab w)]
  have hform : Symp.form Q.toSymp E.toSymp =
      Symp.form E_d.toSymp (shorXCheck loc).toSymp + ∑ j : Fin w, E_a.z j := by
    rw [GenPauli.toSymp_tensor, GenPauli.toSymp_tensor, Symp.form_sumElim,
      Symp.form_comm (shorXCheck loc).toSymp E_d.toSymp]
    congr 1
    rw [show Xall.toSymp = Symp.mk (fun _ => 1) 0 from GenPauli.toSymp_ofX _, Symp.form_apply]
    simp [dotProduct]; rfl
  have hL : (catXMeasProj m * Pauli.toMatrix (GenPauli.inr Xall)) *ᵥ
      (shorXMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ)) =
      ((-1 : ℂ) ^ (∑ j : Fin w, m j).val) •
        (catXMeasProj m *ᵥ (shorXMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ))) := by
    rw [catXMeasProj_mul_ofX_all, Matrix.smul_mulVec]
  have hR : (catXMeasProj m * Pauli.toMatrix (GenPauli.inr Xall)) *ᵥ
      (shorXMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ)) =
      ((-1 : ℂ) ^ (Symp.form E_d.toSymp (shorXCheck loc).toSymp + ∑ j : Fin w, E_a.z j).val) •
        (catXMeasProj m *ᵥ (shorXMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ))) := by
    rw [← Matrix.mulVec_mulVec _ (catXMeasProj m), Matrix.mulVec_mulVec _ (Pauli.toMatrix _),
      ← hshorQ, ← shorXMatrix_mul_toMatrix loc Q, ← Matrix.mulVec_mulVec _ (shorXMatrix loc),
      Matrix.mulVec_mulVec _ (Pauli.toMatrix Q), GenPauli.toMatrix_mul_comm, hform,
      Pauli.phaseChar_toPhase, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec _ (Pauli.toMatrix E), hQfix]
  exact neg_one_val_eq_of_smul_eq hne (hL.symm.trans hR)

/-- When the cat state has no `Z`-errors (`E_a.z = 0`), the `X`-basis measurement parity equals the
exact syndrome bit `Symp.form E_d.toSymp (shorXCheck loc).toSymp`. -/
theorem shorXCheck_syndrome_readout_clean (loc : Fin w ↪ ι)
    {ψ : (ι → F2) → ℂ} (hψ : Pauli.toMatrix (shorXCheck loc) *ᵥ ψ = ψ)
    {φ : (Fin w → F2) → ℂ} (hφ : φ ∈ (catStab w).codeSpace)
    (E_d : Pauli ι) {E_a : Pauli (Fin w)} (hEz : E_a.z = 0) (m : Fin w → F2)
    (hne : catXMeasProj m *ᵥ
      (shorXMatrix loc *ᵥ
        (Pauli.toMatrix (GenPauli.tensor (E_d, E_a)) *ᵥ tensorSum ψ φ)) ≠ 0) :
    ∑ j : Fin w, m j = Symp.form E_d.toSymp (shorXCheck loc).toSymp := by
  have h := shorXCheck_syndrome_readout loc hψ hφ E_d E_a m hne
  simpa [hEz] using h

/-- **No hook errors from ancilla faults in Shor `X`-check (Gottesman, Section 11.1, p. 182)**:
any ancilla error `E_a` of weight at most `s` propagates onto the data block as an error of weight
at most `s` (never higher weight), so the post-coupling data error has weight at most
`E_d.weight + s`. -/
theorem shorXCheck_no_hook_error (loc : Fin w ↪ ι) (E_d : Pauli ι) {E_a : Pauli (Fin w)} {s : ℕ}
    (hs : E_a.weight ≤ s) :
    (Pauli.ofX (liftLoc loc E_a.x) : Pauli ι).weight ≤ s ∧
      (dataPart (shorXAut loc (GenPauli.tensor (E_d, E_a)))).weight ≤ E_d.weight + s := by
  have h1 : (Pauli.ofX (liftLoc loc E_a.x) : Pauli ι).weight ≤ s :=
    (weight_ofX_liftLoc_le loc E_a).trans hs
  refine ⟨h1, ?_⟩
  rw [shorXCheck_propagation, weight_dataPart_tensor]
  calc (Pauli.ofX (liftLoc loc E_a.x) * E_d).weight
      ≤ (Pauli.ofX (liftLoc loc E_a.x) : Pauli ι).weight + E_d.weight := GenPauli.weight_mul_le _ _
    _ ≤ s + E_d.weight := Nat.add_le_add_right h1 _
    _ = E_d.weight + s := Nat.add_comm _ _

/-- **No hook errors from coupling-gate faults in Shor `X`-check**:
any Pauli fault `G` introduced by at most `s` faulty coupling gates `F ⊆ Fin w` (`F.card ≤ s`,
supported on `pairSupport loc F`) remains supported on `pairSupport loc F` after `shorXAut loc`,
so its data component has weight at most `s`. -/
theorem shorXCheck_gate_faults_no_hook (loc : Fin w ↪ ι) {F : Finset (Fin w)} {s : ℕ}
    (hF : F.card ≤ s) {G : Pauli (ι ⊕ Fin w)}
    (hG : G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w))) :
    shorXAut loc G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w)) ∧
      (dataPart (shorXAut loc G)).weight ≤ s := by
  have hmem : shorXAut loc G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w)) := by
    rw [GenPauli.mem_supportedOn]
    intro q hq
    cases q with
    | inl i =>
      have ⟨hGx, hGz⟩ := GenPauli.mem_supportedOn.1 hG (Sum.inl i) hq
      have hlift : liftLoc loc (G.x ∘ Sum.inr) i = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : loc j = i
        · have hjF : j ∉ F := fun h => hq (by
            simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union,
              Set.mem_image, Finset.mem_coe, Function.comp_apply]
            exact Or.inl ⟨j, h, by simp [hj]⟩)
          have hj_not : (Sum.inr j : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
            simp [pairSupport, hjF]
          have hx0 := (GenPauli.mem_supportedOn.1 hG (Sum.inr j) hj_not).1
          simp [hj, hx0]
        · simp [hj]
      simp [shorXFun, hGx, hGz, hlift]
    | inr j =>
      have ⟨hGx, hGz⟩ := GenPauli.mem_supportedOn.1 hG (Sum.inr j) hq
      have hjF : j ∉ F := fun h => hq (by
        simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union,
          Set.mem_image, Finset.mem_coe]
        exact Or.inr ⟨j, h, rfl⟩)
      have hloc_not : (Sum.inl (loc j) : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
        simp [pairSupport, loc.injective.eq_iff, hjF]
      have hz0 := (GenPauli.mem_supportedOn.1 hG (Sum.inl (loc j)) hloc_not).2
      simp [shorXFun, hGx, hGz, hz0]
  exact ⟨hmem, (weight_dataPart_le_of_mem_pairSupport loc hmem).trans hF⟩

/-! ### Shor `Z`-check gadget via transversal `CZ` on `|cat⟩` (`X`-basis readout) -/

/-- Pauli action of transversal `CZ (anc j, data (loc j))` on `ι ⊕ Fin w`. -/
def shorZFun (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) : Pauli (ι ⊕ Fin w) :=
  ⟨P.x,
   Sum.elim (P.z ∘ Sum.inl + liftLoc loc (P.x ∘ Sum.inr)) (P.z ∘ Sum.inr + P.x ∘ Sum.inl ∘ loc),
   P.phase + F2.toPhase ((P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr))⟩

omit [Fintype ι] in
private theorem shorZFun_invol (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorZFun loc (shorZFun loc P) = P := by
  ext q
  · rfl
  · cases q with
    | inl i => simp [shorZFun, add_assoc, F2.add_self]
    | inr j => simp [shorZFun, add_assoc, F2.add_self]
  · change P.phase + F2.toPhase ((P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr)) +
        F2.toPhase ((P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr)) = P.phase
    rw [add_assoc, ← map_add, F2.add_self, map_zero, add_zero]

private theorem shorZFun_mul (loc : Fin w ↪ ι) (P Q : Pauli (ι ⊕ Fin w)) :
    shorZFun loc (P * Q) = shorZFun loc P * shorZFun loc Q := by
  ext q
  · rfl
  · cases q with
    | inl i =>
      change P.z (Sum.inl i) + Q.z (Sum.inl i) +
          liftLoc loc ((P.x + Q.x) ∘ Sum.inr) i =
        (P.z (Sum.inl i) + liftLoc loc (P.x ∘ Sum.inr) i) +
          (Q.z (Sum.inl i) + liftLoc loc (Q.x ∘ Sum.inr) i)
      have hcomp : (P.x + Q.x) ∘ Sum.inr = P.x ∘ Sum.inr + Q.x ∘ Sum.inr := rfl
      rw [hcomp, liftLoc_add]
      simp only [Pi.add_apply]; abel
    | inr j =>
      simp only [shorZFun, GenPauli.mul_z, GenPauli.mul_x, Sum.elim_inr, Pi.add_apply,
        Function.comp_apply]
      abel
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
        F2.toPhase (((P.x + Q.x) ∘ Sum.inl ∘ loc) ⬝ᵥ ((P.x + Q.x) ∘ Sum.inr)) =
      P.phase + F2.toPhase ((P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr)) +
        (Q.phase + F2.toPhase ((Q.x ∘ Sum.inl ∘ loc) ⬝ᵥ (Q.x ∘ Sum.inr))) +
        F2.toPhase ((shorZFun loc P).z ⬝ᵥ Q.x)
    have hdot1 : ((P.x + Q.x) ∘ Sum.inl ∘ loc) ⬝ᵥ ((P.x + Q.x) ∘ Sum.inr) =
        (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
          (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (Q.x ∘ Sum.inr) +
          (Q.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
          (Q.x ∘ Sum.inl ∘ loc) ⬝ᵥ (Q.x ∘ Sum.inr) := by
      simp only [dotProduct, Function.comp_apply, Pi.add_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      abel
    have hdot2 : (shorZFun loc P).z ⬝ᵥ Q.x =
        P.z ⬝ᵥ Q.x + (Q.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
          (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (Q.x ∘ Sum.inr) := by
      have hcross : liftLoc loc (P.x ∘ Sum.inr) ⬝ᵥ (Q.x ∘ Sum.inl) =
          (Q.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) := by
        rw [liftLoc_dotProduct, dotProduct_comm]
        rfl
      simp only [shorZFun, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, add_mul, Finset.sum_add_distrib]
      change ∑ i, P.z (Sum.inl i) * Q.x (Sum.inl i) +
            liftLoc loc (P.x ∘ Sum.inr) ⬝ᵥ (Q.x ∘ Sum.inl) +
            (∑ j, P.z (Sum.inr j) * Q.x (Sum.inr j) +
              (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (Q.x ∘ Sum.inr)) =
          ∑ i, P.z (Sum.inl i) * Q.x (Sum.inl i) + ∑ j, P.z (Sum.inr j) * Q.x (Sum.inr j) +
            (Q.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
            (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (Q.x ∘ Sum.inr)
      rw [hcross]; abel
    rw [hdot1, hdot2]
    simp only [map_add]
    abel

/-- The transversal `CZ (anc j, data (loc j))` Pauli automorphism for Shor `Z`-check extraction
using `|cat⟩` and `X`-basis measurement (Gottesman, Section 11.1, pp. 181–182). -/
def shorZAut (loc : Fin w ↪ ι) : PauliAut (ι ⊕ Fin w) :=
  PauliAut.mk
    { toFun := shorZFun loc
      invFun := shorZFun loc
      left_inv := shorZFun_invol loc
      right_inv := shorZFun_invol loc
      map_mul' := shorZFun_mul loc }
    (fun k => by
      ext q
      · rfl
      · cases q <;> simp [shorZFun]
      · simp [shorZFun])

@[simp] theorem shorZAut_apply (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorZAut loc P = shorZFun loc P := rfl

private theorem commute_cz_shorZ (loc : Fin w ↪ ι) (a b : Fin w) :
    Commute (PauliAut.cz (Sum.inr a) (Sum.inl (loc a)) (by simp))
      (PauliAut.cz (Sum.inr b) (Sum.inl (loc b)) (by simp)) := by
  by_cases hab : a = b
  · subst hab; exact Commute.refl _
  · ext P q
    · rfl
    · cases q with
      | inl i =>
        by_cases ha : i = loc a <;> by_cases hb : i = loc b
        · exact absurd (loc.injective (ha.symm.trans hb)) hab
        · subst ha; simp [Pauli.czFun, loc.injective.ne hab]
        · subst hb; simp [Pauli.czFun, loc.injective.ne (Ne.symm hab)]
        · simp [Pauli.czFun, ha, hb]
      | inr j =>
        by_cases ha : j = a <;> by_cases hb : j = b
        · exact absurd (ha.symm.trans hb) hab
        · subst ha; simp [Pauli.czFun, hab]
        · subst hb; simp [Pauli.czFun, Ne.symm hab]
        · simp [Pauli.czFun, ha, hb]
    · simp only [PauliAut.mul_apply, PauliAut.cz_apply, Pauli.czFun]
      abel

/-- `shorZAut loc` is the product of the `w` commuting elementary two-qubit `CZ` gates
`CZ (anc j, data (loc j))`. -/
theorem shorZAut_eq_noncommProd (loc : Fin w ↪ ι) :
    shorZAut loc =
      (Finset.univ : Finset (Fin w)).noncommProd
        (fun j => PauliAut.cz (Sum.inr j) (Sum.inl (loc j)) (by simp))
        (setPairwise_commute_fun (commute_cz_shorZ loc) _) := by
  have hS : ∀ (S : Finset (Fin w)) (P : Pauli (ι ⊕ Fin w)),
      S.noncommProd (fun j => PauliAut.cz (Sum.inr j) (Sum.inl (loc j)) (by simp))
          (setPairwise_commute_fun (commute_cz_shorZ loc) _) P =
        ⟨P.x,
         Sum.elim (fun i => P.z (Sum.inl i) + ∑ j ∈ S, if loc j = i then P.x (Sum.inr j) else 0)
            (fun j => P.z (Sum.inr j) + if j ∈ S then P.x (Sum.inl (loc j)) else 0),
         P.phase + F2.toPhase (∑ j ∈ S, P.x (Sum.inl (loc j)) * P.x (Sum.inr j))⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro P
      rw [Finset.noncommProd_empty]
      ext q
      · rfl
      · cases q <;> simp
      · simp
    | @insert a s ha ih =>
      intro P
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, PauliAut.mul_apply, ih]
      ext q
      · rfl
      · cases q with
        | inl i =>
          by_cases hia : i = loc a
          · subst hia
            have hzero : ∑ j ∈ s, (if loc j = loc a then P.x (Sum.inr j) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj =>
                ite_eq_right fun h => absurd (loc.injective h ▸ hj) ha
            simp only [PauliAut.cz_apply, Pauli.czFun, Sum.elim_inl, Function.update_self,
              Finset.sum_insert ha, ↓reduceIte, hzero, add_zero]
          · simp only [PauliAut.cz_apply, Pauli.czFun,
              Function.update_of_ne (show (Sum.inl i : ι ⊕ Fin w) ≠ Sum.inl (loc a) by simp [hia]),
              Function.update_of_ne (show (Sum.inl i : ι ⊕ Fin w) ≠ Sum.inr a by simp),
              Sum.elim_inl, Finset.sum_insert ha,
              ite_eq_right (fun h : loc a = i => hia h.symm), zero_add]
        | inr j =>
          by_cases hja : j = a
          · subst hja
            simp only [PauliAut.cz_apply, Pauli.czFun,
              Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inl (loc j) by simp),
              Function.update_self, Sum.elim_inr, Finset.mem_insert, true_or, ↓reduceIte, ha,
              add_zero]
          · simp only [PauliAut.cz_apply, Pauli.czFun,
              Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inl (loc a) by simp),
              Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inr a by simp [hja]),
              Sum.elim_inr, Finset.mem_insert, hja, false_or]
      · simp only [PauliAut.cz_apply, Pauli.czFun, Finset.sum_insert ha, map_add]
        rw [mul_comm (P.x (Sum.inr a)) (P.x (Sum.inl (loc a)))]
        abel
  ext P q
  · rw [hS Finset.univ P]; rfl
  · rw [hS Finset.univ P]
    cases q <;> simp [shorZFun, liftLoc]
  · rw [hS Finset.univ P]
    simp [shorZFun, dotProduct]

/-- The unitary diagonal matrix of transversal `CZ (anc j, data (loc j))` on `ι ⊕ Fin w`. -/
def shorZMatrix (loc : Fin w ↪ ι) : Matrix (ι ⊕ Fin w → F2) (ι ⊕ Fin w → F2) ℂ :=
  Matrix.diagonal fun s => (-1 : ℂ) ^ (((s ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr)).val)

theorem shorZMatrix_mem_unitaryGroup (loc : Fin w ↪ ι) :
    shorZMatrix loc ∈ Matrix.unitaryGroup (ι ⊕ Fin w → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, shorZMatrix,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with s
  change star ((-1 : ℂ) ^ (((s ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr)).val)) *
      (-1 : ℂ) ^ (((s ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr)).val) = 1
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- Conjugation by `shorZMatrix loc` implements `shorZAut loc` on all Pauli matrices. -/
theorem shorZMatrix_mul_toMatrix (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorZMatrix loc * Pauli.toMatrix P = Pauli.toMatrix (shorZAut loc P) * shorZMatrix loc := by
  ext t s
  rw [shorZMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, shorZAut_apply, Pauli.toMatrix_apply,
    Pauli.toMatrix_apply]
  change (-1 : ℂ) ^ (((t ∘ Sum.inl ∘ loc) ⬝ᵥ (t ∘ Sum.inr)).val) *
      (if t = s + P.x then Complex.I ^ P.phase.val * (-1 : ℂ) ^ (P.z ⬝ᵥ s).val else 0) =
    (if t = s + P.x then
        Complex.I ^ (P.phase + F2.toPhase ((P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr))).val *
          (-1 : ℂ) ^ ((shorZFun loc P).z ⬝ᵥ s).val
      else 0) * (-1 : ℂ) ^ (((s ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr)).val)
  split_ifs with ht
  · subst ht
    have hdot1 : ((s + P.x) ∘ Sum.inl ∘ loc) ⬝ᵥ ((s + P.x) ∘ Sum.inr) =
        (s ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr) +
          (s ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
          (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr) +
          (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) := by
      simp only [dotProduct, Function.comp_apply, Pi.add_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      abel
    have hdot2 : (shorZFun loc P).z ⬝ᵥ s =
        P.z ⬝ᵥ s + (s ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
          (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr) := by
      have hcross : liftLoc loc (P.x ∘ Sum.inr) ⬝ᵥ (s ∘ Sum.inl) =
          (s ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) := by
        rw [liftLoc_dotProduct, dotProduct_comm]
        rfl
      simp only [shorZFun, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, add_mul, Finset.sum_add_distrib]
      change ∑ i, P.z (Sum.inl i) * s (Sum.inl i) +
            liftLoc loc (P.x ∘ Sum.inr) ⬝ᵥ (s ∘ Sum.inl) +
            (∑ j, P.z (Sum.inr j) * s (Sum.inr j) +
              (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr)) =
          ∑ i, P.z (Sum.inl i) * s (Sum.inl i) + ∑ j, P.z (Sum.inr j) * s (Sum.inr j) +
            (s ∘ Sum.inl ∘ loc) ⬝ᵥ (P.x ∘ Sum.inr) +
            (P.x ∘ Sum.inl ∘ loc) ⬝ᵥ (s ∘ Sum.inr)
      rw [hcross]; abel
    rw [hdot1, hdot2, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_apply, ← Pauli.phaseChar_toPhase,
      ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase, ← Pauli.phaseChar_toPhase,
      ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    simp only [map_add]
    abel
  · simp

/-- **Shor `Z`-check (`CZ`) Pauli propagation**:
transversal `CZ` copies ancilla `X`-errors as `Z`-errors onto `data (loc j)` and copies data
`X`-errors as `Z`-errors onto `anc j`, with exact phase equality. -/
theorem shorZCheck_propagation (loc : Fin w ↪ ι) (E_d : Pauli ι) (E_a : Pauli (Fin w)) :
    shorZAut loc (GenPauli.tensor (E_d, E_a)) =
      GenPauli.tensor (E_d * Pauli.ofZ (liftLoc loc E_a.x), Pauli.ofZ (E_d.x ∘ loc) * E_a) := by
  ext q
  · cases q <;> simp [shorZFun]
  · cases q with
    | inl i => simp [shorZFun]
    | inr j => simp [shorZFun, add_comm]
  · simp only [shorZAut_apply, shorZFun, GenPauli.tensor_x, GenPauli.tensor_phase,
      GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.ofZ_x, GenPauli.ofZ_z, dotProduct_zero,
      map_zero, add_zero, zero_add]
    have h1 : (Sum.elim E_d.x E_a.x) ∘ Sum.inl ∘ loc = E_d.x ∘ loc := rfl
    have h2 : (Sum.elim E_d.x E_a.x) ∘ Sum.inr = E_a.x := rfl
    rw [h1, h2, add_assoc]

/-- **Shor `Z`-check (`CZ`) exact syndrome readout (Gottesman, Section 11.1, pp. 181–182)**:
for any state `ψ` fixed by `shorZCheck loc` and any cat state `φ ∈ (catStab w).codeSpace`, after
transversal `CZ` and `X`-basis measurement `m`, every outcome with nonzero amplitude satisfies
`∑ j, m j = Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j, E_a.z j`. -/
theorem shorZCheck_syndrome_readout (loc : Fin w ↪ ι)
    {ψ : (ι → F2) → ℂ} (hψ : Pauli.toMatrix (shorZCheck loc) *ᵥ ψ = ψ)
    {φ : (Fin w → F2) → ℂ} (hφ : φ ∈ (catStab w).codeSpace)
    (E_d : Pauli ι) (E_a : Pauli (Fin w)) (m : Fin w → F2)
    (hne : catXMeasProj m *ᵥ
      (shorZMatrix loc *ᵥ
        (Pauli.toMatrix (GenPauli.tensor (E_d, E_a)) *ᵥ tensorSum ψ φ)) ≠ 0) :
    ∑ j : Fin w, m j = Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j : Fin w, E_a.z j := by
  let Xall : Pauli (Fin w) := Pauli.ofX (fun _ => 1)
  let Q : Pauli (ι ⊕ Fin w) := GenPauli.tensor (shorZCheck loc, Xall)
  let E : Pauli (ι ⊕ Fin w) := GenPauli.tensor (E_d, E_a)
  have hshorQ : shorZAut loc Q = GenPauli.inr Xall := by
    ext q
    · cases q <;> simp [Q, Xall, shorZCheck, shorZFun, GenPauli.inr]
    · cases q with
      | inl i => simp [Q, Xall, shorZCheck, shorZFun, GenPauli.inr, F2.add_self]
      | inr j => simp [Q, Xall, shorZCheck, shorZFun, GenPauli.inr]
    · simp [Q, Xall, shorZCheck, shorZFun, GenPauli.inr, dotProduct]
  have hQfix : Pauli.toMatrix Q *ᵥ tensorSum ψ φ = tensorSum ψ φ := by
    rw [toMatrix_tensor_mulVec_tensorSum, hψ, hφ _ (ofX_all_mem_catStab w)]
  have hform : Symp.form Q.toSymp E.toSymp =
      Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j : Fin w, E_a.z j := by
    rw [GenPauli.toSymp_tensor, GenPauli.toSymp_tensor, Symp.form_sumElim,
      Symp.form_comm (shorZCheck loc).toSymp E_d.toSymp]
    congr 1
    rw [show Xall.toSymp = Symp.mk (fun _ => 1) 0 from GenPauli.toSymp_ofX _, Symp.form_apply]
    simp [dotProduct]; rfl
  have hL : (catXMeasProj m * Pauli.toMatrix (GenPauli.inr Xall)) *ᵥ
      (shorZMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ)) =
      ((-1 : ℂ) ^ (∑ j : Fin w, m j).val) •
        (catXMeasProj m *ᵥ (shorZMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ))) := by
    rw [catXMeasProj_mul_ofX_all, Matrix.smul_mulVec]
  have hR : (catXMeasProj m * Pauli.toMatrix (GenPauli.inr Xall)) *ᵥ
      (shorZMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ)) =
      ((-1 : ℂ) ^ (Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j : Fin w, E_a.z j).val) •
        (catXMeasProj m *ᵥ (shorZMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ φ))) := by
    rw [← Matrix.mulVec_mulVec _ (catXMeasProj m), Matrix.mulVec_mulVec _ (Pauli.toMatrix _),
      ← hshorQ, ← shorZMatrix_mul_toMatrix loc Q, ← Matrix.mulVec_mulVec _ (shorZMatrix loc),
      Matrix.mulVec_mulVec _ (Pauli.toMatrix Q), GenPauli.toMatrix_mul_comm, hform,
      Pauli.phaseChar_toPhase, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec _ (Pauli.toMatrix E), hQfix]
  exact neg_one_val_eq_of_smul_eq hne (hL.symm.trans hR)

/-- When the cat state has no `Z`-errors (`E_a.z = 0`), the `X`-basis measurement parity after
transversal `CZ` equals the exact syndrome bit `Symp.form E_d.toSymp (shorZCheck loc).toSymp`. -/
theorem shorZCheck_syndrome_readout_clean (loc : Fin w ↪ ι)
    {ψ : (ι → F2) → ℂ} (hψ : Pauli.toMatrix (shorZCheck loc) *ᵥ ψ = ψ)
    {φ : (Fin w → F2) → ℂ} (hφ : φ ∈ (catStab w).codeSpace)
    (E_d : Pauli ι) {E_a : Pauli (Fin w)} (hEz : E_a.z = 0) (m : Fin w → F2)
    (hne : catXMeasProj m *ᵥ
      (shorZMatrix loc *ᵥ
        (Pauli.toMatrix (GenPauli.tensor (E_d, E_a)) *ᵥ tensorSum ψ φ)) ≠ 0) :
    ∑ j : Fin w, m j = Symp.form E_d.toSymp (shorZCheck loc).toSymp := by
  have h := shorZCheck_syndrome_readout loc hψ hφ E_d E_a m hne
  simpa [hEz] using h

/-- **No hook errors from ancilla faults in Shor `Z`-check (`CZ`)**:
any ancilla error `E_a` of weight at most `s` propagates to a data error of weight at most `s`. -/
theorem shorZCheck_no_hook_error (loc : Fin w ↪ ι) (E_d : Pauli ι) {E_a : Pauli (Fin w)} {s : ℕ}
    (hs : E_a.weight ≤ s) :
    (Pauli.ofZ (liftLoc loc E_a.x) : Pauli ι).weight ≤ s ∧
      (dataPart (shorZAut loc (GenPauli.tensor (E_d, E_a)))).weight ≤ E_d.weight + s := by
  have h1 : (Pauli.ofZ (liftLoc loc E_a.x) : Pauli ι).weight ≤ s :=
    (weight_ofZ_liftLoc_x_le loc E_a).trans hs
  refine ⟨h1, ?_⟩
  rw [shorZCheck_propagation, weight_dataPart_tensor]
  exact (GenPauli.weight_mul_le _ _).trans (Nat.add_le_add_left h1 _)

/-- **No hook errors from coupling-gate faults in Shor `Z`-check (`CZ`)**:
any fault `G` from at most `s` faulty `CZ` gates stays supported on `pairSupport loc F` and has
data weight at most `s`. -/
theorem shorZCheck_gate_faults_no_hook (loc : Fin w ↪ ι) {F : Finset (Fin w)} {s : ℕ}
    (hF : F.card ≤ s) {G : Pauli (ι ⊕ Fin w)}
    (hG : G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w))) :
    shorZAut loc G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w)) ∧
      (dataPart (shorZAut loc G)).weight ≤ s := by
  have hmem : shorZAut loc G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w)) := by
    rw [GenPauli.mem_supportedOn]
    intro q hq
    cases q with
    | inl i =>
      have ⟨hGx, hGz⟩ := GenPauli.mem_supportedOn.1 hG (Sum.inl i) hq
      have hlift : liftLoc loc (G.x ∘ Sum.inr) i = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : loc j = i
        · have hjF : j ∉ F := fun h => hq (by
            simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union,
              Set.mem_image, Finset.mem_coe, Function.comp_apply]
            exact Or.inl ⟨j, h, by simp [hj]⟩)
          have hj_not : (Sum.inr j : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
            simp [pairSupport, hjF]
          have hx0 := (GenPauli.mem_supportedOn.1 hG (Sum.inr j) hj_not).1
          simp [hj, hx0]
        · simp [hj]
      simp [shorZFun, hGx, hGz, hlift]
    | inr j =>
      have ⟨hGx, hGz⟩ := GenPauli.mem_supportedOn.1 hG (Sum.inr j) hq
      have hjF : j ∉ F := fun h => hq (by
        simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union,
          Set.mem_image, Finset.mem_coe]
        exact Or.inr ⟨j, h, rfl⟩)
      have hloc_not : (Sum.inl (loc j) : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
        simp [pairSupport, loc.injective.eq_iff, hjF]
      have hx0 := (GenPauli.mem_supportedOn.1 hG (Sum.inl (loc j)) hloc_not).1
      simp [shorZFun, hGx, hGz, hx0]
  exact ⟨hmem, (weight_dataPart_le_of_mem_pairSupport loc hmem).trans hF⟩

/-! ### Shor `Z`-check gadget via transversal `CNOT (data → anc)` (`Z`-basis readout) -/

/-- Pauli action of transversal CNOT from data qubit `loc j` to ancilla qubit `j`
(`X_{data (loc j)} ↦ X_{data (loc j)} X_{anc j}`, `Z_{anc j} ↦ Z_{data (loc j)} Z_{anc j}`). -/
def shorZCNOTFun (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) : Pauli (ι ⊕ Fin w) :=
  ⟨Sum.elim (P.x ∘ Sum.inl) (P.x ∘ Sum.inr + P.x ∘ Sum.inl ∘ loc),
   Sum.elim (P.z ∘ Sum.inl + liftLoc loc (P.z ∘ Sum.inr)) (P.z ∘ Sum.inr),
   P.phase⟩

omit [Fintype ι] in
private theorem shorZCNOTFun_invol (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorZCNOTFun loc (shorZCNOTFun loc P) = P := by
  ext q
  · cases q with
    | inl i => rfl
    | inr j => simp [shorZCNOTFun, add_assoc, F2.add_self]
  · cases q with
    | inl i => simp [shorZCNOTFun, add_assoc, F2.add_self]
    | inr j => rfl
  · rfl

private theorem shorZCNOTFun_mul (loc : Fin w ↪ ι) (P Q : Pauli (ι ⊕ Fin w)) :
    shorZCNOTFun loc (P * Q) = shorZCNOTFun loc P * shorZCNOTFun loc Q := by
  ext q
  · cases q with
    | inl i => rfl
    | inr j =>
      simp only [shorZCNOTFun, GenPauli.mul_x, Sum.elim_inr, Pi.add_apply, Function.comp_apply]
      abel
  · cases q with
    | inl i =>
      change P.z (Sum.inl i) + Q.z (Sum.inl i) +
          liftLoc loc ((P.z + Q.z) ∘ Sum.inr) i =
        (P.z (Sum.inl i) + liftLoc loc (P.z ∘ Sum.inr) i) +
          (Q.z (Sum.inl i) + liftLoc loc (Q.z ∘ Sum.inr) i)
      have hcomp : (P.z + Q.z) ∘ Sum.inr = P.z ∘ Sum.inr + Q.z ∘ Sum.inr := rfl
      rw [hcomp, liftLoc_add]
      simp only [Pi.add_apply]; abel
    | inr j => rfl
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase + F2.toPhase ((shorZCNOTFun loc P).z ⬝ᵥ (shorZCNOTFun loc Q).x)
    congr 2
    have hdot : (shorZCNOTFun loc P).z ⬝ᵥ (shorZCNOTFun loc Q).x = P.z ⬝ᵥ Q.x := by
      simp only [shorZCNOTFun, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Function.comp_apply, mul_add, add_mul, Finset.sum_add_distrib]
      have hcross : ∑ i : ι, liftLoc loc (P.z ∘ Sum.inr) i * Q.x (Sum.inl i) =
          ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inl (loc j)) :=
        liftLoc_dotProduct loc (P.z ∘ Sum.inr) (Q.x ∘ Sum.inl)
      rw [hcross]
      calc ∑ i : ι, P.z (Sum.inl i) * Q.x (Sum.inl i) +
              ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inl (loc j)) +
              (∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inr j) +
                ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inl (loc j)))
          = ∑ i : ι, P.z (Sum.inl i) * Q.x (Sum.inl i) +
              ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inr j) +
              ((∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inl (loc j))) +
                (∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inl (loc j)))) := by abel
        _ = ∑ i : ι, P.z (Sum.inl i) * Q.x (Sum.inl i) +
              ∑ j : Fin w, P.z (Sum.inr j) * Q.x (Sum.inr j) := by
              rw [F2.add_self, add_zero]
    rw [hdot]

/-- The transversal CNOT (`data (loc j) → anc j`) Pauli automorphism for Shor `Z`-check
extraction using `H^{⊗ w} |cat⟩` and `Z`-basis measurement. -/
def shorZCNOTAut (loc : Fin w ↪ ι) : PauliAut (ι ⊕ Fin w) :=
  PauliAut.mk
    { toFun := shorZCNOTFun loc
      invFun := shorZCNOTFun loc
      left_inv := shorZCNOTFun_invol loc
      right_inv := shorZCNOTFun_invol loc
      map_mul' := shorZCNOTFun_mul loc }
    (fun k => by
      ext q
      · cases q <;> simp [shorZCNOTFun]
      · cases q <;> simp [shorZCNOTFun]
      · rfl)

@[simp] theorem shorZCNOTAut_apply (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorZCNOTAut loc P = shorZCNOTFun loc P := rfl

private theorem commute_cnot_shorZCNOT (loc : Fin w ↪ ι) (a b : Fin w) :
    Commute (PauliAut.cnot (Sum.inl (loc a)) (Sum.inr a) (by simp))
      (PauliAut.cnot (Sum.inl (loc b)) (Sum.inr b) (by simp)) := by
  by_cases hab : a = b
  · subst hab; exact Commute.refl _
  · ext P q
    · cases q with
      | inl i => simp [Pauli.cnotFun]
      | inr j =>
        by_cases ha : j = a <;> by_cases hb : j = b
        · exact absurd (ha.symm.trans hb) hab
        · subst ha; simp [Pauli.cnotFun, hab]
        · subst hb; simp [Pauli.cnotFun, Ne.symm hab]
        · simp [Pauli.cnotFun, ha, hb]
    · cases q with
      | inl i =>
        by_cases ha : i = loc a <;> by_cases hb : i = loc b
        · exact absurd (loc.injective (ha.symm.trans hb)) hab
        · subst ha; simp [Pauli.cnotFun, loc.injective.ne hab]
        · subst hb; simp [Pauli.cnotFun, loc.injective.ne (Ne.symm hab)]
        · simp [Pauli.cnotFun, ha, hb]
      | inr j => simp [Pauli.cnotFun]
    · rfl

/-- `shorZCNOTAut loc` is the product of the `w` commuting elementary two-qubit CNOT gates
`CNOT (data (loc j), anc j)`. -/
theorem shorZCNOTAut_eq_noncommProd (loc : Fin w ↪ ι) :
    shorZCNOTAut loc =
      (Finset.univ : Finset (Fin w)).noncommProd
        (fun j => PauliAut.cnot (Sum.inl (loc j)) (Sum.inr j) (by simp))
        (setPairwise_commute_fun (commute_cnot_shorZCNOT loc) _) := by
  have hS : ∀ (S : Finset (Fin w)) (P : Pauli (ι ⊕ Fin w)),
      S.noncommProd (fun j => PauliAut.cnot (Sum.inl (loc j)) (Sum.inr j) (by simp))
          (setPairwise_commute_fun (commute_cnot_shorZCNOT loc) _) P =
        ⟨Sum.elim (P.x ∘ Sum.inl)
            (fun j => P.x (Sum.inr j) + if j ∈ S then P.x (Sum.inl (loc j)) else 0),
         Sum.elim (fun i => P.z (Sum.inl i) + ∑ j ∈ S, if loc j = i then P.z (Sum.inr j) else 0)
            (P.z ∘ Sum.inr),
         P.phase⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro P
      rw [Finset.noncommProd_empty]
      ext q
      · cases q <;> simp
      · cases q <;> simp
      · rfl
    | @insert a s ha ih =>
      intro P
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, PauliAut.mul_apply, ih]
      ext q
      · cases q with
        | inl i =>
          simp only [PauliAut.cnot_apply, Pauli.cnotFun,
            Function.update_of_ne (show (Sum.inl i : ι ⊕ Fin w) ≠ Sum.inr a by simp), Sum.elim_inl]
        | inr j =>
          by_cases hja : j = a
          · subst hja
            simp only [PauliAut.cnot_apply, Pauli.cnotFun, Function.update_self, Sum.elim_inl,
              Sum.elim_inr, Function.comp_apply, Finset.mem_insert, true_or, ↓reduceIte, ha,
              add_zero]
          · simp only [PauliAut.cnot_apply, Pauli.cnotFun,
              Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inr a by simp [hja]),
              Sum.elim_inr, Finset.mem_insert, hja, false_or]
      · cases q with
        | inl i =>
          by_cases hia : i = loc a
          · subst hia
            have hzero : ∑ j ∈ s, (if loc j = loc a then P.z (Sum.inr j) else 0) = 0 :=
              Finset.sum_eq_zero fun j hj =>
                ite_eq_right fun h => absurd (loc.injective h ▸ hj) ha
            simp only [PauliAut.cnot_apply, Pauli.cnotFun, Sum.elim_inl, Sum.elim_inr,
              Function.update_self, Function.comp_apply, Finset.sum_insert ha, ↓reduceIte,
              hzero, add_zero]
          · simp only [PauliAut.cnot_apply, Pauli.cnotFun,
              Function.update_of_ne (show (Sum.inl i : ι ⊕ Fin w) ≠ Sum.inl (loc a) by simp [hia]),
              Sum.elim_inl, Finset.sum_insert ha,
              ite_eq_right (fun h : loc a = i => hia h.symm), zero_add]
        | inr j =>
          simp only [PauliAut.cnot_apply, Pauli.cnotFun,
            Function.update_of_ne (show (Sum.inr j : ι ⊕ Fin w) ≠ Sum.inl (loc a) by simp),
            Sum.elim_inr]
      · rfl
  ext P q
  · rw [hS Finset.univ P]
    cases q <;> simp [shorZCNOTFun]
  · rw [hS Finset.univ P]
    cases q <;> simp [shorZCNOTFun, liftLoc]
  · rw [hS Finset.univ P]
    rfl

private def shorZCNOTMap (loc : Fin w ↪ ι) (s : ι ⊕ Fin w → F2) : ι ⊕ Fin w → F2 :=
  Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr + s ∘ Sum.inl ∘ loc)

omit [Fintype ι] [DecidableEq ι] in
private theorem shorZCNOTMap_invol (loc : Fin w ↪ ι) (s : ι ⊕ Fin w → F2) :
    shorZCNOTMap loc (shorZCNOTMap loc s) = s := by
  ext q
  cases q with
  | inl i => rfl
  | inr j => simp [shorZCNOTMap, add_assoc, F2.add_self]

omit [Fintype ι] [DecidableEq ι] in
private theorem shorZCNOTMap_add (loc : Fin w ↪ ι) (s t : ι ⊕ Fin w → F2) :
    shorZCNOTMap loc (s + t) = shorZCNOTMap loc s + shorZCNOTMap loc t := by
  ext q
  cases q with
  | inl i => rfl
  | inr j => simp [shorZCNOTMap]; abel

/-- The unitary matrix of transversal CNOT (`data (loc j) → anc j`) on `ι ⊕ Fin w`. -/
def shorZCNOTMatrix (loc : Fin w ↪ ι) : Matrix (ι ⊕ Fin w → F2) (ι ⊕ Fin w → F2) ℂ :=
  Matrix.of fun t s => if t = shorZCNOTMap loc s then 1 else 0

theorem shorZCNOTMatrix_mem_unitaryGroup (loc : Fin w ↪ ι) :
    shorZCNOTMatrix loc ∈ Matrix.unitaryGroup (ι ⊕ Fin w → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hH : (shorZCNOTMatrix loc)ᴴ = shorZCNOTMatrix loc := by
    ext t s
    simp only [Matrix.conjTranspose_apply, shorZCNOTMatrix, Matrix.of_apply]
    have hiff : s = shorZCNOTMap loc t ↔ t = shorZCNOTMap loc s :=
      ⟨fun h => by rw [h, shorZCNOTMap_invol], fun h => by rw [h, shorZCNOTMap_invol]⟩
    simp only [hiff]
    split_ifs <;> simp
  rw [hH]
  ext t s
  simp only [Matrix.mul_apply, shorZCNOTMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply, shorZCNOTMap_invol]

/-- Conjugation by `shorZCNOTMatrix loc` implements `shorZCNOTAut loc` on all Pauli matrices. -/
theorem shorZCNOTMatrix_mul_toMatrix (loc : Fin w ↪ ι) (P : Pauli (ι ⊕ Fin w)) :
    shorZCNOTMatrix loc * Pauli.toMatrix P =
      Pauli.toMatrix (shorZCNOTAut loc P) * shorZCNOTMatrix loc := by
  ext t s
  have hL : (shorZCNOTMatrix loc * Pauli.toMatrix P) t s =
      Pauli.toMatrix P (shorZCNOTMap loc t) s := by
    simp only [Matrix.mul_apply, shorZCNOTMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (shorZCNOTMap loc t)]
    · simp [shorZCNOTMap_invol]
    · intro u _ hu
      have hne : t ≠ shorZCNOTMap loc u := fun h => hu (by rw [h, shorZCNOTMap_invol])
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hR : (Pauli.toMatrix (shorZCNOTAut loc P) * shorZCNOTMatrix loc) t s =
      Pauli.toMatrix (shorZCNOTAut loc P) t (shorZCNOTMap loc s) := by
    simp only [Matrix.mul_apply, shorZCNOTMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hL, hR, Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  have hcond : shorZCNOTMap loc t = s + P.x ↔ t = shorZCNOTMap loc s + (shorZCNOTAut loc P).x := by
    have hx : (shorZCNOTAut loc P).x = shorZCNOTMap loc P.x := rfl
    rw [hx, ← shorZCNOTMap_add]
    exact ⟨fun h => by rw [← shorZCNOTMap_invol loc t, h], fun h => by rw [h, shorZCNOTMap_invol]⟩
  have hdot : (shorZCNOTAut loc P).z ⬝ᵥ shorZCNOTMap loc s = P.z ⬝ᵥ s := by
    simp only [shorZCNOTAut_apply, shorZCNOTFun, shorZCNOTMap, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Function.comp_apply, mul_add, add_mul,
      Finset.sum_add_distrib]
    have hcross : ∑ i : ι, liftLoc loc (P.z ∘ Sum.inr) i * s (Sum.inl i) =
        ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inl (loc j)) :=
      liftLoc_dotProduct loc (P.z ∘ Sum.inr) (s ∘ Sum.inl)
    rw [hcross]
    calc ∑ i : ι, P.z (Sum.inl i) * s (Sum.inl i) +
            ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inl (loc j)) +
            (∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inr j) +
              ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inl (loc j)))
        = ∑ i : ι, P.z (Sum.inl i) * s (Sum.inl i) +
            ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inr j) +
            ((∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inl (loc j))) +
              (∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inl (loc j)))) := by abel
      _ = ∑ i : ι, P.z (Sum.inl i) * s (Sum.inl i) +
            ∑ j : Fin w, P.z (Sum.inr j) * s (Sum.inr j) := by
            rw [F2.add_self, add_zero]
  simp only [hcond, hdot]
  rfl

/-- **Shor `Z`-check (`CNOT data → anc`) Pauli propagation**:
transversal CNOT (`data → anc`) copies data `X`-errors onto ancilla and copies ancilla `Z`-errors
onto `data (loc j)`, with exact phase equality. -/
theorem shorZCNOT_propagation (loc : Fin w ↪ ι) (E_d : Pauli ι) (E_a : Pauli (Fin w)) :
    shorZCNOTAut loc (GenPauli.tensor (E_d, E_a)) =
      GenPauli.tensor (E_d * Pauli.ofZ (liftLoc loc E_a.z), Pauli.ofX (E_d.x ∘ loc) * E_a) := by
  ext q
  · cases q with
    | inl i => simp [shorZCNOTFun]
    | inr j => simp [shorZCNOTFun, add_comm]
  · cases q <;> simp [shorZCNOTFun]
  · simp [shorZCNOTFun]

/-- **Shor `Z`-check (`CNOT data → anc`) exact syndrome readout**:
for any state `ψ` fixed by `shorZCheck loc` and the Hadamard-basis cat state `catStateH w`, after
transversal CNOT (`data → anc`) and `Z`-basis measurement `m`, every outcome with nonzero amplitude
satisfies `∑ j, m j = Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j, E_a.x j`. -/
theorem shorZCNOT_syndrome_readout (loc : Fin w ↪ ι)
    {ψ : (ι → F2) → ℂ} (hψ : Pauli.toMatrix (shorZCheck loc) *ᵥ ψ = ψ)
    (E_d : Pauli ι) (E_a : Pauli (Fin w)) (m : Fin w → F2)
    (hne : catZMeasProj m *ᵥ
      (shorZCNOTMatrix loc *ᵥ
        (Pauli.toMatrix (GenPauli.tensor (E_d, E_a)) *ᵥ tensorSum ψ (catStateH w))) ≠ 0) :
    ∑ j : Fin w, m j = Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j : Fin w, E_a.x j := by
  let Zall : Pauli (Fin w) := Pauli.ofZ (fun _ => 1)
  let Q : Pauli (ι ⊕ Fin w) := GenPauli.tensor (shorZCheck loc, Zall)
  let E : Pauli (ι ⊕ Fin w) := GenPauli.tensor (E_d, E_a)
  have hshorQ : shorZCNOTAut loc Q = GenPauli.inr Zall := by
    ext q
    · cases q <;> simp [Q, Zall, shorZCheck, shorZCNOTFun, GenPauli.inr]
    · cases q with
      | inl i => simp [Q, Zall, shorZCheck, shorZCNOTFun, GenPauli.inr, F2.add_self]
      | inr j => simp [Q, Zall, shorZCheck, shorZCNOTFun, GenPauli.inr]
    · simp [Q, Zall, shorZCheck, shorZCNOTFun, GenPauli.inr]
  have hQfix : Pauli.toMatrix Q *ᵥ tensorSum ψ (catStateH w) = tensorSum ψ (catStateH w) := by
    rw [toMatrix_tensor_mulVec_tensorSum, hψ, toMatrix_ofZ_all_mulVec_catStateH]
  have hform : Symp.form Q.toSymp E.toSymp =
      Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j : Fin w, E_a.x j := by
    rw [GenPauli.toSymp_tensor, GenPauli.toSymp_tensor, Symp.form_sumElim,
      Symp.form_comm (shorZCheck loc).toSymp E_d.toSymp]
    congr 1
    rw [show Zall.toSymp = Symp.mk 0 (fun _ => 1) from GenPauli.toSymp_ofZ _, Symp.form_apply]
    simp [dotProduct]; rfl
  have hL : (catZMeasProj m * Pauli.toMatrix (GenPauli.inr Zall)) *ᵥ
      (shorZCNOTMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ (catStateH w))) =
      ((-1 : ℂ) ^ (∑ j : Fin w, m j).val) •
        (catZMeasProj m *ᵥ
          (shorZCNOTMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ (catStateH w)))) := by
    rw [catZMeasProj_mul_ofZ_all, Matrix.smul_mulVec]
  have hR : (catZMeasProj m * Pauli.toMatrix (GenPauli.inr Zall)) *ᵥ
      (shorZCNOTMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ (catStateH w))) =
      ((-1 : ℂ) ^ (Symp.form E_d.toSymp (shorZCheck loc).toSymp + ∑ j : Fin w, E_a.x j).val) •
        (catZMeasProj m *ᵥ
          (shorZCNOTMatrix loc *ᵥ (Pauli.toMatrix E *ᵥ tensorSum ψ (catStateH w)))) := by
    rw [← Matrix.mulVec_mulVec _ (catZMeasProj m), Matrix.mulVec_mulVec _ (Pauli.toMatrix _),
      ← hshorQ, ← shorZCNOTMatrix_mul_toMatrix loc Q,
      ← Matrix.mulVec_mulVec _ (shorZCNOTMatrix loc),
      Matrix.mulVec_mulVec _ (Pauli.toMatrix Q), GenPauli.toMatrix_mul_comm, hform,
      Pauli.phaseChar_toPhase, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec _ (Pauli.toMatrix E), hQfix]
  exact neg_one_val_eq_of_smul_eq hne (hL.symm.trans hR)

/-- When the `H^{⊗ w}|cat⟩` ancilla has zero `X`-errors (`E_a.x = 0`), the `Z`-basis measurement
parity equals the exact syndrome bit `Symp.form E_d.toSymp (shorZCheck loc).toSymp`. -/
theorem shorZCNOT_syndrome_readout_clean (loc : Fin w ↪ ι)
    {ψ : (ι → F2) → ℂ} (hψ : Pauli.toMatrix (shorZCheck loc) *ᵥ ψ = ψ)
    (E_d : Pauli ι) {E_a : Pauli (Fin w)} (hEx : E_a.x = 0) (m : Fin w → F2)
    (hne : catZMeasProj m *ᵥ
      (shorZCNOTMatrix loc *ᵥ
        (Pauli.toMatrix (GenPauli.tensor (E_d, E_a)) *ᵥ tensorSum ψ (catStateH w))) ≠ 0) :
    ∑ j : Fin w, m j = Symp.form E_d.toSymp (shorZCheck loc).toSymp := by
  have h := shorZCNOT_syndrome_readout loc hψ E_d E_a m hne
  simpa [hEx] using h

/-- **No hook errors from ancilla faults in Shor `Z`-check (`CNOT data → anc`)**:
any ancilla error `E_a` of weight at most `s` propagates to a data error of weight at most `s`. -/
theorem shorZCNOT_no_hook_error (loc : Fin w ↪ ι) (E_d : Pauli ι) {E_a : Pauli (Fin w)} {s : ℕ}
    (hs : E_a.weight ≤ s) :
    (Pauli.ofZ (liftLoc loc E_a.z) : Pauli ι).weight ≤ s ∧
      (dataPart (shorZCNOTAut loc (GenPauli.tensor (E_d, E_a)))).weight ≤ E_d.weight + s := by
  have h1 : (Pauli.ofZ (liftLoc loc E_a.z) : Pauli ι).weight ≤ s :=
    (weight_ofZ_liftLoc_z_le loc E_a).trans hs
  refine ⟨h1, ?_⟩
  rw [shorZCNOT_propagation, weight_dataPart_tensor]
  exact (GenPauli.weight_mul_le _ _).trans (Nat.add_le_add_left h1 _)

/-- **No hook errors from coupling-gate faults in Shor `Z`-check (`CNOT data → anc`)**:
any fault `G` from at most `s` faulty coupling gates stays supported on `pairSupport loc F` and has
data weight at most `s`. -/
theorem shorZCNOT_gate_faults_no_hook (loc : Fin w ↪ ι) {F : Finset (Fin w)} {s : ℕ}
    (hF : F.card ≤ s) {G : Pauli (ι ⊕ Fin w)}
    (hG : G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w))) :
    shorZCNOTAut loc G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w)) ∧
      (dataPart (shorZCNOTAut loc G)).weight ≤ s := by
  have hmem : shorZCNOTAut loc G ∈ GenPauli.supportedOn (pairSupport loc F : Set (ι ⊕ Fin w)) := by
    rw [GenPauli.mem_supportedOn]
    intro q hq
    cases q with
    | inl i =>
      have ⟨hGx, hGz⟩ := GenPauli.mem_supportedOn.1 hG (Sum.inl i) hq
      have hlift : liftLoc loc (G.z ∘ Sum.inr) i = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : loc j = i
        · have hjF : j ∉ F := fun h => hq (by
            simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union,
              Set.mem_image, Finset.mem_coe, Function.comp_apply]
            exact Or.inl ⟨j, h, by simp [hj]⟩)
          have hj_not : (Sum.inr j : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
            simp [pairSupport, hjF]
          have hz0 := (GenPauli.mem_supportedOn.1 hG (Sum.inr j) hj_not).2
          simp [hj, hz0]
        · simp [hj]
      simp [shorZCNOTFun, hGx, hGz, hlift]
    | inr j =>
      have ⟨hGx, hGz⟩ := GenPauli.mem_supportedOn.1 hG (Sum.inr j) hq
      have hjF : j ∉ F := fun h => hq (by
        simp only [pairSupport, Finset.coe_union, Finset.coe_image, Set.mem_union,
          Set.mem_image, Finset.mem_coe]
        exact Or.inr ⟨j, h, rfl⟩)
      have hloc_not : (Sum.inl (loc j) : ι ⊕ Fin w) ∉ (pairSupport loc F : Set (ι ⊕ Fin w)) := by
        simp [pairSupport, loc.injective.eq_iff, hjF]
      have hx0 := (GenPauli.mem_supportedOn.1 hG (Sum.inl (loc j)) hloc_not).1
      simp [shorZCNOTFun, hGx, hGz, hx0]
  exact ⟨hmem, (weight_dataPart_le_of_mem_pairSupport loc hmem).trans hF⟩

end ShorHelpers

end ShorEC

end Gadget
