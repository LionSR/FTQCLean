/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.Hilbert.Lift

/-!
# Measurement and error-correction gadgets in Hilbert space, with arbitrary faults

This file combines the two halves of `FTQCLean.FT.Gadget.Hilbert.Lift` (Theorem 10.1 / Corollary
10.2, and the realization of the Pauli frame in Hilbert space) to obtain Hilbert-space versions of
the fault-tolerance theorems of Gottesman's Chapters 11 and 12 under *arbitrary* faults at the
faulty locations: arbitrary operators, or arbitrary CP maps given by Kraus operators.

## The model

A noisy gadget is a `LocGadget` (one for each classical record of its measurements, the record
being one more index of its Kraus operators). The fault operators at its locations are arbitrary
operators acting on the qubits of the locations; a fault path `Φ` has `#Φ` faults.

* **Transversal measurement (Theorem 11.6)** is defined concretely here. The locations are the
  `n` single-qubit `Z` measurements of the block, `supp i = {i}`. For the record `m` the Kraus
  operator is the linear functional `ψ ↦ ⟨m| N_{i₁} ⋯ N_{iₙ} |ψ⟩` (`transversalZCircuit m`):
  every qubit carries its fault operator and is then measured ideally (a Pauli fault before a
  measurement either commutes with it or flips its outcome, Gottesman, p. 171). The classical
  output is the logical parities of the record corrected by a bounded syndrome decoder, as in
  `PauliFrame.transversalZ`. The ideal measurement is the projector `zParityProj C ω` onto the
  computational basis states whose logical `Z` parities are `ω`, applied to the ideally corrected
  codeword. Here the realization of the frame model is *proved*
  (`PauliFrame.transversalZCircuit_realizesMeas`). Only the `Z`-basis measurement is treated; the
  `X`-basis measurement is its Hadamard conjugate.
* **Steane and Knill error correction (Theorems 12.5 and 12.6)** are stated for every Hilbert
  gadget whose Pauli branches are realized (`PauliFrame.RealizesEC`) by the frame gadgets
  `PauliFrame.steaneEC` and `PauliFrame.knillEC` of `FTQCLean.FT.Gadget.FTErrorCorrection`: the
  Pauli branch with Pauli faults on `Φ` maps `E · codeword` to an amplitude times
  `out E φ · codeword` for some frame branch `φ` with at most `#Φ` faults. This is exactly the
  statement that the frame semantics is the Pauli-branch semantics; it is an explicit hypothesis
  of these theorems (the Hilbert circuits of Steane and Knill EC with their ancilla preparations
  are not constructed in this file). Under it, every Kraus operator of the gadget with arbitrary
  CP maps at the locations of `Φ`, `#Φ ≤ t`, satisfies the Hilbert ECRP and ECCP.
* **An ideal-syndrome EC gadget** (`PauliFrame.idealSyndromeEC`, `idealSyndromeCircuit`) shows
  that the realization hypothesis can be met: the ideal syndrome measurement followed by the
  decoded Pauli correction and arbitrary faults on the `n` qubits, for which the realization is
  proved, yielding the Hilbert ECRP and ECCP under arbitrary faults.

## Main statements

* `LocGadget.isFTECH_of_realizesEC`, `LocGadget.krausOp_isFTECH_of_realizesEC`: a gadget whose
  Pauli branches realize a frame FTEC gadget is a Hilbert FTEC gadget for arbitrary faults.
* `LocGadget.isMCPH_of_realizesMeas`, `LocGadget.krausOp_isMCPH_of_realizesMeas`: the same for
  measurement gadgets and the MCP.
* `PauliFrame.transversalZ_hilbert_isMCPH` (**Theorem 11.6 in Hilbert space**) and its Kraus
  version `PauliFrame.transversalZ_hilbert_krausOp_isMCPH`.
* `PauliFrame.transversalZ_hilbert_outcome_eq`, `PauliFrame.transversalZ_hilbert_cp_outcome_eq`:
  with arbitrary faults (in particular arbitrary trace-preserving CP maps) at the measurement
  locations of `Φ`, the distribution of the decoded logical outcome on every state with at most
  `r` errors, `r + #Φ ≤ t`, equals that of the ideal logical measurement of the ideally decoded
  state. `PauliFrame.sum_transversalZCircuit_krausOp` proves that the noisy gadget is trace
  preserving.
* `PauliFrame.steaneEC_hilbert_isFTECH` (**Theorem 12.5 in Hilbert space**).
* `PauliFrame.knillEC_hilbert_isFTECH` (**Theorem 12.6 in Hilbert space**).
* `PauliFrame.idealSyndromeEC_hilbert_isFTECH`: the ideal-syndrome EC gadget under arbitrary
  faults.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.1, Corollary 10.2, Definitions 10.15–10.18, Theorem 11.6 (Section
11.4), Theorems 12.5 and 12.6 (Sections 12.3 and 12.4).
-/

open Finset Matrix

/-! ### Circuit-level lifts -/

namespace LocGadget

variable {ι lam κ Loc Φf R O : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam]
  [DecidableEq lam]

/-- **Hilbert FTEC under arbitrary faults.** Let the Pauli branches of the gadget `G` on the fault
path `Φ` realize a frame FTEC gadget `Gf` with `#Φ` faults, for a code of distance at least
`2 t + 1`. Then for every family of fault operators that is faulty at most on `Φ` (arbitrary
operators on the qubits of the faulty locations), the gadget satisfies the Hilbert ECRP and ECCP
with `#Φ` faults (Gottesman, Corollary 10.2 with Definitions 10.17–10.18). -/
theorem isFTECH_of_realizesEC [Finite Loc] [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    (G : LocGadget ι Loc (Matrix (ι → F2) (ι → F2) ℂ)) {Gf : PauliFrame.ECGadget ι Φf} {t : ℕ}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (hGf : Gf.IsFTEC S.hat t) {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf → PauliFrame.RealizesEC S Gf Φ.card (G.pauliBranch Pf))
    {N : Loc → Matrix (ι → F2) (ι → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    Gadget.IsFTECH F z t (G.eval N) Φ.card :=
  Gadget.mem_ftecSpace.1 (G.mem_of_forall_pauli (fun Pf hPf =>
    Gadget.mem_ftecSpace.2 ((hreal Pf hPf).isFTECH F z hMin hd hGf)) hN)

/-- **Hilbert FTEC under arbitrary CP faults.** Under the hypotheses of `isFTECH_of_realizesEC`,
every Kraus operator of the gadget in which the locations of `Φ` carry arbitrary CP maps satisfies
the Hilbert ECRP and ECCP with `#Φ` faults. -/
theorem krausOp_isFTECH_of_realizesEC [Finite Loc] [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    (G : LocGadget ι Loc (Matrix (ι → F2) (ι → F2) ℂ)) {Gf : PauliFrame.ECGadget ι Φf} {t : ℕ}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (hGf : Gf.IsFTEC S.hat t) {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf → PauliFrame.RealizesEC S Gf Φ.card (G.pauliBranch Pf))
    {A : Loc → Type*} {K : ∀ l, A l → Matrix (ι → F2) (ι → F2) ℂ} (hK : G.IsKrausFault Φ K)
    (a : ∀ l, A l) : Gadget.IsFTECH F z t (G.krausOp K a) Φ.card :=
  G.isFTECH_of_realizesEC F z hMin hd hGf hreal (hK a)

/-- **Hilbert MCP under arbitrary faults.** Let the Pauli branches of the measurement gadget `G`
(one Kraus operator reporting the outcome `o`) on the fault path `Φ` realize a frame measurement
gadget `Gm` satisfying the MCP. Then for every family of fault operators that is faulty at most
on `Φ`, the gadget satisfies the Hilbert MCP with `#Φ` faults for the ideal projector `Pm o`
(Gottesman, Corollary 10.2 with Definition 10.15). -/
theorem isMCPH_of_realizesMeas [Finite Loc] [Finite κ] {X : Type*} {S : StabCode ι}
    (G : LocGadget ι Loc (Matrix X (ι → F2) ℂ)) {Gm : PauliFrame.MeasGadget ι R Φf O}
    {ideal : R → Symp ι F2 → O} {Pm : O → Matrix (ι → F2) (ι → F2) ℂ} {t : ℕ} {o : O}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hGm : Gm.IsMCP S.hat t ideal) {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf →
      PauliFrame.RealizesMeas S Gm ideal Pm Φ.card o (G.pauliBranch Pf))
    {N : Loc → Matrix (ι → F2) (ι → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    Gadget.IsMCPH F z t (Pm o) (G.eval N) Φ.card :=
  Gadget.mem_mcpSpace.1 (G.mem_of_forall_pauli (fun Pf hPf =>
    Gadget.mem_mcpSpace.2 ((hreal Pf hPf).isMCPH F z hMin hGm)) hN)

/-- **Hilbert MCP under arbitrary CP faults**: every Kraus operator of the measurement gadget with
arbitrary CP maps at the locations of `Φ` satisfies the Hilbert MCP with `#Φ` faults. -/
theorem krausOp_isMCPH_of_realizesMeas [Finite Loc] [Finite κ] {X : Type*}
    {S : StabCode ι} (G : LocGadget ι Loc (Matrix X (ι → F2) ℂ))
    {Gm : PauliFrame.MeasGadget ι R Φf O} {ideal : R → Symp ι F2 → O}
    {Pm : O → Matrix (ι → F2) (ι → F2) ℂ} {t : ℕ} {o : O} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) (hGm : Gm.IsMCP S.hat t ideal)
    {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf →
      PauliFrame.RealizesMeas S Gm ideal Pm Φ.card o (G.pauliBranch Pf))
    {A : Loc → Type*} {K : ∀ l, A l → Matrix (ι → F2) (ι → F2) ℂ} (hK : G.IsKrausFault Φ K)
    (a : ∀ l, A l) : Gadget.IsMCPH F z t (Pm o) (G.krausOp K a) Φ.card :=
  G.isMCPH_of_realizesMeas F z hMin hGm hreal (hK a)

end LocGadget

/-! ### Theorem 11.6: transversal measurement in Hilbert space -/

namespace PauliFrame

section Products

variable {ι : Type*} [Fintype ι]

/-- The product of the operators at all the locations `ι`, in a fixed order, as a multilinear
map. -/
noncomputable def prodML (ι : Type*) [Fintype ι] (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ (Fintype.card ι) A).domDomCongr (Fintype.equivFin ι).symm

theorem prodML_apply {A : Type*} [Ring A] [Algebra ℂ A] (N : ι → A) :
    prodML ι A N = (List.ofFn fun k => N ((Fintype.equivFin ι).symm k)).prod :=
  rfl

/-- The product of the Pauli operators of a Pauli branch, in the order of `prodML`. -/
noncomputable def pauliProd (P : ι → Pauli ι) : Pauli ι :=
  (List.ofFn fun k => P ((Fintype.equivFin ι).symm k)).prod

theorem support_list_prod_subset (L : List (Pauli ι)) (T : Finset ι)
    (h : ∀ P ∈ L, P.support ⊆ T) : L.prod.support ⊆ T := by
  classical
  induction L with
  | nil =>
    intro i hi
    simp [GenPauli.mem_support] at hi
  | cons P L ih =>
    rw [List.prod_cons]
    intro i hi
    rw [GenPauli.support_def, GenPauli.toSymp_mul] at hi
    rcases Finset.mem_union.1 (Symp.support_add_subset _ _ hi) with hP | hL
    · exact h P List.mem_cons_self hP
    · exact ih (fun Q hQ => h Q (List.mem_cons_of_mem P hQ)) hL

variable [DecidableEq ι]

theorem prodML_toMatrix (P : ι → Pauli ι) :
    prodML ι (Matrix (ι → F2) (ι → F2) ℂ) (fun i => Pauli.toMatrix (P i)) =
      Pauli.toMatrix (pauliProd P) := by
  rw [prodML_apply, pauliProd, map_list_prod, List.map_ofFn]
  rfl

end Products

section TransversalZ

variable {ι lam κ ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- The row of a matrix at the basis state `m`, as a linear map to linear functionals. -/
def rowMap (m : ι → F2) :
    Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix Unit (ι → F2) ℂ where
  toFun A := Matrix.of fun _ y => A m y
  map_add' A B := by
    ext
    simp
  map_smul' c A := by
    ext
    simp

/-- **The noisy transversal `Z` measurement with the record `m`** (Gottesman, Section 11.4): the
`n` measurement locations act on single qubits, `supp i = {i}`; with the fault operators `N i`
the Kraus operator for the record `m` is the functional `ψ ↦ ⟨m| N_{i₁} ⋯ N_{iₙ} |ψ⟩`. -/
noncomputable def transversalZCircuit (m : ι → F2) : LocGadget ι ι (Matrix Unit (ι → F2) ℂ) where
  supp i := {i}
  eval := (rowMap m).compMultilinearMap (prodML ι (Matrix (ι → F2) (ι → F2) ℂ))

theorem transversalZCircuit_eval_mulVec (m : ι → F2) (N : ι → Matrix (ι → F2) (ι → F2) ℂ)
    (ψ : (ι → F2) → ℂ) (u : Unit) :
    ((transversalZCircuit m).eval N *ᵥ ψ) u =
      (prodML ι (Matrix (ι → F2) (ι → F2) ℂ) N *ᵥ ψ) m :=
  rfl

/-- The logical `Z` parities of a measured word: the parities of all `Z`-type logical operators
`zb ∈ C_X^⊥`. -/
def zParities (C : CSSCode ι) (x : ι → F2) : C.C_X.dual → F2 :=
  fun zb => (zb : ι → F2) ⬝ᵥ x

/-- The classical output of the transversal `Z` measurement for the record `m`: the logical
parities of the record corrected by the syndrome decoder `δ` (as in `PauliFrame.transversalZ`). -/
def zOutcome (C : CSSCode ι) (H : Matrix ρ ι F2) (δ : (ρ → F2) → ι → F2) (m : ι → F2) :
    C.C_X.dual → F2 :=
  zParities C (correct H δ m)

/-- **The ideal logical `Z` measurement**: the projector onto the computational basis states
whose logical `Z` parities are `ω`. Applied to a codeword it projects onto the outcome `ω` of the
measurement of all logical `Z` operators. -/
noncomputable def zParityProj (C : CSSCode ι) (ω : C.C_X.dual → F2) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun x => @ite _ (zParities C x = ω) (Classical.dec _) 1 0

/-- A nonzero amplitude of `P χ` at `m` comes from the amplitude of `χ` at `m + P.x`. -/
theorem toMatrix_mulVec_apply_ne_zero {P : Pauli ι} {χ : (ι → F2) → ℂ} {m : ι → F2}
    (h : (Pauli.toMatrix P *ᵥ χ) m ≠ 0) : χ (m + P.x) ≠ 0 := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  change Pauli.toMatrix P m y * χ y ≠ 0 at hy
  have hxy : m = y + P.x := by
    by_contra hne
    exact hy (by simp [Pauli.toMatrix_apply, hne])
  have hy' : m + P.x = y := by
    rw [hxy, add_assoc, ZModModule.add_self, add_zero]
  rw [hy']
  exact right_ne_zero_of_mul hy

/-- The Pauli product of a Pauli branch on the fault path `Φ` is supported on `Φ`. -/
theorem support_pauliProd_subset {Φ : Finset ι} {P : ι → Pauli ι}
    (hP : (transversalZCircuit (0 : ι → F2)).IsPauliFault Φ P) : (pauliProd P).support ⊆ Φ := by
  refine support_list_prod_subset _ Φ fun Q hQ => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hQ
  set i := (Fintype.equivFin ι).symm k
  by_cases hi : i ∈ Φ
  · exact (hP.1 i hi).trans (Finset.singleton_subset_iff.2 hi)
  · rw [hP.2 i hi]
    intro j hj
    simp [GenPauli.mem_support] at hj

/-- **The Pauli branches of the noisy transversal `Z` measurement realize the frame gadget
`PauliFrame.transversalZ`.** With Pauli faults on the fault path `Φ`, the branch for the record
`m` fires on `E χ` only if the codeword `χ` has a nonzero amplitude at a word `x₀ ∈ C_Z^⊥` (the
ideal record) such that the frame branch with the `#Φ`-bounded flips `μ = (∏ P).x` reports the
outcome `zOutcome m`; the ideal outcome of `x₀` then has nonzero probability on `χ`. -/
theorem transversalZCircuit_realizesMeas (C : CSSCode ι) (H : Matrix ρ ι F2)
    (δ : (ρ → F2) → ι → F2) (m : ι → F2) {Φ : Finset ι} {P : ι → Pauli ι}
    (hP : (transversalZCircuit m).IsPauliFault Φ P) :
    RealizesMeas C.toStabCode (transversalZ C H δ) (transversalZIdeal C) (zParityProj C)
      Φ.card (zOutcome C H δ m) ((transversalZCircuit m).pauliBranch P) := by
  intro E χ hχ hne
  set Q := pauliProd P
  have hamp : (Pauli.toMatrix (Q * E) *ᵥ χ) m ≠ 0 := by
    intro h0
    apply hne
    funext u
    rw [LocGadget.pauliBranch, transversalZCircuit_eval_mulVec, prodML_toMatrix,
      Matrix.mulVec_mulVec, ← map_mul]
    exact h0
  have hx := toMatrix_mulVec_apply_ne_zero hamp
  set x := m + (Q * E).x
  have hxC : x ∈ C.C_Z.dual := by
    by_contra hn
    exact hx (CSSCode.apply_eq_zero_of_mem_codeSpace _ hχ hn)
  refine ⟨⟨x, hxC⟩, Q.x, ?_, ?_, ?_⟩
  · have hQ : (pauliProd P).support ⊆ Φ := support_pauliProd_subset ⟨hP.1, hP.2⟩
    calc hammingNorm Q.x = hammingNorm (Symp.x Q.toSymp) := rfl
      _ ≤ Symp.weight Q.toSymp := Symp.hammingNorm_x_le_weight _
      _ = Q.support.card := rfl
      _ ≤ Φ.card := Finset.card_le_card hQ
  · change zParities C (correct H δ (x + Symp.x E.toSymp + Q.x)) = zParities C (correct H δ m)
    congr 2
    rw [GenPauli.x_toSymp]
    ext i
    simp only [x, GenPauli.mul_x, Pi.add_apply]
    have : ∀ a b c : F2, a + (b + c) + c + b = a := by decide
    exact this _ _ _
  · intro h0
    apply hx
    have h1 := congrFun h0 x
    have hid : transversalZIdeal C ⟨x, hxC⟩ 0 = zParities C x := by
      funext zb
      simp [transversalZIdeal, zParities]
    rw [hid, zParityProj, Matrix.mulVec_diagonal] at h1
    simpa using h1

/-- **Theorem 11.6 in Hilbert space, arbitrary faults.** Let `C` be a CSS code of distance at
least `2 t + 1`, `δ` a bounded syndrome decoder for a check matrix `H` of `C_Z^⊥`, and `F` a frame
of least weight of `C`. For every record `m`, every fault path `Φ` of measurement locations and
every family of fault operators `N` faulty at most on `Φ` (arbitrary single-qubit operators before
the measurements of `Φ`), the Kraus operator of the noisy transversal `Z` measurement reporting
the decoded logical parities `zOutcome m` satisfies the Hilbert MCP with `#Φ` faults: on every
state with at most `r` errors, `r + #Φ ≤ t`, it vanishes unless the ideal logical `Z`
measurement of the ideally decoded state can give `zOutcome m`. -/
theorem transversalZ_hilbert_isMCPH [Finite κ] (C : CSSCode ι) {H : Matrix ρ ι F2} {t : ℕ}
    {δ : (ρ → F2) → ι → F2} (hH : LinearCode.ofCheck H = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδ : IsWordDecoder H t δ)
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : ι → F2) {Φ : Finset ι} {N : ι → Matrix (ι → F2) (ι → F2) ℂ}
    (hN : (transversalZCircuit m).IsFaultFamily Φ N) :
    Gadget.IsMCPH F z t (zParityProj C (zOutcome C H δ m)) ((transversalZCircuit m).eval N)
      Φ.card :=
  (transversalZCircuit m).isMCPH_of_realizesMeas F z hMin (transversalZ_isMCP C hH hd hδ)
    (fun _ hP => transversalZCircuit_realizesMeas C H δ m hP) hN

/-- **Theorem 11.6 in Hilbert space, arbitrary CP faults.** Every Kraus operator of the noisy
transversal `Z` measurement in which the measurement locations of `Φ` carry arbitrary CP maps
(Kraus operators on their qubits) satisfies the Hilbert MCP with `#Φ` faults. -/
theorem transversalZ_hilbert_krausOp_isMCPH [Finite κ] (C : CSSCode ι) {H : Matrix ρ ι F2}
    {t : ℕ} {δ : (ρ → F2) → ι → F2} (hH : LinearCode.ofCheck H = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδ : IsWordDecoder H t δ)
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (m : ι → F2) {Φ : Finset ι} {A : ι → Type*} {K : ∀ i, A i → Matrix (ι → F2) (ι → F2) ℂ}
    (hK : (transversalZCircuit m).IsKrausFault Φ K) (a : ∀ i, A i) :
    Gadget.IsMCPH F z t (zParityProj C (zOutcome C H δ m)) ((transversalZCircuit m).krausOp K a)
      Φ.card :=
  transversalZ_hilbert_isMCPH C hH hd hδ F z hMin m (hK a)

/-- The projectors of distinct outcomes of the ideal logical `Z` measurement annihilate each
other. -/
theorem zParityProj_mul_of_ne (C : CSSCode ι) {ω ω' : C.C_X.dual → F2} (h : ω ≠ ω') :
    zParityProj C ω' * zParityProj C ω = 0 := by
  rw [zParityProj, zParityProj, Matrix.diagonal_mul_diagonal]
  ext x y
  simp only [Matrix.diagonal_apply, Matrix.zero_apply]
  split_ifs with h1 h2 h3 <;> simp_all

omit [DecidableEq ι] in
/-- The projectors of the ideal logical `Z` measurement are complete. -/
theorem sum_zParityProj (C : CSSCode ι) [Fintype (C.C_X.dual → F2)] :
    ∑ ω, zParityProj C ω = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [zParityProj, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (zParities C x) (fun ω _ hω => by simp [Ne.symm hω])
      (fun h => absurd (mem_univ _) h)]
    simp
  · simp [hxy]

/-- The ideal logical `Z` measurement maps codewords to codewords: its projectors commute with
every stabilizer, since the `X` part of a stabilizer lies in `C_X` and does not change the
logical `Z` parities. -/
theorem zParityProj_mulVec_mem_codeSpace (C : CSSCode ι) (ω : C.C_X.dual → F2)
    {χ : (ι → F2) → ℂ} (hχ : χ ∈ C.toStabCode.codeSpace) :
    zParityProj C ω *ᵥ χ ∈ C.toStabCode.codeSpace := by
  rw [StabCode.mem_codeSpace] at hχ ⊢
  intro P hP
  have hPx : P.x ∈ C.C_X := (CSSCode.mem_hat_toStabCode.1 (StabCode.toSymp_mem_hat hP)).1
  have hcomm : Pauli.toMatrix P * zParityProj C ω = zParityProj C ω * Pauli.toMatrix P := by
    ext a b
    rw [zParityProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hab : a = b + P.x
    · have hpar : zParities C a = zParities C b := by
        funext zb
        rw [zParities, zParities, hab, dotProduct_add, dotProduct_comm (zb : ι → F2) P.x,
          LinearCode.mem_dual.1 zb.property _ hPx, add_zero]
      rw [hpar, mul_comm]
    · simp [Pauli.toMatrix_apply, hab]
  rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hχ P hP]

/-- Summing over the records of the transversal measurement removes the final measurement:
`∑ m, Kₘᴴ Kₘ = Aᴴ A` for the product `A` of the fault operators. -/
theorem sum_transversalZCircuit_conjTranspose_mul (N : ι → Matrix (ι → F2) (ι → F2) ℂ) :
    ∑ m : ι → F2, ((transversalZCircuit m).eval N)ᴴ * (transversalZCircuit m).eval N =
      (prodML ι _ N)ᴴ * prodML ι _ N := by
  ext x y
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, transversalZCircuit, rowMap]

omit [DecidableEq ι] in
/-- **Trace preservation of a sequence of CP maps.** If every factor `M k` is given by a
trace-preserving family of Kraus operators, so is the ordered product: the sum over all choices
of one Kraus operator per factor of `Pᴴ P` is the identity. -/
theorem sum_conjTranspose_mul_listProd {Q A : Type*} [Fintype Q] [DecidableEq Q] [Fintype A] :
    ∀ (n : ℕ) (M : Fin n → A → Matrix Q Q ℂ), (∀ k, ∑ x, (M k x)ᴴ * M k x = 1) →
      ∑ a : Fin n → A, (List.ofFn fun k => M k (a k)).prodᴴ *
        (List.ofFn fun k => M k (a k)).prod = 1
  | 0, M, _ => by simp
  | n + 1, M, hM => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => A).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, ← sum_conjTranspose_mul_listProd n (fun k => M k.succ)
        (fun k => hM k.succ)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, Matrix.conjTranspose_mul]
    set P := (List.ofFn fun k : Fin n => M k.succ (a' k)).prod
    calc ∑ x, Pᴴ * (M 0 x)ᴴ * (M 0 x * P) = ∑ x, Pᴴ * ((M 0 x)ᴴ * M 0 x) * P := by
          simp only [Matrix.mul_assoc]
      _ = Pᴴ * (∑ x, (M 0 x)ᴴ * M 0 x) * P := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = Pᴴ * P := by rw [hM 0, Matrix.mul_one]

/-- **The noisy transversal measurement with CP faults is trace preserving**: if every location
carries a trace-preserving family of Kraus operators `K l`, the Kraus operators of the gadget,
indexed by the record and one Kraus operator per location, form a trace-preserving family. -/
theorem sum_transversalZCircuit_krausOp {A : Type*} [Fintype A]
    (K : ι → A → Matrix (ι → F2) (ι → F2) ℂ) (hK : ∀ l, ∑ x, (K l x)ᴴ * K l x = 1) :
    ∑ b : (ι → F2) × (ι → A), ((transversalZCircuit b.1).krausOp K b.2)ᴴ *
      (transversalZCircuit b.1).krausOp K b.2 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [LocGadget.krausOp, sum_transversalZCircuit_conjTranspose_mul, prodML_apply]
  set e := Fintype.equivFin ι
  rw [← (Equiv.arrowCongr e.symm (Equiv.refl A)).sum_comp]
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply,
    Equiv.apply_symm_apply, Equiv.refl_apply]
  exact sum_conjTranspose_mul_listProd _ (fun k => K (e.symm k)) (fun k => hK _)

/-- The fault paths of the transversal measurement do not depend on the record. -/
theorem transversalZCircuit_isFaultFamily_iff {m m' : ι → F2} {Φ : Finset ι}
    {N : ι → Matrix (ι → F2) (ι → F2) ℂ} :
    (transversalZCircuit m).IsFaultFamily Φ N ↔ (transversalZCircuit m').IsFaultFamily Φ N := by
  simp only [LocGadget.IsFaultFamily, transversalZCircuit]

open Classical in
/-- **Theorem 11.6 in Hilbert space: exact outcome statistics under arbitrary faults.** Let `C` be
a CSS code of distance at least `2 t + 1`, `δ` a bounded syndrome decoder for a check matrix of
`C_Z^⊥`, and `F` a frame of least weight. Consider a noisy transversal `Z` measurement whose
Kraus operators are indexed by `b : B`: the record `m b` and fault operators `N b` faulty at most
on a common fault path `Φ` (for instance all the products of Kraus operators of arbitrary CP maps
at the locations of `Φ`), forming a trace-preserving family. For every state `ψ` with at most `r`
errors, `r + #Φ ≤ t`, the probability that the decoded logical parities are `ω` equals the
probability of `ω` in the ideal logical `Z` measurement of the ideally decoded and re-encoded
state, summed over the syndrome branches of the ideal decoder (Gottesman, eq. (10.21)). -/
theorem transversalZ_hilbert_outcome_eq [Fintype κ] [DecidableEq κ] (C : CSSCode ι)
    {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    (hH : LinearCode.ofCheck H = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδ : IsWordDecoder H t δ) (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {r : ℕ} {Φ : Finset ι} (hrΦ : r + Φ.card ≤ t) {B : Type*}
    [Fintype B] (m : B → ι → F2) (N : B → ι → Matrix (ι → F2) (ι → F2) ℂ)
    (hN : ∀ b, (transversalZCircuit (m b)).IsFaultFamily Φ (N b))
    (hK : ∑ b, ((transversalZCircuit (m b)).eval (N b))ᴴ *
      (transversalZCircuit (m b)).eval (N b) = 1)
    {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ C.toStabCode.errorSpace r) (ω : C.C_X.dual → F2) :
    ∑ b ∈ univ.filter (fun b => zOutcome C H δ (m b) = ω),
        star ((transversalZCircuit (m b)).eval (N b) *ᵥ ψ) ⬝ᵥ
          ((transversalZCircuit (m b)).eval (N b) *ᵥ ψ) =
      ∑ s : κ → F2,
        star (zParityProj C ω *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ))) ⬝ᵥ
          (zParityProj C ω *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ))) := by
  have : Fintype C.C_X.dual := Fintype.ofFinite _
  convert Gadget.sum_measCorrect_eq F z hMin (zParityProj C) (sum_zParityProj C)
    (fun ω ω' h => zParityProj_mul_of_ne C h)
    (fun ω χ hχ => zParityProj_mulVec_mem_codeSpace C ω hχ)
    (fun b => (transversalZCircuit (m b)).eval (N b)) (fun b => zOutcome C H δ (m b)) hK
    (fun b => transversalZ_hilbert_isMCPH C hH hd hδ F z hMin (m b) (hN b) r hrΦ) hψ ω

open Classical in
/-- **Theorem 11.6 in Hilbert space with arbitrary CP faults: exact outcome statistics.** Let every
measurement location `l` of the transversal `Z` measurement carry a trace-preserving CP map with
Kraus operators `K l`, arbitrary operators on its qubit for `l ∈ Φ` and multiples of the identity
otherwise. On every state with at most `r` errors, `r + #Φ ≤ t`, the probability that the decoded
logical parities are `ω` is the probability of `ω` in the ideal logical `Z` measurement of the
ideally decoded state. -/
theorem transversalZ_hilbert_cp_outcome_eq [Fintype κ] [DecidableEq κ] (C : CSSCode ι)
    {H : Matrix ρ ι F2} {t : ℕ} {δ : (ρ → F2) → ι → F2}
    (hH : LinearCode.ofCheck H = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδ : IsWordDecoder H t δ) (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {r : ℕ} {Φ : Finset ι} (hrΦ : r + Φ.card ≤ t) {A : Type*}
    [Fintype A] (K : ι → A → Matrix (ι → F2) (ι → F2) ℂ)
    (hK : (transversalZCircuit (0 : ι → F2)).IsKrausFault Φ K)
    (hTP : ∀ l, ∑ x, (K l x)ᴴ * K l x = 1) {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ C.toStabCode.errorSpace r) (ω : C.C_X.dual → F2) :
    ∑ b ∈ univ.filter (fun b : (ι → F2) × (ι → A) => zOutcome C H δ b.1 = ω),
        star ((transversalZCircuit b.1).krausOp K b.2 *ᵥ ψ) ⬝ᵥ
          ((transversalZCircuit b.1).krausOp K b.2 *ᵥ ψ) =
      ∑ s : κ → F2,
        star (zParityProj C ω *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ))) ⬝ᵥ
          (zParityProj C ω *ᵥ (F.encoderMatrix z *ᵥ (F.decodeKraus z s *ᵥ ψ))) := by
  have hN : ∀ b : (ι → F2) × (ι → A),
      (transversalZCircuit b.1).IsFaultFamily Φ (fun l => K l (b.2 l)) :=
    fun b => transversalZCircuit_isFaultFamily_iff.1 (hK b.2)
  have hsum : ∑ b : (ι → F2) × (ι → A), ((transversalZCircuit b.1).eval fun l => K l (b.2 l))ᴴ *
      (transversalZCircuit b.1).eval (fun l => K l (b.2 l)) = 1 :=
    sum_transversalZCircuit_krausOp K hTP
  exact transversalZ_hilbert_outcome_eq C hH hd hδ F z hMin hrΦ Prod.fst
    (fun (b : (ι → F2) × (ι → A)) l => K l (b.2 l)) hN hsum hψ ω

end TransversalZ

end PauliFrame

/-! ### Theorems 12.5 and 12.6: Steane and Knill error correction in Hilbert space -/

namespace PauliFrame

variable {ι lam κ Loc : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.5 in Hilbert space, arbitrary CP faults (Steane EC).** Let `C` be a CSS code of
distance at least `2 t + 1`, `δX`, `δZ` bounded syndrome decoders for check matrices of `C_X^⊥`
and `C_Z^⊥`, and `A0`, `Ap` frame preparation gadgets of `|0̄⟩` and `|+̄⟩` satisfying PPP and PCP.
Let `G` be the noisy Hilbert circuit of Steane EC for one classical record, and suppose that its
Pauli branches on the fault path `Φ` are realized by the frame Steane gadget with `#Φ` faults.
Then, for a frame of least weight, every Kraus operator of `G` in which the locations of `Φ`
carry arbitrary CP maps satisfies the Hilbert ECRP and ECCP with `#Φ` faults. -/
theorem steaneEC_hilbert_isFTECH {ρX ρZ Φ0 Φp : Type*} [Finite Loc] [Fintype κ] [DecidableEq κ]
    (C : CSSCode ι) {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {t : ℕ}
    {δX : (ρX → F2) → ι → F2} {δZ : (ρZ → F2) → ι → F2} {A0 : PrepGadget ι Φ0}
    {Ap : PrepGadget ι Φp} (hHX : LinearCode.ofCheck HX = C.C_X.dual)
    (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual) (hd : C.toStabCode.DistGE (2 * t + 1))
    (hδX : IsWordDecoder HX t δX) (hδZ : IsWordDecoder HZ t δZ)
    (h0P : A0.IsPPP C.toStabCode.hat t) (h0C : A0.IsPCP (zeroHat C) t)
    (hpP : Ap.IsPPP C.toStabCode.hat t) (hpC : Ap.IsPCP (plusHat C) t)
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (G : LocGadget ι Loc (Matrix (ι → F2) (ι → F2) ℂ)) {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf →
      RealizesEC C.toStabCode (steaneEC C HX HZ δX δZ A0 Ap) Φ.card (G.pauliBranch Pf))
    {A : Loc → Type*} {K : ∀ l, A l → Matrix (ι → F2) (ι → F2) ℂ} (hK : G.IsKrausFault Φ K)
    (a : ∀ l, A l) : Gadget.IsFTECH F z t (G.krausOp K a) Φ.card :=
  G.krausOp_isFTECH_of_realizesEC F z hMin hd
    (steaneEC_isFTEC hHX hHZ hd hδX hδZ h0P h0C hpP hpC) hreal hK a

/-- **Theorem 12.6 in Hilbert space, arbitrary CP faults (Knill EC).** Let the generators `M`
span the stabilizer space of a code `S` of distance at least `2 t + 1`, `δ` a syndrome decoder,
and `Gb` a frame preparation gadget of the encoded Bell pair satisfying PPP and PCP. Let `G` be
the noisy Hilbert circuit of Knill EC for one classical record (a map from the data block to the
output block), and suppose that its Pauli branches on the fault path `Φ` are realized by the
frame Knill gadget with `#Φ` faults. Then, for a frame of least weight, every Kraus operator of
`G` in which the locations of `Φ` carry arbitrary CP maps satisfies the Hilbert ECRP and ECCP
with `#Φ` faults. -/
theorem knillEC_hilbert_isFTECH {κ' Φb : Type*} [Finite Loc] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} {M : κ' → Symp ι F2} {t : ℕ} {δ : (κ' → F2) → Symp ι F2}
    {Gb : TwoPrepGadget ι Φb} (hM : Submodule.span F2 (Set.range M) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hδ : IsSympDecoder M t δ) (hGP : Gb.IsPPP S.hat t)
    (hGC : Gb.IsPCP (bellHat S.hat) t) (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (G : LocGadget ι Loc (Matrix (ι → F2) (ι → F2) ℂ))
    {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf →
      RealizesEC S (knillEC S.hat M δ Gb) Φ.card (G.pauliBranch Pf))
    {A : Loc → Type*} {K : ∀ l, A l → Matrix (ι → F2) (ι → F2) ℂ} (hK : G.IsKrausFault Φ K)
    (a : ∀ l, A l) : Gadget.IsFTECH F z t (G.krausOp K a) Φ.card :=
  G.krausOp_isFTECH_of_realizesEC F z hMin hd
    (knillEC_isFTEC S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd) hδ hGP hGC) hreal hK a

end PauliFrame

/-! ### A gadget meeting the realization hypothesis: ideal syndrome measurement -/

namespace PauliFrame

section IdealSyndrome

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam] {S : StabCode ι}

/-- Pauli operators with the same symplectic vector differ by a phase. -/
theorem exists_eq_scalar_mul_of_toSymp_eq {P P' : Pauli ι} (h : P.toSymp = P'.toSymp) :
    ∃ a : ZMod 4, P = GenPauli.scalar a * P' := by
  have h0 : (P * P'⁻¹).toSymp = 0 := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, h, add_neg_cancel]
  refine ⟨(P * P'⁻¹).phase, ?_⟩
  rw [← GenPauli.toSymp_eq_zero_iff.1 h0, inv_mul_cancel_right]

/-- An error followed by the correction of its syndrome by the table of a frame is in the
normalizer. -/
theorem toSymp_add_dec_mem_dual (F : S.Frame lam κ) (E : Pauli ι) :
    E.toSymp + (F.dec (F.syndrome E)).toSymp ∈ Symp.dual S.hat := by
  have hN : (F.dec (F.syndrome E))⁻¹ * E ∈ S.normalizer := by
    rw [← F.isBasis.isGeneratedBy.syndrome_eq_zero_iff, Pauli.syndrome_mul, Pauli.syndrome_inv,
      F.syndrome_dec, ZModModule.add_self]
  have h := StabCode.mem_normalizer_iff_toSymp.1 hN
  rwa [GenPauli.toSymp_mul, GenPauli.toSymp_inv, f2_neg, add_comm] at h

/-- **The ideal-syndrome EC gadget in the Pauli-frame model**: the ideal measurement of the
syndrome of the generators of the frame `F`, the correction `dec σ` of the measured syndrome `σ`,
and then the Pauli faults `φ` on the qubits of the block (one location per qubit). -/
def idealSyndromeEC (F : S.Frame lam κ) : ECGadget ι (Symp ι F2) where
  out e φ := e + (F.dec (F.syndrome (GenPauli.ofSymp e))).toSymp + φ
  faults φ := Symp.weight φ

/-- The ideal-syndrome EC gadget is a fault-tolerant EC gadget in the frame model for a frame of
least weight of a code of distance at least `2 t + 1`. -/
theorem idealSyndromeEC_isFTEC {F : S.Frame lam κ} (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) : (idealSyndromeEC F).IsFTEC S.hat t := by
  refine ⟨fun e φ _ => ⟨φ, le_rfl, ?_⟩, fun r e l φ hl hdec hrs => ?_⟩
  · have h := toSymp_add_dec_mem_dual F (GenPauli.ofSymp e)
    rw [GenPauli.toSymp_ofSymp] at h
    change e + (F.dec (F.syndrome (GenPauli.ofSymp e))).toSymp + φ + φ ∈ _
    rwa [add_assoc _ φ φ, ZModModule.add_self, add_zero]
  · obtain ⟨f, hf, hm⟩ := hdec
    change r + Symp.weight φ ≤ t at hrs
    have hef : e + f ∈ Symp.dual S.hat := by
      have : e + f = (e + f + l) + l := by f2_abel
      rw [this]
      exact (Symp.dual S.hat).add_mem (S.hat_le_dual hm) hl
    have hsyn : F.syndrome (GenPauli.ofSymp e) = F.syndrome (GenPauli.ofSymp f) := by
      have hN : GenPauli.ofSymp e * GenPauli.ofSymp f ∈ S.normalizer := by
        rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp,
          GenPauli.toSymp_ofSymp]
        exact hef
      have h0 := F.isBasis.isGeneratedBy.syndrome_eq_zero_iff.2 hN
      rw [Pauli.syndrome_mul] at h0
      rw [← sub_eq_zero, f2_sub]
      exact h0
    have hfd : f + (F.dec (F.syndrome (GenPauli.ofSymp f))).toSymp ∈ S.hat := by
      have hdual := toSymp_add_dec_mem_dual F (GenPauli.ofSymp f)
      rw [GenPauli.toSymp_ofSymp] at hdual
      have hw : (F.dec (F.syndrome (GenPauli.ofSymp f))).weight ≤ r := by
        refine (hMin _).trans ?_
        rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
        exact hf
      rw [GenPauli.weight_def] at hw
      exact StabCode.distGE_iff_frame.1 hd _ hdual
        (lt_of_le_of_lt (Symp.weight_add_le _ _) (by omega))
    refine ⟨φ, by omega, ?_⟩
    change e + (F.dec (F.syndrome (GenPauli.ofSymp e))).toSymp + φ + φ + l ∈ _
    rw [hsyn]
    have : e + (F.dec (F.syndrome (GenPauli.ofSymp f))).toSymp + φ + φ + l =
        (e + f + l) + (f + (F.dec (F.syndrome (GenPauli.ofSymp f))).toSymp) := by f2_abel
    rw [this]
    exact S.hat.add_mem hm hfd

variable [DecidableEq ι] [DecidableEq lam]

/-- The operator of a sum of frames is a phase times the product of their operators. -/
theorem exists_toMatrix_ofSymp_add (u v : Symp ι F2) :
    ∃ c : ℂ, Pauli.toMatrix (GenPauli.ofSymp (u + v) : Pauli ι) =
      c • (Pauli.toMatrix (GenPauli.ofSymp u) * Pauli.toMatrix (GenPauli.ofSymp v)) := by
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq
    (P := GenPauli.ofSymp (u + v)) (P' := GenPauli.ofSymp u * GenPauli.ofSymp v)
    (by rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp])
  refine ⟨Complex.I ^ a.val, ?_⟩
  rw [ha, map_mul, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

omit [DecidableEq ι] [DecidableEq lam] [Fintype lam] in
/-- The dot product with a word on a disjoint union splits into the two parts. -/
theorem dotProduct_sumElim [Fintype κ] (u : ι ⊕ κ → F2) (a : ι → F2) (b : κ → F2) :
    u ⬝ᵥ Sum.elim a b = (fun i => u (Sum.inl i)) ⬝ᵥ a + (fun k => u (Sum.inr k)) ⬝ᵥ b := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- **The ideal-syndrome EC gadget in Hilbert space**, for the measured syndrome `σ`: the ideal
recovery branch `encoder * decodeKraus σ` (`Gadget.idealECBranch`), followed by one location on
each qubit (`supp i = {i}`) carrying its fault operator. -/
noncomputable def idealSyndromeCircuit (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (σ : κ → F2) : LocGadget ι ι (Matrix (ι → F2) (ι → F2) ℂ) where
  supp i := {i}
  eval := (LinearMap.mulRight ℂ (Gadget.idealECBranch F z σ)).compMultilinearMap
    (prodML ι (Matrix (ι → F2) (ι → F2) ℂ))

/-- **The Pauli branches of the ideal-syndrome EC circuit realize the frame gadget
`idealSyndromeEC`**: on `E · codeword`, the branch with syndrome `σ` vanishes unless
`σ = syndrome E`, and then returns a phase times the frame state `E + dec σ + (∏ P)` on the same
codeword. -/
theorem idealSyndromeCircuit_realizesEC [Finite κ] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (σ : κ → F2) {Φ : Finset ι} {P : ι → Pauli ι}
    (hP : (idealSyndromeCircuit F z σ).IsPauliFault Φ P) :
    RealizesEC S (idealSyndromeEC F) Φ.card ((idealSyndromeCircuit F z σ).pauliBranch P) := by
  have : Fintype κ := Fintype.ofFinite κ
  intro E
  set Q := pauliProd P
  have hbranch : (idealSyndromeCircuit F z σ).pauliBranch P =
      Pauli.toMatrix Q * (F.encoderMatrix z * F.decodeKraus z σ) := by
    change prodML ι _ (fun i => Pauli.toMatrix (P i)) * Gadget.idealECBranch F z σ = _
    rw [prodML_toMatrix]
    rfl
  have hQ : Q.support ⊆ Φ := support_pauliProd_subset ⟨hP.1, hP.2⟩
  refine ⟨Q.toSymp, Finset.card_le_card hQ, ?_⟩
  have hdk := F.decodeKraus_mul_toMatrix_mul_encoderMatrix z E σ
  by_cases hσ : σ = F.syndrome E
  · rw [ite_eq_left hσ] at hdk
    set R : Pauli ι := Q * ((F.dec σ)⁻¹ * E)
    set T : Pauli ι := GenPauli.ofSymp ((idealSyndromeEC F).out E.toSymp Q.toSymp)
    have hs : F.syndrome (GenPauli.ofSymp E.toSymp) = F.syndrome E :=
      Pauli.syndrome_congr F.gen (GenPauli.toSymp_ofSymp _)
    have hRT : R.toSymp = T.toSymp := by
      rw [GenPauli.toSymp_ofSymp]
      change R.toSymp = E.toSymp +
        (F.dec (F.syndrome (GenPauli.ofSymp E.toSymp))).toSymp + Q.toSymp
      rw [hs, ← hσ]
      simp only [R, GenPauli.toSymp_mul, GenPauli.toSymp_inv, f2_neg]
      f2_abel
    obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq hRT
    refine ⟨Complex.I ^ a.val, fun χ hχ => ?_⟩
    obtain ⟨v, rfl⟩ := (LinearMap.mem_range).1 (F.range_encoderMatrix z ▸ hχ :
      χ ∈ LinearMap.range (F.encoderMatrix z).mulVecLin)
    have htr : ((F.transition E 0 : S.normalizer) : Pauli ι) = (F.dec σ)⁻¹ * E := by
      simp [StabCode.Frame.transition, F.dec_zero, hσ]
    have hlog := F.toMatrix_mul_encoderMatrix z (F.transition E 0)
    rw [htr] at hlog
    change Pauli.toMatrix ((F.dec σ)⁻¹ * E) * F.encoderMatrix z =
      F.encoderMatrix z * Pauli.toMatrix (F.logicalAction E 0) at hlog
    have hmat : Pauli.toMatrix Q * (F.encoderMatrix z * F.decodeKraus z σ) * Pauli.toMatrix E *
        F.encoderMatrix z = Complex.I ^ a.val • (Pauli.toMatrix T * F.encoderMatrix z) := by
      calc Pauli.toMatrix Q * (F.encoderMatrix z * F.decodeKraus z σ) * Pauli.toMatrix E *
            F.encoderMatrix z
          = Pauli.toMatrix Q * F.encoderMatrix z *
              (F.decodeKraus z σ * Pauli.toMatrix E * F.encoderMatrix z) := by
            simp only [Matrix.mul_assoc]
        _ = Pauli.toMatrix Q * (Pauli.toMatrix ((F.dec σ)⁻¹ * E) * F.encoderMatrix z) := by
            rw [hdk, Matrix.mul_assoc, ← hlog]
        _ = Pauli.toMatrix R * F.encoderMatrix z := by
            rw [← Matrix.mul_assoc, ← map_mul]
        _ = Complex.I ^ a.val • (Pauli.toMatrix T * F.encoderMatrix z) := by
            rw [ha, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_mul]
    simp only [Matrix.mulVecLin_apply]
    rw [hbranch, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, frameState, Matrix.mulVec_mulVec,
      hmat, Matrix.smul_mulVec]
  · rw [ite_eq_right hσ] at hdk
    refine ⟨0, fun χ hχ => ?_⟩
    obtain ⟨v, rfl⟩ := (LinearMap.mem_range).1 (F.range_encoderMatrix z ▸ hχ :
      χ ∈ LinearMap.range (F.encoderMatrix z).mulVecLin)
    simp only [Matrix.mulVecLin_apply]
    rw [hbranch, zero_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show Pauli.toMatrix Q * (F.encoderMatrix z * F.decodeKraus z σ) * Pauli.toMatrix E *
        F.encoderMatrix z = Pauli.toMatrix Q * F.encoderMatrix z *
          (F.decodeKraus z σ * Pauli.toMatrix E * F.encoderMatrix z) by
        simp only [Matrix.mul_assoc], hdk, Matrix.mul_zero, Matrix.zero_mulVec]

/-- **The ideal-syndrome EC gadget in Hilbert space under arbitrary faults.** For a frame of
least weight of a code of distance at least `2 t + 1`, every measured syndrome `σ`, every set
`Φ` of faulty qubits and every family of fault operators faulty at most on `Φ` (arbitrary
operators on the qubits of `Φ` after the recovery), the gadget satisfies the Hilbert ECRP and
ECCP with `#Φ` faults. -/
theorem idealSyndromeEC_hilbert_isFTECH [Fintype κ] [DecidableEq κ] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (σ : κ → F2) {Φ : Finset ι}
    {N : ι → Matrix (ι → F2) (ι → F2) ℂ} (hN : (idealSyndromeCircuit F z σ).IsFaultFamily Φ N) :
    Gadget.IsFTECH F z t ((idealSyndromeCircuit F z σ).eval N) Φ.card :=
  (idealSyndromeCircuit F z σ).isFTECH_of_realizesEC F z hMin hd (idealSyndromeEC_isFTEC hMin hd)
    (fun _ hP => idealSyndromeCircuit_realizesEC F z σ hP) hN

/-- **The ideal-syndrome EC gadget under arbitrary CP faults**: every Kraus operator of the gadget
with arbitrary CP maps on the qubits of `Φ` after the recovery is a Hilbert FTEC branch with
`#Φ` faults. -/
theorem idealSyndromeEC_hilbert_krausOp_isFTECH [Fintype κ] [DecidableEq κ] (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (σ : κ → F2) {Φ : Finset ι} {A : ι → Type*}
    {K : ∀ i, A i → Matrix (ι → F2) (ι → F2) ℂ}
    (hK : (idealSyndromeCircuit F z σ).IsKrausFault Φ K) (a : ∀ i, A i) :
    Gadget.IsFTECH F z t ((idealSyndromeCircuit F z σ).krausOp K a) Φ.card :=
  idealSyndromeEC_hilbert_isFTECH F z hMin hd σ (hK a)

end IdealSyndrome

end PauliFrame
