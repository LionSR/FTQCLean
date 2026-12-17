/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.Dem
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Machine.AtomArray
import QICLean.Circuit.Core.Channel
import QICLean.Circuit.Core.Circuit
import QICLean.Circuit.Core.Layer
import QICLean.Circuit.Core.LocalGate
import QICLean.Circuit.Core.Outcome
import QICLean.Circuit.Core.Seq
import QICLean.Circuit.Geometry.Subsets

/-!
# Bridging FTQCLean Stabilizer Circuits, DEMs, and Atom Arrays to QICLean

This file connects `FTQCLean`'s algebraic stabilizer circuits, Detector Error Models (DEMs),
neutral-atom Rydberg pulses, and three-level atom-loss models directly to `QICLean`'s
`QuantumCircuit.Circuit` framework:

1. **Part 1 — `StabGate` and Gottesman–Knill on `QICLean.Circuit.outcomeProb`**:
   packages elementary Clifford gates (`CliffordGate Q`) and Pauli product measurements (`Pauli Q`)
   as a `QuantumCircuit.GateFamily` on `QubitSystem Q := fun _ ↦ F2`, compiles adaptive
   `StabCircuit Q` into `QuantumCircuit.Circuit`, proves CPTP trace preservation, and lifts
   `StabCircuit.sim_spec` directly onto `QuantumCircuit.Circuit.outcomeProb`.
2. **Part 2 — `FlatCircuit` Semantics, Noisy `QICLean.Circuit`, and `dem_sound_law`**:
   compiles non-adaptive `FlatCircuit Q` and its spacetime fault-injected variant
   `FlatCircuit.toNoisyQICCircuit c Λ f` into `QuantumCircuit.Circuit`, proves exact
   Pauli-propagation Kraus intertwining (`FlatCircuit.toNoisyQICCircuit_kraus_eq`), deduces exact
   shift invariance of `outcomeProb` for every density matrix `ρ`
   (`FlatCircuit.toNoisyQICCircuit_outcomeProb_eq`), and proves `dem_sound_law`: under any fault
   distribution `ν`, the noisy detector-observable distribution equals the exact DEM pushforward
   whenever the clean circuit is deterministic on `ρ` (along with a stabilizer-code sufficiency
   theorem for `DetectorData.IsStateDeterministic`).
3. **Part 3 — Neutral-Atom Global Rydberg Pulse Compilation**:
   compiles any `cfg : AtomArray.RydbergConfig Q` into a genuine parallel `QuantumCircuit.Layer`
   of disjoint 2-atom local `CZ` `KrausGate`s on `cfg.pairs` and identity onsite families on free
   atoms, proving exact compilation soundness `cfg.toQICLayer.kraus KrausGate.ev i = cfg.toMatrix`.
4. **Part 4 — 3-Level Atom-Loss System (`ManyBody.Qudits Q 3`) and No-Loss Sector Restriction**:
   embeds qubits into 3-level atoms (`0, 1` computational, `2` lost) via the isometry
   `noLossEmbedMatrix Q`, defines `StabGate3` with loss-resolving `Option F2` Pauli measurements,
   proves CPTP on `LossSystem Q`, and proves the No-Loss Sector Restriction Lemma: on any state
   `V * ρ * Vᴴ` supported in the no-loss subspace, loss outcomes occur with probability `0` and
   all no-loss outcome probabilities and the channel output match the 2-level circuit identically.

Sources:
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May 2024),
  Sections 6.2.2–6.2.3 (Theorem 6.7).
* N. Delfosse and A. Paetznick, *Spacetime codes of Clifford circuits* (`2304.05943v2`), Prop. 1.
* P.-J. H. S. Derks et al., *Designing fault-tolerant circuits using detector error models*
  (`2407.13826v3`), Definitions 2.1–2.11.
* D. B. Tan, W.-H. Lin, and J. Cong, *Compilation for Dynamically Field-Programmable Qubit Arrays*
  (`2306.03487v5`), Implications 8–10.

## Main definitions

* `QubitSystem`: the `QICLean` qubit site system `fun _ ↦ F2`.
* `StabGate`, `StabGate.ev`: stabilizer gate family on `QubitSystem Q`.
* `StabCircuit.toQICCircuit`, `StabCircuit.readout`: compilation of adaptive stabilizer circuits.
* `FlatCircuit.toQICCircuit`, `FlatCircuit.readout`, `FlatCircuit.toFaultedQICCircuit`,
  `FlatCircuit.toNoisyQICCircuit`, `FlatCircuit.noisyReadout`: clean and fault-injected compilation
  of flat stabilizer circuits.
* `FlatCircuit.cleanDetObsProb`, `FlatCircuit.noisyDetObsProb`: clean and noisy detector-observable
  probability distributions.
* `FlatCircuit.backPropPauli`, `FlatCircuit.IsCommutingCheck`: exact back-propagated check
  operators and commuting-check condition for deterministic detecting regions.
* `AtomArray.RydbergConfig.toQICLayer`: parallel 2-atom `CZ` layer compiling a global Rydberg pulse.
* `LossSystem`, `embedBit`, `embedConfig`, `noLossEmbedMatrix`, `embedMatrix3`, `liftMatrix3`,
  `measProj3`, `StabGate3`, `StabGate3.ev`, `FlatCircuit.toQICCircuit3`, `FlatCircuit.readout3`:
  3-level atom-loss system, isometry, and loss-resolving stabilizer circuits.

## Main statements

* `StabCircuit.toQICCircuit_isKrausCPTP`, `StabCircuit.toQICCircuit_kraus_eq_branchOp`,
  `StabCircuit.toQICCircuit_outcomeProb_sim`: CPTP and Gottesman–Knill on `QICLean.Circuit`.
* `FlatCircuit.toNoisyQICCircuit_kraus_eq`, `FlatCircuit.toNoisyQICCircuit_outcomeProb_eq`,
  `FlatCircuit.noisyDetObsProb_eq_conv`, `dem_sound_law`,
  `FlatCircuit.cleanDetObsProb_deterministic_of_isStateDeterministic`,
  `dem_sound_law_of_isStateDeterministic`: circuit-level noisy DEM distributional soundness.
* `AtomArray.RydbergConfig.toQICLayer_forall_isUnitary`,
  `AtomArray.RydbergConfig.toQICLayer_kraus_eq_toMatrix`,
  `AtomArray.RydbergConfig.ofLayer_toQICLayer_map_eq`: exact Rydberg pulse compilation.
* `FlatCircuit.toQICCircuit3_isKrausCPTP`,
  `FlatCircuit.toQICCircuit3_outcomeProb_eq_zero_of_loss`,
  `FlatCircuit.toQICCircuit3_outcomeProb_some_eq`,
  `FlatCircuit.toQICCircuit3_map_embedMatrix3`: 3-level atom-loss CPTP and no-loss restriction.
-/

open Finset Matrix ManyBody QuantumCircuit

namespace FTQCLean.Semantics

/-! ### Section 0: Shared Hilbert-space, Pauli-projector, and `QICLean` helpers -/

/-- The `QICLean` site system assigning a single qubit (`F2`) to every site in `Q`.
Its configuration space `ManyBody.Config (QubitSystem Q)` is definitionally `Q → F2`. -/
abbrev QubitSystem (Q : Type) : Q → Type := fun _ ↦ F2

/-- Canonical equivalence between configurations on any full region `D` (`∀ q, q ∈ D`) and global
configurations `ManyBody.Config X`. -/
def fullConfigEquiv {Q : Type} {D : Finset Q} (hD : ∀ q : Q, q ∈ D) (X : Q → Type) :
    RegionConfig X D ≃ Config X where
  toFun σ q := σ ⟨q, hD q⟩
  invFun σ q := σ q.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem fullConfigEquiv_apply {Q : Type} {D : Finset Q} (hD : ∀ q : Q, q ∈ D)
    (X : Q → Type) (σ : RegionConfig X D) (q : Q) :
    fullConfigEquiv hD X σ q = σ ⟨q, hD q⟩ := rfl

@[simp] theorem fullConfigEquiv_symm_apply {Q : Type} {D : Finset Q} (hD : ∀ q : Q, q ∈ D)
    (X : Q → Type) (σ : Config X) (q : {q : Q // q ∈ D}) :
    (fullConfigEquiv hD X).symm σ q = σ q.val := rfl

/-- Placing a global matrix on a full region `D` (`∀ q, q ∈ D`) via `fullConfigEquiv` recovers the
matrix identically. -/
theorem place_full_submatrix {Q : Type} [Fintype Q] [DecidableEq Q] (X : Q → Type)
    [∀ s, DecidableEq (X s)] {D : Finset Q} (hD : ∀ q : Q, q ∈ D)
    (M : Matrix (Config X) (Config X) ℂ) :
    place (X := X) D (M.submatrix (fullConfigEquiv hD X) (fullConfigEquiv hD X)) = M := by
  ext σ τ
  rw [place_apply, ite_eq_left (fun v hv => absurd (hD v) hv)]
  rfl

section PauliProjHelpers

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem isHermitian_signed {b : F2} {P : Pauli Q} (hP : P.IsHermitian) :
    (Pauli.signed b P).IsHermitian := by
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · simpa using hP
  · rw [Pauli.signed_one, GenPauli.isHermitian_iff_mul_self, neg_mul_neg]
    exact GenPauli.isHermitian_iff_mul_self.1 hP

theorem measProj_isHermitian {P : Pauli Q} (hP : P.IsHermitian) (b : F2) :
    (Pauli.measProj P b).IsHermitian := by
  have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  rw [Pauli.measProj, Matrix.IsHermitian, Matrix.conjTranspose_smul, hhalf,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    (Pauli.isHermitian_toMatrix_iff.2 (isHermitian_signed hP)).eq]

theorem toMatrix_signed_mul_measProj {P : Pauli Q} (hP : P.IsHermitian) (b : F2) :
    Pauli.toMatrix (Pauli.signed b P) * Pauli.measProj P b = Pauli.measProj P b := by
  rw [Pauli.measProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Pauli.toMatrix_mul_self_of_isHermitian (isHermitian_signed hP), add_comm]

theorem measProj_mul_toMatrix_signed {P : Pauli Q} (hP : P.IsHermitian) (b : F2) :
    Pauli.measProj P b * Pauli.toMatrix (Pauli.signed b P) = Pauli.measProj P b := by
  rw [Pauli.measProj, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
    Pauli.toMatrix_mul_self_of_isHermitian (isHermitian_signed hP), add_comm]

theorem measProj_mul_self {P : Pauli Q} (hP : P.IsHermitian) (b : F2) :
    Pauli.measProj P b * Pauli.measProj P b = Pauli.measProj P b := by
  calc Pauli.measProj P b * Pauli.measProj P b
      = (1 / 2 : ℂ) • (1 + Pauli.toMatrix (Pauli.signed b P)) * Pauli.measProj P b := rfl
    _ = (1 / 2 : ℂ) • (Pauli.measProj P b +
          Pauli.toMatrix (Pauli.signed b P) * Pauli.measProj P b) := by
        rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul]
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • Pauli.measProj P b) := by
        rw [toMatrix_signed_mul_measProj hP b, two_smul]
    _ = Pauli.measProj P b := by
        rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- The two measurement projections of a Hermitian Pauli operator resolve the identity. -/
theorem measProj_sum_eq_one {P : Pauli Q} (hP : P.IsHermitian) :
    ∑ b : F2, (Pauli.measProj P b)ᴴ * Pauli.measProj P b = 1 := by
  have hterm : ∀ b : F2, (Pauli.measProj P b)ᴴ * Pauli.measProj P b = Pauli.measProj P b :=
    fun b ↦ by rw [(measProj_isHermitian hP b).eq, measProj_mul_self hP b]
  simp_rw [hterm]
  have hsum : (∑ b : F2, Pauli.measProj P b) = Pauli.measProj P 0 + Pauli.measProj P 1 :=
    Fin.sum_univ_two (Pauli.measProj P)
  rw [hsum]
  simp only [Pauli.measProj, Pauli.signed_zero, Pauli.signed_one, Pauli.toMatrix_neg, ← smul_add]
  have hadd : (1 + Pauli.toMatrix P) + (1 + -Pauli.toMatrix P) =
      (2 : ℂ) • (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
    rw [two_smul]
    abel
  rw [hadd, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

/-- Exact intertwining of a Pauli measurement projector with any Pauli operator `E`: pushing `E`
to the left shifts the outcome bit by `Symp.form E.toSymp P.toSymp` with no global phase. -/
theorem measProj_mul_toMatrix (P E : Pauli Q) (b : F2) :
    Pauli.measProj P b * Pauli.toMatrix E =
      Pauli.toMatrix E * Pauli.measProj P (b + Symp.form E.toSymp P.toSymp) := by
  rcases F2.eq_zero_or_eq_one (Symp.form E.toSymp P.toSymp) with h0 | h1
  · rw [h0, add_zero]
    have hcomm : Commute (Pauli.signed b P) E := by
      rw [Pauli.commute_iff, Pauli.toSymp_signed, Symp.form_comm, h0]
    have hmat : Pauli.toMatrix (Pauli.signed b P) * Pauli.toMatrix E =
        Pauli.toMatrix E * Pauli.toMatrix (Pauli.signed b P) := by
      rw [← map_mul, hcomm.eq, map_mul]
    simp only [Pauli.measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hmat]
  · rw [h1]
    have hanti : Pauli.signed b P * E = E * Pauli.signed (b + 1) P := by
      have hform : Symp.form (Pauli.signed b P).toSymp E.toSymp = 1 := by
        rw [Pauli.toSymp_signed, Symp.form_comm, h1]
      rw [Pauli.signed_add_one, mul_neg]
      exact Pauli.mul_eq_neg_mul_iff.2 hform
    have hmat : Pauli.toMatrix (Pauli.signed b P) * Pauli.toMatrix E =
        Pauli.toMatrix E * Pauli.toMatrix (Pauli.signed (b + 1) P) := by
      rw [← map_mul, hanti, map_mul]
    simp only [Pauli.measProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hmat]

theorem toMatrix_signed_eq_smul (b : F2) (P : Pauli Q) :
    Pauli.toMatrix (Pauli.signed b P) = (-1 : ℂ) ^ b.val • Pauli.toMatrix P := by
  rw [Pauli.signed_eq_scalar_mul, map_mul, GenPauli.toMatrix_scalar, Pauli.phaseChar_toPhase,
    Matrix.smul_mul, Matrix.one_mul]

/-- Right-multiplying `measProj P b` by `P` pulls out the eigenvalue `(-1)^b`. -/
theorem measProj_mul_toMatrix_self {P : Pauli Q} (hP : P.IsHermitian) (b : F2) :
    Pauli.measProj P b * Pauli.toMatrix P = (-1 : ℂ) ^ b.val • Pauli.measProj P b := by
  have hP' : Pauli.toMatrix P = (-1 : ℂ) ^ b.val • Pauli.toMatrix (Pauli.signed b P) := by
    rw [toMatrix_signed_eq_smul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  conv_lhs => rw [hP']
  rw [Matrix.mul_smul, measProj_mul_toMatrix_signed hP b]

end PauliProjHelpers

section TraceAndOutcomeHelpers

theorem neg_one_pow_add_F2 (a b : F2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 by decide]

theorem trace_mul_left_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) (K ρ : Matrix α α ℂ) :
    ((U * K) * ρ * (U * K)ᴴ).trace = (K * ρ * Kᴴ).trace := by
  calc ((U * K) * ρ * (U * K)ᴴ).trace
      = (U * (K * ρ * Kᴴ) * Uᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Uᴴ * (U * (K * ρ * Kᴴ))).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * U) * (K * ρ * Kᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (K * ρ * Kᴴ).trace := by
        rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

theorem trace_mul_left_isometry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {V : Matrix β α ℂ} (hV : Vᴴ * V = 1) (K ρ : Matrix α α ℂ) :
    ((V * K) * ρ * (V * K)ᴴ).trace = (K * ρ * Kᴴ).trace := by
  calc ((V * K) * ρ * (V * K)ᴴ).trace
      = (V * (K * ρ * Kᴴ) * Vᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (Vᴴ * (V * (K * ρ * Kᴴ))).trace := Matrix.trace_mul_comm _ _
    _ = ((Vᴴ * V) * (K * ρ * Kᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (K * ρ * Kᴴ).trace := by rw [hV, Matrix.one_mul]

/-- Post-processing a bijective readout `r` by a classical function `g` sums `outcomeProb` over the
fiber of `g`. -/
theorem outcomeProb_comp_of_bijective {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)]
    (ev : Interpretation G) (c : Circuit Γ G X Z)
    {Ω₁ Ω₂ : Type} [Fintype Ω₁] [DecidableEq Ω₁] [DecidableEq Ω₂]
    {r : c.Index → Ω₁} (hr : Function.Bijective r) (g : Ω₁ → Ω₂)
    (ρ : Matrix (Config X) (Config X) ℂ) (ω₂ : Ω₂) :
    c.outcomeProb ev (g ∘ r) ρ ω₂ =
      ∑ ω₁ ∈ Finset.univ.filter (fun ω₁ => g ω₁ = ω₂), c.outcomeProb ev r ρ ω₁ := by
  have hprob : ∀ p, c.prob ev ρ p = c.outcomeProb ev r ρ (r p) := fun p => by
    rw [Circuit.outcomeProb, Finset.sum_eq_single p
      (fun q hq hqp => absurd (hr.1 (Finset.mem_filter.1 hq).2) hqp)
      (fun hp => absurd (by simp) hp)]
  rw [Circuit.outcomeProb]
  refine Finset.sum_bij (fun p _ => r p) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩
  · intro p₁ _ p₂ _ h
    exact hr.1 h
  · intro ω₁ hω₁
    obtain ⟨p, rfl⟩ := hr.2 ω₁
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hω₁).2⟩, rfl⟩
  · intro p _
    exact hprob p

/-- For a locally trace-preserving `QICLean` circuit, the outcome probabilities of any finite
readout sum to `(ρ.trace).re`. -/
theorem sum_outcomeProb_eq_trace {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
    {G : Finset S → (S → Type) → (S → Type) → Type 1} [GateFamily G]
    {X Z : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] [∀ s, Fintype (Z s)]
    (ev : Interpretation G) (c : Circuit Γ G X Z) (hc : c.Forall ev KrausFamily.IsTP)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] (r : c.Index → Ω)
    (ρ : Matrix (Config X) (Config X) ℂ) :
    ∑ ω : Ω, c.outcomeProb ev r ρ ω = ρ.trace.re := by
  simp only [Circuit.outcomeProb]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  simp only [Circuit.prob, ← Complex.re_sum, ← Matrix.trace_sum]
  have hmap : (∑ p : c.Index, c.kraus ev p * ρ * (c.kraus ev p)ᴴ) = c.map ev ρ := rfl
  rw [hmap, c.trace_map ev hc ρ]

end TraceAndOutcomeHelpers

/-! ### Part 1: `StabGate` as a `QICLean` `GateFamily` and Gottesman–Knill on `outcomeProb` -/

/-- Stabilizer gate syntax on `QubitSystem Q`: elementary Clifford gates (with trivial outcome
`Unit`) and Pauli product measurements (with binary outcome `F2`), acting on any full cell `D`
covering all sites `Q` (in particular `Finset.univ`). -/
inductive StabGate (Q : Type) : Finset Q → (Q → Type) → (Q → Type) → Type 1
  /-- An elementary Clifford gate acting globally on a full cell `D` (`∀ q, q ∈ D`). -/
  | cliff (g : CliffordGate Q) (D : Finset Q) (hD : ∀ q : Q, q ∈ D) :
      StabGate Q D (QubitSystem Q) (QubitSystem Q)
  /-- A Pauli product measurement of `P` acting globally on a full cell `D` (`∀ q, q ∈ D`). -/
  | mpp (P : Pauli Q) (D : Finset Q) (hD : ∀ q : Q, q ∈ D) :
      StabGate Q D (QubitSystem Q) (QubitSystem Q)

instance instGateFamilyStabGate {Q : Type} : GateFamily (S := Q) (StabGate Q) where
  Outcome
    | .cliff _ _ _ => Unit
    | .mpp _ _ _ => F2
  fintype
    | .cliff _ _ _ => inferInstanceAs (Fintype Unit)
    | .mpp _ _ _ => inferInstanceAs (Fintype F2)

namespace StabGate

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Convenience constructor for a Clifford gate on the full cell `Finset.univ`. -/
abbrev mkCliff (g : CliffordGate Q) :
    StabGate Q Finset.univ (QubitSystem Q) (QubitSystem Q) :=
  StabGate.cliff g Finset.univ Finset.mem_univ

/-- Convenience constructor for a Pauli product measurement on the full cell `Finset.univ`. -/
abbrev mkMpp (P : Pauli Q) :
    StabGate Q Finset.univ (QubitSystem Q) (QubitSystem Q) :=
  StabGate.mpp P Finset.univ Finset.mem_univ

/-- The matrix interpretation of `StabGate` in `QICLean`: Clifford gates act by `g.toMatrix` and
Pauli measurements act by `Pauli.measProj P b`. -/
noncomputable def ev : Interpretation (S := Q) (StabGate Q) :=
  fun {_ _ _} _ _ _ _ g =>
    match g with
    | .cliff c _ hD => fun _ =>
        c.toMatrix.submatrix (fullConfigEquiv hD (QubitSystem Q))
          (fullConfigEquiv hD (QubitSystem Q))
    | .mpp P _ hD => fun b =>
        (Pauli.measProj P b).submatrix (fullConfigEquiv hD (QubitSystem Q))
          (fullConfigEquiv hD (QubitSystem Q))

/-- The `KrausFamily` of a `StabGate` under `StabGate.ev`. -/
noncomputable def krausFamily {D : Finset Q} {X Y : Q → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (g : StabGate Q D X Y) : KrausFamily (RegionConfig X D) (RegionConfig Y D) :=
  ⟨GateFamily.Outcome g, StabGate.ev g⟩

/-- Every Clifford gate in `StabGate` is unitary. -/
theorem isUnitary_cliff (g : CliffordGate Q) {D : Finset Q} (hD : ∀ q : Q, q ∈ D) :
    (krausFamily (StabGate.cliff g D hD)).IsUnitary :=
  (KrausFamily.isUnitary_single g.toMatrix_mem_unitaryGroup).reindex
    (fullConfigEquiv hD (QubitSystem Q)) (fullConfigEquiv hD (QubitSystem Q))

/-- Every Clifford gate in `StabGate` is trace-preserving. -/
theorem isTP_cliff (g : CliffordGate Q) {D : Finset Q} (hD : ∀ q : Q, q ∈ D) :
    (krausFamily (StabGate.cliff g D hD)).IsTP :=
  (isUnitary_cliff g hD).isTP

/-- Every Hermitian Pauli product measurement in `StabGate` is trace-preserving. -/
theorem isTP_mpp {P : Pauli Q} (hP : P.IsHermitian) {D : Finset Q} (hD : ∀ q : Q, q ∈ D) :
    (krausFamily (StabGate.mpp P D hD)).IsTP := by
  let K : KrausFamily (Q → F2) (Q → F2) := ⟨F2, Pauli.measProj P⟩
  have hK : K.IsTP := measProj_sum_eq_one hP
  exact hK.reindex (fullConfigEquiv hD (QubitSystem Q)) (fullConfigEquiv hD (QubitSystem Q))

/-- Single-gate `QICLean` layer executing an elementary Clifford gate `g`. -/
def cliffLayer (g : CliffordGate Q) :
    Layer (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q) :=
  Layer.single (Finset.univ : Finset Q) (mkCliff g)

/-- Single-gate `QICLean` layer executing a Pauli product measurement of `P`. -/
def mppLayer (P : Pauli Q) :
    Layer (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q) :=
  Layer.single (Finset.univ : Finset Q) (mkMpp P)

/-- The measurement outcome bit recorded by an index of `mppLayer P`. -/
def mppOutcome (P : Pauli Q) (i : (mppLayer P).Index) : F2 :=
  i.1 ⟨Finset.univ, Finset.mem_singleton_self _⟩

instance instUniqueCliffLayerIndex (g : CliffordGate Q) : Unique (cliffLayer g).Index where
  default :=
    (fun x => by
      rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      exact (),
     fun s => False.elim (s.property (by simp [cliffLayer, Layer.single])))
  uniq i := by
    refine Prod.ext (funext fun x => ?_) (funext fun s => ?_)
    · rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      rfl
    · exact False.elim (s.property (by simp [cliffLayer, Layer.single]))

/-- Bijection between layer indices of `mppLayer P` and binary measurement outcomes `F2`. -/
def mppLayerIndexEquiv (P : Pauli Q) : (mppLayer P).Index ≃ F2 where
  toFun := mppOutcome P
  invFun b :=
    (fun x => by
      rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      exact b,
     fun s => False.elim (s.property (by simp [mppLayer, Layer.single])))
  left_inv i := by
    refine Prod.ext (funext fun x => ?_) (funext fun s => ?_)
    · rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      rfl
    · exact False.elim (s.property (by simp [mppLayer, Layer.single]))
  right_inv _ := rfl

@[simp] theorem mppLayerIndexEquiv_apply (P : Pauli Q) (i : (mppLayer P).Index) :
    mppLayerIndexEquiv P i = mppOutcome P i := rfl

@[simp] theorem mppOutcome_symm (P : Pauli Q) (b : F2) :
    mppOutcome P ((mppLayerIndexEquiv P).symm b) = b :=
  (mppLayerIndexEquiv P).apply_symm_apply b

theorem mppOutcome_injective (P : Pauli Q) : Function.Injective (mppOutcome P) :=
  (mppLayerIndexEquiv P).injective

@[simp] theorem kraus_cliffLayer (g : CliffordGate Q) (i : (cliffLayer g).Index) :
    (cliffLayer g).kraus ev i = g.toMatrix :=
  (Layer.kraus_single (Γ := Geometry.subsets Q) ev (Finset.univ : Finset Q) (mkCliff g) i).trans
    (place_full_submatrix (QubitSystem Q) Finset.mem_univ g.toMatrix)

@[simp] theorem kraus_mppLayer (P : Pauli Q) (i : (mppLayer P).Index) :
    (mppLayer P).kraus ev i = Pauli.measProj P (mppOutcome P i) :=
  (Layer.kraus_single (Γ := Geometry.subsets Q) ev (Finset.univ : Finset Q) (mkMpp P) i).trans
    (place_full_submatrix (QubitSystem Q) Finset.mem_univ (Pauli.measProj P (mppOutcome P i)))

theorem forall_isTP_cliffLayer (g : CliffordGate Q) :
    (cliffLayer g).Forall ev KrausFamily.IsTP := by
  refine ⟨fun b => ?_, fun s => False.elim (s.property (by simp [cliffLayer, Layer.single]))⟩
  rcases b with ⟨D, hD⟩
  obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
  exact isTP_cliff g Finset.mem_univ

theorem forall_isTP_mppLayer {P : Pauli Q} (hP : P.IsHermitian) :
    (mppLayer P).Forall ev KrausFamily.IsTP := by
  refine ⟨fun b => ?_, fun s => False.elim (s.property (by simp [mppLayer, Layer.single]))⟩
  rcases b with ⟨D, hD⟩
  obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
  exact isTP_mpp hP Finset.mem_univ

end StabGate

end FTQCLean.Semantics

namespace StabCircuit

open FTQCLean.Semantics

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Compile an adaptive stabilizer circuit `StabCircuit Q` into a `QICLean` `QuantumCircuit.Circuit`
over `StabGate Q`. -/
def toQICCircuit :
    StabCircuit Q →
      Circuit (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q)
  | .done => Circuit.done (QubitSystem Q)
  | .gate g next => Circuit.step (StabGate.cliffLayer g) fun _ => next.toQICCircuit
  | .measure P next =>
      Circuit.step (StabGate.mppLayer P) fun i => (next (StabGate.mppOutcome P i)).toQICCircuit

/-- If every measured Pauli operator in `C` is Hermitian, every gate and onsite family of
`C.toQICCircuit` is trace-preserving. -/
theorem toQICCircuit_forall_isTP (C : StabCircuit Q) (hC : C.MeasHermitian) :
    C.toQICCircuit.Forall StabGate.ev KrausFamily.IsTP := by
  induction C with
  | done => trivial
  | gate g next ih =>
    exact ⟨StabGate.forall_isTP_cliffLayer g, fun _ => ih hC⟩
  | measure P next ih =>
    exact ⟨StabGate.forall_isTP_mppLayer hC.1, fun i => ih _ (hC.2 _)⟩

/-- An adaptive stabilizer circuit with Hermitian Pauli measurements compiles to a CPTP quantum
channel in `QICLean`. -/
theorem toQICCircuit_isKrausCPTP (C : StabCircuit Q) (hC : C.MeasHermitian) :
    IsKrausCPTP (C.toQICCircuit.map StabGate.ev) :=
  Circuit.isKrausCPTP_map StabGate.ev C.toQICCircuit (C.toQICCircuit_forall_isTP hC)

/-- The measurement record read out from a branch of `C.toQICCircuit`. -/
def readout : (C : StabCircuit Q) → C.toQICCircuit.Index → List F2
  | .done, _ => []
  | .gate _ next, p => next.readout p.2
  | .measure P next, p =>
      StabGate.mppOutcome P p.1 :: (next (StabGate.mppOutcome P p.1)).readout p.2

/-- Distinct branches of `C.toQICCircuit` produce distinct measurement records. -/
theorem readout_injective (C : StabCircuit Q) : Function.Injective C.readout := by
  induction C with
  | done =>
    intro p₁ p₂ _
    cases p₁; cases p₂; rfl
  | gate g next ih =>
    rintro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    have hi : i₁ = i₂ := Subsingleton.elim i₁ i₂
    subst hi
    exact Sigma.ext rfl (heq_of_eq (ih h))
  | measure P next ih =>
    rintro ⟨i₁, q₁⟩ ⟨i₂, q₂⟩ h
    simp only [readout, List.cons.injEq] at h
    have hi : i₁ = i₂ := StabGate.mppOutcome_injective P h.1
    subst hi
    exact Sigma.ext rfl (heq_of_eq (ih _ h.2))

/-- Exact Kraus equality: the `QICLean` Kraus operator on branch `p` equals `C.branchOp` at the
readout of `p`. -/
theorem toQICCircuit_kraus_eq_branchOp (C : StabCircuit Q) (p : C.toQICCircuit.Index) :
    C.toQICCircuit.kraus StabGate.ev p = C.branchOp (C.readout p) := by
  induction C with
  | done => rfl
  | gate g next ih =>
    rcases p with ⟨i, q⟩
    change next.toQICCircuit.kraus StabGate.ev q * (StabGate.cliffLayer g).kraus StabGate.ev i =
      next.branchOp (next.readout q) * g.toMatrix
    rw [ih q, StabGate.kraus_cliffLayer]
  | measure P next ih =>
    rcases p with ⟨i, q⟩
    change (next (StabGate.mppOutcome P i)).toQICCircuit.kraus StabGate.ev q *
        (StabGate.mppLayer P).kraus StabGate.ev i =
      (next (StabGate.mppOutcome P i)).branchOp
          ((next (StabGate.mppOutcome P i)).readout q) *
        Pauli.measProj P (StabGate.mppOutcome P i)
    rw [ih _ q, StabGate.kraus_mppLayer]

/-- Any measurement list `bs` not realized by any branch of `C.toQICCircuit` has `branchOp = 0`. -/
theorem branchOp_eq_zero_of_not_mem_range_readout (C : StabCircuit Q) {bs : List F2}
    (hbs : ∀ p : C.toQICCircuit.Index, C.readout p ≠ bs) : C.branchOp bs = 0 := by
  induction C generalizing bs with
  | done =>
    cases bs with
    | nil => exact absurd rfl (hbs ())
    | cons _ _ => rfl
  | gate g next ih =>
    have hnext : ∀ q : next.toQICCircuit.Index, next.readout q ≠ bs :=
      fun q => hbs (Sigma.mk default q)
    rw [branchOp, ih hnext, Matrix.zero_mul]
  | measure P next ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hnext : ∀ q : (next b).toQICCircuit.Index, (next b).readout q ≠ bs := by
        intro q hq
        let i : (StabGate.mppLayer P).Index := (StabGate.mppLayerIndexEquiv P).symm b
        have hi : StabGate.mppOutcome P i = b := StabGate.mppOutcome_symm P b
        let q' : (next (StabGate.mppOutcome P i)).toQICCircuit.Index := hi ▸ q
        let p : (measure P next).toQICCircuit.Index := Sigma.mk i q'
        have hread : (measure P next).readout p = b :: bs := by
          change StabGate.mppOutcome P i ::
            (next (StabGate.mppOutcome P i)).readout q' = b :: bs
          generalize_proofs
          cases hi
          exact congrArg (List.cons b) hq
        exact hbs p hread
      rw [branchOp, ih b hnext, Matrix.zero_mul]

/-- Exact formula for `outcomeProb` of a compiled adaptive stabilizer circuit on any `ρ`. -/
theorem toQICCircuit_outcomeProb_eq_branchOp (C : StabCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (bs : List F2) :
    C.toQICCircuit.outcomeProb StabGate.ev C.readout ρ bs =
      (C.branchOp bs * ρ * (C.branchOp bs)ᴴ).trace.re := by
  classical
  by_cases h : ∃ p : C.toQICCircuit.Index, C.readout p = bs
  · obtain ⟨p, rfl⟩ := h
    rw [Circuit.outcomeProb, Finset.sum_eq_single p
      (fun q hq hqp => absurd (C.readout_injective (Finset.mem_filter.1 hq).2) hqp)
      (fun hp => absurd (by simp) hp)]
    rw [Circuit.prob, C.toQICCircuit_kraus_eq_branchOp p]
  · push Not at h
    have hfilt : Finset.univ.filter (fun p : C.toQICCircuit.Index => C.readout p = bs) = ∅ := by
      ext p
      simp [h p]
    rw [Circuit.outcomeProb, hfilt, Finset.sum_empty,
      C.branchOp_eq_zero_of_not_mem_range_readout h]
    simp

/-- **Gottesman–Knill theorem on `QICLean.Circuit.outcomeProb`**: for any adaptive stabilizer
circuit `C` with Hermitian Pauli measurements, any stabilizer state `ψ ∈ Pauli.fixedSpace S` with
`star ψ ⬝ᵥ ψ = 1`, and any outcome list `bs` with `C.sim S bs = some (w, S')`, the `QICLean`
circuit outcome probability equals `(w : ℝ)`. -/
theorem toQICCircuit_outcomeProb_sim (C : StabCircuit Q) (hC : C.MeasHermitian)
    (S : Subgroup (Pauli Q)) (bs : List F2) {w : ℚ} {S' : Subgroup (Pauli Q)}
    (hsim : C.sim S bs = some (w, S')) {ψ : (Q → F2) → ℂ}
    (hψ : ψ ∈ Pauli.fixedSpace (S : Set (Pauli Q))) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    C.toQICCircuit.outcomeProb StabGate.ev C.readout (Matrix.vecMulVec ψ (star ψ)) bs =
      (w : ℝ) := by
  rw [C.toQICCircuit_outcomeProb_eq_branchOp]
  have htr : (C.branchOp bs * Matrix.vecMulVec ψ (star ψ) * (C.branchOp bs)ᴴ).trace =
      star (C.branchOp bs *ᵥ ψ) ⬝ᵥ (C.branchOp bs *ᵥ ψ) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec,
      dotProduct_comm]
  rw [htr, C.star_branchOp_mulVec hC S bs hsim hψ, hnorm, mul_one]
  norm_cast

end StabCircuit

/-! ### Part 2: `FlatCircuit` Semantics, Noisy `QICLean.Circuit`, and `dem_sound_law` -/

namespace FlatCircuit

open FTQCLean.Semantics

section CleanFlatCircuit

variable {Q : Type} [Fintype Q]

/-- Every Pauli operator measured by an `mpp` instruction in a flat circuit `c` is Hermitian. -/
def MeasHermitian : FlatCircuit Q → Prop
  | [] => True
  | .gate _ :: c => MeasHermitian c
  | .mpp P :: c => P.IsHermitian ∧ MeasHermitian c

theorem measHermitian_iff (c : FlatCircuit Q) :
    MeasHermitian c ↔ ∀ m : Fin (numMeas c), (measPauli c m).IsHermitian := by
  induction c with
  | nil =>
    simp [MeasHermitian]
  | cons instr c ih =>
    cases instr with
    | gate _ => exact ih
    | mpp P =>
      simp only [MeasHermitian, ih]
      constructor
      · rintro ⟨hP, hc⟩ m
        exact Fin.cases hP hc m
      · intro h
        exact ⟨h (0 : Fin (numMeas c + 1)), fun m => h m.succ⟩

variable [DecidableEq Q]

/-- Compile a flat non-adaptive stabilizer circuit `c` into a `QICLean` `QuantumCircuit.Circuit`. -/
def toQICCircuit :
    FlatCircuit Q →
      Circuit (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q)
  | [] => Circuit.done (QubitSystem Q)
  | .gate g :: c => Circuit.step (StabGate.cliffLayer g) fun _ => toQICCircuit c
  | .mpp P :: c => Circuit.step (StabGate.mppLayer P) fun _ => toQICCircuit c

theorem toQICCircuit_forall_isTP (c : FlatCircuit Q) (hc : MeasHermitian c) :
    (toQICCircuit c).Forall StabGate.ev KrausFamily.IsTP := by
  induction c with
  | nil => trivial
  | cons instr c ih =>
    cases instr with
    | gate g => exact ⟨StabGate.forall_isTP_cliffLayer g, fun _ => ih hc⟩
    | mpp P => exact ⟨StabGate.forall_isTP_mppLayer hc.1, fun _ => ih hc.2⟩

theorem toQICCircuit_isKrausCPTP (c : FlatCircuit Q) (hc : MeasHermitian c) :
    IsKrausCPTP ((toQICCircuit c).map StabGate.ev) :=
  Circuit.isKrausCPTP_map StabGate.ev (toQICCircuit c) (toQICCircuit_forall_isTP c hc)

/-- Measurement record readout `(toQICCircuit c).Index → (Fin (numMeas c) → F2)` of a flat
circuit. -/
def readout : (c : FlatCircuit Q) → (toQICCircuit c).Index → (Fin (numMeas c) → F2)
  | [], _ => Fin.elim0
  | .gate _ :: c, p => readout c p.2
  | .mpp P :: c, p => Fin.cases (StabGate.mppOutcome P p.1) (readout c p.2)

/-- Explicit bijection between branches of `toQICCircuit c` and binary measurement records
`Fin (numMeas c) → F2`. -/
def readoutEquiv : (c : FlatCircuit Q) → (toQICCircuit c).Index ≃ (Fin (numMeas c) → F2)
  | [] =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun r => funext fun m => Fin.elim0 m }
  | .gate _ :: c =>
    { toFun := fun p => readoutEquiv c p.2
      invFun := fun r => ⟨default, (readoutEquiv c).symm r⟩
      left_inv := fun ⟨i, q⟩ => by
        have hi : i = default := Subsingleton.elim i default
        subst hi
        exact Sigma.ext rfl (heq_of_eq ((readoutEquiv c).left_inv q))
      right_inv := fun r => (readoutEquiv c).right_inv r }
  | .mpp P :: c =>
    { toFun := fun p => Fin.cases (StabGate.mppOutcome P p.1) (readoutEquiv c p.2)
      invFun := fun r =>
        ⟨(StabGate.mppLayerIndexEquiv P).symm (r (0 : Fin (numMeas c + 1))),
          (readoutEquiv c).symm (fun m : Fin (numMeas c) => r m.succ)⟩
      left_inv := fun ⟨i, q⟩ => by
        have hi : (StabGate.mppLayerIndexEquiv P).symm (StabGate.mppOutcome P i) = i :=
          (StabGate.mppLayerIndexEquiv P).symm_apply_apply i
        refine Sigma.ext hi (heq_of_eq ?_)
        simp
      right_inv := fun r => by
        funext m
        refine Fin.cases ?_ (fun m' => ?_) m
        · simp
        · simp }

theorem readoutEquiv_apply (c : FlatCircuit Q) (p : (toQICCircuit c).Index) :
    readoutEquiv c p = readout c p := by
  induction c with
  | nil => rfl
  | cons instr c ih =>
    cases instr with
    | gate _ => exact ih p.2
    | mpp P =>
      funext m
      refine Fin.cases rfl (fun m' => ?_) m
      exact congrFun (ih p.2) m'

/-- The measurement readout of `FlatCircuit.toQICCircuit` is bijective. -/
theorem readout_bijective (c : FlatCircuit Q) : Function.Bijective (readout c) := by
  have heq : readout c = readoutEquiv c := funext fun p => (readoutEquiv_apply c p).symm
  rw [heq]
  exact (readoutEquiv c).bijective

/-- The matrix Kraus operator applied by `c` on measurement record `r : Fin (numMeas c) → F2`. -/
noncomputable def branchOp :
    (c : FlatCircuit Q) → (Fin (numMeas c) → F2) → Matrix (Q → F2) (Q → F2) ℂ
  | [], _ => 1
  | .gate g :: c, r => branchOp c r * g.toMatrix
  | .mpp P :: c, r =>
      branchOp c (fun m : Fin (numMeas c) => r m.succ) *
        Pauli.measProj P (r (0 : Fin (numMeas c + 1)))

theorem toQICCircuit_kraus_eq_branchOp (c : FlatCircuit Q) (p : (toQICCircuit c).Index) :
    (toQICCircuit c).kraus StabGate.ev p = branchOp c (readout c p) := by
  induction c with
  | nil => rfl
  | cons instr c ih =>
    cases instr with
    | gate g =>
      rcases p with ⟨i, q⟩
      change (toQICCircuit c).kraus StabGate.ev q * (StabGate.cliffLayer g).kraus StabGate.ev i =
        branchOp c (readout c q) * g.toMatrix
      rw [ih q, StabGate.kraus_cliffLayer]
    | mpp P =>
      rcases p with ⟨i, q⟩
      change (toQICCircuit c).kraus StabGate.ev q * (StabGate.mppLayer P).kraus StabGate.ev i = _
      rw [ih q, StabGate.kraus_mppLayer]
      rfl

theorem toQICCircuit_outcomeProb_eq_branchOp (c : FlatCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Fin (numMeas c) → F2) :
    (toQICCircuit c).outcomeProb StabGate.ev (readout c) ρ r =
      (branchOp c r * ρ * (branchOp c r)ᴴ).trace.re :=
  Circuit.outcomeProb_of_bijective StabGate.ev (toQICCircuit c) (readout_bijective c)
    (ρ := ρ) (f := fun r => (branchOp c r * ρ * (branchOp c r)ᴴ).trace.re)
    (fun p => by rw [Circuit.prob, toQICCircuit_kraus_eq_branchOp c p]) r

end CleanFlatCircuit

/-! #### Fault-injected `QICLean` circuits and exact Pauli-propagation Kraus intertwining -/

section FaultedFlatCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Compile a flat circuit `c` with a step-wise Pauli fault assignment
`faults : Fin (c.length + 1) → Pauli Q`, injecting `faults k.castSucc` immediately before each
instruction `k` and `faults (Fin.last c.length)` after the final instruction. -/
def toFaultedQICCircuit :
    (c : FlatCircuit Q) → (Fin (c.length + 1) → Pauli Q) →
      Circuit (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q)
  | [], faults =>
      Circuit.step (StabGate.cliffLayer (.pauli (faults 0))) fun _ => Circuit.done (QubitSystem Q)
  | .gate g :: c, faults =>
      Circuit.step (StabGate.cliffLayer (.pauli (faults 0))) fun _ =>
        Circuit.step (StabGate.cliffLayer g) fun _ =>
          toFaultedQICCircuit c (fun t => faults t.succ)
  | .mpp P :: c, faults =>
      Circuit.step (StabGate.cliffLayer (.pauli (faults 0))) fun _ =>
        Circuit.step (StabGate.mppLayer P) fun _ =>
          toFaultedQICCircuit c (fun t => faults t.succ)

theorem toFaultedQICCircuit_forall_isTP (c : FlatCircuit Q) (hc : MeasHermitian c)
    (faults : Fin (c.length + 1) → Pauli Q) :
    (toFaultedQICCircuit c faults).Forall StabGate.ev KrausFamily.IsTP := by
  induction c with
  | nil =>
    exact ⟨StabGate.forall_isTP_cliffLayer _, fun _ => trivial⟩
  | cons instr c ih =>
    cases instr with
    | gate g =>
      exact ⟨StabGate.forall_isTP_cliffLayer _, fun _ =>
        ⟨StabGate.forall_isTP_cliffLayer g, fun _ => ih hc _⟩⟩
    | mpp P =>
      exact ⟨StabGate.forall_isTP_cliffLayer _, fun _ =>
        ⟨StabGate.forall_isTP_mppLayer hc.1, fun _ => ih hc.2 _⟩⟩

theorem toFaultedQICCircuit_isKrausCPTP (c : FlatCircuit Q) (hc : MeasHermitian c)
    (faults : Fin (c.length + 1) → Pauli Q) :
    IsKrausCPTP ((toFaultedQICCircuit c faults).map StabGate.ev) :=
  Circuit.isKrausCPTP_map StabGate.ev (toFaultedQICCircuit c faults)
    (toFaultedQICCircuit_forall_isTP c hc faults)

/-- Raw (pre-readout-flip) measurement record of a fault-injected flat circuit. -/
def rawFaultedReadout :
    (c : FlatCircuit Q) → (faults : Fin (c.length + 1) → Pauli Q) →
      (toFaultedQICCircuit c faults).Index → (Fin (numMeas c) → F2)
  | [], _, _ => Fin.elim0
  | .gate _ :: c, faults, p => rawFaultedReadout c (fun t => faults t.succ) p.2.2
  | .mpp P :: c, faults, p =>
      Fin.cases (StabGate.mppOutcome P p.2.1) (rawFaultedReadout c (fun t => faults t.succ) p.2.2)

/-- Explicit bijection between branches of `toFaultedQICCircuit c faults` and raw measurement
records `Fin (numMeas c) → F2`. -/
def rawFaultedReadoutEquiv :
    (c : FlatCircuit Q) → (faults : Fin (c.length + 1) → Pauli Q) →
      (toFaultedQICCircuit c faults).Index ≃ (Fin (numMeas c) → F2)
  | [], _ =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨default, ()⟩
      left_inv := fun ⟨i, q⟩ => by
        have hi : i = default := Subsingleton.elim i default
        subst hi
        cases q
        rfl
      right_inv := fun r => funext fun m => Fin.elim0 m }
  | .gate _ :: c, faults =>
    { toFun := fun p => rawFaultedReadoutEquiv c (fun t => faults t.succ) p.2.2
      invFun := fun r =>
        ⟨default, default, (rawFaultedReadoutEquiv c (fun t => faults t.succ)).symm r⟩
      left_inv := fun ⟨i, j, q⟩ => by
        have hi : i = default := Subsingleton.elim i default
        have hj : j = default := Subsingleton.elim j default
        subst hi; subst hj
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl
          (heq_of_eq ((rawFaultedReadoutEquiv c (fun t => faults t.succ)).left_inv q))))
      right_inv := fun r => (rawFaultedReadoutEquiv c (fun t => faults t.succ)).right_inv r }
  | .mpp P :: c, faults =>
    { toFun := fun p =>
        Fin.cases (StabGate.mppOutcome P p.2.1)
          (rawFaultedReadoutEquiv c (fun t => faults t.succ) p.2.2)
      invFun := fun r =>
        ⟨default, (StabGate.mppLayerIndexEquiv P).symm (r (0 : Fin (numMeas c + 1))),
          (rawFaultedReadoutEquiv c (fun t => faults t.succ)).symm
            (fun m : Fin (numMeas c) => r m.succ)⟩
      left_inv := fun ⟨i, j, q⟩ => by
        have hi : i = default := Subsingleton.elim i default
        subst hi
        have hj : (StabGate.mppLayerIndexEquiv P).symm (StabGate.mppOutcome P j) = j :=
          (StabGate.mppLayerIndexEquiv P).symm_apply_apply j
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext hj (heq_of_eq ?_)))
        simp
      right_inv := fun r => by
        funext m
        refine Fin.cases ?_ (fun m' => ?_) m
        · simp
        · simp }

theorem rawFaultedReadoutEquiv_apply (c : FlatCircuit Q) (faults : Fin (c.length + 1) → Pauli Q)
    (p : (toFaultedQICCircuit c faults).Index) :
    rawFaultedReadoutEquiv c faults p = rawFaultedReadout c faults p := by
  induction c with
  | nil => rfl
  | cons instr c ih =>
    cases instr with
    | gate _ => exact ih (fun t => faults t.succ) p.2.2
    | mpp P =>
      funext m
      refine Fin.cases rfl (fun m' => ?_) m
      exact congrFun (ih (fun t => faults t.succ) p.2.2) m'

theorem rawFaultedReadout_bijective (c : FlatCircuit Q) (faults : Fin (c.length + 1) → Pauli Q) :
    Function.Bijective (rawFaultedReadout c faults) := by
  have heq : rawFaultedReadout c faults = rawFaultedReadoutEquiv c faults :=
    funext fun p => (rawFaultedReadoutEquiv_apply c faults p).symm
  rw [heq]
  exact (rawFaultedReadoutEquiv c faults).bijective

private theorem cumErr_cons_succ (instr : CircuitInstr Q) (c : FlatCircuit Q)
    (faults : Fin ((instr :: c).length + 1) → Pauli Q) (k : Fin (c.length + 1)) :
    cumErr (instr :: c) faults k.succ =
      cumErr c (Function.update (fun t => faults t.succ) 0
        (faults 1 * instr.toPauliAut (faults 0))) k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    simp [FlatCircuit.cumErr, FlatCircuit.cumErrAux]
  | succ k ih =>
    have hk' : k < c.length := Nat.lt_of_succ_lt_succ hk
    let kFin : Fin c.length := ⟨k, hk'⟩
    have hstep : (⟨k + 1, hk⟩ : Fin (c.length + 1)) = kFin.succ := rfl
    rw [hstep]
    have hsucc_eq : cumErr (instr :: c) faults kFin.succ.succ =
        faults kFin.succ.succ * (instr :: c)[kFin.succ.val].toPauliAut
          (cumErr (instr :: c) faults kFin.castSucc.succ) := rfl
    have hih : cumErr (instr :: c) faults kFin.castSucc.succ =
        cumErr c (Function.update (fun t => faults t.succ) 0
          (faults 1 * instr.toPauliAut (faults 0))) kFin.castSucc :=
      ih (Nat.lt_trans hk' (Nat.lt_succ_self _))
    rw [hsucc_eq, hih, FlatCircuit.cumErr_succ, Function.update_of_ne (Fin.succ_ne_zero kFin)]
    rfl

private theorem toFaultedQICCircuit_kraus_mul_toMatrix (c : FlatCircuit Q)
    (faults : Fin (c.length + 1) → Pauli Q) (E : Pauli Q)
    (p : (toFaultedQICCircuit c faults).Index) :
    let faultsE := Function.update faults 0 (faults 0 * E)
    (toFaultedQICCircuit c faults).kraus StabGate.ev p * Pauli.toMatrix E =
      Pauli.toMatrix (cumErr c faultsE (Fin.last c.length)) *
        branchOp c (rawFaultedReadout c faults p + recordShift c faultsE 0) := by
  induction c generalizing E with
  | nil =>
    intro faultsE
    rcases p with ⟨i, q⟩
    change (1 : Matrix (Q → F2) (Q → F2) ℂ) *
        (StabGate.cliffLayer (.pauli (faults 0))).kraus StabGate.ev i * Pauli.toMatrix E =
      Pauli.toMatrix (cumErr [] faultsE (Fin.last 0)) * 1
    rw [Matrix.one_mul, Matrix.mul_one, StabGate.kraus_cliffLayer]
    change Pauli.toMatrix (faults 0) * Pauli.toMatrix E = Pauli.toMatrix (faultsE 0)
    rw [← map_mul]
    simp [faultsE]
  | cons instr c ih =>
    intro faultsE
    cases instr with
    | gate g =>
      rcases p with ⟨i, j, q⟩
      let faults' : Fin (c.length + 1) → Pauli Q := fun t => faults t.succ
      let E' : Pauli Q := g.toPauliAut (faults 0 * E)
      let faults'E' : Fin (c.length + 1) → Pauli Q := Function.update faults' 0 (faults' 0 * E')
      have hcum : ∀ k : Fin (c.length + 1),
          cumErr (CircuitInstr.gate g :: c) faultsE k.succ = cumErr c faults'E' k := by
        intro k
        rw [cumErr_cons_succ]
        congr 1
      have hshift : recordShift (CircuitInstr.gate g :: c) faultsE 0 =
          recordShift c faults'E' 0 := by
        funext (m : Fin (numMeas c))
        change Symp.form
            (cumErr (CircuitInstr.gate g :: c) faultsE (measStep c m).castSucc.succ).toSymp
            (measPauli c m).toSymp + 0 =
          Symp.form (cumErr c faults'E' (measStep c m).castSucc).toSymp
            (measPauli c m).toSymp + 0
        rw [hcum]
      have hstep :
          (toFaultedQICCircuit (CircuitInstr.gate g :: c) faults).kraus StabGate.ev ⟨i, j, q⟩ *
            Pauli.toMatrix E =
          ((toFaultedQICCircuit c faults').kraus StabGate.ev q * Pauli.toMatrix E') *
            g.toMatrix := by
        change ((toFaultedQICCircuit c faults').kraus StabGate.ev q *
            (StabGate.cliffLayer g).kraus StabGate.ev j) *
            (StabGate.cliffLayer (.pauli (faults 0))).kraus StabGate.ev i * Pauli.toMatrix E = _
        rw [StabGate.kraus_cliffLayer, StabGate.kraus_cliffLayer]
        change ((toFaultedQICCircuit c faults').kraus StabGate.ev q * g.toMatrix) *
            Pauli.toMatrix (faults 0) * Pauli.toMatrix E = _
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, g.toMatrix_mul_toMatrix,
          ← CliffordGate.toPauliAut_apply, ← Matrix.mul_assoc]
      rw [hstep, ih faults' E' q]
      have hlast : (Fin.last (CircuitInstr.gate g :: c).length) = (Fin.last c.length).succ := rfl
      rw [hlast, hcum (Fin.last c.length), hshift, Matrix.mul_assoc]
      rfl
    | mpp P =>
      rcases p with ⟨i, j, q⟩
      let faults' : Fin (c.length + 1) → Pauli Q := fun t => faults t.succ
      let E' : Pauli Q := faults 0 * E
      let faults'E' : Fin (c.length + 1) → Pauli Q := Function.update faults' 0 (faults' 0 * E')
      have hcum : ∀ k : Fin (c.length + 1),
          cumErr (CircuitInstr.mpp P :: c) faultsE k.succ = cumErr c faults'E' k := by
        intro k
        rw [cumErr_cons_succ]
        congr 1
      have hshift0 : recordShift (CircuitInstr.mpp P :: c) faultsE 0 (0 : Fin (numMeas c + 1)) =
          Symp.form E'.toSymp P.toSymp := by
        change Symp.form (cumErr (CircuitInstr.mpp P :: c) faultsE 0).toSymp P.toSymp + 0 = _
        simp [faultsE, E']
      have hshiftSucc : ∀ m : Fin (numMeas c),
          recordShift (CircuitInstr.mpp P :: c) faultsE 0 m.succ =
            recordShift c faults'E' 0 m := by
        intro m
        change Symp.form
            (cumErr (CircuitInstr.mpp P :: c) faultsE (measStep c m).castSucc.succ).toSymp
            (measPauli c m).toSymp + 0 =
          Symp.form (cumErr c faults'E' (measStep c m).castSucc).toSymp
            (measPauli c m).toSymp + 0
        rw [hcum]
      have hstep :
          (toFaultedQICCircuit (CircuitInstr.mpp P :: c) faults).kraus StabGate.ev ⟨i, j, q⟩ *
            Pauli.toMatrix E =
          ((toFaultedQICCircuit c faults').kraus StabGate.ev q * Pauli.toMatrix E') *
            Pauli.measProj P (StabGate.mppOutcome P j + Symp.form E'.toSymp P.toSymp) := by
        change ((toFaultedQICCircuit c faults').kraus StabGate.ev q *
            (StabGate.mppLayer P).kraus StabGate.ev j) *
            (StabGate.cliffLayer (.pauli (faults 0))).kraus StabGate.ev i * Pauli.toMatrix E = _
        rw [StabGate.kraus_mppLayer, StabGate.kraus_cliffLayer]
        change ((toFaultedQICCircuit c faults').kraus StabGate.ev q *
            Pauli.measProj P (StabGate.mppOutcome P j)) *
            Pauli.toMatrix (faults 0) * Pauli.toMatrix E = _
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, measProj_mul_toMatrix,
          ← Matrix.mul_assoc]
      rw [hstep, ih faults' E' q]
      have hlast : (Fin.last (CircuitInstr.mpp P :: c).length) = (Fin.last c.length).succ := rfl
      rw [hlast, hcum (Fin.last c.length), Matrix.mul_assoc]
      let p0 : (toFaultedQICCircuit (CircuitInstr.mpp P :: c) faults).Index :=
        Sigma.mk i (Sigma.mk j q)
      have hr0 : (rawFaultedReadout (CircuitInstr.mpp P :: c) faults p0 +
          recordShift (CircuitInstr.mpp P :: c) faultsE 0) (0 : Fin (numMeas c + 1)) =
          StabGate.mppOutcome P j + Symp.form E'.toSymp P.toSymp := by
        change StabGate.mppOutcome P j +
          recordShift (CircuitInstr.mpp P :: c) faultsE 0 (0 : Fin (numMeas c + 1)) = _
        rw [hshift0]
      have hrS : (fun m : Fin (numMeas c) =>
          (rawFaultedReadout (CircuitInstr.mpp P :: c) faults p0 +
            recordShift (CircuitInstr.mpp P :: c) faultsE 0) m.succ) =
          rawFaultedReadout c faults' q + recordShift c faults'E' 0 := by
        funext m
        change rawFaultedReadout c faults' q m +
          recordShift (CircuitInstr.mpp P :: c) faultsE 0 m.succ = _
        rw [hshiftSucc]
        rfl
      change Pauli.toMatrix _ *
          (branchOp c (rawFaultedReadout c faults' q + recordShift c faults'E' 0) *
            Pauli.measProj P (StabGate.mppOutcome P j + Symp.form E'.toSymp P.toSymp)) =
        Pauli.toMatrix _ *
          (branchOp c (fun m : Fin (numMeas c) =>
              (rawFaultedReadout (CircuitInstr.mpp P :: c) faults p0 +
                recordShift (CircuitInstr.mpp P :: c) faultsE 0) m.succ) *
            Pauli.measProj P ((rawFaultedReadout (CircuitInstr.mpp P :: c) faults p0 +
              recordShift (CircuitInstr.mpp P :: c) faultsE 0) (0 : Fin (numMeas c + 1))))
      rw [hrS, hr0]

/-- **Exact Pauli-propagation Kraus intertwining**: on every branch `p`, the Kraus operator of a
fault-injected circuit equals the final cumulative Pauli error `toMatrix (cumErr c faults last)`
times the clean branch operator evaluated at the shifted measurement record. -/
theorem toFaultedQICCircuit_kraus_eq (c : FlatCircuit Q)
    (faults : Fin (c.length + 1) → Pauli Q) (p : (toFaultedQICCircuit c faults).Index) :
    (toFaultedQICCircuit c faults).kraus StabGate.ev p =
      Pauli.toMatrix (cumErr c faults (Fin.last c.length)) *
        branchOp c (rawFaultedReadout c faults p + recordShift c faults 0) := by
  have h := toFaultedQICCircuit_kraus_mul_toMatrix c faults 1 p
  have hupd : Function.update faults 0 (faults 0 * 1) = faults := by
    simp
  rw [map_one, Matrix.mul_one, hupd] at h
  exact h

/-- Fault-injected `QICLean` circuit associated to a `FaultModel c` and binary fault configuration
`f : Λ.Mech → F2`, injecting `Λ.combinedPauli (F2.support f)` at every circuit step. -/
def toNoisyQICCircuit (c : FlatCircuit Q) (Λ : FaultModel c) (f : Λ.Mech → F2) :
    Circuit (Geometry.subsets Q) (StabGate Q) (QubitSystem Q) (QubitSystem Q) :=
  toFaultedQICCircuit c (Λ.combinedPauli (F2.support f))

/-- Noisy measurement readout of `toNoisyQICCircuit c Λ f`, adding the classical readout flip mask
`Λ.combinedRo (F2.support f)` modulo `2`. -/
def noisyReadout (c : FlatCircuit Q) (Λ : FaultModel c) (f : Λ.Mech → F2)
    (p : (toNoisyQICCircuit c Λ f).Index) : Fin (numMeas c) → F2 :=
  rawFaultedReadout c (Λ.combinedPauli (F2.support f)) p + Λ.combinedRo (F2.support f)

theorem toNoisyQICCircuit_forall_isTP (c : FlatCircuit Q) (hc : MeasHermitian c)
    (Λ : FaultModel c) (f : Λ.Mech → F2) :
    (toNoisyQICCircuit c Λ f).Forall StabGate.ev KrausFamily.IsTP :=
  toFaultedQICCircuit_forall_isTP c hc (Λ.combinedPauli (F2.support f))

theorem toNoisyQICCircuit_isKrausCPTP (c : FlatCircuit Q) (hc : MeasHermitian c)
    (Λ : FaultModel c) (f : Λ.Mech → F2) :
    IsKrausCPTP ((toNoisyQICCircuit c Λ f).map StabGate.ev) :=
  toFaultedQICCircuit_isKrausCPTP c hc (Λ.combinedPauli (F2.support f))

theorem noisyReadout_bijective (c : FlatCircuit Q) (Λ : FaultModel c) (f : Λ.Mech → F2) :
    Function.Bijective (noisyReadout c Λ f) := by
  let ro := Λ.combinedRo (F2.support f)
  have hshift : Function.Bijective (fun r : Fin (numMeas c) → F2 => r + ro) :=
    Function.Involutive.bijective fun r => by rw [add_assoc, F2.vec_add_self, add_zero]
  exact hshift.comp (rawFaultedReadout_bijective c (Λ.combinedPauli (F2.support f)))

/-- **Exact Pauli-propagation Kraus intertwining for a `FaultModel`**: on every branch `p`, the
noisy Kraus operator equals the final cumulative Pauli unitary times the clean branch operator at
`noisyReadout c Λ f p + Λ.rShift (F2.support f)`. -/
theorem toNoisyQICCircuit_kraus_eq (c : FlatCircuit Q) (Λ : FaultModel c) (f : Λ.Mech → F2)
    (p : (toNoisyQICCircuit c Λ f).Index) :
    (toNoisyQICCircuit c Λ f).kraus StabGate.ev p =
      Pauli.toMatrix (cumErr c (Λ.combinedPauli (F2.support f)) (Fin.last c.length)) *
        branchOp c (noisyReadout c Λ f p + Λ.rShift (F2.support f)) := by
  refine (toFaultedQICCircuit_kraus_eq c (Λ.combinedPauli (F2.support f)) p).trans ?_
  congr 2
  have hrec : recordShift c (Λ.combinedPauli (F2.support f)) (Λ.combinedRo (F2.support f)) =
      recordShift c (Λ.combinedPauli (F2.support f)) 0 + Λ.combinedRo (F2.support f) := by
    funext m
    simp [FlatCircuit.recordShift]
  rw [noisyReadout, ← Λ.recordShift_combined_eq_rShift (F2.support f), hrec]
  funext m
  simp only [Pi.add_apply]
  have hadd : ∀ a b c : F2, a + b = a + c + (b + c) := by decide
  exact hadd _ _ _

/-- **Noisy circuit outcome distribution shift theorem**: for EVERY matrix `ρ` (pure or mixed
density matrix!) and EVERY measurement record `r : Fin (numMeas c) → F2`, the outcome probability
of the fault-injected circuit `toNoisyQICCircuit c Λ f` at `r` equals the clean circuit outcome
probability at `r + Λ.rShift (F2.support f)`. -/
theorem toNoisyQICCircuit_outcomeProb_eq (c : FlatCircuit Q) (Λ : FaultModel c) (f : Λ.Mech → F2)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Fin (numMeas c) → F2) :
    (toNoisyQICCircuit c Λ f).outcomeProb StabGate.ev (noisyReadout c Λ f) ρ r =
      (toQICCircuit c).outcomeProb StabGate.ev (readout c) ρ (r + Λ.rShift (F2.support f)) := by
  refine Circuit.outcomeProb_of_bijective StabGate.ev (toNoisyQICCircuit c Λ f)
    (noisyReadout_bijective c Λ f) (ρ := ρ)
    (f := fun r => (toQICCircuit c).outcomeProb StabGate.ev (readout c) ρ
      (r + Λ.rShift (F2.support f)))
    (fun p => ?_) r
  rw [Circuit.prob, toNoisyQICCircuit_kraus_eq c Λ f p,
    trace_mul_left_unitary (Pauli.toMatrix_mem_unitaryGroup _),
    toQICCircuit_outcomeProb_eq_branchOp]

/-! #### Detector-observable distributions and `dem_sound_law` -/

/-- The clean detector-observable readout `(δ.det *ᵥ r, δ.obs *ᵥ r)` of a flat circuit. -/
def cleanDetObsReadout {D O : Type} [Fintype D] [Fintype O] (c : FlatCircuit Q)
    (δ : DetectorData c D O) (p : (toQICCircuit c).Index) : (D → F2) × (O → F2) :=
  (δ.det *ᵥ readout c p, δ.obs *ᵥ readout c p)

/-- The noisy detector-observable readout `(δ.det *ᵥ r, δ.obs *ᵥ r)` of a fault-injected circuit. -/
def noisyDetObsReadout {D O : Type} [Fintype D] [Fintype O] (c : FlatCircuit Q)
    (δ : DetectorData c D O) (Λ : FaultModel c) (f : Λ.Mech → F2)
    (p : (toNoisyQICCircuit c Λ f).Index) : (D → F2) × (O → F2) :=
  (δ.det *ᵥ noisyReadout c Λ f p, δ.obs *ᵥ noisyReadout c Λ f p)

/-- Clean detector-observable probability distribution on input `ρ`. -/
noncomputable def cleanDetObsProb {D O : Type} [Fintype D] [Fintype O]
    [DecidableEq D] [DecidableEq O] (c : FlatCircuit Q) (δ : DetectorData c D O)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (x : (D → F2) × (O → F2)) : ℝ :=
  (toQICCircuit c).outcomeProb StabGate.ev (cleanDetObsReadout c δ) ρ x

/-- Mixed noisy detector-observable probability distribution averaged over a fault law
`ν : (Λ.Mech → F2) → ℝ`. -/
noncomputable def noisyDetObsProb {D O : Type} [Fintype D] [Fintype O]
    [DecidableEq D] [DecidableEq O] (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (ν : (Λ.Mech → F2) → ℝ) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (x : (D → F2) × (O → F2)) : ℝ :=
  ∑ f : Λ.Mech → F2,
    ν f * (toNoisyQICCircuit c Λ f).outcomeProb StabGate.ev (noisyDetObsReadout c δ Λ f) ρ x

/-- For any fixed fault configuration `f` and ANY input state `ρ`, the noisy detector-observable
probability at `(d, o)` equals the clean probability shifted by the DEM image of `f`. -/
theorem noisyDetObs_outcomeProb_eq {D O : Type} [Fintype D] [Fintype O]
    [DecidableEq D] [DecidableEq O] (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (f : Λ.Mech → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d : D → F2) (o : O → F2) :
    (toNoisyQICCircuit c Λ f).outcomeProb StabGate.ev (noisyDetObsReadout c δ Λ f) ρ (d, o) =
      cleanDetObsProb c δ ρ (d + (dem c δ Λ).H *ᵥ f, o + (dem c δ Λ).L *ᵥ f) := by
  let g : (Fin (numMeas c) → F2) → (D → F2) × (O → F2) := fun r => (δ.det *ᵥ r, δ.obs *ᵥ r)
  have hclean : cleanDetObsReadout c δ = g ∘ readout c := rfl
  have hnoisy : noisyDetObsReadout c δ Λ f = g ∘ noisyReadout c Λ f := rfl
  rw [hnoisy, outcomeProb_comp_of_bijective StabGate.ev (toNoisyQICCircuit c Λ f)
      (noisyReadout_bijective c Λ f) g ρ (d, o),
    cleanDetObsProb, hclean, outcomeProb_comp_of_bijective StabGate.ev (toQICCircuit c)
      (readout_bijective c) g ρ (d + (dem c δ Λ).H *ᵥ f, o + (dem c δ Λ).L *ᵥ f)]
  have hdem := dem_sound_comb c δ Λ (F2.support f)
  rw [F2.indicator_support] at hdem
  refine Finset.sum_bij (fun r _ => r + Λ.rShift (F2.support f)) ?_ ?_ ?_ ?_
  · intro r hr
    have hgr := (Finset.mem_filter.1 hr).2
    simp only [g, Prod.mk.injEq] at hgr
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [g, Matrix.mulVec_add, hgr.1, hgr.2, hdem.1, hdem.2]
  · intro r₁ _ r₂ _ h
    have h' := congrArg (· + Λ.rShift (F2.support f)) h
    simpa only [add_assoc, F2.vec_add_self, add_zero] using h'
  · intro r' hr'
    have hgr' := (Finset.mem_filter.1 hr').2
    simp only [g, Prod.mk.injEq] at hgr'
    refine ⟨r' + Λ.rShift (F2.support f), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simp only [g, Matrix.mulVec_add, hgr'.1, hgr'.2, hdem.1, hdem.2, add_assoc,
        F2.vec_add_self, add_zero]
    · simp only [add_assoc, F2.vec_add_self, add_zero]
  · intro r _
    exact toNoisyQICCircuit_outcomeProb_eq c Λ f ρ r

/-- **General DEM convolution law**: for ANY quantum state `ρ` and ANY fault distribution `ν`,
the noisy detector-observable distribution is the convolution of the clean distribution with the
DEM pushforward of `ν`. -/
theorem noisyDetObsProb_eq_conv {D O : Type} [Fintype D] [Fintype O]
    [DecidableEq D] [DecidableEq O] (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (ν : (Λ.Mech → F2) → ℝ) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d : D → F2) (o : O → F2) :
    noisyDetObsProb c δ Λ ν ρ (d, o) =
      ∑ f : Λ.Mech → F2,
        ν f * cleanDetObsProb c δ ρ (d + (dem c δ Λ).H *ᵥ f, o + (dem c δ Λ).L *ᵥ f) := by
  unfold noisyDetObsProb
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [noisyDetObs_outcomeProb_eq c δ Λ f ρ d o]

/-- **Distributional soundness of the Detector Error Model (`dem_sound_law`)**: whenever the clean
circuit has deterministic detector syndrome `d₀` and observable `o₀` on input state `ρ`, the noisy
detector-observable probability distribution under fault law `ν` equals the exact DEM pushforward
of `ν` shifted by `(d₀, o₀)`. -/
theorem dem_sound_law {D O : Type} [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (ν : (Λ.Mech → F2) → ℝ)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    (d : D → F2) (o : O → F2) :
    noisyDetObsProb c δ Λ ν ρ (d, o) =
      ∑ f ∈ Finset.univ.filter
        (fun f => (d₀ + (dem c δ Λ).H *ᵥ f, o₀ + (dem c δ Λ).L *ᵥ f) = (d, o)), ν f := by
  rw [noisyDetObsProb_eq_conv c δ Λ ν ρ d o]
  simp_rw [hdet, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  have hiff : ∀ {α : Type} (a b e : α → F2), a + e = b ↔ b + e = a := fun a b e =>
    ⟨fun h => by rw [← h, add_assoc, F2.vec_add_self, add_zero],
     fun h => by rw [← h, add_assoc, F2.vec_add_self, add_zero]⟩
  exact and_congr (hiff d d₀ _) (hiff o o₀ _)

/-! #### Back-propagated check operators and stabilizer sufficiency for `dem_sound_law` -/

/-- Exact back-propagated Pauli operator of a measurement parity mask `w : Fin (numMeas c) → F2`
at step `0`, obtained by pulling each measured Pauli operator in `w` back through all preceding
Clifford gates. -/
def backPropPauli : (c : FlatCircuit Q) → (Fin (numMeas c) → F2) → Pauli Q
  | [], _ => 1
  | .gate g :: c, w => g.toPauliAut⁻¹ (backPropPauli c w)
  | .mpp P :: c, w =>
      (if w (0 : Fin (numMeas c + 1)) = 1 then P else 1) *
        backPropPauli c (fun m : Fin (numMeas c) => w m.succ)

/-- A measurement parity mask `w` is a *commuting check* (valid detecting region) if every
measurement in `c` commutes with the back-propagated check operator immediately following it. -/
def IsCommutingCheck : (c : FlatCircuit Q) → (Fin (numMeas c) → F2) → Prop
  | [], _ => True
  | .gate _ :: c, w => IsCommutingCheck c w
  | .mpp P :: c, w =>
      Symp.form (backPropSymp c (fun m : Fin (numMeas c) => w m.succ)) P.toSymp = 0 ∧
        IsCommutingCheck c (fun m : Fin (numMeas c) => w m.succ)

private theorem cliffordPrefix_cons_succ (instr : CircuitInstr Q) (c : FlatCircuit Q) (t : ℕ) :
    cliffordPrefix (instr :: c) (t + 1) = cliffordPrefix c t * instr.toPauliAut := by
  simp [FlatCircuit.cliffordPrefix, List.take_succ_cons]

private theorem cliffordBetween_cons_succ (instr : CircuitInstr Q) (c : FlatCircuit Q)
    (t₁ t₂ : ℕ) :
    cliffordBetween (instr :: c) (t₁ + 1) (t₂ + 1) = cliffordBetween c t₁ t₂ := by
  simp [FlatCircuit.cliffordBetween, cliffordPrefix_cons_succ, mul_assoc]

/-- The symplectic vector of `backPropPauli c w` equals `backPropSymp c w`. -/
theorem toSymp_backPropPauli (c : FlatCircuit Q) (w : Fin (numMeas c) → F2) :
    (backPropPauli c w).toSymp = backPropSymp c w := by
  induction c with
  | nil =>
    change (1 : Pauli Q).toSymp = ∑ m : Fin 0, _
    simp
  | cons instr c ih =>
    cases instr with
    | gate g =>
      let w' : Fin (numMeas c) → F2 := w
      have ih' : (backPropPauli c w').toSymp = backPropSymp c w' := ih w'
      change (g.toPauliAut⁻¹ (backPropPauli c w')).toSymp =
        ∑ m : Fin (numMeas c),
          w' m • ((cliffordPrefix (CircuitInstr.gate g :: c) (measStep c m).succ.val)⁻¹
            (measPauli c m)).toSymp
      rw [PauliAut.toSymp_apply, ih', FlatCircuit.backPropSymp]
      change g.toPauliAut⁻¹.symplecticMatrix.mulVecLin _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul]
      change w' m • (g.toPauliAut⁻¹.symplecticMatrix *ᵥ
          ((cliffordPrefix c (measStep c m).val)⁻¹ (measPauli c m)).toSymp) = _
      rw [← PauliAut.toSymp_apply, ← PauliAut.mul_apply, ← _root_.mul_inv_rev,
        ← CircuitInstr.toPauliAut_gate g, ← cliffordPrefix_cons_succ]
      rfl
    | mpp P =>
      let w' : Fin (numMeas c + 1) → F2 := w
      have ih' := ih (fun m : Fin (numMeas c) => w' m.succ)
      change ((if w' 0 = 1 then P else 1) * backPropPauli c (fun m => w' m.succ)).toSymp =
        ∑ m : Fin (numMeas c + 1),
          w' m • ((cliffordPrefix (CircuitInstr.mpp P :: c)
            (measStep (CircuitInstr.mpp P :: c) m).val)⁻¹
            (measPauli (CircuitInstr.mpp P :: c) m)).toSymp
      rw [GenPauli.toSymp_mul, ih', Fin.sum_univ_succ, FlatCircuit.backPropSymp]
      congr 1
      rcases F2.eq_zero_or_eq_one (w' 0) with h0 | h1
      · simp [h0]
      · simp [h1]

/-- Inductive `IsCommutingCheck` is equivalent to the spacetime detecting-region commutation
condition `∀ m, Symp.form (backPropSympAt c (measStep c m).succ w) (measPauli c m).toSymp = 0`. -/
theorem isCommutingCheck_iff_backPropSympAt (c : FlatCircuit Q) (w : Fin (numMeas c) → F2) :
    IsCommutingCheck c w ↔
      ∀ m : Fin (numMeas c),
        Symp.form (backPropSympAt c (measStep c m).succ w) (measPauli c m).toSymp = 0 := by
  induction c with
  | nil =>
    simp [IsCommutingCheck]
  | cons instr c ih =>
    cases instr with
    | gate g =>
      let w' : Fin (numMeas c) → F2 := w
      change IsCommutingCheck c w' ↔
        ∀ m : Fin (numMeas c),
          Symp.form (backPropSympAt (CircuitInstr.gate g :: c) (measStep c m).succ.succ w')
            (measPauli c m).toSymp = 0
      rw [ih w']
      refine forall_congr' fun m => ?_
      have hbp : backPropSympAt (CircuitInstr.gate g :: c) (measStep c m).succ.succ w' =
          backPropSympAt c (measStep c m).succ w' := by
        change (∑ m' : Fin (numMeas c),
            if (measStep c m).val + 1 + 1 ≤ (measStep c m').val + 1 then
              w' m' • ((cliffordBetween (CircuitInstr.gate g :: c)
                ((measStep c m).val + 1 + 1) ((measStep c m').val + 1))⁻¹ (measPauli c m')).toSymp
            else 0) = _
        refine Finset.sum_congr rfl fun m' _ => ?_
        simp only [Nat.succ_le_succ_iff, cliffordBetween_cons_succ]
        rfl
      rw [hbp]
    | mpp P =>
      let w' : Fin (numMeas c + 1) → F2 := w
      change (Symp.form (backPropSymp c (fun m => w' m.succ)) P.toSymp = 0 ∧
          IsCommutingCheck c (fun m => w' m.succ)) ↔
        ∀ m : Fin (numMeas c + 1),
          Symp.form (backPropSympAt (CircuitInstr.mpp P :: c)
            (measStep (CircuitInstr.mpp P :: c) m).succ w')
            (measPauli (CircuitInstr.mpp P :: c) m).toSymp = 0
      rw [ih (fun m => w' m.succ)]
      have hbp0 : backPropSympAt (CircuitInstr.mpp P :: c)
          (measStep (CircuitInstr.mpp P :: c) (0 : Fin (numMeas c + 1))).succ w' =
          backPropSymp c (fun m => w' m.succ) := by
        change (∑ m : Fin (numMeas c + 1),
            if 1 ≤ (measStep (CircuitInstr.mpp P :: c) m).val then
              w' m • ((cliffordBetween (CircuitInstr.mpp P :: c) 1
                (measStep (CircuitInstr.mpp P :: c) m).val)⁻¹
                (measPauli (CircuitInstr.mpp P :: c) m)).toSymp
            else 0) = backPropSymp c (fun m => w' m.succ)
        rw [Fin.sum_univ_succ]
        simp only [FlatCircuit.measStep_cons_mpp_zero, Fin.val_zero,
          show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add,
          FlatCircuit.measStep_cons_mpp_succ, FlatCircuit.measPauli_cons_mpp_succ, Fin.val_succ,
          Nat.succ_le_succ_iff, Nat.zero_le, cliffordBetween_cons_succ,
          FlatCircuit.cliffordBetween_zero, FlatCircuit.backPropSymp]
      have hbpS : ∀ m : Fin (numMeas c),
          backPropSympAt (CircuitInstr.mpp P :: c)
            (measStep (CircuitInstr.mpp P :: c) m.succ).succ w' =
            backPropSympAt c (measStep c m).succ (fun m' => w' m'.succ) := by
        intro m
        change (∑ m' : Fin (numMeas c + 1),
            if (measStep c m).val + 1 + 1 ≤ (measStep (CircuitInstr.mpp P :: c) m').val then
              w' m' • ((cliffordBetween (CircuitInstr.mpp P :: c) ((measStep c m).val + 1 + 1)
                (measStep (CircuitInstr.mpp P :: c) m').val)⁻¹
                (measPauli (CircuitInstr.mpp P :: c) m')).toSymp
            else 0) = _
        rw [Fin.sum_univ_succ]
        simp only [FlatCircuit.measStep_cons_mpp_zero, Fin.val_zero,
          show ¬ ((measStep c m).val + 1 + 1 ≤ 0) by omega, ↓reduceIte, zero_add,
          FlatCircuit.measStep_cons_mpp_succ, FlatCircuit.measPauli_cons_mpp_succ, Fin.val_succ,
          Nat.succ_le_succ_iff, cliffordBetween_cons_succ]
        rfl
      constructor
      · rintro ⟨h0, hS⟩ m
        refine Fin.cases ?_ (fun m' => ?_) m
        · rw [hbp0, FlatCircuit.measPauli_cons_mpp_zero]
          exact h0
        · rw [hbpS m', FlatCircuit.measPauli_cons_mpp_succ]
          exact hS m'
      · intro h
        refine ⟨?_, fun m' => ?_⟩
        · simpa only [hbp0, FlatCircuit.measPauli_cons_mpp_zero] using h 0
        · simpa only [hbpS m', FlatCircuit.measPauli_cons_mpp_succ] using h m'.succ

/-- For a circuit whose measurements are all mutually commuting (such as repeated syndrome
measurement `repeatMeasCircuit M T` of stabilizer generators), every parity check is commuting. -/
theorem isCommutingCheck_of_pairwise_commute (c : FlatCircuit Q)
    (hcomm : ∀ m₁ m₂ : Fin (numMeas c),
      Symp.form ((cliffordBetween c (measStep c m₁).val (measStep c m₂).val)⁻¹
        (measPauli c m₂)).toSymp (measPauli c m₁).toSymp = 0)
    (w : Fin (numMeas c) → F2) : IsCommutingCheck c w := by
  rw [isCommutingCheck_iff_backPropSympAt]
  intro m₁
  rw [FlatCircuit.backPropSympAt, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m₂ _ => ?_
  split_ifs with hle
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hstep : cliffordBetween c ((measStep c m₁).val + 1) (measStep c m₂).val =
        cliffordBetween c (measStep c m₁).val (measStep c m₂).val := by
      have h1 : cliffordPrefix c ((measStep c m₁).val + 1) =
          cliffordPrefix c (measStep c m₁).val := by
        rw [FlatCircuit.cliffordPrefix_succ c (measStep c m₁).isLt, getElem_measStep c m₁,
          CircuitInstr.toPauliAut_mpp, one_mul]
      simp [FlatCircuit.cliffordBetween, h1]
    rw [Fin.val_succ, hstep, hcomm m₁ m₂, mul_zero]
  · simp

/-- Any pure-measurement circuit of mutually commuting Pauli operators has `IsCommutingCheck` for
every parity mask `w`. -/
theorem isCommutingCheck_map_mpp (l : List (Pauli Q))
    (hcomm : ∀ P ∈ l, ∀ P' ∈ l, Commute P P') (w : Fin (numMeas (l.map CircuitInstr.mpp)) → F2) :
    IsCommutingCheck (l.map CircuitInstr.mpp) w := by
  refine isCommutingCheck_of_pairwise_commute _ (fun m₁ m₂ => ?_) w
  simp only [FlatCircuit.cliffordBetween_map_mpp, inv_one, PauliAut.one_apply,
    FlatCircuit.measPauli_map_mpp]
  exact Pauli.commute_iff.1 (hcomm _ (List.getElem_mem _) _ (List.getElem_mem _))

/-- If every measured Pauli operator is Hermitian and `w` is a commuting check, then
`backPropPauli c w` is Hermitian. -/
theorem backPropPauli_isHermitian (c : FlatCircuit Q) (hc : MeasHermitian c)
    {w : Fin (numMeas c) → F2} (hw : IsCommutingCheck c w) :
    (backPropPauli c w).IsHermitian := by
  induction c with
  | nil => exact GenPauli.isHermitian_one
  | cons instr c ih =>
    cases instr with
    | gate g =>
      rw [backPropPauli, GenPauli.isHermitian_iff, ← map_inv,
        GenPauli.isHermitian_iff.1 (ih hc hw)]
    | mpp P =>
      rw [backPropPauli]
      have hQ : (backPropPauli c (fun m : Fin (numMeas c) => w m.succ)).IsHermitian :=
        ih hc.2 hw.2
      by_cases h0 : w (0 : Fin (numMeas c + 1)) = 1
      · simp only [h0, ↓reduceIte]
        have hcomm : Commute P (backPropPauli c (fun m : Fin (numMeas c) => w m.succ)) := by
          rw [Pauli.commute_iff, Symp.form_comm, toSymp_backPropPauli]
          exact hw.1
        exact hc.1.mul hQ hcomm
      · simp only [h0, ↓reduceIte, one_mul]
        exact hQ

/-- **Exact back-propagated eigenrelation**: for any Hermitian-measurement flat circuit `c` and any
commuting check `w`, right-multiplying `branchOp c r` by `toMatrix (backPropPauli c w)` pulls out
the exact parity eigenvalue `(-1)^(w ⬝ᵥ r)` for every measurement record `r`. -/
theorem branchOp_mul_toMatrix_backPropPauli (c : FlatCircuit Q) (hc : MeasHermitian c)
    {w : Fin (numMeas c) → F2} (hw : IsCommutingCheck c w) (r : Fin (numMeas c) → F2) :
    branchOp c r * Pauli.toMatrix (backPropPauli c w) =
      (-1 : ℂ) ^ (w ⬝ᵥ r).val • branchOp c r := by
  induction c with
  | nil =>
    have hdot : w ⬝ᵥ r = 0 := by
      change ∑ m : Fin 0, w m * r m = 0
      simp
    rw [hdot]
    simp [branchOp, backPropPauli]
  | cons instr c ih =>
    cases instr with
    | gate g =>
      rw [branchOp, backPropPauli, Matrix.mul_assoc, g.toMatrix_mul_toMatrix,
        ← CliffordGate.toPauliAut_apply, PauliAut.apply_inv_apply, ← Matrix.mul_assoc,
        ih hc hw r, Matrix.smul_mul]
      rfl
    | mpp P =>
      let w' : Fin (numMeas c) → F2 := fun m => w m.succ
      let r' : Fin (numMeas c) → F2 := fun m => r m.succ
      let z0 : Fin (numMeas c + 1) := 0
      have hcomm : Commute (backPropPauli c w') P := by
        rw [Pauli.commute_iff, toSymp_backPropPauli]
        exact hw.1
      have hmeasComm : Pauli.measProj P (r z0) * Pauli.toMatrix (backPropPauli c w') =
          Pauli.toMatrix (backPropPauli c w') * Pauli.measProj P (r z0) := by
        have h := measProj_mul_toMatrix P (backPropPauli c w') (r z0)
        rwa [Pauli.commute_iff.1 hcomm, add_zero] at h
      have hhead : Pauli.measProj P (r z0) * Pauli.toMatrix (if w z0 = 1 then P else 1) =
          (-1 : ℂ) ^ (w z0 * r z0).val • Pauli.measProj P (r z0) := by
        rcases F2.eq_zero_or_eq_one (w z0) with h0 | h1
        · simp [h0]
        · simp only [h1, ↓reduceIte, one_mul]
          exact measProj_mul_toMatrix_self hc.1 (r z0)
      have hdot : w ⬝ᵥ r = w z0 * r z0 + w' ⬝ᵥ r' := Fin.sum_univ_succ _
      calc branchOp (CircuitInstr.mpp P :: c) r *
              Pauli.toMatrix (backPropPauli (CircuitInstr.mpp P :: c) w)
          = branchOp c r' *
              (Pauli.measProj P (r z0) * Pauli.toMatrix (if w z0 = 1 then P else 1)) *
              Pauli.toMatrix (backPropPauli c w') := by
            simp only [branchOp, backPropPauli, map_mul, Matrix.mul_assoc, r', w', z0]
        _ = (-1 : ℂ) ^ (w z0 * r z0).val •
              (branchOp c r' *
                (Pauli.measProj P (r z0) * Pauli.toMatrix (backPropPauli c w'))) := by
            rw [hhead, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (-1 : ℂ) ^ (w z0 * r z0).val •
              ((branchOp c r' * Pauli.toMatrix (backPropPauli c w')) *
                Pauli.measProj P (r z0)) := by
            rw [hmeasComm, Matrix.mul_assoc]
        _ = (-1 : ℂ) ^ (w z0 * r z0).val •
              ((-1 : ℂ) ^ (w' ⬝ᵥ r').val • (branchOp c r' * Pauli.measProj P (r z0))) := by
            rw [ih hc.2 hw.2 r', Matrix.smul_mul]
        _ = (-1 : ℂ) ^ (w ⬝ᵥ r).val • branchOp (CircuitInstr.mpp P :: c) r := by
            rw [smul_smul, ← neg_one_pow_add_F2, ← hdot]
            rfl

private theorem exists_signed_backPropPauli_mem (c : FlatCircuit Q) (hc : MeasHermitian c)
    {S : StabCode Q} {w : Fin (numMeas c) → F2} (hw : IsCommutingCheck c w)
    (hdet : DeterministicCheck c S w) :
    ∃ b : F2, Pauli.signed b (backPropPauli c w) ∈ S := by
  obtain ⟨M, hM, hMsymp⟩ := hdet
  have hP := backPropPauli_isHermitian c hc hw
  have hM_herm := S.isHermitian hM
  have hsymp : M.toSymp = (backPropPauli c w).toSymp := by
    rw [hMsymp, toSymp_backPropPauli]
  have hP_eq := Pauli.isHermitian_iff_eq_herm.1 hP
  have hM_eq := Pauli.isHermitian_iff_eq_herm.1 hM_herm
  rw [hsymp] at hM_eq
  rcases hP_eq with h1 | h1 <;> rcases hM_eq with h2 | h2
  · exact ⟨0, by rw [Pauli.signed_zero, h1, ← h2]; exact hM⟩
  · exact ⟨1, by rw [Pauli.signed_one, h1, ← h2]; exact hM⟩
  · exact ⟨1, by rw [Pauli.signed_one, h1, neg_neg, ← h2]; exact hM⟩
  · exact ⟨0, by rw [Pauli.signed_zero, h1, ← h2]; exact hM⟩

/-- **Stabilizer-state determinism sufficiency theorem**: on any normalized code state
`ψ ∈ S.codeSpace` (`star ψ ⬝ᵥ ψ = 1`) of a stabilizer code `S`, if `δ` is state-deterministic
(`δ.IsStateDeterministic S`) and every detector and observable row is a commuting check, then the
clean detector-observable distribution of `c` on `ρ = vecMulVec ψ (star ψ)` is deterministic at a
unique reference pair `(d₀, o₀)`. -/
theorem cleanDetObsProb_deterministic_of_isStateDeterministic {D O : Type}
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (hc : MeasHermitian c) (δ : DetectorData c D O) (S : StabCode Q)
    (hdet : δ.IsStateDeterministic S)
    (hcommD : ∀ d : D, IsCommutingCheck c (δ.det.row d))
    (hcommO : ∀ o : O, IsCommutingCheck c (δ.obs.row o)) :
    ∃ (d₀ : D → F2) (o₀ : O → F2),
      ∀ {ψ : (Q → F2) → ℂ}, ψ ∈ S.codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ x, cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) x =
          if x = (d₀, o₀) then 1 else 0 := by
  have hd_ex : ∀ d : D, ∃ b : F2, Pauli.signed b (backPropPauli c (δ.det.row d)) ∈ S :=
    fun d => exists_signed_backPropPauli_mem c hc (hcommD d) (hdet.1 d)
  have ho_ex : ∀ o : O, ∃ b : F2, Pauli.signed b (backPropPauli c (δ.obs.row o)) ∈ S :=
    fun o => exists_signed_backPropPauli_mem c hc (hcommO o) (hdet.2 o)
  choose d₀ hd₀ using hd_ex
  choose o₀ ho₀ using ho_ex
  refine ⟨d₀, o₀, fun {ψ} hψ hnorm x => ?_⟩
  have hvanish : ∀ (w : Fin (numMeas c) → F2) (b : F2),
      IsCommutingCheck c w → Pauli.signed b (backPropPauli c w) ∈ S →
      ∀ r : Fin (numMeas c) → F2, w ⬝ᵥ r ≠ b → branchOp c r *ᵥ ψ = 0 := by
    intro w b hw hmem r hne
    have hfix : Pauli.toMatrix (Pauli.signed b (backPropPauli c w)) *ᵥ ψ = ψ := hψ _ hmem
    have heig : Pauli.toMatrix (backPropPauli c w) *ᵥ ψ = (-1 : ℂ) ^ b.val • ψ := by
      rw [toMatrix_signed_eq_smul, Matrix.smul_mulVec] at hfix
      have hmul := congrArg (fun v => (-1 : ℂ) ^ b.val • v) hfix
      simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using hmul
    have h1 : (branchOp c r * Pauli.toMatrix (backPropPauli c w)) *ᵥ ψ =
        (-1 : ℂ) ^ (w ⬝ᵥ r).val • (branchOp c r *ᵥ ψ) := by
      rw [branchOp_mul_toMatrix_backPropPauli c hc hw r, Matrix.smul_mulVec]
    have h2 : (branchOp c r * Pauli.toMatrix (backPropPauli c w)) *ᵥ ψ =
        (-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    have hsign : (-1 : ℂ) ^ (w ⬝ᵥ r).val = -((-1 : ℂ) ^ b.val) := by
      rcases F2.eq_zero_or_eq_one (w ⬝ᵥ r) with hwr | hwr <;>
        rcases F2.eq_zero_or_eq_one b with hb | hb <;>
        rw [hwr, hb] at hne ⊢
      · exact absurd rfl hne
      · norm_num [show (1 : F2).val = 1 from rfl]
      · norm_num [show (1 : F2).val = 1 from rfl]
      · exact absurd rfl hne
    have heq : (-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ) =
        -((-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ)) := by
      rw [← neg_smul, ← hsign, ← h1, h2]
    have hzero : (-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ) = 0 :=
      funext fun s => CharZero.eq_neg_self_iff.1 (congrFun heq s)
    have hpow_ne : (-1 : ℂ) ^ b.val ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (smul_eq_zero.1 hzero).resolve_left hpow_ne
  have hprob_zero : ∀ y : (D → F2) × (O → F2), y ≠ (d₀, o₀) →
      cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) y = 0 := by
    intro y hy
    rw [cleanDetObsProb, Circuit.outcomeProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := (Finset.mem_filter.1 hp).2
    rw [Circuit.prob, toQICCircuit_kraus_eq_branchOp c p]
    have hbranch_zero : branchOp c (readout c p) *ᵥ ψ = 0 := by
      by_cases hd_eq : δ.det *ᵥ readout c p = d₀
      · have ho_ne : δ.obs *ᵥ readout c p ≠ o₀ := fun ho_eq =>
          hy (hp'.symm.trans (Prod.ext hd_eq ho_eq))
        have ⟨o, ho⟩ : ∃ o : O, (δ.obs *ᵥ readout c p) o ≠ o₀ o := by
          by_contra hall
          push Not at hall
          exact ho_ne (funext hall)
        exact hvanish (δ.obs.row o) (o₀ o) (hcommO o) (ho₀ o) (readout c p) ho
      · have ⟨d, hd⟩ : ∃ d : D, (δ.det *ᵥ readout c p) d ≠ d₀ d := by
          by_contra hall
          push Not at hall
          exact hd_eq (funext hall)
        exact hvanish (δ.det.row d) (d₀ d) (hcommD d) (hd₀ d) (readout c p) hd
    have hvmv : Matrix.vecMulVec (0 : (Q → F2) → ℂ) (star ψ) = 0 := by
      ext i j; simp [Matrix.vecMulVec]
    rw [Matrix.mul_vecMulVec, hbranch_zero, hvmv, Matrix.zero_mul, Matrix.trace_zero,
      Complex.zero_re]
  by_cases hx : x = (d₀, o₀)
  · subst hx
    rw [ite_eq_left rfl]
    have hsum : ∑ y : (D → F2) × (O → F2),
        cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) y = 1 := by
      have htr := sum_outcomeProb_eq_trace StabGate.ev (toQICCircuit c)
        (toQICCircuit_forall_isTP c hc) (cleanDetObsReadout c δ) (Matrix.vecMulVec ψ (star ψ))
      rw [Matrix.trace_vecMulVec, dotProduct_comm, hnorm, Complex.one_re] at htr
      exact htr
    rw [Finset.sum_eq_single (d₀, o₀) (fun y _ hy => hprob_zero y hy)
      (fun h => absurd (Finset.mem_univ _) h)] at hsum
    exact hsum
  · rw [ite_eq_right hx]
    exact hprob_zero x hx

/-- **Detector determinism on code states**: if every detector of `δ` is a deterministic commuting
check for `S`, there is a reference syndrome `d₀` such that, on every code state of `S`, the clean
detector-observable distribution vanishes off the syndrome `d₀`, whatever the observables are. -/
theorem cleanDetObsProb_eq_zero_of_isDeterministic {D O : Type}
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (hc : MeasHermitian c) (δ : DetectorData c D O) (S : StabCode Q)
    (hdet : δ.IsDeterministic S)
    (hcommD : ∀ d : D, IsCommutingCheck c (δ.det.row d)) :
    ∃ d₀ : D → F2,
      ∀ {ψ : (Q → F2) → ℂ}, ψ ∈ S.codeSpace →
        ∀ (d : D → F2) (o : O → F2), d ≠ d₀ →
          cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) (d, o) = 0 := by
  have hd_ex : ∀ d : D, ∃ b : F2, Pauli.signed b (backPropPauli c (δ.det.row d)) ∈ S :=
    fun d => exists_signed_backPropPauli_mem c hc (hcommD d) (hdet d)
  choose d₀ hd₀ using hd_ex
  refine ⟨d₀, fun {ψ} hψ d o hne => ?_⟩
  have hvanish : ∀ (w : Fin (numMeas c) → F2) (b : F2),
      IsCommutingCheck c w → Pauli.signed b (backPropPauli c w) ∈ S →
      ∀ r : Fin (numMeas c) → F2, w ⬝ᵥ r ≠ b → branchOp c r *ᵥ ψ = 0 := by
    intro w b hw hmem r hne
    have hfix : Pauli.toMatrix (Pauli.signed b (backPropPauli c w)) *ᵥ ψ = ψ := hψ _ hmem
    have heig : Pauli.toMatrix (backPropPauli c w) *ᵥ ψ = (-1 : ℂ) ^ b.val • ψ := by
      rw [toMatrix_signed_eq_smul, Matrix.smul_mulVec] at hfix
      have hmul := congrArg (fun v => (-1 : ℂ) ^ b.val • v) hfix
      simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using hmul
    have h1 : (branchOp c r * Pauli.toMatrix (backPropPauli c w)) *ᵥ ψ =
        (-1 : ℂ) ^ (w ⬝ᵥ r).val • (branchOp c r *ᵥ ψ) := by
      rw [branchOp_mul_toMatrix_backPropPauli c hc hw r, Matrix.smul_mulVec]
    have h2 : (branchOp c r * Pauli.toMatrix (backPropPauli c w)) *ᵥ ψ =
        (-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    have hsign : (-1 : ℂ) ^ (w ⬝ᵥ r).val = -((-1 : ℂ) ^ b.val) := by
      rcases F2.eq_zero_or_eq_one (w ⬝ᵥ r) with hwr | hwr <;>
        rcases F2.eq_zero_or_eq_one b with hb | hb <;>
        rw [hwr, hb] at hne ⊢
      · exact absurd rfl hne
      · norm_num [show (1 : F2).val = 1 from rfl]
      · norm_num [show (1 : F2).val = 1 from rfl]
      · exact absurd rfl hne
    have heq : (-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ) =
        -((-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ)) := by
      rw [← neg_smul, ← hsign, ← h1, h2]
    have hzero : (-1 : ℂ) ^ b.val • (branchOp c r *ᵥ ψ) = 0 :=
      funext fun s => CharZero.eq_neg_self_iff.1 (congrFun heq s)
    have hpow_ne : (-1 : ℂ) ^ b.val ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (smul_eq_zero.1 hzero).resolve_left hpow_ne
  rw [cleanDetObsProb, Circuit.outcomeProb]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := (Finset.mem_filter.1 hp).2
  rw [Circuit.prob, toQICCircuit_kraus_eq_branchOp c p]
  have hbranch_zero : branchOp c (readout c p) *ᵥ ψ = 0 := by
    have hdr : δ.det *ᵥ readout c p = d := congrArg Prod.fst hp'
    have ⟨k, hk⟩ : ∃ k : D, (δ.det *ᵥ readout c p) k ≠ d₀ k := by
      by_contra hall
      push Not at hall
      exact hne (hdr.symm.trans (funext hall))
    exact hvanish (δ.det.row k) (d₀ k) (hcommD k) (hd₀ k) (readout c p) hk
  have hvmv : Matrix.vecMulVec (0 : (Q → F2) → ℂ) (star ψ) = 0 := by
    ext i j; simp [Matrix.vecMulVec]
  rw [Matrix.mul_vecMulVec, hbranch_zero, hvmv, Matrix.zero_mul, Matrix.trace_zero,
    Complex.zero_re]

/-- End-to-end `dem_sound_law` specialized directly to any normalized stabilizer code state
`ψ ∈ S.codeSpace` with `DetectorData.IsStateDeterministic` and commuting checks. -/
theorem dem_sound_law_of_isStateDeterministic {D O : Type}
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (hc : MeasHermitian c) (δ : DetectorData c D O) (Λ : FaultModel c)
    (S : StabCode Q) (hdet : δ.IsStateDeterministic S)
    (hcommD : ∀ d : D, IsCommutingCheck c (δ.det.row d))
    (hcommO : ∀ o : O, IsCommutingCheck c (δ.obs.row o)) :
    ∃ (d₀ : D → F2) (o₀ : O → F2),
      ∀ (ν : (Λ.Mech → F2) → ℝ) {ψ : (Q → F2) → ℂ},
        ψ ∈ S.codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ (d : D → F2) (o : O → F2),
          noisyDetObsProb c δ Λ ν (Matrix.vecMulVec ψ (star ψ)) (d, o) =
            ∑ f ∈ Finset.univ.filter
              (fun f => (d₀ + (dem c δ Λ).H *ᵥ f, o₀ + (dem c δ Λ).L *ᵥ f) = (d, o)), ν f := by
  obtain ⟨d₀, o₀, hclean⟩ :=
    cleanDetObsProb_deterministic_of_isStateDeterministic c hc δ S hdet hcommD hcommO
  exact ⟨d₀, o₀, fun ν {_} hψ hnorm d o =>
    dem_sound_law c δ Λ ν _ d₀ o₀ (hclean hψ hnorm) d o⟩

end FaultedFlatCircuit

end FlatCircuit

/-! ### Part 3: Neutral-Atom Global Rydberg Pulse Compilation on `QICLean.Circuit` -/

namespace FTQCLean.Semantics

/-- The 2-element (or singleton, on diagonals) `Finset` underlying an unordered pair `e : Sym2 Q`.
-/
def sym2ToFinset {Q : Type*} [DecidableEq Q] (e : Sym2 Q) : Finset Q :=
  Sym2.lift ⟨fun a b => ({a, b} : Finset Q), fun a b => Finset.pair_comm a b⟩ e

@[simp] theorem sym2ToFinset_mk {Q : Type*} [DecidableEq Q] (a b : Q) :
    sym2ToFinset s(a, b) = ({a, b} : Finset Q) := rfl

theorem mem_sym2ToFinset {Q : Type*} [DecidableEq Q] {e : Sym2 Q} {q : Q} :
    q ∈ sym2ToFinset e ↔ q ∈ e := by
  induction e using Sym2.ind with
  | _ a b => simp

theorem sym2ToFinset_injective {Q : Type*} [DecidableEq Q] :
    Function.Injective (sym2ToFinset (Q := Q)) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [sym2ToFinset_mk] at h
      have ha : a ∈ ({c, d} : Finset Q) := h ▸ Finset.mem_insert_self a {b}
      have hb : b ∈ ({c, d} : Finset Q) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have hc : c ∈ ({a, b} : Finset Q) := h.symm ▸ Finset.mem_insert_self c {d}
      have hd : d ∈ ({a, b} : Finset Q) :=
        h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
      rw [Sym2.eq_iff]
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl
        · rcases hd with rfl | rfl <;> simp
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hb with rfl | rfl
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases hc with rfl | rfl <;> simp

/-- The local controlled-`Z` matrix on any cell `D : Finset Q` of `QubitSystem Q`: diagonal with
phase `(-1)^(∏ v ∈ D, x v)`. On a 2-atom cell `{a, b}` (`a ≠ b`), this is the exact 2-qubit `CZ`
gate, independent of atom ordering. -/
def localCZMatrix {Q : Type} [DecidableEq Q] (D : Finset Q) :
    Matrix (RegionConfig (QubitSystem Q) D) (RegionConfig (QubitSystem Q) D) ℂ :=
  Matrix.diagonal fun x => (-1 : ℂ) ^ (∏ v : {v // v ∈ D}, (x v).val)

/-- The canonical 2-qubit `CZ` matrix on `F2 × F2`. -/
def twoQubitCZ : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.diagonal fun p => (-1 : ℂ) ^ (p.1.val * p.2.val)

theorem localCZMatrix_mem_unitaryGroup {Q : Type} [DecidableEq Q] (D : Finset Q) :
    localCZMatrix D ∈ Matrix.unitaryGroup (RegionConfig (QubitSystem Q) D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, localCZMatrix,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with x
  change star ((-1 : ℂ) ^ (∏ v : {v // v ∈ D}, (x v).val)) *
      (-1 : ℂ) ^ (∏ v : {v // v ∈ D}, (x v).val) = 1
  rw [star_pow, star_neg, star_one, ← mul_pow, neg_mul_neg, one_mul, one_pow]

/-- The local 2-qubit `CZ` gate on cell `D` as a `QICLean` `KrausGate`. -/
def localCZGate {Q : Type} [DecidableEq Q] (D : Finset Q) :
    KrausGate D (QubitSystem Q) (QubitSystem Q) :=
  KrausFamily.single (localCZMatrix D)

theorem localCZGate_isUnitary {Q : Type} [DecidableEq Q] (D : Finset Q) :
    (localCZGate D).IsUnitary :=
  KrausFamily.isUnitary_single (localCZMatrix_mem_unitaryGroup D)

/-- On any two distinct sites `{a} ∪ {b}`, `localCZGate` agrees with `KrausGate.ofMatrix` of
`twoQubitCZ` along `ManyBody.pairEquiv`. -/
theorem localCZGate_eq_ofMatrix_pairEquiv {Q : Type} [DecidableEq Q] {a b : Q} (hab : a ≠ b) :
    localCZGate ({a} ∪ {b}) =
      KrausGate.ofMatrix (ManyBody.pairEquiv (QubitSystem Q) hab) twoQubitCZ := by
  unfold localCZGate KrausGate.ofMatrix
  congr 1
  ext y x
  rw [localCZMatrix, Matrix.submatrix_apply, twoQubitCZ, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  have heq : y = x ↔ ManyBody.pairEquiv (QubitSystem Q) hab y =
      ManyBody.pairEquiv (QubitSystem Q) hab x :=
    (ManyBody.pairEquiv (QubitSystem Q) hab).injective.eq_iff.symm
  simp only [heq]
  split_ifs with h
  · have hprod : (∏ v : {v // v ∈ ({a} ∪ {b} : Finset Q)}, (y v).val) =
        (ManyBody.pairEquiv (QubitSystem Q) hab y).1.val *
          (ManyBody.pairEquiv (QubitSystem Q) hab y).2.val := by
      let e : {v // v ∈ ({a} ∪ {b} : Finset Q)} ≃ Bool :=
        { toFun := fun v => if v.val = a then false else true
          invFun := fun t => if t then ⟨b, by simp⟩ else ⟨a, by simp⟩
          left_inv := fun ⟨v, hv⟩ => by
            simp only [Finset.mem_union, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · simp
            · simp [hab.symm]
          right_inv := fun t => by cases t <;> simp [hab.symm] }
      rw [Fintype.prod_equiv e _ (fun t => (y (e.symm t)).val)
          (fun v => by rw [e.symm_apply_apply]),
        Fintype.prod_bool, mul_comm]
      rfl
    rw [hprod]
  · rfl

end FTQCLean.Semantics

namespace AtomArray.RydbergConfig

open FTQCLean.Semantics

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Compile a neutral-atom `RydbergConfig Q` into a parallel `QICLean` `QuantumCircuit.Layer`
whose cells are the disjoint 2-atom cells `{a, b}` of `cfg.pairs`, each carrying `localCZGate`,
and whose free (unpaired) sites carry the identity `KrausFamily.single 1`. -/
def toQICLayer (cfg : RydbergConfig Q) :
    Layer (Geometry.subsets Q) KrausGate (QubitSystem Q) (QubitSystem Q) where
  cells := cfg.pairs.image sym2ToFinset
  pairwiseDisjoint := by
    intro D₁ hD₁ D₂ hD₂ hne
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hD₁)
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hD₂)
    have hene : e₁ ≠ e₂ := fun h => hne (congrArg sym2ToFinset h)
    rw [Function.onFun, Geometry.subsets_cell, Geometry.subsets_cell, Finset.disjoint_left]
    intro q hq₁ hq₂
    exact cfg.disjoint_pairs e₁ he₁ e₂ he₂ hene q
      ⟨mem_sym2ToFinset.1 hq₁, mem_sym2ToFinset.1 hq₂⟩
  gate b := localCZGate b.val
  onsite _ := KrausFamily.single 1

/-- Every local gate and onsite family in `cfg.toQICLayer` is unitary. -/
theorem toQICLayer_forall_isUnitary (cfg : RydbergConfig Q) :
    cfg.toQICLayer.Forall KrausGate.ev KrausFamily.IsUnitary :=
  ⟨fun b => localCZGate_isUnitary b.val, fun _ => KrausFamily.isUnitary_single (one_mem _)⟩

/-- Every local gate and onsite family in `cfg.toQICLayer` is trace-preserving. -/
theorem toQICLayer_forall_isTP (cfg : RydbergConfig Q) :
    cfg.toQICLayer.Forall KrausGate.ev KrausFamily.IsTP :=
  cfg.toQICLayer_forall_isUnitary.mono fun _ h => h.isTP

instance instUniqueToQICLayerIndex (cfg : RydbergConfig Q) : Unique cfg.toQICLayer.Index where
  default := (fun _ => (), fun _ => ())
  uniq _ := Prod.ext (funext fun _ => rfl) (funext fun _ => rfl)

/-- **Exact compilation soundness of a global Rydberg CZ pulse**: the Kraus operator of
`cfg.toQICLayer` equals `cfg.toMatrix` identically. -/
theorem toQICLayer_kraus_eq_toMatrix (cfg : RydbergConfig Q) (i : cfg.toQICLayer.Index) :
    cfg.toQICLayer.kraus KrausGate.ev i = cfg.toMatrix := by
  ext y x
  rw [Layer.kraus_apply, cfg.toMatrix_eq_diagonal, Matrix.diagonal_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl]
    have hfree : (∏ s : cfg.toQICLayer.Free,
        (cfg.toQICLayer.onsite s).op (i.2 s) (y s) (y s)) = 1 :=
      Finset.prod_eq_one fun s _ => by simp [toQICLayer]
    rw [hfree, mul_one]
    have hcells : (∏ b : cfg.toQICLayer.cells,
        KrausGate.ev (cfg.toQICLayer.gate b) (i.1 b) (fun v => y v) (fun v => y v)) =
        ∏ D ∈ cfg.pairs.image sym2ToFinset,
          (-1 : ℂ) ^ (∏ v : {v // v ∈ D}, (y v.val).val) := by
      have hterm : ∀ b : cfg.toQICLayer.cells,
          KrausGate.ev (cfg.toQICLayer.gate b) (i.1 b) (fun v => y v) (fun v => y v) =
            (-1 : ℂ) ^ (∏ v : {v // v ∈ b.val}, (y v.val).val) := fun b => by
        simp [toQICLayer, localCZGate, localCZMatrix]
      simp_rw [hterm]
      exact Finset.prod_coe_sort cfg.toQICLayer.cells
        (fun D => (-1 : ℂ) ^ (∏ v : {v // v ∈ D}, (y v.val).val))
    rw [hcells, Finset.prod_image (fun e₁ _ e₂ _ h => sym2ToFinset_injective h)]
    refine Finset.prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := cfg.ne_of_mem_pairs he
      rw [czPhase_mk]
      congr 1
      let eqv : {v // v ∈ sym2ToFinset s(a, b)} ≃ Bool :=
        { toFun := fun v => if v.val = a then false else true
          invFun := fun t => if t then ⟨b, by simp⟩ else ⟨a, by simp⟩
          left_inv := fun ⟨v, hv⟩ => by
            simp only [sym2ToFinset_mk, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · simp
            · simp [hab.symm]
          right_inv := fun t => by cases t <;> simp [hab.symm] }
      rw [Fintype.prod_equiv eqv _ (fun t => (y (eqv.symm t).val).val)
          (fun v => by rw [eqv.symm_apply_apply]),
        Fintype.prod_bool, mul_comm]
      rfl
  · rw [ite_eq_right hyx]
    have ⟨q, hq⟩ : ∃ q : Q, y q ≠ x q := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    by_cases hmem : q ∈ cfg.toQICLayer.cells.biUnion (Geometry.subsets Q).cell
    · obtain ⟨D, hD, hqD⟩ := Finset.mem_biUnion.1 hmem
      refine mul_eq_zero_of_left ?_ _
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨D, hD⟩) ?_
      have hne : (fun v : {v // v ∈ D} => y v.val) ≠ (fun v : {v // v ∈ D} => x v.val) :=
        fun h => hq (congrFun h ⟨q, hqD⟩)
      simp [toQICLayer, localCZGate, localCZMatrix, Matrix.diagonal_apply_ne _ hne]
    · refine mul_eq_zero_of_right _ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨q, hmem⟩) ?_
      simp [toQICLayer, Matrix.one_apply_ne hq]

/-- Channel-level soundness of a compiled global Rydberg CZ pulse:
`(Circuit.ofLayer cfg.toQICLayer).map KrausGate.ev ρ = cfg.toMatrix * ρ * cfg.toMatrixᴴ`. -/
theorem ofLayer_toQICLayer_map_eq (cfg : RydbergConfig Q) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (Circuit.ofLayer cfg.toQICLayer).map KrausGate.ev ρ = cfg.toMatrix * ρ * cfg.toMatrixᴴ := by
  rw [Circuit.map_ofLayer, KrausFamily.map_apply]
  change ∑ i : cfg.toQICLayer.Index,
    cfg.toQICLayer.kraus KrausGate.ev i * ρ * (cfg.toQICLayer.kraus KrausGate.ev i)ᴴ = _
  rw [Fintype.sum_unique, cfg.toQICLayer_kraus_eq_toMatrix]

end AtomArray.RydbergConfig

/-! ### Part 4: 3-Level Atom-Loss System (`ManyBody.Qudits Q 3`) and No-Loss Sector Restriction -/

namespace FTQCLean.Semantics

/-- The 3-level neutral-atom site system (`0, 1` computational states, `2` lost atom). -/
abbrev LossSystem (Q : Type) : Q → Type := ManyBody.Qudits Q 3

/-- Computational basis embedding `F2 ↪ Fin 3` sending `0 ↦ 0` and `1 ↦ 1` (avoiding `2`). -/
def embedBit : F2 ↪ Fin 3 where
  toFun b := ⟨b.val, by have := b.val_lt; omega⟩
  inj' a b h := ZMod.val_injective 2 (by simpa using congrArg Fin.val h)

@[simp] theorem embedBit_zero : embedBit 0 = (0 : Fin 3) := rfl

@[simp] theorem embedBit_one : embedBit 1 = (1 : Fin 3) := rfl

theorem embedBit_ne_two (b : F2) : embedBit b ≠ (2 : Fin 3) := by
  intro h
  have hval : b.val = 2 := congrArg Fin.val h
  have hlt := b.val_lt
  omega

/-- Embedding of computational qubit configurations into 3-level atom configurations (the no-loss
subspace). -/
def embedConfig (Q : Type) : (Q → F2) ↪ Config (LossSystem Q) where
  toFun s q := embedBit (s q)
  inj' _ _ h := funext fun q => embedBit.injective (congrFun h q)

/-- The isometric embedding matrix `V : ℂ^(Q → F2) → ℂ^(Q → Fin 3)` onto the no-loss subspace. -/
def noLossEmbedMatrix (Q : Type) [Fintype Q] [DecidableEq Q] :
    Matrix (Config (LossSystem Q)) (Q → F2) ℂ :=
  Matrix.of fun y x => if y = embedConfig Q x then 1 else 0

/-- `noLossEmbedMatrix Q` is an isometry: `Vᴴ * V = 1`. -/
theorem noLossEmbedMatrix_conjTranspose_mul_self (Q : Type) [Fintype Q] [DecidableEq Q] :
    (noLossEmbedMatrix Q)ᴴ * noLossEmbedMatrix Q = 1 := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, noLossEmbedMatrix, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (embedConfig Q x₁)]
  · simp [(embedConfig Q).injective.eq_iff]
  · intro y _ hy
    simp [hy]
  · intro h
    exact absurd (Finset.mem_univ _) h

section LossOperators

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Orthogonal projection onto the lost-atom sector (`1 - V * Vᴴ`). -/
def lostSectorProj (Q : Type) [Fintype Q] [DecidableEq Q] :
    Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ :=
  1 - noLossEmbedMatrix Q * (noLossEmbedMatrix Q)ᴴ

/-- Zero-padded embedding `V * M * Vᴴ` of a 2-level operator `M` into the 3-level no-loss subspace.
-/
def embedMatrix3 (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ :=
  noLossEmbedMatrix Q * M * (noLossEmbedMatrix Q)ᴴ

/-- Lifting a 2-level operator `M` to the 3-level system: acts as `M` on the no-loss subspace and
as the identity `1` on any configuration containing a lost atom. -/
def liftMatrix3 (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ :=
  embedMatrix3 M + lostSectorProj Q

theorem embedMatrix3_mul_noLossEmbedMatrix (M : Matrix (Q → F2) (Q → F2) ℂ) :
    embedMatrix3 M * noLossEmbedMatrix Q = noLossEmbedMatrix Q * M := by
  rw [embedMatrix3, Matrix.mul_assoc, Matrix.mul_assoc,
    noLossEmbedMatrix_conjTranspose_mul_self, Matrix.mul_one]

theorem lostSectorProj_mul_noLossEmbedMatrix :
    lostSectorProj Q * noLossEmbedMatrix Q = 0 := by
  rw [lostSectorProj, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    noLossEmbedMatrix_conjTranspose_mul_self, Matrix.mul_one, sub_self]

theorem noLossEmbedMatrix_conjTranspose_mul_lostSectorProj :
    (noLossEmbedMatrix Q)ᴴ * lostSectorProj Q = 0 := by
  rw [lostSectorProj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
    noLossEmbedMatrix_conjTranspose_mul_self, Matrix.one_mul, sub_self]

theorem lostSectorProj_conjTranspose : (lostSectorProj Q)ᴴ = lostSectorProj Q := by
  simp [lostSectorProj]

theorem lostSectorProj_mul_self : lostSectorProj Q * lostSectorProj Q = lostSectorProj Q := by
  calc lostSectorProj Q * lostSectorProj Q
      = lostSectorProj Q * 1 -
          lostSectorProj Q * noLossEmbedMatrix Q * (noLossEmbedMatrix Q)ᴴ := by
        rw [lostSectorProj, Matrix.mul_sub, Matrix.mul_assoc]
    _ = lostSectorProj Q := by
        rw [Matrix.mul_one, lostSectorProj_mul_noLossEmbedMatrix, Matrix.zero_mul, sub_zero]

theorem embedMatrix3_conjTranspose (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (embedMatrix3 M)ᴴ = embedMatrix3 Mᴴ := by
  simp [embedMatrix3, Matrix.mul_assoc]

theorem embedMatrix3_mul (M₁ M₂ : Matrix (Q → F2) (Q → F2) ℂ) :
    embedMatrix3 M₁ * embedMatrix3 M₂ = embedMatrix3 (M₁ * M₂) := by
  calc embedMatrix3 M₁ * embedMatrix3 M₂
      = noLossEmbedMatrix Q * M₁ * ((noLossEmbedMatrix Q)ᴴ * noLossEmbedMatrix Q) * M₂ *
          (noLossEmbedMatrix Q)ᴴ := by simp only [embedMatrix3, Matrix.mul_assoc]
    _ = embedMatrix3 (M₁ * M₂) := by
        rw [noLossEmbedMatrix_conjTranspose_mul_self, Matrix.mul_one]
        simp only [embedMatrix3, Matrix.mul_assoc]

theorem embedMatrix3_add (M₁ M₂ : Matrix (Q → F2) (Q → F2) ℂ) :
    embedMatrix3 (M₁ + M₂) = embedMatrix3 M₁ + embedMatrix3 M₂ := by
  simp [embedMatrix3, Matrix.mul_add, Matrix.add_mul]

theorem embedMatrix3_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix (Q → F2) (Q → F2) ℂ) :
    embedMatrix3 (∑ i ∈ s, f i) = ∑ i ∈ s, embedMatrix3 (f i) := by
  simp [embedMatrix3, Matrix.mul_sum, Matrix.sum_mul]

theorem embedMatrix3_mul_lostSectorProj (M : Matrix (Q → F2) (Q → F2) ℂ) :
    embedMatrix3 M * lostSectorProj Q = 0 := by
  rw [embedMatrix3, Matrix.mul_assoc, noLossEmbedMatrix_conjTranspose_mul_lostSectorProj,
    Matrix.mul_zero]

theorem lostSectorProj_mul_embedMatrix3 (M : Matrix (Q → F2) (Q → F2) ℂ) :
    lostSectorProj Q * embedMatrix3 M = 0 := by
  rw [embedMatrix3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, lostSectorProj_mul_noLossEmbedMatrix,
    Matrix.zero_mul, Matrix.zero_mul]

theorem liftMatrix3_mul_noLossEmbedMatrix (M : Matrix (Q → F2) (Q → F2) ℂ) :
    liftMatrix3 M * noLossEmbedMatrix Q = noLossEmbedMatrix Q * M := by
  rw [liftMatrix3, Matrix.add_mul, embedMatrix3_mul_noLossEmbedMatrix,
    lostSectorProj_mul_noLossEmbedMatrix, add_zero]

theorem liftMatrix3_one : liftMatrix3 (1 : Matrix (Q → F2) (Q → F2) ℂ) = 1 := by
  simp [liftMatrix3, embedMatrix3, lostSectorProj]

theorem liftMatrix3_conjTranspose (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (liftMatrix3 M)ᴴ = liftMatrix3 Mᴴ := by
  rw [liftMatrix3, Matrix.conjTranspose_add, embedMatrix3_conjTranspose,
    lostSectorProj_conjTranspose, liftMatrix3]

theorem liftMatrix3_mul (M₁ M₂ : Matrix (Q → F2) (Q → F2) ℂ) :
    liftMatrix3 M₁ * liftMatrix3 M₂ = liftMatrix3 (M₁ * M₂) := by
  rw [liftMatrix3, liftMatrix3, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    embedMatrix3_mul, embedMatrix3_mul_lostSectorProj, lostSectorProj_mul_embedMatrix3,
    lostSectorProj_mul_self, add_zero, zero_add, liftMatrix3]

theorem liftMatrix3_mem_unitaryGroup {U : Matrix (Q → F2) (Q → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Q → F2) ℂ) :
    liftMatrix3 U ∈ Matrix.unitaryGroup (Config (LossSystem Q)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, liftMatrix3_conjTranspose,
    liftMatrix3_mul, ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU,
    liftMatrix3_one]

/-- On any configuration `y` containing a lost atom (`∃ q, y q = 2`), `liftMatrix3 M` acts as the
identity matrix. -/
theorem liftMatrix3_apply_of_lost (M : Matrix (Q → F2) (Q → F2) ℂ)
    {y : Config (LossSystem Q)} (hy : ∃ q, y q = 2) (z : Config (LossSystem Q)) :
    liftMatrix3 M y z = if y = z then 1 else 0 := by
  have hnot : ∀ x : Q → F2, y ≠ embedConfig Q x := by
    obtain ⟨q, hq⟩ := hy
    intro x heq
    have hq' := congrFun heq q
    rw [hq] at hq'
    exact embedBit_ne_two (x q) hq'.symm
  have hrow : ∀ x : Q → F2, noLossEmbedMatrix Q y x = 0 := fun x => by
    simp [noLossEmbedMatrix, hnot x]
  have hembed : ∀ A : Matrix (Q → F2) (Config (LossSystem Q)) ℂ,
      (noLossEmbedMatrix Q * A) y z = 0 := fun A => by
    simp [Matrix.mul_apply, hrow]
  simp only [liftMatrix3, embedMatrix3, lostSectorProj, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_assoc, hembed, zero_add, sub_zero, Matrix.one_apply]

/-- Loss-resolving Pauli measurement Kraus operators on the 3-level system (`Option F2`):
`some b` applies `embedMatrix3 (Pauli.measProj P b)` on the no-loss subspace and `none` projects
onto the lost-atom subspace `1 - V * Vᴴ`. -/
noncomputable def measProj3 (P : Pauli Q) :
    Option F2 → Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ
  | some b => embedMatrix3 (Pauli.measProj P b)
  | none => lostSectorProj Q

@[simp] theorem measProj3_some_mul_noLossEmbedMatrix (P : Pauli Q) (b : F2) :
    measProj3 P (some b) * noLossEmbedMatrix Q = noLossEmbedMatrix Q * Pauli.measProj P b :=
  embedMatrix3_mul_noLossEmbedMatrix (Pauli.measProj P b)

@[simp] theorem measProj3_none_mul_noLossEmbedMatrix (P : Pauli Q) :
    measProj3 P none * noLossEmbedMatrix Q = 0 :=
  lostSectorProj_mul_noLossEmbedMatrix

/-- The loss-resolving Pauli measurement Kraus operators `measProj3 P` are trace-preserving on
`LossSystem Q` whenever `P` is Hermitian. -/
theorem measProj3_sum_eq_one {P : Pauli Q} (hP : P.IsHermitian) :
    ∑ o : Option F2, (measProj3 P o)ᴴ * measProj3 P o = 1 := by
  rw [Fintype.sum_option]
  simp only [measProj3, lostSectorProj_conjTranspose, lostSectorProj_mul_self,
    embedMatrix3_conjTranspose, embedMatrix3_mul, ← embedMatrix3_sum, measProj_sum_eq_one hP]
  simp [embedMatrix3, lostSectorProj]

end LossOperators

/-- 3-level atom-loss stabilizer gate family on `LossSystem Q`: Clifford unitaries (acting as
identity on lost atoms, outcome `Unit`) and loss-resolving Pauli measurements (outcome
`Option F2`), acting on any full cell `D` covering all sites `Q`. -/
inductive StabGate3 (Q : Type) : Finset Q → (Q → Type) → (Q → Type) → Type 1
  /-- A Clifford gate lifted to `LossSystem Q` (identity on lost atoms). -/
  | cliff (g : CliffordGate Q) (D : Finset Q) (hD : ∀ q : Q, q ∈ D) :
      StabGate3 Q D (LossSystem Q) (LossSystem Q)
  /-- A loss-resolving Pauli product measurement of `P` on `LossSystem Q`. -/
  | mpp (P : Pauli Q) (D : Finset Q) (hD : ∀ q : Q, q ∈ D) :
      StabGate3 Q D (LossSystem Q) (LossSystem Q)

instance instGateFamilyStabGate3 {Q : Type} : GateFamily (S := Q) (StabGate3 Q) where
  Outcome
    | .cliff _ _ _ => Unit
    | .mpp _ _ _ => Option F2
  fintype
    | .cliff _ _ _ => inferInstanceAs (Fintype Unit)
    | .mpp _ _ _ => inferInstanceAs (Fintype (Option F2))

namespace StabGate3

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Convenience constructor for a lifted Clifford gate on `Finset.univ`. -/
abbrev mkCliff (g : CliffordGate Q) :
    StabGate3 Q Finset.univ (LossSystem Q) (LossSystem Q) :=
  StabGate3.cliff g Finset.univ Finset.mem_univ

/-- Convenience constructor for a loss-resolving Pauli measurement on `Finset.univ`. -/
abbrev mkMpp (P : Pauli Q) :
    StabGate3 Q Finset.univ (LossSystem Q) (LossSystem Q) :=
  StabGate3.mpp P Finset.univ Finset.mem_univ

/-- Matrix interpretation of `StabGate3` on `LossSystem Q`. -/
noncomputable def ev : Interpretation (S := Q) (StabGate3 Q) :=
  fun {_ _ _} _ _ _ _ g =>
    match g with
    | .cliff c _ hD => fun _ =>
        (liftMatrix3 c.toMatrix).submatrix (fullConfigEquiv hD (LossSystem Q))
          (fullConfigEquiv hD (LossSystem Q))
    | .mpp P _ hD => fun o =>
        (measProj3 P o).submatrix (fullConfigEquiv hD (LossSystem Q))
          (fullConfigEquiv hD (LossSystem Q))

/-- The `KrausFamily` of a `StabGate3` gate under `StabGate3.ev`. -/
noncomputable def krausFamily {D : Finset Q} {X Y : Q → Type}
    [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
    (g : StabGate3 Q D X Y) : KrausFamily (RegionConfig X D) (RegionConfig Y D) :=
  ⟨GateFamily.Outcome g, StabGate3.ev g⟩

theorem isUnitary_cliff (g : CliffordGate Q) {D : Finset Q} (hD : ∀ q : Q, q ∈ D) :
    (krausFamily (StabGate3.cliff g D hD)).IsUnitary :=
  (KrausFamily.isUnitary_single (liftMatrix3_mem_unitaryGroup g.toMatrix_mem_unitaryGroup)).reindex
    (fullConfigEquiv hD (LossSystem Q)) (fullConfigEquiv hD (LossSystem Q))

theorem isTP_cliff (g : CliffordGate Q) {D : Finset Q} (hD : ∀ q : Q, q ∈ D) :
    (krausFamily (StabGate3.cliff g D hD)).IsTP :=
  (isUnitary_cliff g hD).isTP

theorem isTP_mpp {P : Pauli Q} (hP : P.IsHermitian) {D : Finset Q} (hD : ∀ q : Q, q ∈ D) :
    (krausFamily (StabGate3.mpp P D hD)).IsTP := by
  let K : KrausFamily (Config (LossSystem Q)) (Config (LossSystem Q)) :=
    ⟨Option F2, measProj3 P⟩
  have hK : K.IsTP := measProj3_sum_eq_one hP
  exact hK.reindex (fullConfigEquiv hD (LossSystem Q)) (fullConfigEquiv hD (LossSystem Q))

/-- Single-gate 3-level Clifford layer. -/
def cliffLayer (g : CliffordGate Q) :
    Layer (Geometry.subsets Q) (StabGate3 Q) (LossSystem Q) (LossSystem Q) :=
  Layer.single (Finset.univ : Finset Q) (mkCliff g)

/-- Single-gate 3-level loss-resolving Pauli measurement layer. -/
def mppLayer (P : Pauli Q) :
    Layer (Geometry.subsets Q) (StabGate3 Q) (LossSystem Q) (LossSystem Q) :=
  Layer.single (Finset.univ : Finset Q) (mkMpp P)

/-- Outcome `Option F2` recorded by an index of `StabGate3.mppLayer P`. -/
def mppOutcome (P : Pauli Q) (i : (mppLayer P).Index) : Option F2 :=
  i.1 ⟨Finset.univ, Finset.mem_singleton_self _⟩

instance instUniqueCliffLayerIndex (g : CliffordGate Q) : Unique (cliffLayer g).Index where
  default :=
    (fun x => by
      rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      exact (),
     fun s => False.elim (s.property (by simp [cliffLayer, Layer.single])))
  uniq i := by
    refine Prod.ext (funext fun x => ?_) (funext fun s => ?_)
    · rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      rfl
    · exact False.elim (s.property (by simp [cliffLayer, Layer.single]))

/-- Bijection between layer indices of `StabGate3.mppLayer P` and outcomes `Option F2`. -/
def mppLayerIndexEquiv (P : Pauli Q) : (mppLayer P).Index ≃ Option F2 where
  toFun := mppOutcome P
  invFun o :=
    (fun x => by
      rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      exact o,
     fun s => False.elim (s.property (by simp [mppLayer, Layer.single])))
  left_inv i := by
    refine Prod.ext (funext fun x => ?_) (funext fun s => ?_)
    · rcases x with ⟨D, hD⟩
      obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
      rfl
    · exact False.elim (s.property (by simp [mppLayer, Layer.single]))
  right_inv _ := rfl

@[simp] theorem mppLayerIndexEquiv_apply (P : Pauli Q) (i : (mppLayer P).Index) :
    mppLayerIndexEquiv P i = mppOutcome P i := rfl

@[simp] theorem mppOutcome_symm (P : Pauli Q) (o : Option F2) :
    mppOutcome P ((mppLayerIndexEquiv P).symm o) = o :=
  (mppLayerIndexEquiv P).apply_symm_apply o

@[simp] theorem kraus_cliffLayer (g : CliffordGate Q) (i : (cliffLayer g).Index) :
    (cliffLayer g).kraus ev i = liftMatrix3 g.toMatrix :=
  (Layer.kraus_single (Γ := Geometry.subsets Q) ev (Finset.univ : Finset Q) (mkCliff g) i).trans
    (place_full_submatrix (LossSystem Q) Finset.mem_univ (liftMatrix3 g.toMatrix))

@[simp] theorem kraus_mppLayer (P : Pauli Q) (i : (mppLayer P).Index) :
    (mppLayer P).kraus ev i = measProj3 P (mppOutcome P i) :=
  (Layer.kraus_single (Γ := Geometry.subsets Q) ev (Finset.univ : Finset Q) (mkMpp P) i).trans
    (place_full_submatrix (LossSystem Q) Finset.mem_univ (measProj3 P (mppOutcome P i)))

theorem forall_isTP_cliffLayer (g : CliffordGate Q) :
    (cliffLayer g).Forall ev KrausFamily.IsTP := by
  refine ⟨fun b => ?_, fun s => False.elim (s.property (by simp [cliffLayer, Layer.single]))⟩
  rcases b with ⟨D, hD⟩
  obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
  exact isTP_cliff g Finset.mem_univ

theorem forall_isTP_mppLayer {P : Pauli Q} (hP : P.IsHermitian) :
    (mppLayer P).Forall ev KrausFamily.IsTP := by
  refine ⟨fun b => ?_, fun s => False.elim (s.property (by simp [mppLayer, Layer.single]))⟩
  rcases b with ⟨D, hD⟩
  obtain rfl : D = Finset.univ := Finset.mem_singleton.1 hD
  exact isTP_mpp hP Finset.mem_univ

end StabGate3

end FTQCLean.Semantics

namespace FlatCircuit

open FTQCLean.Semantics

section AtomLossCircuit

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Compile a flat stabilizer circuit `c` into the 3-level atom-loss system `LossSystem Q`. -/
def toQICCircuit3 :
    FlatCircuit Q →
      Circuit (Geometry.subsets Q) (StabGate3 Q) (LossSystem Q) (LossSystem Q)
  | [] => Circuit.done (LossSystem Q)
  | .gate g :: c => Circuit.step (StabGate3.cliffLayer g) fun _ => toQICCircuit3 c
  | .mpp P :: c => Circuit.step (StabGate3.mppLayer P) fun _ => toQICCircuit3 c

theorem toQICCircuit3_forall_isTP (c : FlatCircuit Q) (hc : MeasHermitian c) :
    (toQICCircuit3 c).Forall StabGate3.ev KrausFamily.IsTP := by
  induction c with
  | nil => trivial
  | cons instr c ih =>
    cases instr with
    | gate g => exact ⟨StabGate3.forall_isTP_cliffLayer g, fun _ => ih hc⟩
    | mpp P => exact ⟨StabGate3.forall_isTP_mppLayer hc.1, fun _ => ih hc.2⟩

theorem toQICCircuit3_isKrausCPTP (c : FlatCircuit Q) (hc : MeasHermitian c) :
    IsKrausCPTP ((toQICCircuit3 c).map StabGate3.ev) :=
  Circuit.isKrausCPTP_map StabGate3.ev (toQICCircuit3 c) (toQICCircuit3_forall_isTP c hc)

/-- Loss-resolving measurement readout `(toQICCircuit3 c).Index → (Fin (numMeas c) → Option F2)`. -/
def readout3 : (c : FlatCircuit Q) → (toQICCircuit3 c).Index → (Fin (numMeas c) → Option F2)
  | [], _ => Fin.elim0
  | .gate _ :: c, p => readout3 c p.2
  | .mpp P :: c, p => Fin.cases (StabGate3.mppOutcome P p.1) (readout3 c p.2)

/-- Explicit bijection between branches of `toQICCircuit3 c` and `Fin (numMeas c) → Option F2`. -/
def readout3Equiv :
    (c : FlatCircuit Q) → (toQICCircuit3 c).Index ≃ (Fin (numMeas c) → Option F2)
  | [] =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ()
      left_inv := fun _ => rfl
      right_inv := fun r => funext fun m => Fin.elim0 m }
  | .gate _ :: c =>
    { toFun := fun p => readout3Equiv c p.2
      invFun := fun r => ⟨default, (readout3Equiv c).symm r⟩
      left_inv := fun ⟨i, q⟩ => by
        have hi : i = default := Subsingleton.elim i default
        subst hi
        exact Sigma.ext rfl (heq_of_eq ((readout3Equiv c).left_inv q))
      right_inv := fun r => (readout3Equiv c).right_inv r }
  | .mpp P :: c =>
    { toFun := fun p => Fin.cases (StabGate3.mppOutcome P p.1) (readout3Equiv c p.2)
      invFun := fun r =>
        ⟨(StabGate3.mppLayerIndexEquiv P).symm (r (0 : Fin (numMeas c + 1))),
          (readout3Equiv c).symm (fun m : Fin (numMeas c) => r m.succ)⟩
      left_inv := fun ⟨i, q⟩ => by
        have hi : (StabGate3.mppLayerIndexEquiv P).symm (StabGate3.mppOutcome P i) = i :=
          (StabGate3.mppLayerIndexEquiv P).symm_apply_apply i
        refine Sigma.ext hi (heq_of_eq ?_)
        simp
      right_inv := fun r => by
        funext m
        refine Fin.cases ?_ (fun m' => ?_) m
        · simp
        · simp }

theorem readout3Equiv_apply (c : FlatCircuit Q) (p : (toQICCircuit3 c).Index) :
    readout3Equiv c p = readout3 c p := by
  induction c with
  | nil => rfl
  | cons instr c ih =>
    cases instr with
    | gate _ => exact ih p.2
    | mpp P =>
      funext m
      refine Fin.cases rfl (fun m' => ?_) m
      exact congrFun (ih p.2) m'

theorem readout3_bijective (c : FlatCircuit Q) : Function.Bijective (readout3 c) := by
  have heq : readout3 c = readout3Equiv c := funext fun p => (readout3Equiv_apply c p).symm
  rw [heq]
  exact (readout3Equiv c).bijective

/-- On any no-loss branch (`readout3 c p = Option.some ∘ r`), the 3-level Kraus operator intertwines
with `noLossEmbedMatrix Q` to yield the 2-level branch operator `branchOp c r`. -/
theorem toQICCircuit3_kraus_mul_noLossEmbedMatrix_some (c : FlatCircuit Q)
    (p : (toQICCircuit3 c).Index) {r : Fin (numMeas c) → F2}
    (hp : readout3 c p = Option.some ∘ r) :
    (toQICCircuit3 c).kraus StabGate3.ev p * noLossEmbedMatrix Q =
      noLossEmbedMatrix Q * branchOp c r := by
  induction c with
  | nil =>
    change (1 : Matrix (Config (LossSystem Q)) (Config (LossSystem Q)) ℂ) *
        noLossEmbedMatrix Q =
      noLossEmbedMatrix Q * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  | cons instr c ih =>
    cases instr with
    | gate g =>
      rcases p with ⟨i, q⟩
      change (toQICCircuit3 c).kraus StabGate3.ev q *
          (StabGate3.cliffLayer g).kraus StabGate3.ev i * noLossEmbedMatrix Q =
        noLossEmbedMatrix Q * (branchOp c r * g.toMatrix)
      rw [StabGate3.kraus_cliffLayer, Matrix.mul_assoc, liftMatrix3_mul_noLossEmbedMatrix,
        ← Matrix.mul_assoc, ih q hp, Matrix.mul_assoc]
    | mpp P =>
      rcases p with ⟨i, q⟩
      have h0 : StabGate3.mppOutcome P i = some (r (0 : Fin (numMeas c + 1))) :=
        congrFun hp (0 : Fin (numMeas c + 1))
      have hsucc : readout3 c q = Option.some ∘ (fun m : Fin (numMeas c) => r m.succ) :=
        funext fun m => congrFun hp m.succ
      change (toQICCircuit3 c).kraus StabGate3.ev q *
          (StabGate3.mppLayer P).kraus StabGate3.ev i * noLossEmbedMatrix Q =
        noLossEmbedMatrix Q *
          (branchOp c (fun m : Fin (numMeas c) => r m.succ) *
            Pauli.measProj P (r (0 : Fin (numMeas c + 1))))
      rw [StabGate3.kraus_mppLayer, h0, Matrix.mul_assoc, measProj3_some_mul_noLossEmbedMatrix,
        ← Matrix.mul_assoc, ih q hsucc, Matrix.mul_assoc]

/-- On any branch reporting at least one loss (`∃ m, readout3 c p m = none`), the 3-level Kraus
operator annihilates the no-loss embedding `noLossEmbedMatrix Q`. -/
theorem toQICCircuit3_kraus_mul_noLossEmbedMatrix_loss (c : FlatCircuit Q)
    (p : (toQICCircuit3 c).Index) (hloss : ∃ m : Fin (numMeas c), readout3 c p m = none) :
    (toQICCircuit3 c).kraus StabGate3.ev p * noLossEmbedMatrix Q = 0 := by
  induction c with
  | nil =>
    obtain ⟨m, _⟩ := hloss
    exact Fin.elim0 m
  | cons instr c ih =>
    cases instr with
    | gate g =>
      rcases p with ⟨i, q⟩
      change (toQICCircuit3 c).kraus StabGate3.ev q *
          (StabGate3.cliffLayer g).kraus StabGate3.ev i * noLossEmbedMatrix Q = 0
      rw [StabGate3.kraus_cliffLayer, Matrix.mul_assoc, liftMatrix3_mul_noLossEmbedMatrix,
        ← Matrix.mul_assoc, ih q hloss, Matrix.zero_mul]
    | mpp P =>
      rcases p with ⟨i, q⟩
      change (toQICCircuit3 c).kraus StabGate3.ev q *
          (StabGate3.mppLayer P).kraus StabGate3.ev i * noLossEmbedMatrix Q = 0
      rw [StabGate3.kraus_mppLayer, Matrix.mul_assoc]
      cases h0 : StabGate3.mppOutcome P i with
      | none =>
        rw [measProj3_none_mul_noLossEmbedMatrix, Matrix.mul_zero]
      | some b =>
        obtain ⟨m, hm⟩ := hloss
        have hloss' : ∃ m' : Fin (numMeas c), readout3 c q m' = none := by
          refine Fin.cases (fun h => ?_) (fun m' h => ⟨m', h⟩) m hm
          change StabGate3.mppOutcome P i = none at h
          rw [h0] at h
          exact absurd h (by simp)
        rw [measProj3_some_mul_noLossEmbedMatrix, ← Matrix.mul_assoc, ih q hloss', Matrix.zero_mul]

/-- **No-Loss Sector Restriction Lemma (loss probability = 0)**: on any state `embedMatrix3 ρ =
V * ρ * Vᴴ` supported in the no-loss subspace, every measurement record reporting a lost atom
(`none`) occurs with probability `0`. -/
theorem toQICCircuit3_outcomeProb_eq_zero_of_loss (c : FlatCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) {r₃ : Fin (numMeas c) → Option F2}
    (hloss : ∃ m : Fin (numMeas c), r₃ m = none) :
    (toQICCircuit3 c).outcomeProb StabGate3.ev (readout3 c) (embedMatrix3 ρ) r₃ = 0 := by
  rw [Circuit.outcomeProb]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hrp : readout3 c p = r₃ := (Finset.mem_filter.1 hp).2
  have hzero : (toQICCircuit3 c).kraus StabGate3.ev p * noLossEmbedMatrix Q = 0 :=
    toQICCircuit3_kraus_mul_noLossEmbedMatrix_loss c p (hrp.symm ▸ hloss)
  rw [Circuit.prob, embedMatrix3]
  have heq : (toQICCircuit3 c).kraus StabGate3.ev p *
      (noLossEmbedMatrix Q * ρ * (noLossEmbedMatrix Q)ᴴ) *
      ((toQICCircuit3 c).kraus StabGate3.ev p)ᴴ = 0 := by
    calc _ = ((toQICCircuit3 c).kraus StabGate3.ev p * noLossEmbedMatrix Q) * ρ *
            (noLossEmbedMatrix Q)ᴴ * ((toQICCircuit3 c).kraus StabGate3.ev p)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hzero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [heq, Matrix.trace_zero, Complex.zero_re]

/-- On any state supported in the no-loss subspace, the total probability of observing any loss
event (`∃ m, r₃ m = none`) is `0`. -/
theorem toQICCircuit3_prob_anyLoss_eq_zero (c : FlatCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ r₃ ∈ Finset.univ.filter (fun r₃ : Fin (numMeas c) → Option F2 => ∃ m, r₃ m = none),
      (toQICCircuit3 c).outcomeProb StabGate3.ev (readout3 c) (embedMatrix3 ρ) r₃ = 0 :=
  Finset.sum_eq_zero fun _ hr =>
    toQICCircuit3_outcomeProb_eq_zero_of_loss c ρ (Finset.mem_filter.1 hr).2

/-- **No-Loss Sector Restriction Lemma (exact outcome agreement)**: on any state
`embedMatrix3 ρ = V * ρ * Vᴴ` supported in the no-loss subspace, the 3-level circuit outcome
probability at `Option.some ∘ r` equals the 2-level circuit outcome probability at `r` identically.
-/
theorem toQICCircuit3_outcomeProb_some_eq (c : FlatCircuit Q)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Fin (numMeas c) → F2) :
    (toQICCircuit3 c).outcomeProb StabGate3.ev (readout3 c) (embedMatrix3 ρ) (Option.some ∘ r) =
      (toQICCircuit c).outcomeProb StabGate.ev (readout c) ρ r := by
  obtain ⟨p, hp⟩ := (readout3_bijective c).2 (Option.some ∘ r)
  rw [Circuit.outcomeProb, Finset.sum_eq_single p
    (fun q hq hqp =>
      absurd ((readout3_bijective c).1 ((Finset.mem_filter.1 hq).2.trans hp.symm)) hqp)
    (fun hnot => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩) hnot)]
  rw [Circuit.prob, embedMatrix3, toQICCircuit_outcomeProb_eq_branchOp]
  have hmul : (toQICCircuit3 c).kraus StabGate3.ev p *
      (noLossEmbedMatrix Q * ρ * (noLossEmbedMatrix Q)ᴴ) *
      ((toQICCircuit3 c).kraus StabGate3.ev p)ᴴ =
    (noLossEmbedMatrix Q * branchOp c r) * ρ * (noLossEmbedMatrix Q * branchOp c r)ᴴ := by
    have hK := toQICCircuit3_kraus_mul_noLossEmbedMatrix_some c p hp
    calc _ = ((toQICCircuit3 c).kraus StabGate3.ev p * noLossEmbedMatrix Q) * ρ *
            ((toQICCircuit3 c).kraus StabGate3.ev p * noLossEmbedMatrix Q)ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (noLossEmbedMatrix Q * branchOp c r) * ρ * (noLossEmbedMatrix Q * branchOp c r)ᴴ := by
          rw [hK]
  rw [hmul, trace_mul_left_isometry (noLossEmbedMatrix_conjTranspose_mul_self Q)]

/-- **No-Loss Sector Restriction Lemma (channel-level commutation)**: the 3-level circuit channel
applied to `embedMatrix3 ρ` equals `embedMatrix3` of the 2-level circuit channel applied to `ρ`. -/
theorem toQICCircuit3_map_embedMatrix3 (c : FlatCircuit Q) (ρ : Matrix (Q → F2) (Q → F2) ℂ) :
    (toQICCircuit3 c).map StabGate3.ev (embedMatrix3 ρ) =
      embedMatrix3 ((toQICCircuit c).map StabGate.ev ρ) := by
  classical
  change ∑ p : (toQICCircuit3 c).Index,
      (toQICCircuit3 c).kraus StabGate3.ev p * embedMatrix3 ρ *
        ((toQICCircuit3 c).kraus StabGate3.ev p)ᴴ =
    embedMatrix3 (∑ p : (toQICCircuit c).Index,
      (toQICCircuit c).kraus StabGate.ev p * ρ * ((toQICCircuit c).kraus StabGate.ev p)ᴴ)
  rw [embedMatrix3_sum]
  let liftIdx : (toQICCircuit c).Index → (toQICCircuit3 c).Index :=
    fun p => (readout3Equiv c).symm (Option.some ∘ readout c p)
  have hlift_inj : Function.Injective liftIdx := by
    intro p₁ p₂ h
    have h1 := (readout3Equiv c).symm.injective h
    exact (readout_bijective c).1 (funext fun m => Option.some.inj (congrFun h1 m))
  have hread_lift : ∀ p : (toQICCircuit c).Index,
      readout3 c (liftIdx p) = Option.some ∘ readout c p := fun p => by
    rw [← readout3Equiv_apply]
    exact (readout3Equiv c).apply_symm_apply _
  refine (Finset.sum_bij_ne_zero (fun p _ _ => liftIdx p) ?_ ?_ ?_ ?_).symm
  · intro p _ _
    exact Finset.mem_univ _
  · intro p₁ _ _ p₂ _ _ h
    exact hlift_inj h
  · intro p₃ _ hp₃
    by_cases hloss : ∃ m : Fin (numMeas c), readout3 c p₃ m = none
    · exfalso
      apply hp₃
      have hzero := toQICCircuit3_kraus_mul_noLossEmbedMatrix_loss c p₃ hloss
      calc (toQICCircuit3 c).kraus StabGate3.ev p₃ * embedMatrix3 ρ *
            ((toQICCircuit3 c).kraus StabGate3.ev p₃)ᴴ
          = ((toQICCircuit3 c).kraus StabGate3.ev p₃ * noLossEmbedMatrix Q) * ρ *
              (noLossEmbedMatrix Q)ᴴ * ((toQICCircuit3 c).kraus StabGate3.ev p₃)ᴴ := by
            simp only [embedMatrix3, Matrix.mul_assoc]
        _ = 0 := by rw [hzero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
    · push Not at hloss
      let r : Fin (numMeas c) → F2 := fun m =>
        (readout3 c p₃ m).get (Option.isSome_iff_ne_none.2 (hloss m))
      have hr : readout3 c p₃ = Option.some ∘ r := funext fun m => by
        simp [r]
      let p : (toQICCircuit c).Index := (readoutEquiv c).symm r
      have hp : readout c p = r := by
        rw [← readoutEquiv_apply]
        exact (readoutEquiv c).apply_symm_apply r
      have hEq : liftIdx p = p₃ := (readout3_bijective c).1 (by rw [hread_lift, hp, hr])
      refine ⟨p, Finset.mem_univ p, ?_, hEq⟩
      intro h0
      apply hp₃
      rw [← hEq]
      have hK := toQICCircuit3_kraus_mul_noLossEmbedMatrix_some c (liftIdx p) (hread_lift p)
      have hterm : (toQICCircuit3 c).kraus StabGate3.ev (liftIdx p) * embedMatrix3 ρ *
          ((toQICCircuit3 c).kraus StabGate3.ev (liftIdx p))ᴴ =
        embedMatrix3 ((toQICCircuit c).kraus StabGate.ev p * ρ *
          ((toQICCircuit c).kraus StabGate.ev p)ᴴ) := by
        rw [toQICCircuit_kraus_eq_branchOp c p]
        calc _ = ((toQICCircuit3 c).kraus StabGate3.ev (liftIdx p) * noLossEmbedMatrix Q) * ρ *
                ((toQICCircuit3 c).kraus StabGate3.ev (liftIdx p) * noLossEmbedMatrix Q)ᴴ := by
              simp only [embedMatrix3, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (noLossEmbedMatrix Q * branchOp c (readout c p)) * ρ *
                (noLossEmbedMatrix Q * branchOp c (readout c p))ᴴ := by rw [hK]
          _ = embedMatrix3 (branchOp c (readout c p) * ρ * (branchOp c (readout c p))ᴴ) := by
              simp only [embedMatrix3, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hterm, h0]
  · intro p _ _
    have hK := toQICCircuit3_kraus_mul_noLossEmbedMatrix_some c (liftIdx p) (hread_lift p)
    rw [toQICCircuit_kraus_eq_branchOp c p]
    calc embedMatrix3 (branchOp c (readout c p) * ρ * (branchOp c (readout c p))ᴴ)
        = (noLossEmbedMatrix Q * branchOp c (readout c p)) * ρ *
            (noLossEmbedMatrix Q * branchOp c (readout c p))ᴴ := by
          simp only [embedMatrix3, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = ((toQICCircuit3 c).kraus StabGate3.ev (liftIdx p) * noLossEmbedMatrix Q) * ρ *
            ((toQICCircuit3 c).kraus StabGate3.ev (liftIdx p) * noLossEmbedMatrix Q)ᴴ := by
          rw [hK]
      _ = (toQICCircuit3 c).kraus StabGate3.ev (liftIdx p) * embedMatrix3 ρ *
            ((toQICCircuit3 c).kraus StabGate3.ev (liftIdx p))ᴴ := by
          simp only [embedMatrix3, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end AtomLossCircuit

end FlatCircuit
