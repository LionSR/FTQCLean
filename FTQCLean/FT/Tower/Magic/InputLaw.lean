/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.ZInput
import FTQCLean.FT.Tower.Noiseless.LocOp
import FTQCLean.FT.GateTeleportation

/-!
# Record laws of stabilizer circuits on an arbitrary input state

The circuits of `FTQCLean.FT.Tower.Circuit` start in `|0…0⟩`. For magic-state injection some
qubits start instead in the magic state `|T⟩ = R_{π/8} |+⟩` (Gottesman, Section 13.1), and the
rest of the circuit is the same stabilizer circuit. This file sets up the outcome distribution
and the law of the ideal record for an arbitrary input density matrix `ρ`.

The Pauli-frame bridge `Circ.out_eq` does not depend on the input: a Pauli fault passes through
the branch operators of a stabilizer circuit, shifting the record by its flip, whatever the input
(Delfosse–Paetznick, arXiv:2304.05943, Proposition 1). So the outcome distribution from `ρ` with
faults `F` is the ideal record law from `ρ` shifted by the flip of `F` (`Circ.outFrom_eq`).

An input error that fixes the input state changes nothing physically and translates the ideal
record law by its flip (`Frag.recLawFrom_add_flipIn_of_conj`). For the magic input this applies
to Pauli errors of `Z` type that vanish on the magic qubits (`Frag.recLawFrom_add_flipIn`): this
is how the logical `Z̄` left by a fault-tolerant preparation of `|0̄⟩` is absorbed one level down,
as in `FTQCLean.FT.Tower.ZInput`, now in the presence of magic qubits.

## Modelling choice

The magic state enters as part of the initial product state: a qubit `q ∈ M` starts in `|T⟩`, and
its first location (an ordinary preparation of `|0⟩`, whose instruction is the identity) models
the faulty preparation of the magic state. A fault there is a Pauli operator applied to `|T⟩`.

## Main definitions

* `FTQCLean.Tower.Frag.lawFrom`, `FTQCLean.Tower.Frag.recLawFrom`: the law of the ideal record from
  the input `ρ`, per measurement and per location.
* `FTQCLean.Tower.Circ.outFrom`: the outcome distribution from the input `ρ` with faults `F`.
* `FTQCLean.Tower.Magic.magicVec`, `FTQCLean.Tower.Magic.magicInput`: the product state with
  `|T⟩` on `M` and `|0⟩` elsewhere.

## Main statements

* `FTQCLean.Tower.Circ.outFrom_eq`: the outcome distribution is the ideal record law shifted by
  the flip of the faults.
* `FTQCLean.Tower.Frag.recLawFrom_vecMulVec_eq_nsq`: from a pure input `ψ`, the ideal record law
  per location is the squared norm of the branch operator applied to `ψ`.
* `FTQCLean.Tower.Circ.isProbDist_outFrom_magicInput`: from the magic input, outcome
  distributions are probability distributions.
* `FTQCLean.Tower.Frag.recLawFrom_add_flipIn`: a `Z`-type input error off the magic qubits leaves
  the ideal record law from the magic input invariant up to its flip.
-/

open Finset Matrix QuantumCircuit FTQCLean.Semantics

namespace FTQCLean.Tower

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The probability of the measurement record `r` in the ideal circuit from the input `ρ`. -/
noncomputable def lawFrom (ρ : Matrix (Q → F2) (Q → F2) ℂ) (r : Fin P.flat.numMeas → F2) : ℝ :=
  (FlatCircuit.branchOp P.flat r * ρ * (FlatCircuit.branchOp P.flat r)ᴴ).trace.re

/-- The law of the ideal measurement record from the input `ρ`, recorded per location. -/
noncomputable def recLawFrom (ρ : Matrix (Q → F2) (Q → F2) ℂ) (s : P.Loc → F2) : ℝ :=
  ∑ r with P.locRecord r = s, P.lawFrom ρ r

theorem lawFrom_ρ₀ : P.lawFrom ρ₀ = P.law := rfl

theorem recLawFrom_ρ₀ : P.recLawFrom ρ₀ = P.recLaw := rfl

/-- **An input error fixing the input state translates the ideal record law by its flip**: if
the Pauli operator of `v` fixes `ρ` under conjugation, the law of the ideal record from `ρ` is
invariant under translation by the flip of `v` (Delfosse–Paetznick, arXiv:2304.05943,
Proposition 1, through `FlatCircuit.branchOp_mul_toMatrix`). -/
theorem recLawFrom_add_flipIn_of_conj {ρ : Matrix (Q → F2) (Q → F2) ℂ} {v : Symp Q F2}
    (hρ : Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) * ρ *
      (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q))ᴴ = ρ) (s : P.Loc → F2) :
    P.recLawFrom ρ (s + P.flipIn v 0) = P.recLawFrom ρ s := by
  set E : Pauli Q := GenPauli.ofSymp v
  set sh := P.flat.pauliFlipVec 0 E
  have hsh : P.flipIn v 0 = P.locRecord sh := by
    rw [flipIn, FlatCircuit.recordShift_eq_sum_pauliFlipVec, add_zero]
    congr 1
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · refine FlatCircuit.pauliFlipVec_congr _ _ ?_
      simp [stepFaultIn, E]
    · intro t _
      refine (FlatCircuit.pauliFlipVec_congr _ _ ?_).trans (FlatCircuit.pauliFlipVec_one _ _)
      simp [stepFaultIn, Fin.succ_ne_zero]
  have hlaw : ∀ r, P.lawFrom ρ (r + sh) = P.lawFrom ρ r := by
    intro r
    have h := FlatCircuit.branchOp_mul_toMatrix P.flat r E
    set B := FlatCircuit.branchOp P.flat r
    set B' := FlatCircuit.branchOp P.flat (r + sh)
    set M := Pauli.toMatrix E
    set U := Pauli.toMatrix (P.flat.cliffordAut E)
    calc P.lawFrom ρ (r + sh) = ((U * B') * ρ * (U * B')ᴴ).trace.re := by
          rw [trace_mul_left_unitary (Pauli.toMatrix_mem_unitaryGroup _)]
          rfl
      _ = (B * (M * ρ * Mᴴ) * Bᴴ).trace.re := by
          rw [← h, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = P.lawFrom ρ r := by rw [hρ]; rfl
  rw [hsh]
  unfold recLawFrom
  rw [sum_filter, sum_filter]
  refine (Fintype.sum_equiv (Equiv.addRight sh)
    (fun r => if P.locRecord r = s then P.lawFrom ρ (r + sh) else 0) _ fun r => ?_).symm.trans ?_
  · simp only [Equiv.coe_addRight, P.locRecord_add, add_left_inj]
  · exact sum_congr rfl fun r _ => by split_ifs <;> simp [hlaw]

/-- The probability of the record `r` from a pure input `ψ` as a squared norm. -/
theorem lawFrom_vecMulVec (ψ : (Q → F2) → ℂ) (r : Fin P.flat.numMeas → F2) :
    P.lawFrom (vecMulVec ψ (star ψ)) r =
      Noiseless.nsq (FlatCircuit.branchOp P.flat r *ᵥ ψ) := by
  set B := FlatCircuit.branchOp P.flat r
  have h : B * vecMulVec ψ (star ψ) * Bᴴ = vecMulVec (B *ᵥ ψ) (star (B *ᵥ ψ)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]
  rw [lawFrom, h, trace_vecMulVec, Noiseless.nsq, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- **The ideal record law from a pure input per location**: the probability of the record `s`
per location from the input `ψ` is the squared norm of the branch operator of `s` applied to
`ψ` (the form of `Frag.recLaw_eq_nsq` for an arbitrary pure input). -/
theorem recLawFrom_vecMulVec_eq_nsq (ψ : (Q → F2) → ℂ) (s : P.Loc → F2) :
    P.recLawFrom (vecMulVec ψ (star ψ)) s = Noiseless.nsq (P.locOp s *ᵥ ψ) := by
  rw [recLawFrom, filter_congr fun r _ => P.locRecord_eq_iff r s, locOp_eq_posOp,
    ← Noiseless.sum_nsq_branchOp]
  exact sum_congr rfl fun r _ => P.lawFrom_vecMulVec ψ r

end Frag

/-! ### Outcome distributions from an arbitrary input -/

namespace Circ

variable {Out : Type} [Fintype Out] [DecidableEq Out] (C : Circ Out)

/-- The outcome distribution of the circuit with faults `F` on the input `ρ`: the probability of
every classical output of the noisy circuit. -/
noncomputable def outFrom (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.Loc → Symp C.Q F2)
    (x : Out) : ℝ :=
  (C.faulted F).outcomeProb StabGate.ev (C.readout F) ρ x

omit [Fintype Out] in
theorem outFrom_ρ₀ : C.outFrom Frag.ρ₀ = C.out := rfl

omit [Fintype Out] [DecidableEq Out] in
theorem outcomeProb_raw_from (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.Loc → Symp C.Q F2)
    (r : Fin C.frag.flat.numMeas → F2) :
    (C.faulted F).outcomeProb StabGate.ev
        (FlatCircuit.rawFaultedReadout C.frag.flat (C.frag.stepFault F)) ρ r =
      C.frag.lawFrom ρ (r + C.frag.flat.recordShift (C.frag.stepFault F) 0) := by
  refine Circuit.outcomeProb_of_bijective StabGate.ev (C.faulted F)
    (FlatCircuit.rawFaultedReadout_bijective _ _) (ρ := ρ)
    (f := fun r => C.frag.lawFrom ρ (r + C.frag.flat.recordShift (C.frag.stepFault F) 0))
    (fun p => ?_) r
  rw [Circuit.prob, FlatCircuit.toFaultedQICCircuit_kraus_eq,
    trace_mul_left_unitary (Pauli.toMatrix_mem_unitaryGroup _)]
  rfl

omit [Fintype Out] in
/-- **The noisy outcome distribution from any input is the ideal law shifted by the flip of the
faults**: with faults `F` on the input `ρ`, the probability of the output `x` is the probability
under the ideal record law from `ρ` that the output of the ideal record plus the flip caused by
`F` is `x` (Delfosse–Paetznick, arXiv:2304.05943, Proposition 1). The input does not enter the
Pauli-frame argument. -/
theorem outFrom_eq (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.Loc → Symp C.Q F2) (x : Out) :
    C.outFrom ρ F x =
      ∑ s, C.frag.recLawFrom ρ s * if C.post (s + C.frag.flip F) = x then 1 else 0 := by
  set sh := C.frag.flat.recordShift (C.frag.stepFault F) 0
  have h1 : C.outFrom ρ F x =
      ∑ r with C.post (C.frag.locRecord r) = x, C.frag.lawFrom ρ (r + sh) := by
    unfold outFrom
    rw [show C.readout F = (fun r => C.post (C.frag.locRecord r)) ∘
        FlatCircuit.rawFaultedReadout C.frag.flat (C.frag.stepFault F) from rfl,
      outcomeProb_comp_of_bijective StabGate.ev _ (FlatCircuit.rawFaultedReadout_bijective _ _)]
    exact sum_congr rfl fun r _ => C.outcomeProb_raw_from ρ F r
  have h2 : ∑ r with C.post (C.frag.locRecord r) = x, C.frag.lawFrom ρ (r + sh) =
      ∑ r, C.frag.lawFrom ρ r *
        if C.post (C.frag.locRecord r + C.frag.flip F) = x then 1 else 0 := by
    rw [sum_filter]
    refine Fintype.sum_equiv (Equiv.addRight sh) _ _ fun r => ?_
    have key : C.frag.locRecord (r + sh) + C.frag.flip F = C.frag.locRecord r := by
      rw [Frag.flip, ← C.frag.locRecord_add, add_assoc, F2.vec_add_self, add_zero]
    simp only [Equiv.coe_addRight, key]
    split_ifs <;> simp
  rw [h1, h2]
  simp only [Frag.recLawFrom, sum_mul]
  rw [← sum_fiberwise_of_maps_to (g := C.frag.locRecord) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r hr => ?_
  rw [(mem_filter.mp hr).2]

omit [Fintype Out] in
/-- Outcome probabilities from a pure input are nonnegative. -/
theorem outFrom_vecMulVec_nonneg (ψ : (C.Q → F2) → ℂ) (F : C.Loc → Symp C.Q F2) (x : Out) :
    0 ≤ C.outFrom (vecMulVec ψ (star ψ)) F x := by
  unfold outFrom Circuit.outcomeProb
  refine sum_nonneg fun p _ => ?_
  rw [Circuit.prob_vecMulVec]
  exact sum_nonneg fun _ _ => sq_nonneg _

/-- Outcome probabilities sum to the trace of the input. -/
theorem sum_outFrom (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.Loc → Symp C.Q F2) :
    ∑ x, C.outFrom ρ F x = ρ.trace.re := by
  unfold outFrom
  exact sum_outcomeProb_eq_trace StabGate.ev _
    (FlatCircuit.toFaultedQICCircuit_forall_isTP _ C.frag.measHermitian_flat _) _ ρ

end Circ

/-! ### The magic input -/

namespace Magic

open GateTeleportation

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The one-qubit input on the qubit `q`: the magic state `|T⟩ = R_{π/8} |+⟩` on the magic qubits
`M`, and `|0⟩` elsewhere. -/
noncomputable def siteVec (M : Finset Q) (q : Q) : F2 → ℂ :=
  if q ∈ M then magicStateT else ketZero

/-- The product input `|T⟩^{⊗ M} ⊗ |0⟩^{⊗ (Q ∖ M)}`. -/
noncomputable def magicVec (M : Finset Q) : (Q → F2) → ℂ :=
  fun s => ∏ q, siteVec M q (s q)

/-- The density matrix of the product input with `|T⟩` on the magic qubits `M`. -/
noncomputable def magicInput (M : Finset Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  vecMulVec (magicVec M) (star (magicVec M))

omit [Fintype Q] in
theorem star_siteVec_dotProduct (M : Finset Q) (q : Q) :
    star (siteVec M q) ⬝ᵥ siteVec M q = 1 := by
  unfold siteVec
  split_ifs
  · exact star_magicStateT_dotProduct
  · exact star_ketZero_dotProduct

/-- The magic input is a unit vector. -/
theorem star_magicVec_dotProduct (M : Finset Q) :
    star (magicVec M) ⬝ᵥ magicVec M = 1 := by
  have h : ∀ q, ∑ b, star (siteVec M q b) * siteVec M q b = 1 := fun q =>
    star_siteVec_dotProduct M q
  calc star (magicVec M) ⬝ᵥ magicVec M
      = ∑ s : Q → F2, ∏ q, star (siteVec M q (s q)) * siteVec M q (s q) := by
        refine sum_congr rfl fun s _ => ?_
        simp only [Pi.star_apply, magicVec, star_prod, prod_mul_distrib]
    _ = ∏ q, ∑ b, star (siteVec M q b) * siteVec M q b :=
        (Fintype.prod_sum fun q b => star (siteVec M q b) * siteVec M q b).symm
    _ = 1 := prod_eq_one fun q _ => h q

/-- The magic input has unit trace. -/
theorem trace_magicInput (M : Finset Q) : (magicInput M).trace = 1 := by
  rw [magicInput, trace_vecMulVec, ← star_magicVec_dotProduct M, dotProduct_comm]

/-- The amplitudes of the magic input vanish unless every qubit off `M` is `0`. -/
theorem magicVec_eq_zero {M : Finset Q} {s : Q → F2} {q : Q} (hq : q ∉ M) (hs : s q ≠ 0) :
    magicVec M s = 0 := by
  refine prod_eq_zero (mem_univ q) ?_
  simp [siteVec, hq, ketZero, hs]

/-- **A `Z`-type Pauli operator vanishing on the magic qubits fixes the magic input.** -/
theorem toMatrix_mulVec_magicVec {M : Finset Q} {v : Symp Q F2} (hv : Symp.x v = 0)
    (hM : ∀ q ∈ M, Symp.z v q = 0) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) *ᵥ magicVec M = magicVec M := by
  ext t
  have hrow : (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) *ᵥ magicVec M) t =
      (-1 : ℂ) ^ ((Symp.z v ⬝ᵥ t).val) * magicVec M t := by
    simp only [mulVec, dotProduct, Pauli.toMatrix_apply, GenPauli.ofSymp_x, GenPauli.ofSymp_z,
      GenPauli.ofSymp_phase, hv, add_zero, ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp [show (0 : ZMod 4).val = 0 from rfl]
  rw [hrow]
  by_cases h : ∃ q, q ∉ M ∧ t q ≠ 0
  · obtain ⟨q, hq, ht⟩ := h
    rw [magicVec_eq_zero hq ht, mul_zero]
  · push Not at h
    have hdot : Symp.z v ⬝ᵥ t = 0 := by
      refine sum_eq_zero fun q _ => ?_
      by_cases hq : q ∈ M
      · rw [hM q hq, zero_mul]
      · rw [h q hq, mul_zero]
    simp [hdot]

theorem toMatrix_mul_magicInput {M : Finset Q} {v : Symp Q F2} (hv : Symp.x v = 0)
    (hM : ∀ q ∈ M, Symp.z v q = 0) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) * magicInput M *
      (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q))ᴴ = magicInput M := by
  rw [magicInput, Matrix.mul_vecMulVec, toMatrix_mulVec_magicVec hv hM, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, toMatrix_mulVec_magicVec hv hM]

end Magic

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- **A `Z`-type input error off the magic qubits does not change the record law**: from the
magic input `|T⟩^{⊗ M} ⊗ |0⟩^{⊗ (Q ∖ M)}`, the law of the ideal record is invariant under the flip
of an input error of `Z` type that vanishes on `M`. This is the magic-input form of
`Frag.recLaw_add_flipIn`, used to absorb the logical `Z̄` left on a fault-tolerantly prepared
`|0̄⟩` one level down (Gottesman, Definition 10.14). -/
theorem recLawFrom_add_flipIn {M : Finset Q} {v : Symp Q F2} (hv : Symp.x v = 0)
    (hM : ∀ q ∈ M, Symp.z v q = 0) (s : P.Loc → F2) :
    P.recLawFrom (Magic.magicInput M) (s + P.flipIn v 0) = P.recLawFrom (Magic.magicInput M) s :=
  P.recLawFrom_add_flipIn_of_conj (Magic.toMatrix_mul_magicInput hv hM) s

end Frag

namespace Circ

variable {Out : Type} [Fintype Out] [DecidableEq Out] (C : Circ Out)

/-- From the magic input, the outcome distribution of every realization is a probability
distribution. -/
theorem isProbDist_outFrom_magicInput (M : Finset C.Q) (F : C.Loc → Symp C.Q F2) :
    IsProbDist (C.outFrom (Magic.magicInput M) F) :=
  ⟨Circ.outFrom_vecMulVec_nonneg C _ F, by
    rw [C.sum_outFrom, Magic.trace_magicInput, Complex.one_re]⟩

end Circ

end FTQCLean.Tower
