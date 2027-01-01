/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Twirling.FrameSquaringThreshold
import FTQCLean.FT.Tower.Magic.InjectTower

/-!
# Random frames with a bath, and magic states injected inside the tower

This file extends `FrameSquaringThreshold` from Clifford circuits to Clifford circuits with
feed-forward and magic states injected inside the tower (`MInj`). This gives universal
computation, for example `T` by injection.

* `physTraceI_eq`, `physRecDistI_eq`: the framed physical circuit on an input density matrix `ρ`
  is the mixture over the Pauli histories, with the weights of `FrameSquaringCircuit`.
* `physLawLv`: **the physical outcome distribution of a level under framed bath noise.** As in
  `ILevel.physLaw`, the record `ρ` has its Born probability with the gates chosen by the
  controller on the decoded logical record. The flags are causal, so this is the adaptive
  process.
* `physLawLv_eq`: it is the mixture of `ILevel.physLaw` with the Pauli faults of the histories.
  The weights do not depend on the logical record, because the slices of a level share the
  program, and the noise and the frames do not depend on the flags.
* `frame_inj_statDist_le`: **the threshold with injected magic states.** It is
  `MInj.inj_statDist_le` with `p = (9/2) ε²`, for `(9/2) ε² ≤ p_th / 2`.

## The magic-state inputs

* The raw magic states `σ` are ideal. They are the input density matrix on the register qubits,
  as in `MInj`.
* They are encoded at every level by noisy encoders. The framed bath noise acts after every
  location of the encoders, as after every other location.
* The frames act on all qubits after each location, so on the register qubits after their first
  location (an input wait). They do not act on `σ` before it enters.
* As in `MInj`, every injected state carries an error `O(p) = O(ε²)` that does not decrease with
  the level. Distillation inside the tower is not done.
-/

open Finset Matrix STower HTower CSSTower TwirlS MTower
open scoped Matrix.Norms.L2Operator Kronecker

namespace FrameSquaring

section Input

variable {Out : Type} (D : STower.Circuit Out) {B : Type} [Fintype B] [DecidableEq B]

/-- **The physical branch on an input `ρ`** is the mixture over the Pauli histories of the
branches with the faults of the history. -/
theorem physTraceI_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (ψ : B → ℂ) (m : D.L → Bool) :
    (trace (physRhoI D N ρ ψ m)).re = ∑ E, weight D N ψ E *
      (trace (D.krausOf (faults D E) m * ρ * (D.krausOf (faults D E) m)ᴴ)).re := by
  rw [physRhoI_eq, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun E _ => ?_
  rw [trace_conj_kronecker, trace_mul_vecMulVec, Complex.re_mul_ofReal, mul_comm]
  by_cases hE : ∀ x ∈ D.prog, Supp x.2 (E x.1)
  · obtain ⟨c, hc, h⟩ := sysK_eq_smul D hE m
    have hcc : c * star c = 1 := by
      rw [show star c = (starRingEnd ℂ) c from rfl, Complex.mul_conj', hc]; simp
    rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hcc, one_smul, weight]
  · simp only [not_forall] at hE
    obtain ⟨x, hx, hs⟩ := hE
    have h0 : bathK D N E = 0 := by
      unfold bathK
      exact foldl_mul_eq_zero (c := fun y : D.L × Op D.Q => coef (N y.1) (E y.1).1 (E y.1).2)
        hx (hloc x hx _ hs) 1
    simp [weight, h0]

/-- The Born probability of the record `r` of the physical circuit on the input `ρ ⊗ ψ`. -/
noncomputable def physRecDistI (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (ψ : B → ℂ) (r : D.L → Bool) : ℝ :=
  ∑ m, if D.qrecord 0 m = r then (trace (physRhoI D N ρ ψ m)).re else 0

theorem physRecDistI_eq (N : D.L → Matrix ((D.Q → F2) × B) ((D.Q → F2) × B) ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0)
    (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ) (ψ : B → ℂ) (r : D.L → Bool) :
    physRecDistI D N ρ ψ r = ∑ E, weight D N ψ E * recDistI D ρ (faults D E) r := by
  simp only [physRecDistI, recDistI, physTraceI_eq D N hloc, qrecord_faults, mul_sum, mul_ite,
    mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

end Input

section Level

variable {Out : Type} [DecidableEq Out] {A : FCircuit Out} {B : Type} [Fintype B] [DecidableEq B]

/-- **The physical outcome distribution of a level of the magic-state tower under framed bath
noise**: the record `ρ` has the Born probability of the physical circuit on `inp ⊗ ψ`, with the
gates chosen by the controller on the logical record `dec ρ` (as in `ILevel.physLaw`). -/
noncomputable def physLawLv (lv : ILevel A)
    (N : lv.B.L → Matrix ((lv.B.Q → F2) × B) ((lv.B.Q → F2) × B) ℂ) (ψ : B → ℂ) (x : Out) : ℝ :=
  ∑ ρ, if A.C.readout (lv.dec ρ) = x then physRecDistI (lv.slice (lv.dec ρ)) N lv.inp ψ ρ else 0

/-- **The framed level is the mixture of the levels with Pauli faults.** The weights of the
histories do not depend on the logical record: the slices share the program. -/
theorem physLawLv_eq (lv : ILevel A)
    (N : lv.B.L → Matrix ((lv.B.Q → F2) × B) ((lv.B.Q → F2) × B) ℂ)
    (hloc : ∀ x ∈ lv.B.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0) (ψ : B → ℂ)
    (x : Out) : physLawLv lv N ψ x = ∑ E, weight lv.B N ψ E * lv.physLaw (faults lv.B E) x := by
  have h : ∀ ρ, physRecDistI (lv.slice (lv.dec ρ)) N lv.inp ψ ρ =
      ∑ E, weight lv.B N ψ E * recDistI (lv.slice (lv.dec ρ)) lv.inp (faults lv.B E) ρ :=
    fun ρ => physRecDistI_eq (lv.slice (lv.dec ρ)) N hloc lv.inp ψ ρ
  simp only [physLawLv, ILevel.physLaw, h, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun ρ _ => ?_
  split_ifs <;> simp

end Level

section Inj

open MInj

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : FCircuit Out} {R : Type} [Fintype R]
  [DecidableEq R] {B : Type} [Fintype B] [DecidableEq B]

/-- **Clifford + injected magic states under framed Hamiltonian noise with a bath.** Let `A` be a
Clifford circuit with feed-forward and magic inputs `M`, and `σ` the raw magic states (ideal, a
density matrix). At the level `n` of the tower with injected magic states, after every location
`x` (encoders of every level included) a unitary `N x` acts on the qubits of `x` and on a shared
bath started in `ψ`, inside a fresh uniformly random Pauli frame. Let the fault paths of the
space-time operator be locally bounded with rate `ε`, `(9/2) ε² ≤ p_th / 2`. Then the outcome
distribution is within `|L| p_th ((9/2) ε² / p_th) ^ (2 ^ n) + 37 |R| (9/2) ε²` of the adaptive Born
law of `A` on `σ`. -/
theorem frame_inj_statDist_le (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ)
    (N : (jlevel M n).B.L → Matrix (((jlevel M n).B.Q → F2) × B) (((jlevel M n).B.Q → F2) × B) ℂ)
    (hU : ∀ x, N x ∈ unitary _)
    (hloc : ∀ x ∈ (jlevel M n).B.prog, ∀ e, ¬ Supp x.2 e → coef (N x.1) e.1 e.2 = 0)
    (W : Finset ((jlevel M n).B.L × (jlevel M n).B.Q) →
      Matrix (((jlevel M n).B.L × (jlevel M n).B.Q → F2) × B)
        (((jlevel M n).B.L × (jlevel M n).B.Q → F2) × B) ℂ)
    (hWV : ∑ Ω, W Ω = spaceTime (jlevel M n).B N)
    (hW : ∀ Ω a, a ∉ Ω → (sysPaulis (B := B)).CommAt a (W Ω)) {ε : ℝ}
    (hlb : IsLocallyBounded W fun _ => ε) {ψ : B → ℂ} (hψ : ∑ b, ‖ψ b‖ ^ 2 = 1)
    (hε : (9 / 2) * ε ^ 2 ≤ towerThreshold / 2) :
    statDist (physLawLv ((jlevel M n).toI σ) N ψ) (A.adaptLaw (embed M.ι σ)) ≤
      Fintype.card A.C.L * (towerThreshold * ((9 / 2) * ε ^ 2 / towerThreshold) ^ (2 ^ n)) +
        Fintype.card R * (37 * ((9 / 2) * ε ^ 2)) := by
  set ν := frameNoise (jlevel M n).B N hU hψ ((9 / 2) * ε ^ 2)
    (sum_weight_superset_le (jlevel M n).B N hloc W hWV hW hlb hψ)
  have e : physLawLv ((jlevel M n).toI σ) N ψ =
      fun x => ∑ i, ν.w i * ((jlevel M n).toI σ).physLaw (ν.real i).val x :=
    funext fun x => physLawLv_eq ((jlevel M n).toI σ) N hloc ψ x
  rw [e]
  exact inj_statDist_le M hσ (by positivity) hε n ν fun _ => le_rfl

end Inj

end FrameSquaring
