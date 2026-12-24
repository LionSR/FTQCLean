/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelectExRec
import FTQCLean.FT.Tower.PauliCircuit

/-!
# Level reduction commutes with averaging over a uniform tape

The outcome of a CSS circuit of the shared model (`CSSTower.Circuit`) is random only through its
tape: the outcomes of the preparations and measurements in the other basis are uniform bits
(`CSSTower.lawOf`). At a fixed tape the circuit is deterministic, as the circuits of the
post-selected simulation (`PSDag.Circuit`, whose noisy circuits have point-mass outcomes) are.
This file relates the two through the shared `NoisyCircuit`:

* `NoisyCircuit.average`: the average of a family of noisy circuits over a uniform tape `ω : T`.
  A realization on a fault path is one realization of each member on that path; its outcome
  distribution is the average.
* `LevelReduction.average`: level reductions of the members with the same bad locations give a
  level reduction of the averages, with the same bad locations and malignant sets.
* `CSSTower.Circuit.atTape`: the circuit at the fixed tape `ω`, a noisy circuit with point-mass
  outcomes; `CSSTower.noisy_out_eq_average`: the outcome law of the CSS circuit is the average
  of its point masses over the tape.

**Scope restriction (tape-dependent faults):** a realization of the average may choose its faults
as a function of the tape, so a reduction onto the average of the circuits at fixed tapes is onto
noise at least as strong as that of `CSSTower.noisy`, whose faults do not depend on the tape.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Lemma 14.5, Theorem 14.6; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §5.
-/

open Finset

universe u v w

namespace NoisyCircuit

variable {Loc : Type u} {Out : Type v} [Fintype Out] {T : Type w} [Fintype T] [Nonempty T]

/-- The average of a family of probability distributions is a probability distribution. -/
theorem isProbDist_average {d : T → Out → ℝ} (h : ∀ ω, IsProbDist (d ω)) :
    IsProbDist fun x => (Fintype.card T : ℝ)⁻¹ * ∑ ω, d ω x where
  nonneg x :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sum_nonneg fun ω _ => (h ω).nonneg x)
  sum_eq_one := by
    rw [← mul_sum, sum_comm]
    simp only [(h _).sum_eq_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- **The average of noisy circuits over a uniform tape** `ω : T`: a realization on the fault
path `Φ` is a realization of each member on `Φ`, and its outcome distribution is the average of
theirs. -/
noncomputable def average (N : T → NoisyCircuit.{u, v, w} Loc Out) :
    NoisyCircuit.{u, v, w} Loc Out where
  Real Φ := ∀ ω, (N ω).Real Φ
  out r x := (Fintype.card T : ℝ)⁻¹ * ∑ ω, (N ω).out (r ω) x
  ideal x := (Fintype.card T : ℝ)⁻¹ * ∑ ω, (N ω).ideal x
  isProbDist_out r := isProbDist_average fun ω => (N ω).isProbDist_out (r ω)
  isProbDist_ideal := isProbDist_average fun ω => (N ω).isProbDist_ideal
  out_empty r := funext fun x => by
    simp only [(N _).out_empty]

/-- Transporting a realization along an equality of fault paths keeps its outcome. -/
theorem out_cast (N : NoisyCircuit Loc Out) {Φ Ψ : Finset Loc} (h : Φ = Ψ) (r : N.Real Φ) :
    N.out (h ▸ r) = N.out r := by
  subst h
  rfl

end NoisyCircuit

namespace LevelReduction

variable {Loc₁ Loc₀ : Type u} {Out : Type v} [Fintype Out] {T : Type w} [Fintype T] [Nonempty T]

/-- **Level reduction commutes with averaging over the tape**: level reductions of the members of
two families with the bad locations of the member `ω₀` give a level reduction of the averages,
with those bad locations and the malignant sets of `ω₀`. -/
noncomputable def average {N₁ : T → NoisyCircuit.{u, v, w} Loc₁ Out}
    {N₀ : T → NoisyCircuit.{u, v, w} Loc₀ Out} (R : ∀ ω, LevelReduction (N₁ ω) (N₀ ω)) (ω₀ : T)
    (hbad : ∀ ω, (R ω).bad = (R ω₀).bad) :
    LevelReduction (NoisyCircuit.average N₁) (NoisyCircuit.average N₀) where
  bad := (R ω₀).bad
  malignant := (R ω₀).malignant
  sim {Φ} r := by
    choose r' hr' using fun ω => (R ω).sim (r ω)
    refine ⟨fun ω => congrFun (hbad ω) Φ ▸ r' ω, funext fun x => ?_⟩
    change (Fintype.card T : ℝ)⁻¹ * _ = (Fintype.card T : ℝ)⁻¹ * _
    congr 1
    refine sum_congr rfl fun ω _ => ?_
    rw [NoisyCircuit.out_cast, hr']
  exists_disjoint_witness := (R ω₀).exists_disjoint_witness

end LevelReduction

namespace CSSTower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The CSS circuit `C` at the fixed tape `ω`**: a realization on the fault path `Φ` is a
pattern of faults confined to `Φ`, and its outcome is the point mass at the outcome of the run
with the tape `ω`. -/
noncomputable def Circuit.atTape (C : Circuit Out) (ω : C.L → Bool) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := PostSelect.dirac (C.outcome F.val ω)
  ideal := PostSelect.dirac (C.outcome 0 ω)
  isProbDist_out _ := PostSelect.isProbDist_dirac _
  isProbDist_ideal := PostSelect.isProbDist_dirac _
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (notMem_empty l)
    change PostSelect.dirac (C.outcome F.val ω) = _
    rw [this]

/-- **The outcome law of a CSS circuit is the average over the tape** of the point masses of the
circuit at fixed tapes, for the same faults. -/
theorem noisy_out_eq_average (C : Circuit Out) {Φ : Finset C.L} (F : (noisy C).Real Φ) :
    (noisy C).out F = (NoisyCircuit.average C.atTape).out fun _ => F := by
  funext x
  change lawOf (C.outcome F.val) x =
    (Fintype.card (C.L → Bool) : ℝ)⁻¹ * ∑ ω, PostSelect.dirac (C.outcome F.val ω) x
  simp only [lawOf, PostSelect.dirac, sum_boole, card_tape, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_inv_mul]
  congr 2
  exact congrArg _ (filter_congr fun ω _ => eq_comm)

end CSSTower
