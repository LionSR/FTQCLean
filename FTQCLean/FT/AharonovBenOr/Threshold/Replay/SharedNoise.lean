/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayedNoise
import FTQCLean.FT.Threshold.CorrelatedNoise

/-!
# Timed circuits in the library's noise model

The rest of the library states threshold theorems for a `NoisyCircuit` under `AdvNoise`:
adversarial local stochastic noise with a hidden variable (Gottesman, Definition 14.1). A timed
circuit on a classical input, with a function of its output, is such a noisy circuit
(`Rows.noisyCircuit`). A circuit which is `Rows.Accurate` is accurate for all these noises
(`Rows.Accurate.statDist_advNoise`), so every threshold theorem of Aharonov and Ben-Or for
probabilistic noise holds in this model. The same is true for exponentially decaying correlations
(`Rows.Accurate.statDist_correlatedNoise`).
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

open Entrance SupportedChannel

variable {Q A B : Ports} {G : Alphabet Q} {J O : Type}

/-!
## Noise that does nothing
-/

theorem jointLift_one (s : B → Bool) :
    (jointLift s (KrausFamily.single (1 : Act Q (active s) (active s)))).map = LinearMap.id := by
  apply LinearMap.ext
  intro ρ
  rw [KrausFamily.map_apply]
  have h (i) : (jointLift s (KrausFamily.single (1 : Act Q (active s) (active s)))).op i = 1 := by
    refine (congrArg (Matrix.submatrix · (parts s Q) (parts s Q))
      Matrix.one_kronecker_one).trans ?_
    exact Matrix.submatrix_one_equiv _
  refine (sum_congr rfl fun i _ => ?_).trans
    (show ∑ _ : Unit × Unit, ρ = ρ by simp)
  rw [h, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

/-- The noise that does nothing. -/
def Rows.idle (h : J → Bool) : {A B : Ports} → (z : Rows G J A B) → z.Noise h
  | _, _, .last _ _ => ⟨KrausFamily.single 1, Coding.identity_tp _ _⟩
  | _, _, .cons _ _ t => (⟨KrausFamily.single 1, Coding.identity_tp _ _⟩, idle h t)

theorem Rows.operate_idle (h k : J → Bool) (z : Rows G J A B) (ρ : Act Q A A) :
    (z.operate h (z.idle h)).map ρ = (z.operate k (z.idle k)).map ρ := by
  induction z with
  | last s _ => simp only [operate, idle, KrausFamily.map_comp, jointLift_one]
  | cons s _ t ih => simp only [operate, idle, KrausFamily.map_comp, jointLift_one, ih]

/-- The adversary that does nothing. -/
def Rows.passive (h : J → Bool) (z : Rows G J A B) : z.Adversary h := (z.idle h).adversary

theorem Rows.channel_passive (h k : J → Bool) (z : Rows G J A B) (ρ : Act Q A A) :
    (z.passive h).channel.map ρ = (z.passive k).channel.map ρ := by
  rw [passive, passive, Noise.channel_map, Noise.channel_map, z.operate_idle h k]

/-!
## A timed circuit as a noisy circuit
-/

variable [DecidableEq J]

/-- Without struck wires a trace-preserving run is the ideal one. -/
theorem quiet_channel [Nonempty (Wire A Q)] (z : Rows G J A B) {K : Device Q A B}
    (hk : K.IsTP) (hm : K.adjoint.map ∈ z.net.response (z.flags ∅)) :
    K.map = z.net.ideal.map := by
  have hf : z.flags ∅ = fun _ => false := by
    funext j
    simp [Rows.flags]
  have hr : K.adjoint.map ∈ z.net.response (fun _ => false) := hf ▸ hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (z.net.response_clean hr)
  have he := LinearMap.congr_fun ha 1
  rw [LinearMap.smul_apply, pull_one _ z.net.ideal_tp, pull_one _ hk] at he
  let x : Wire A Q := Classical.arbitrary _
  have hv := congrFun (congrFun he x) x
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hv
  rw [hv, one_smul] at ha
  exact map_of_pull ha.symm

variable [Fintype O] [DecidableEq O]

theorem Rows.Strategy.output_dist {z : Rows G J A B} (x : Wire A Q)
    (f : Wire B Q → O) {F : Finset z.net.Live} (d : z.Strategy F) :
    IsProbDist (born f (d.channel.map (density x))) := by
  refine born_dist _ (d.channel.map_posSemidef (density_psd x)) ?_
  rw [KrausFamily.trace_map d.channel_tp, density_trace, Complex.one_re]

namespace Rows

/-- A timed circuit on a classical input, with a function `f` of its output, as a noisy circuit.
Its locations are the gates and waits. The noise of a fault path is one arbitrary joint channel on
the struck wires and an environment in every time step. The environment is blank at the start and
persists between the time steps. -/
def noisyCircuit (z : Rows G J A B) (x : Wire A Q) (f : Wire B Q → O) :
    NoisyCircuit z.net.Live O where
  Real F := z.Strategy F
  out {F} d := born f (d.channel.map (density x))
  ideal := expected z.net x f
  isProbDist_out d := Strategy.output_dist _ _ d
  isProbDist_ideal := expected_dist z.net _ _
  out_empty d := by
    have : Nonempty (Wire A Q) := ⟨x⟩
    rw [quiet_channel z d.channel_tp d.channel_mem]
    rfl

variable {I : Type} [Fintype I]

/-- The law of the fault path and the hidden variable. -/
def record (z : Rows G J A B) {x : Wire A Q} {f : Wire B Q → O}
    (ν : AdvNoise (z.noisyCircuit x f) I) : FaultRecordLaw z.net.Live I where
  joint F i := if ν.path i = F then ν.w i else 0
  rates := ν.rate
  joint_nonneg F i := by
    split
    · exact ν.w_nonneg i
    · exact le_rfl
  stochastic := by
    convert ν.isLocalStochastic_pathWeight using 2 with F
    exact (sum_filter _ _).symm

/-- Noise with a hidden variable is one of the laws of `Rows.law`. -/
theorem exists_law (z : Rows G J A B) (x : Wire A Q) (f : Wire B Q → O)
    (ν : AdvNoise (z.noisyCircuit x f) I) :
    ∃ d : ∀ F, I → z.Strategy F, z.law x f (z.record ν) d = ν.out := by
  let d (F) (i : I) : z.Strategy F :=
    if h : ν.path i = F then h ▸ ν.real i else z.passive _
  refine ⟨d, funext fun o => ?_⟩
  rw [Rows.law, PhysicalClock.mix, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (ν.path i)]
  · have h : d (ν.path i) i = ν.real i := dite_eq_left rfl
    simp only [record, ite_true, h]
    rfl
  · intro F _ hF
    simp only [record, ite_eq_right hF.symm, zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- An accurate circuit is accurate under every adversarial local stochastic noise with small
rates. -/
theorem Accurate.statDist_advNoise {z : Rows G J A B} {x : Wire A Q} {f : Wire B Q → O}
    {ideal : O → ℝ} {q ε : ℝ} (h : z.Accurate x f ideal q ε)
    (ν : AdvNoise (z.noisyCircuit x f) I) (hν : ∀ l, ν.rate l ≤ q) :
    statDist ν.out ideal ≤ ε := by
  obtain ⟨d, hd⟩ := z.exists_law x f ν
  exact hd ▸ (h I (z.record ν) hν d).2

/-- An accurate circuit is accurate under noise with exponentially decaying correlations: a fault
path with `k` faults among `v` locations has probability at most `c * η ^ k * (1 - η) ^ (v - k)`, or
the same with different rates `p l ≤ q` for the locations. -/
theorem Accurate.statDist_correlatedNoise {z : Rows G J A B} {x : Wire A Q} {f : Wire B Q → O}
    {ideal : O → ℝ} {q ε c : ℝ} {p : z.net.Live → ℝ} (h : z.Accurate x f ideal q ε)
    (hi : IsProbDist ideal) (ν : CorrelatedNoise (z.noisyCircuit x f) I c p) (hp₀ : ∀ l, 0 ≤ p l)
    (hp₁ : ∀ l, p l ≤ 1) (hp : ∀ l, p l ≤ q) : statDist ν.out ideal ≤ (2 * c + 1) * ε :=
  ν.statDist_out_le hp₀ hp₁ ⟨z.passive _⟩ hi fun μ hμ => h.statDist_advNoise μ (by rwa [hμ])

end Rows

end

end FTQCLean.AharonovBenOr.Network
