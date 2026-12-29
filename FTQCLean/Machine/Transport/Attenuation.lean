/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Exposure
import FTQCLean.Machine.Transport.Memory

/-!
# Observable attenuation in a noisy schedule

The Fourier coefficients of each phase word law multiply the Heisenberg
signals of the surviving Paulis. A common Clifford suffix determines
their exposure. The proof averages the full record channel and permits
arbitrary extra phase noise at steps charged zero time.
-/

open Finset Matrix Pauli KrausFamily FlatCircuit Real CliffordRelabel

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {T₂ : ℝ} {ν : PhaseNoise A} {τ : Op A → ℕ}

local notation "H" => A → F2

/-- Time spent moving in this operation. -/
def moving : Op A → ℕ
  | .move _ t => t
  | _ => 0

namespace PhaseNoise

/-- Fourier coefficient of the conditional phase law. -/
noncomputable def bias (ν : PhaseNoise A) (o : Op A) (v : H) : ℝ :=
  ∑ x, ν.weight o x * (-1 : ℝ) ^ (x ⬝ᵥ v).val

theorem abs_bias_le (ν : PhaseNoise A) (o : Op A) (v : H) : |ν.bias o v| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact (sum_congr rfl fun x _ => by
    rw [abs_mul, abs_of_nonneg (ν.nonneg o x), abs_pow, abs_neg, abs_one, one_pow, mul_one]).trans
    (ν.total o)

/-- Each operation attenuates each X component at least as strongly as
independent dephasing for its charged duration `τ o`. -/
def Damped (ν : PhaseNoise A) (T₂ : ℝ) (τ : Op A → ℕ) : Prop :=
  ∀ o v, |ν.bias o v| ≤ exp (-T₂⁻¹ * (τ o * hammingNorm v : ℕ))

theorem damped_of_law
    (h : ∀ o, τ o ≠ 0 → ν.weight o = phaseLaw (fun _ => t2DephasingParam T₂ (τ o))) :
    ν.Damped T₂ τ := by
  intro o v
  by_cases h0 : τ o = 0
  · simpa only [h0, zero_mul, Nat.cast_zero, mul_zero, exp_zero] using ν.abs_bias_le o v
  have he : 1 - 2 * t2DephasingParam T₂ (τ o) = exp (-τ o / T₂) := by
    unfold t2DephasingParam
    ring
  rw [bias, h o h0, character_phaseLaw, prod_const, ← hammingNorm, he,
    ← Real.exp_natCast_mul, abs_of_pos (exp_pos _), Nat.cast_mul]
  exact le_of_eq (congrArg exp (by ring))

theorem MovesDephase.damped (h : ν.MovesDephase T₂) : ν.Damped T₂ moving := by
  refine damped_of_law ?_
  rintro (_ | _ | _ | _ | _) h0 <;> first | exact h _ _ | exact (h0 rfl).elim

theorem storage_damped (hT : 0 < T₂) : (storage A hT).Damped T₂ idle :=
  damped_of_law fun _ _ => rfl

/-- Real-linear probe of a full observable. -/
abbrev Probe (A : Type) := Matrix (A → F2) (A → F2) ℂ →ₗ[ℝ] ℝ

private theorem attenuate_step {o : Op A} {m : FlatCircuit A} (hm : m.MeasHermitian)
    (P : Pauli A) {β : ℝ}
    (h : ∀ F : Probe A, ν.average params ((Machine params A).next c o) σ
        (fun n => F (n.pull (toMatrix P))) = β * F (m.pull (toMatrix P))) (F : Probe A) :
    let E : FlatCircuit A := (Machine params A).emit c o
    ν.average params c (o :: σ) (fun n => F (n.pull (toMatrix P))) =
      ν.bias o (m.pullAut P).x * β * F ((E ++ m).pull (toMatrix P)) := by
  let E : FlatCircuit A := (Machine params A).emit c o
  let G : Probe A := F.comp (E.pull.restrictScalars ℝ)
  let c' := (Machine params A).next c o
  change (∑ x, ν.weight o x * ν.average params c' σ
    (fun n => F ((E ++ kick x :: n).pull (toMatrix P)))) =
      ν.bias o (m.pullAut P).x * β * F ((E ++ m).pull (toMatrix P))
  rw [pull_append E m, bias, Finset.sum_mul, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  let J := G.comp ((pull [kick x]).restrictScalars ℝ)
  have he (n : FlatCircuit A) :
      F ((E ++ kick x :: n).pull (toMatrix P)) = J (n.pull (toMatrix P)) := by
    rw [pull_append, show kick x :: n = [kick x] ++ n from rfl, pull_append]
    rfl
  simp only [he, mul_assoc]
  rw [h J]
  apply congrArg (ν.weight o x * ·)
  change β * G ((pull [kick x]) (m.pull (toMatrix P))) =
    _ * (β * G (m.pull (toMatrix P)))
  rcases pull_pauli hm P with hz | hp
  · simp only [hz, map_zero, mul_zero]
  rw [hp, pull_kick_pauli, map_smul, smul_eq_mul, mul_left_comm]

open scoped Classical in
/-- Cumulative exposure along a successful, fixed schedule. The same
observable-dependent attenuation works for every real-linear probe.
The exposure bound is joint over the normalizer. -/
theorem Damped.attenuation (hν : ν.Damped T₂ τ)
    (hr : Schedule.run (Machine params A) c σ = some tr) (C : StabCode δ)
    [Fintype C.normalizer] (f : δ ↪ A) :
    ∃ X : C.normalizer → ℕ, Exposed C.numLogical (σ.map τ).sum X ∧
      ∀ P : C.normalizer, ∃ β : ℝ, |β| ≤ exp (-T₂⁻¹ * X P) ∧
        ∀ F : Probe A, ν.average params c σ
          (fun n => F (n.pull (toMatrix (extP f P.val)))) =
          β * F (tr.moments.flatten.pull (toMatrix (extP f P.val))) := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    exact ⟨_, Exposed.zero _, fun P => ⟨1, by simp, fun F => by rw [one_mul]; rfl⟩⟩
  | cons o os ih =>
    obtain ⟨_, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    let m : FlatCircuit A := tr'.moments.flatten
    have hm : m.MeasHermitian := (run_causal hr').hermitian
    obtain ⟨X, hX, hx⟩ := ih hr'
    let Y := fun P : C.normalizer => τ o * hammingNorm (m.pullAut (extP f P.val)).x
    refine ⟨Y + X, (clifford_exposed C f m.pullAut (τ o)).add hX, ?_⟩
    intro P
    obtain ⟨β, hb, h⟩ := hx P
    refine ⟨ν.bias o (m.pullAut (extP f P.val)).x * β, ?_, ?_⟩
    · rw [abs_mul, Pi.add_apply, Nat.cast_add, mul_add, exp_add]
      exact mul_le_mul (hν o _) hb (abs_nonneg _) (exp_pos _).le
    intro F
    rw [flatten_step]
    exact attenuate_step (o := o) hm (extP f P.val) h F

end PhaseNoise

end AtomArray.Transport
