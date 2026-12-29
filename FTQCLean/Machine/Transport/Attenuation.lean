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
signals of the surviving Paulis. The suffix and the linear record signs determine
their exposure. The proof averages the full record channel and permits
arbitrary extra phase noise at steps charged zero time.
-/

open Finset Matrix Pauli KrausFamily FlatCircuit Real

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

local notation "Mat" => Matrix (A → F2) (A → F2) ℂ
local notation "D" => Symp δ F2

private theorem Damped.factor (hν : ν.Damped T₂ τ) (o : Op A) (T : PauliPath δ A)
    [Fintype ↥(Symp.dual T.live)] {X : Pauli δ → Mat} (ht : T.Tracks X) (P : Pauli δ) :
    ∃ γ : ℝ, |γ| ≤ exp (-T₂⁻¹ * (τ o * hammingNorm (T.observe P.toSymp) : ℕ)) ∧
      ∀ G : Probe A, (∑ x, ν.weight o x * G ((pull [kick x]) (X P))) = γ * G (X P) := by
  rcases ht P with hz | ⟨hv, Q, he, hq⟩
  · exact ⟨0, by rw [abs_zero]; exact (exp_pos _).le, fun G => by simp [hz]⟩
  rw [T.observe_weight hv, ← hq, GenPauli.x_toSymp, he]
  refine ⟨ν.bias o Q.x, hν o Q.x, fun G => ?_⟩
  simp only [bias, pull_kick_pauli, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc]

private theorem attenuate_step {o : Op A} {m : FlatCircuit A} (u : ℕ → D) (v : D)
    (Z : Mat) {β γ : ℝ}
    (h : ∀ F : Probe A, ν.average params ((Machine params A).next c o) σ
        (fun n => F (n.parityPull (fun i => u (i + numMeas ((Machine params A).emit c o))) v Z)) =
      β * F (m.parityPull (fun i => u (i + numMeas ((Machine params A).emit c o))) v Z))
    (hg : let Y := m.parityPull (fun i => u (i + numMeas ((Machine params A).emit c o))) v Z
      ∀ G : Probe A, (∑ x, ν.weight o x * G ((pull [kick x]) Y)) = γ * G Y)
    (F : Probe A) :
    let E : FlatCircuit A := (Machine params A).emit c o
    ν.average params c (o :: σ) (fun n => F (n.parityPull u v Z)) =
      β * γ * F ((E ++ m).parityPull u v Z) := by
  let E : FlatCircuit A := (Machine params A).emit c o
  let u' := fun i => u (i + E.numMeas)
  let G : Probe A := F.comp ((E.parityPull u v).restrictScalars ℝ)
  let c' := (Machine params A).next c o
  change (∑ x, ν.weight o x * ν.average params c' σ
    (fun n => F ((E ++ kick x :: n).parityPull u v Z))) =
      β * γ * F ((E ++ m).parityPull u v Z)
  rw [parityPull_append E m, mul_assoc]
  change _ = β * (γ * G (m.parityPull u' v Z))
  erw [← hg G, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  let J := G.comp ((pull [kick x]).restrictScalars ℝ)
  have he (n : FlatCircuit A) :
      F ((E ++ kick x :: n).parityPull u v Z) = J (n.parityPull u' v Z) := by
    rw [parityPull_append, show kick x :: n = [kick x] ++ n from rfl, parityPull_append,
      parityPull_unrecorded (m := [kick x]) rfl]
    rfl
  simp only [he]
  erw [h J, mul_left_comm]
  rfl

/-- Cumulative attenuation for linear signs of all measured bits. Each
observable is attenuated by the same factor for all real-linear probes.
The exposure bound is joint over the tested Pauli subspace. -/
theorem Damped.attenuation (hν : ν.Damped T₂ τ)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (V : Submodule F2 D) [Fintype ↥(ofSympSubmodule V)]
    {T : PauliPath δ A} {Z : Pauli δ → Mat} (hz : T.Tracks Z) (u : ℕ → D) :
    ∃ X : ofSympSubmodule V → ℕ, Exposed (Symp.pairCount V) (σ.map τ).sum X ∧
      ∀ P : ofSympSubmodule V, ∃ β : ℝ, |β| ≤ exp (-T₂⁻¹ * X P) ∧
        ∀ F : Probe A, ν.average params c σ
          (fun n => F (n.parityPull u P.val.toSymp (Z P.val))) =
          β * F (tr.moments.flatten.parityPull u P.val.toSymp (Z P.val)) := by
  classical
  induction σ generalizing c tr u with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at hr
    subst tr
    exact ⟨_, Exposed.zero _, fun P => ⟨1, by simp, fun F => by rw [one_mul]; rfl⟩⟩
  | cons o os ih =>
    obtain ⟨_, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
    let u' := fun i => u (i + numMeas ((Machine params A).emit c o))
    obtain ⟨T', ht⟩ := hz.circuit (run_causal hr').hermitian u'
    obtain ⟨X, hX, hx⟩ := ih hr' u'
    refine ⟨_, (path_exposed V T' (τ o)).add hX, ?_⟩
    intro P
    obtain ⟨β, hb, h⟩ := hx P
    obtain ⟨γ, hg, he⟩ := hν.factor o T' ht P.val
    refine ⟨β * γ, ?_, ?_⟩
    · rw [abs_mul, Pi.add_apply, Nat.cast_add, mul_add, exp_add, mul_comm |β|]
      exact mul_le_mul hg hb (abs_nonneg _) (exp_pos _).le
    intro F
    rw [flatten_step]
    exact attenuate_step (o := o) u P.val.toSymp (Z P.val) h he F

end PhaseNoise

end AtomArray.Transport
