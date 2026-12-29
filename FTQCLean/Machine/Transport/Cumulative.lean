/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Attenuation

/-!
# Cumulative dephasing converse for syndrome extraction

For a fixed schedule the best possible reference score without a final
correction is at most the identity-storage fidelity of the logical qubits
for the entire charged time. This holds at any array size, even allowing
the syndrome report to use all discarded bits and the hidden noise pattern.
-/

open Finset Matrix Pauli KrausFamily FlatCircuit Real CliffordRelabel

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {T₂ : ℝ} {ν : PhaseNoise A} {τ : Op A → ℕ} {C : StabCode δ} {M : B → Pauli δ}

namespace PhaseNoise

theorem average_sum_bound {I : Type} [Fintype I] (ν : PhaseNoise A)
    (params : Params) (c : Conf A) (σ : List (Op A)) {b : ℝ}
    (F : FlatCircuit A → ℝ) (G : I → FlatCircuit A → ℝ)
    (h : ∀ m, b * F m ≤ ∑ i, G i m) :
    b * ν.average params c σ F ≤ ∑ i, ν.average params c σ (G i) := by
  induction σ generalizing c F G with
  | nil => exact h []
  | cons o os ih =>
    simp only [average, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [mul_left_comm, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ _ _ fun m => h _) (ν.nonneg _ _)

/-- Read off a Pauli transfer coefficient from the full observable. -/
noncomputable def transferProbe (g : δ ↪ A) (a : A → F2) (R : Pauli δ) : Probe A where
  toFun X := (basisTrace g a (X * (placeData g (toMatrix R))ᴴ)).re
  map_add' X Y := by
    simp only [basisTrace, Matrix.add_mul, Matrix.add_apply, sum_add_distrib, Complex.add_re]
  map_smul' r X := by
    simp only [basisTrace, Matrix.smul_mul, Matrix.smul_apply, ← Finset.smul_sum, Complex.smul_re,
      RingHom.id_apply]

theorem transferProbe_apply (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2) (P R : Pauli δ) :
    transferProbe g a R (m.pull (toMatrix (extP f P))) =
      ((dataFamily m g f a univ).transfer (toMatrix P) (toMatrix R)).re := by
  rw [dataFamily_transfer, placeData_toMatrix]
  rfl

theorem transferProbe_bound {m : FlatCircuit A} (hm : m.MeasHermitian)
    (g f : δ ↪ A) (a : A → F2) (P : Pauli δ) :
    |transferProbe g a P (m.pull (toMatrix (extP f P)))| ≤ Fintype.card (δ → F2) := by
  rw [transferProbe_apply]
  exact (Complex.abs_re_le_norm _).trans
    ((dataFamily_isTP hm g f a).norm_transfer_le
      (toMatrix_mem_unitaryGroup _) (toMatrix_mem_unitaryGroup _))

/-- Lift observable bounds to an averaged test. No independence between
observables is required. -/
theorem average_test {I : Type} [Fintype I] [Nonempty I] {k : ℕ} {D : ℝ}
    (ν : PhaseNoise A) (params : Params) (c : Conf A) (σ : List (Op A))
    (F : FlatCircuit A → ℝ) (G : I → FlatCircuit A → ℝ)
    (ht : ∀ m, (Fintype.card I * D : ℝ) * F m ≤ ∑ i, G i m) (hD : 0 < D)
    {t : ℕ} {X : I → ℕ} (hX : Exposed k t X) {s : ℝ} (hs : 0 ≤ s)
    (he : ∀ i, ν.average params c σ (G i) ≤ exp (-s * X i) * D) :
    ν.average params c σ F ≤ ((1 + exp (-s * t)) / 2) ^ k := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card I * D : ℝ))
  refine (ν.average_sum_bound params c σ F G ht).trans ((sum_le_sum fun i _ => he i).trans ?_)
  rw [← Finset.sum_mul, mul_right_comm (Fintype.card I : ℝ)]
  exact mul_le_mul_of_nonneg_right (hX s hs) hD.le

open scoped Classical in
/-- The entire moving time matters for an uncorrected quantum output.
Arbitrary classical reporting cannot reverse the attenuation of the
normalizer. The reporter may even see the hidden Pauli insertions. -/
theorem Damped.syndrome_bound (hν : ν.Damped T₂ τ) (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : A → F2)
    (report : ∀ m, Reporter B m f) :
    ν.average params c σ (fun m => syndromeScore M m g f a (report m)) ≤
      ((1 + exp (-T₂⁻¹ * (σ.map τ).sum)) / 2) ^ C.numLogical := by
  let D := Fintype.card (δ → F2)
  let N := Fintype.card C.normalizer
  let F := fun m => syndromeScore M m g f a (report m)
  let G := fun (P : C.normalizer) (m : FlatCircuit A) =>
    transferProbe g a P.val (m.pull (toMatrix (extP f P.val)))
  have ht (m : FlatCircuit A) : (N * D : ℝ) * F m ≤ ∑ P, G P m := by
    simp only [G, transferProbe_apply, mul_assoc, mul_comm (D : ℝ)]
    exact hM.normalizer_test (dataFamily m g f a univ) (fun i => report m i.1.val i.2)
  obtain ⟨X, hX, hx⟩ := hν.attenuation hr C f
  have he (P : C.normalizer) : ν.average params c σ (G P) ≤ exp (-T₂⁻¹ * X P) * D := by
    obtain ⟨β, hb, h⟩ := hx P
    rw [show ν.average params c σ (G P) = _ from h (transferProbe g a P.val)]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hb (transferProbe_bound (m := tr.moments.flatten)
      (run_causal hr).hermitian g f a P.val) (abs_nonneg _) (exp_pos _).le
  exact ν.average_test params c σ F G ht (by unfold D; positivity) hX (by positivity) he

end PhaseNoise

end AtomArray.Transport
