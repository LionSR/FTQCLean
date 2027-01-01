/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.CheckBound
import FTQCLean.Machine.Transport.Dephasing.HiddenChecks
import FTQCLean.Machine.Transport.Dephasing.SiteLaw

/-!
# From missing checks to measured defect statistics

The test at parameter `p` is the probability generating function of the
number of violated checks. It pays `log (2 / (1 + p))` per missing
stabilizer. With a positive spatial deficit this controls the entire low
energy tail, even when the probability of the exact code space is tiny.
-/

open Real Finset FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  [Fintype B] [DecidableEq B] {C : StabCode δ} {G : B → Pauli δ}
  {params : Params} {c : Conf A} {σ : List (Op A)} {ν : Conf A → PhaseNoise A}
  {q p : ℝ}

theorem CheckBound.defects (hG : C.IsGeneratedBy G) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (hp : 0 ≤ p) (hp' : p < 1) :
    CheckBound C f (log (2 / (1 + p))) (defectTest G g f a F x (p ^ ·)) := by
  refine ⟨log_pos ((one_lt_div (by positivity)).mpr (by linarith)), ?_, fun L => ?_⟩
  · exact log_le_log (by positivity) (div_le_self (by norm_num) (by linarith))
  rw [exp_natCast_mul, exp_log (by positivity), div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), one_mul]
  exact MaskedLayer.defect_moment L hG g f a F x hp hp'.le

namespace PhaseNoise

/-- Hidden phase noise commutes with finite linear combinations of output tests. -/
theorem evolve_weighted {I : Type} [Fintype I] (w : I → ℝ)
    (U : I → FlatCircuit A → ℝ) :
    evolve ν params c σ (fun m => ∑ i, w i * U i m) =
      ∑ i, w i * evolve ν params c σ (U i) := by
  induction σ generalizing c U with
  | nil => rfl
  | cons o σ ih =>
    simp only [evolve, mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    let E : FlatCircuit A := (Machine params A).emit c o
    refine sum_congr rfl fun i _ => ?_
    rw [ih (c := (Machine params A).next c o)
      (fun j m => U j (E ++ kick i :: m)), mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm ..

private theorem evolve_one (U : FlatCircuit A → ℝ) (hU : ∀ m, m.MeasHermitian → U m = 1) :
    evolve ν params c σ U = 1 := by
  induction σ generalizing c U with
  | nil => exact hU [] trivial
  | cons o σ ih =>
    rw [evolve, ← (ν c).total o]
    let E : FlatCircuit A := (Machine params A).emit c o
    refine sum_congr rfl fun i _ => ?_
    rw [ih (c := (Machine params A).next c o) (fun m => U (E ++ kick i :: m))
      (fun m hm => hU _ ((measHermitian_append_iff _ _).mpr
        ⟨Machine.emit_measHermitian c o, hm⟩)), mul_one]

/-- Distribution on the *actual* simultaneous check outcomes. The noise
is hidden and the Pauli frame sees only the public record and final readout. -/
noncomputable def outputLaw (ν : Conf A → PhaseNoise A) (params : Params) (c : Conf A)
    (σ : List (Op A)) (G : B → Pauli δ) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (s : B → F2) : ℝ :=
  evolve ν params c σ fun m => (corrected m g f a F).syndromeLaw G x s

omit [Fintype B] [DecidableEq B] in
theorem outputLaw_nonneg (G : B → Pauli δ) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (s : B → F2) :
    0 ≤ outputLaw ν params c σ G g f a F x s := by
  suffices ∀ U : FlatCircuit A → ℝ, (∀ m, 0 ≤ U m) → 0 ≤ evolve ν params c σ U from
    this _ fun _ => syndromeLaw_nonneg ..
  induction σ generalizing c with
  | nil => exact fun _ h => h []
  | cons o σ ih =>
    intro U hu
    rw [evolve]
    exact sum_nonneg fun i _ => mul_nonneg ((ν c).nonneg o i) (ih _ fun _ => hu _)

theorem outputLaw_expectation (G : B → Pauli δ) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) (u : ℕ → ℝ) :
    ∑ s, u (hammingNorm s) * outputLaw ν params c σ G g f a F x s =
      evolve ν params c σ (defectTest G g f a F x u) :=
  (evolve_weighted (fun s => u (hammingNorm s))
    (fun s m => (corrected m g f a F).syndromeLaw G x s)).symm

theorem sum_outputLaw (hG : C.IsGeneratedBy G) (g f : δ ↪ A) (a : A → F2)
    (F : List F2 → Outside f → Pauli δ) (x : δ → F2) :
    ∑ s, outputLaw ν params c σ G g f a F x s = 1 := by
  have he := outputLaw_expectation (ν := ν) (params := params) (c := c) (σ := σ)
    G g f a F x (fun _ => 1)
  simp only [one_mul] at he
  refine he.trans (evolve_one _ fun m hm => ?_)
  have ht : (corrected m g f a F).IsTP := (dataFamily_isTP hm g f a).unframe _
  simp only [defectTest, KrausFamily.defects, one_mul, sum_syndromeLaw _ hG,
    ht.adjoint_one, Matrix.one_apply_eq, Complex.one_re]

end PhaseNoise

open PhaseNoise

/-- Control of the generating function, with `q` effective missing checks. -/
theorem CheckDeficit.moment {f : δ ↪ A} (h : CheckDeficit C f (evolve ν params c σ) q)
    (hG : C.IsGeneratedBy G) (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ)
    (x : δ → F2) (hp : 0 ≤ p) (hp' : p < 1) :
    ∑ s, p ^ hammingNorm s * outputLaw ν params c σ G g f a F x s ≤
      exp (-(q * log (2 / (1 + p)))) := by
  rw [outputLaw_expectation G g f a F x (p ^ ·)]
  exact h (CheckBound.defects hG g f a F x hp hp')

end AtomArray.Transport
