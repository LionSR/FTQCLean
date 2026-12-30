/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.ControlThreshold
import FTQCLean.Quantum.Code.Subsystem.InvariantGauge

/-!
# A qubit with a clock measured at its last position

The register consists of a qubit and a clock with positions 0 to d.
With probability one half nothing happens. Otherwise, positions below
d advance by one, and at d the qubit is measured in the standard basis.
No outcome is available to the controller.

We first construct the channel and a family of codes. The upper bound
on storage time, allowing arbitrary encodings, is in `ClockLifetime`.
-/

open Matrix OperatorQEC
open scoped Kronecker

noncomputable section

namespace Reliability.ExactMemory.MeasuredClock

abbrev Time (d : ℕ) := Fin (d + 1)
abbrev Space (d : ℕ) := Bool × Time d

/-- The unilateral shift, zero on the last clock vector. -/
def shift (d : ℕ) : Matrix (Time d) (Time d) ℂ :=
  basisInclusion (Fin.succEmb d) * (basisInclusion Fin.castSuccEmb)ᴴ

/-- Projection on a single qubit value at the last position. -/
def read (d : ℕ) (q : Bool) : Matrix (Space d) (Space d) ℂ :=
  single (q, Fin.last d) (q, Fin.last d) 1

/-- The common phase is immaterial. This choice keeps the entries
in the Gaussian rationals. -/
def c : ℂ := (1 + Complex.I) / 2

theorem norm_c : star c * c + star c * c = 1 := by
  simp only [c, star_div₀, star_add, star_one, star_ofNat, Complex.star_def, Complex.conj_I]
  linear_combination -1 / 2 * Complex.I_sq

theorem c_ne : c ≠ 0 := by
  intro h
  have := norm_c
  simp [h] at this

def raw (d : ℕ) : Option (Option Bool) → Matrix (Space d) (Space d) ℂ
  | none => 1
  | some none => (1 : Matrix Bool Bool ℂ) ⊗ₖ shift d
  | some (some q) => read d q

def noise (d : ℕ) : KrausFamily (Space d) (Space d) :=
  ⟨Option (Option Bool), fun i ↦ c • raw d i⟩

variable {d g : ℕ}

theorem shift_apply (i : Time d) (j : Fin d) :
    shift d i j.castSucc = if i = j.succ then 1 else 0 := by
  exact (mul_conjTranspose_basisInclusion_apply_self Fin.castSuccEmb
    (basisInclusion (Fin.succEmb d)) i j).trans (by simp [basisInclusion, Matrix.one_apply])

theorem shift_last (i : Time d) : shift d i (Fin.last d) = 0 := by
  apply mul_conjTranspose_basisInclusion_apply_of_notMem
  rintro ⟨j, hj⟩
  exact j.castSucc_ne_last hj

theorem shift_effect (d : ℕ) :
    (shift d)ᴴ * shift d + single (Fin.last d) (Fin.last d) 1 = 1 := by
  have he : (basisInclusion (Fin.succEmb d))ᴴ * basisInclusion (Fin.succEmb d) = 1 :=
    basisInclusion_isIsometry _
  rw [shift, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (basisInclusion (Fin.succEmb d)), he, Matrix.one_mul]
  ext i j
  induction j using Fin.lastCases with
  | last =>
    rw [Matrix.add_apply, mul_conjTranspose_basisInclusion_apply_of_notMem]
    · simp [Matrix.single_apply, Matrix.one_apply, eq_comm]
    · rintro ⟨j, hj⟩
      exact j.castSucc_ne_last hj
  | cast j =>
    rw [Matrix.add_apply]
    have hj := mul_conjTranspose_basisInclusion_apply_self Fin.castSuccEmb
      (basisInclusion Fin.castSuccEmb) i j
    simp only [Fin.coe_castSuccEmb] at hj
    rw [hj]
    simp [basisInclusion, ne_comm, Matrix.one_apply]

theorem read_effect (d : ℕ) :
    (read d true)ᴴ * read d true + (read d false)ᴴ * read d false =
      (1 : Matrix Bool Bool ℂ) ⊗ₖ single (Fin.last d) (Fin.last d) (1 : ℂ) := by
  unfold read
  simp only [conjTranspose_single, star_one, single_mul_single_same, one_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  cases a <;> cases b <;> simp [Matrix.single_apply]

theorem tp (d : ℕ) : (noise d).IsTP := by
  have he : ((1 : Matrix Bool Bool ℂ) ⊗ₖ shift d)ᴴ * ((1 : Matrix Bool Bool ℂ) ⊗ₖ shift d) +
      ((read d true)ᴴ * read d true + (read d false)ᴴ * read d false) = 1 := by
    rw [read_effect, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      one_mul, ← kronecker_add, shift_effect, one_kronecker_one]
  change ∑ i, (c • raw d i)ᴴ * (c • raw d i) = 1
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Finset.smul_sum, Fintype.sum_option, Fintype.sum_bool, raw, conjTranspose_one, one_mul]
  rw [he, smul_add, ← add_smul, mul_comm c, norm_c, one_smul]

/-- A round without a disposable auxiliary system. -/
def round (d : ℕ) : Round (Space d) :=
  ⟨Space d, noise d, tp d, 1⟩

theorem raw_mem (d : ℕ) (i : Option (Option Bool)) :
    raw d i ∈ Submodule.span ℂ (Set.range (noise d).op) := by
  have h : c • raw d i ∈ Submodule.span ℂ (Set.range (noise d).op) :=
    Submodule.subset_span ⟨i, rfl⟩
  simpa only [inv_smul_smul₀ c_ne] using Submodule.smul_mem _ c⁻¹ h

/-- Use the first g positions for the input gauge. -/
def enc (h : g ≤ d + 1) : Matrix (Space d) (Bool × Fin g) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ basisInclusion (Fin.castLEEmb h)

theorem enc_iso (h : g ≤ d + 1) : (enc h)ᴴ * enc h = 1 :=
  IsIsometry.kronecker _ _ (by simp [IsIsometry]) (basisInclusion_isIsometry _)

theorem read_enc (h : g ≤ d) (q : Bool) :
    read d q * enc (Nat.le_succ_of_le h) = 0 := by
  ext x ⟨a, j⟩
  by_cases hx : x = (q, Fin.last d)
  · subst x
    have hj : Fin.last d ≠ Fin.castLE (Nat.le_succ_of_le h) j := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_last, Fin.val_castLE] at hh
      omega
    rw [read, single_mul_apply_same]
    simp [enc, basisInclusion, Matrix.one_apply, hj]
  · exact single_mul_apply_of_ne _ _ _ _ _ hx _

theorem raw_enc (h : g ≤ d) (i : Option (Option Bool)) :
    ∃ B : Matrix (Fin (g + 1)) (Fin g) ℂ,
      raw d i * enc (Nat.le_succ_of_le h) =
        enc (Nat.succ_le_succ h) * ((1 : Matrix Bool Bool ℂ) ⊗ₖ B) := by
  rcases i with _ | (_ | q)
  · refine ⟨basisInclusion Fin.castSuccEmb, ?_⟩
    rw [raw, Matrix.one_mul, enc, enc, ← mul_kronecker_mul, one_mul,
      basisInclusion_mul_basisInclusion]
    rfl
  · refine ⟨basisInclusion (Fin.succEmb g), ?_⟩
    rw [raw, enc, enc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      basisInclusion_mul_basisInclusion]
    congr 1
    ext x j
    rw [mul_basisInclusion_apply]
    have he := shift_apply x (Fin.castLE h j)
    exact he.trans (by simp [basisInclusion, Matrix.one_apply, Fin.ext_iff])
  · exact ⟨0, by rw [raw, read_enc h]; simp⟩

/-- At every step the gauge can be enlarged by one position. -/
theorem step (hg : 0 < g) (h : g ≤ d) : Step Bool g (round d) (g + 1) := by
  let : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  have hw := enc_iso (Nat.le_succ_of_le h)
  have hv := enc_iso (Nat.succ_le_succ h)
  have ht : Transmits (noise d) (enc (Nat.le_succ_of_le h)) (enc (Nat.succ_le_succ h)) := by
    refine transmits_of_kraus hw hv (tp d) fun i ↦ ?_
    obtain ⟨B, hb⟩ := raw_enc h i
    refine ⟨c • B, ?_⟩
    rw [show (noise d).op i = c • raw d i from rfl]
    rw [Matrix.smul_mul, hb, kronecker_smul, Matrix.mul_smul]
  exact ⟨hg, fits_of_embedding (Nat.succ_pos g) hv, (Nat.mul_one _).ge, _, hw,
    ht.correctable hv, by simpa [round] using ht.outputRank_le⟩
end Reliability.ExactMemory.MeasuredClock
