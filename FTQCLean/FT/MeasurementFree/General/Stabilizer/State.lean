/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Logical
/-!
# Encoded states with errors under the measurement of logical operators (Sections 10.2 and 13.3)

Gottesman, Sections 10.2, 12.2.3 and 13.3. The space `ES d R 𝓚` is spanned by the encodings of the
logical states of `𝓚` with errors on at most `R` qubits, the other qubits being in basis states.
A measurement of a logical operator, the application of a logical Pauli operator, and the
correction of errors map these spaces to each other.

## Main statements

* `lm_ES`, `pau_ES`: the measurement and the application of a logical Pauli operator with `s`
  faults add at most `s` errors.
* `ecL`, `ec_any`, `ec_good`: the error correction with `s ≤ t` faults gives an encoded state with
  at most `s` errors from any state; it preserves the logical state if the errors and the faults
  are at most `t` (Gottesman, Definitions 10.17, 10.18).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, 10.17, 10.18, Sections 12.2.3, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire
open PauliFrame.ECCircuit (sgn sgn_add sgn_zero sgn_mul_self)

variable {ι κ Λ lam Bc V J : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} {Cl : Type} [DecidableEq Cl] (cl : ι → Cl)
  (F : S.Frame lam κ) (z₀ : F.toLogicalFrame.ZeroState)

/-- **The encodings of the logical states of `𝓚` with errors in at most `R` columns** (Gottesman,
Section 10.2), where `cl` gives the column of each qubit of the code, the data qubits being `d`,
and their combinations. -/
noncomputable def ES (d : Λ × ι ↪ V) (R : ℕ) (𝓚 : Set (Matrix (Λ × lam → F2) J ℂ)) :
    Submodule ℂ (Matrix (V → F2) J ℂ) :=
  Submodule.span ℂ {N | ∃ (y : V → F2) (E : Pauli (Λ × ι)) (K : Matrix (Λ × lam → F2) J ℂ),
    colWt (Prod.map id cl) E ≤ R ∧ K ∈ 𝓚 ∧ N = ket d y (toMatrix E * (encP F z₀ 0 * K))}

variable {cl F z₀} {d : Λ × ι ↪ V} {R : ℕ} {𝓚 𝓚' : Set (Matrix (Λ × lam → F2) J ℂ)}

/-- An encoded state with errors up to a scalar. -/
theorem ket_mem_ES {y : V → F2} {E : Pauli (Λ × ι)} {K : Matrix (Λ × lam → F2) J ℂ}
    (hE : colWt (Prod.map id cl) E ≤ R) (hK : K ∈ Submodule.span ℂ 𝓚) :
    ket d y (toMatrix E * (encP F z₀ 0 * K)) ∈ ES cl F z₀ d R 𝓚 := by
  induction hK using Submodule.span_induction with
  | mem K hK => exact Submodule.subset_span ⟨y, E, K, hE, hK, rfl⟩
  | zero =>
    rw [Matrix.mul_zero, Matrix.mul_zero, ket_zero]
    exact zero_mem _
  | add K K' _ _ h h' =>
    rw [Matrix.mul_add, Matrix.mul_add, ket_add]
    exact add_mem h h'
  | smul c K _ h =>
    rw [Matrix.mul_smul, Matrix.mul_smul, ket_smul]
    exact Submodule.smul_mem _ c h

/-- More errors, more logical states. -/
theorem ES_mono {R' : ℕ} (hR : R ≤ R') (h : 𝓚 ⊆ Submodule.span ℂ 𝓚') :
    ES cl F z₀ d R 𝓚 ≤ ES cl F z₀ d R' 𝓚' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, E, K, hE, hK, rfl⟩
  exact ket_mem_ES (hE.trans hR) (h hK)

variable [Fintype κ] [DecidableEq κ] [DecidableEq V] [Fintype V] {θ : Bc → F2}
  {w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V} {t : ℕ} {x₀ : Λ × ι}
  {Lc : List (Option Bc × Pauli (Λ × lam))} {l s : ℕ} {r r' : ℕ → F2}
  {M : Matrix (V → F2) (V → F2) ℂ} {N : Matrix (V → F2) J ℂ} {C₀ : Type} [DecidableEq C₀]
  {p : V → C₀}

omit [DecidableEq κ] [Fintype κ] [DecidableEq V] [Fintype V] in
/-- A state with the syndromes `σ` and further errors is an encoded state with errors. -/
theorem ket_errC_mem_ES {y : V → F2} {E : Pauli (Λ × ι)} {σ : Λ → κ → F2}
    {K : Matrix (Λ × lam → F2) J ℂ}
    (hE : colWt (Prod.map id cl) E + colWt (Prod.map id cl) (errC F σ) ≤ R)
    (hK : K ∈ Submodule.span ℂ 𝓚) :
    ket d y (toMatrix E * (encP F z₀ σ * K)) ∈ ES cl F z₀ d R 𝓚 := by
  rw [← toMatrix_errC, Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix E), ← map_mul]
  exact ket_mem_ES ((colWt_mul_le _ _ _).trans hE) hK

/-- **The measurement of a logical operator** on encoded states with errors (Gottesman,
Sections 12.2.3, 13.3). -/
theorem lm_ES (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1)) {P : Pauli (Λ × lam)}
    (hP : enV θ Lc = P) (hP2 : P * P = 1) (h : MRun p θ l (lm F w t x₀ Lc l) s r r' M)
    (hR : R + s ≤ t) (hN : N ∈ ES cl F z₀ (dW w) R 𝓚) :
    M * N ∈ ES cl F z₀ (dW w) (R + s)
      ((fun K => (1 + sgn (lB F w t x₀ Lc l P r') • toMatrix P) * K) '' 𝓚) := by
  refine mul_mem_of_span ?_ hN
  rintro _ ⟨y, E, K, hE, hK, rfl⟩
  refine Submodule.span_le.2 ?_ (lm_good z₀ hw hF hd hP hP2 h hR hE y K)
  rintro _ ⟨y', E', -, hE', rfl⟩
  exact ket_errC_mem_ES hE' (Submodule.subset_span ⟨K, hK, rfl⟩)

omit [DecidableEq κ] [Fintype κ] in
/-- **The application of a logical Pauli operator** to encoded states with errors. -/
theorem pau_ES (hw : Spaced p (Prod.map id cl) w) {C : (ℕ → F2) → (Bc → F2) → Pauli (Λ × lam)}
    (h : MRun p θ l (pau (dW w) fun r θ => lop F Λ (C r θ)) s r r' M)
    (hN : N ∈ ES cl F z₀ (dW w) R 𝓚) :
    M * N ∈ ES cl F z₀ (dW w) (R + s) ((fun K => toMatrix (C r θ) * K) '' 𝓚) := by
  refine mul_mem_of_span ?_ hN
  rintro _ ⟨y, E, K, hE, hK, rfl⟩
  refine Submodule.span_le.2 ?_ (pau_run (fun _ _ => hw.dat) h y _).2
  rintro _ ⟨y', E', hE', rfl⟩
  obtain ⟨c, hc⟩ := toMatrix_swap (lop F Λ (C r θ)) E
  have h1 : toMatrix E' * (toMatrix (lop F Λ (C r θ)) *
      (toMatrix E * (encP F z₀ (0 : Λ → κ → F2) * K))) =
        c • (toMatrix (E' * E) * (encP F z₀ (0 : Λ → κ → F2) * (toMatrix (C r θ) * K))) := by
    rw [← Matrix.mul_assoc (toMatrix (lop F Λ _)), hc, ← Matrix.mul_assoc
      (encP F z₀ 0), ← lop_mul_encP_zero, map_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [h1, ket_smul]
  exact Submodule.smul_mem _ _ (ket_mem_ES ((colWt_mul_le _ _ _).trans (by omega))
    (Submodule.subset_span ⟨K, hK, rfl⟩))

/-! ### Error correction -/

variable (F w t x₀) in
/-- **The error correction** (Gottesman, Section 12.2.3): the generators of the stabilizer are
measured repeatedly, and the operator of the table for the syndromes is undone. -/
noncomputable def ecL : List (MLoc V Bc) :=
  lm F w t x₀ [] 0 ++
    pau (dW w) fun r _ => (errC F (lS F w t x₀ ([] : List (Option Bc × Pauli (Λ × lam))) 0 r))⁻¹

omit [DecidableEq κ] [Fintype κ] in
/-- The correction of the error found. -/
theorem corr_mul (E' E'' : Pauli (Λ × ι)) (σ : Λ → κ → F2) (K : Matrix (Λ × lam → F2) J ℂ) :
    ∃ c : ℂ, toMatrix E'' * (toMatrix (errC F σ)⁻¹ * (toMatrix E' * (encP F z₀ σ * K))) =
      c • (toMatrix (E'' * E') * (encP F z₀ (0 : Λ → κ → F2) * K)) := by
  obtain ⟨c, hc⟩ := toMatrix_swap (errC F σ)⁻¹ E'
  refine ⟨c, ?_⟩
  rw [← Matrix.mul_assoc (toMatrix (errC F σ)⁻¹), hc, ← toMatrix_errC, map_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (toMatrix (errC F σ)⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mul]

/-- **The error correction of any state** with `s ≤ t` faults gives an encoded state with at most
`s` errors (Gottesman, Definition 10.17). -/
theorem ec_any (z₀ : F.toLogicalFrame.ZeroState) (hw : Spaced p (Prod.map id cl) w)
    (h : MRun p θ 0 (ecL F w t x₀) s r r' M)
    (hs : s ≤ t) (z : V → F2) (T : Matrix (Λ × ι → F2) J ℂ) :
    M * ket (dW w) z T ∈ ES cl F z₀ (dW w) s Set.univ := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
  rw [Matrix.mul_assoc]
  refine mul_mem_of_span ?_ (lm_any z₀ hw (by simp [enV]) h1 (by omega) z T)
  rintro _ ⟨z', E', K, hE', rfl⟩
  refine Submodule.span_le.2 ?_ (pau_run (fun _ _ => hw.dat) h2 z' _).2
  rintro _ ⟨z'', E'', hE'', rfl⟩
  obtain ⟨c, hc⟩ := corr_mul (z₀ := z₀) E' E''
    (lS F w t x₀ ([] : List (Option Bc × Pauli (Λ × lam))) 0 r₁) K
  rw [hc, ket_smul]
  exact Submodule.smul_mem _ _ (ket_mem_ES ((colWt_mul_le _ _ _).trans (by omega))
    (Submodule.subset_span (Set.mem_univ K)))

/-- **The error correction of an encoded state with `R` errors**, with `s` faults, `R + s ≤ t`,
preserves the logical state and leaves at most `s` errors (Gottesman, Definitions 10.17,
10.18). -/
theorem ec_good (hw : Spaced p (Prod.map id cl) w) (hF : F.IsMinCol cl)
    (hd : S.ColDistGE cl (2 * t + 1))
    (h : MRun p θ 0 (ecL F w t x₀) s r r' M) (hR : R + s ≤ t) (hN : N ∈ ES cl F z₀ (dW w) R 𝓚) :
    M * N ∈ ES cl F z₀ (dW w) s 𝓚 := by
  obtain ⟨s₁, s₂, r₁, M₁, M₂, h1, h2, rfl, rfl⟩ := MRun.append_inv h
  refine mul_mem_of_span ?_ hN
  rintro _ ⟨y, E, K, hE, hK, rfl⟩
  rw [Matrix.mul_assoc]
  refine mul_mem_of_span ?_ (lm_good z₀ hw hF hd (P := 1) rfl (one_mul 1) h1 (by omega) hE y K)
  rintro _ ⟨z', E', hE', -, rfl⟩
  refine Submodule.span_le.2 ?_ (pau_run (fun _ _ => hw.dat) h2 z' _).2
  rintro _ ⟨z'', E'', hE'', rfl⟩
  obtain ⟨c, hc⟩ := corr_mul (z₀ := z₀) E' E''
    (lS F w t x₀ ([] : List (Option Bc × Pauli (Λ × lam))) 0 r₁)
    ((1 + sgn (lB F w t x₀ ([] : List (Option Bc × Pauli (Λ × lam))) 0 1 r₁) • toMatrix 1) * K)
  rw [hc, ket_smul]
  refine Submodule.smul_mem _ _ (ket_mem_ES ((colWt_mul_le _ _ _).trans (by omega)) ?_)
  rw [map_one, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hK' := Submodule.subset_span (R := ℂ) hK
  exact add_mem hK' (Submodule.smul_mem _ _ hK')

end StabKit

end HilbertMB
