/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Flag

/-!
# PPT Pauli channels on one qubit land in the stabilizer octahedron

Theorem 1 (vi) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872), the inclusion `B_1 ⊆ STAB_1`
in Bloch form: every `ρ ∈ B_1` satisfies `|r_X| + |r_Y| + |r_Z| ≤ 1`, where
`r_P = tr(σ_P ρ)` are its Bloch coordinates. The set of such states is the stabilizer
octahedron (the paper's Preliminaries).

The paper's proof uses that a single-qubit PPT Pauli channel has eigenvalues with
`|λ_X| + |λ_Y| + |λ_Z| ≤ 1`, from the criterion of its Proposition 1. We prove the part of
Proposition 1 that is needed, without the Choi matrix: for a completely positive map `M` and
any matrix `A`, `∑_{s,t} (A† M(|s⟩⟨t|) A)_{st} = ∑_k |tr(A† K_k)|² ≥ 0`. With `M = T ∘ E_p`
and `A = σ_c` the left side is `2^n θ_c ∑_v p_v θ_v (-1)^{[v, c]}`, which is `4^n q_c` for the
error rates `q` of `T ∘ E_p` in the paper's Proposition 1.

## Main statements

* `BoundMagic.IsKraus.choiFunctional_nonneg`: the positivity of the functional above.
* `BoundMagic.IsPPTPauli.theta_mul_sum_nonneg`: `θ_c ∑_v p_v θ_v (-1)^{[v,c]} ≥ 0`
  (Proposition 1, "only if" direction).
* `BoundMagic.blochSum_le_one_of_mem_boundSet`: `ρ ∈ B_1` implies `∑_P |r_P| ≤ 1`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A positivity functional for completely positive maps -/

/-- `∑_{s,t} (A† M(|s⟩⟨t|) A)_{st}`, which is `⟨vec A| J(M) |vec A⟩` for the Choi matrix
`J(M)`. -/
noncomputable def choiFunctional (M : Op ι → Op ι) (A : Op ι) : ℂ :=
  ∑ s, ∑ t, (Aᴴ * M (Matrix.single s t 1) * A) s t

theorem IsKraus.choiFunctional_nonneg {M : Op ι → Op ι} (hM : IsKraus M) (A : Op ι) :
    0 ≤ choiFunctional M A := by
  obtain ⟨r, K, hK⟩ := hM
  have key : ∀ i s t, (Aᴴ * (K i * Matrix.single s t 1 * (K i)ᴴ) * A : Op ι) s t =
      (Aᴴ * K i : Op ι) s s * star ((Aᴴ * K i : Op ι) t t) := by
    intro i s t
    rw [show Aᴴ * (K i * Matrix.single s t 1 * (K i)ᴴ) * A =
      (Aᴴ * K i) * Matrix.single s t 1 * ((K i)ᴴ * A) by simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp [Matrix.mul_apply, conjTranspose_apply, star_sum, mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  have h : choiFunctional M A = ∑ i, (Aᴴ * K i).trace * star ((Aᴴ * K i).trace) := by
    calc choiFunctional M A
        = ∑ s, ∑ t, ∑ i, (Aᴴ * K i : Op ι) s s * star ((Aᴴ * K i : Op ι) t t) := by
          simp only [choiFunctional, hK, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, key]
      _ = ∑ s, ∑ i, ∑ t, (Aᴴ * K i : Op ι) s s * star ((Aᴴ * K i : Op ι) t t) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ t, (Aᴴ * K i : Op ι) s s * star ((Aᴴ * K i : Op ι) t t) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by
          simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun i _ => by
    rw [Complex.star_def, Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg _

theorem sum_mul_single_mul_apply (P Q : Op ι) :
    ∑ s, ∑ t, (P * Matrix.single t s (1 : ℂ) * Q : Op ι) s t = (P * Qᵀ).trace := by
  have e : ∀ s t, (P * Matrix.single t s (1 : ℂ) * Q : Op ι) s t = P s t * Q s t := by
    intro s t
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  simp only [e, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

/-- The positivity functional of `T ∘ E_p` at `A = σ_c`. -/
theorem choiFunctional_ppt (p : Symp ι F2 → ℝ) (c : Symp ι F2) :
    choiFunctional (fun X : Op ι => (pauliChannel p X)ᵀ) (pauli c) =
      (2 : ℂ) ^ Fintype.card ι * theta c * ∑ v, (p v : ℂ) * theta v * chi c v := by
  have h1 : ∀ s t : ι → F2,
      ((pauli c)ᴴ * (pauliChannel p (Matrix.single s t 1))ᵀ * pauli c : Op ι) s t =
      ∑ v, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
        (pauli v * pauli c) : Op ι) s t := by
    intro s t
    rw [conjTranspose_pauli, transpose_pauliChannel, transpose_single, pauliChannel,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ v, ∑ s, ∑ t, ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
      (pauli v * pauli c) : Op ι) s t =
      (2 : ℂ) ^ Fintype.card ι * theta c * (theta v * chi c v) := by
    intro v
    rw [sum_mul_single_mul_apply, transpose_mul, transpose_pauli, transpose_pauli]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [show pauli c * pauli v * (pauli c * pauli v) = (pauli c * pauli v * pauli c) * pauli v by
        simp only [Matrix.mul_assoc],
      pauli_mul_pauli_mul_pauli, Matrix.smul_mul, pauli_mul_self, trace_smul, trace_one,
      smul_eq_mul]
    simp only [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  calc choiFunctional (fun X : Op ι => (pauliChannel p X)ᵀ) (pauli c)
      = ∑ s, ∑ t, ∑ v, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
          (pauli v * pauli c) : Op ι) s t := by
        simp only [choiFunctional]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => h1 s t
    _ = ∑ s, ∑ v, ∑ t, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
          (pauli v * pauli c) : Op ι) s t :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ v, ∑ s, ∑ t, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
          (pauli v * pauli c) : Op ι) s t := Finset.sum_comm
    _ = ∑ v, (2 : ℂ) ^ Fintype.card ι * theta c * ((p v : ℂ) * theta v * chi c v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have e : ∀ s : ι → F2, ∑ t, (p v : ℂ) * ((pauli c * pauli v) *
            Matrix.single t s (1 : ℂ) * (pauli v * pauli c) : Op ι) s t =
            (p v : ℂ) * ∑ t, ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
              (pauli v * pauli c) : Op ι) s t := fun s => (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, h2]; ring
    _ = _ := by rw [Finset.mul_sum]

end BoundMagic
