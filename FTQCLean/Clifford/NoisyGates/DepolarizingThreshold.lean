/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.NoisyGates.WorstCaseNoiseUpper

/-!
# Exact depolarizing and `T`-gate noise thresholds for one-qubit Clifford mixtures

Buhrman, Cleve, Laurent, Linden, Schrijver and Unger, "New limits on fault-tolerant quantum
computation" (arXiv:quant-ph/0604141v2, Sections 2–5, Lemma 2, Theorem 1) determine the exact
depolarizing noise threshold `θ̂ = (6 - 2√2)/7 ≈ 45.3%` at which every one-qubit unitary gate
`U ∈ SU(2)` followed by single-qubit depolarizing noise `D_p(ρ) = (1 - p) ρ + p (tr ρ / 2) I`
becomes a probabilistic mixture of Clifford unitaries, note that `θ̃ ≤ (3/4) θ̂ ≈ 34%` (Section 5),
and remark that the `π/8` (`T`) gate requires only about `15%` adversarial noise (exact value
`(2 - √2)/4 ≈ 14.64%`, Reichardt, arXiv:quant-ph/0608085).

## Main results

* `Clifford.WorstCaseNoise.thetaHat_eq`: `θ̂ = (6 - 2√2)/7 ≈ 45.3%` exactly (BCLLSU, Lemma 2 &
  Theorem 1).
* `Clifford.WorstCaseNoise.pHat_mem_depolAdmissible`: for **every** `U ∈ SU(2)` and every
  `p ∈ [(6 - 2√2)/7, 1]`, `D_p ∘ U` is a mixture of Clifford unitaries. At `p = (6 - 2√2)/7` the
  decomposition uses an explicit convex combination of **at most 11** Clifford unitaries (4 axes,
  4 positive edges, and 3 body diagonals of the 48 binary-octahedral quaternions) via an
  elementary sum-of-squares certificate in sorted quaternion coordinates.
* `Clifford.WorstCaseNoise.rzGate_depolNoisy_isCliffordMixture_iff` and
  `Clifford.WorstCaseNoise.pDep_rzGate_eq`: for every `Z`-rotation `rzGate θ` with
  `θ ∈ [0, π/4]` and every `p ≤ 1`, `D_p ∘ rzGate θ` is a mixture of Clifford unitaries if and
  only if `p ≥ 2 (cos θ + sin θ - 1) / (2 (cos θ + sin θ) - 1)`.
* `Clifford.WorstCaseNoise.tGate_depolNoisy_isCliffordMixture_iff` and
  `Clifford.WorstCaseNoise.pDep_T_eq`: exact depolarizing threshold `(6 - 2√2)/7` for the
  `T` (`π/8`) gate `rzGate (π/4)`.
* `Clifford.WorstCaseNoise.pU_le_three_fourths_pDep` and
  `Clifford.WorstCaseNoise.thetaTilde_le_three_fourths_thetaHat`: the BCLLSU Section 5 bridge
  `p_U ≤ (3/4) p_dep(U)` and `θ̃ ≤ (3/4) θ̂` for every `U ∈ SU(2)`.
* `Clifford.WorstCaseNoise.pU_T_eq`: exact adversarial noise threshold
  `p_T = (2 - √2)/4 ≈ 14.64%` for the `T` gate `rzGate (π/4)` (BCLLSU §5; Reichardt 2006).

## Scope

* As in `WorstCaseNoise` and the source, "Clifford operation" means a one-qubit Clifford unitary
  in `Clifford (Fin 1)`; mixtures of non-unitary or adaptive stabilizer operations are not treated.
* The full two-qubit circuit simulation consequence of BCLLSU Theorem 1 (classical simulation of
  noisy universal circuits above `θ̂`) is not formalized here.
-/

open Matrix

namespace Clifford

namespace WorstCaseNoise

open Pauli

/-! ### Completely depolarizing channel and depolarizing threshold definitions -/

/-- The one-qubit completely depolarizing operation `ρ ↦ (tr ρ / 2) I`. -/
noncomputable def depolOp (ρ : Q1) : Q1 := ((1 / 2 : ℝ) : ℂ) • (ρ.trace • (1 : Q1))

/-- The depolarized implementation `D_p ∘ U : ρ ↦ (1 - p) U ρ U† + p (tr ρ / 2) I`. -/
noncomputable def depolNoisy (U : Q1) (p : ℝ) (ρ : Q1) : Q1 :=
  ((1 - p : ℝ) : ℂ) • (U * ρ * Uᴴ) + (p : ℂ) • depolOp ρ

/-- The depolarizing noise levels `p ∈ [0, 1]` at which `D_p ∘ U` is a mixture of Clifford
unitaries. -/
def depolAdmissible (U : Q1) : Set ℝ :=
  {p | 0 ≤ p ∧ p ≤ 1 ∧ IsCliffordMixture (depolNoisy U p)}

/-- `p_dep(U)`: the infimum of depolarizing noise levels making `D_p ∘ U` a Clifford mixture. -/
noncomputable def pDep (U : Q1) : ℝ := sInf (depolAdmissible U)

/-- `θ̂ = sup_{U ∈ SU(2)} p_dep(U)`: the worst-case depolarizing threshold of Buhrman et al. -/
noncomputable def thetaHat : ℝ :=
  sSup (pDep '' {U : Q1 | U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ})

/-- The exact threshold `(6 - 2√2)/7 ≈ 45.3%`. -/
noncomputable def pHat : ℝ := (6 - 2 * Real.sqrt 2) / 7

private def v4 (a b c d : ℝ) : Fin 4 → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

/-- The `Z`-rotation by angle `θ` on the Bloch sphere: `U = cos(θ/2) I - i sin(θ/2) Z`.
At `θ = π/4` this is the `T` (`π/8`) gate up to global phase. -/
noncomputable def rzGate (θ : ℝ) : Q1 := Uq ![Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)]

private theorem rzGate_eq_v4 (θ : ℝ) :
    rzGate θ = Uq (v4 (Real.cos (θ / 2)) 0 0 (Real.sin (θ / 2))) := by
  rw [rzGate]; congr 1; funext j; fin_cases j <;> rfl

private theorem Φ_sum_fin {r : ℕ} (G : Fin r → Fin 4 → Fin 4 → ℝ) (ρ : Q1) :
    ∑ k, Φ (G k) ρ = Φ (fun j l => ∑ k, G k j l) ρ := by
  simp only [Φ, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem depolOp_eq_pauliAvg (ρ : Q1) :
    depolOp ρ = ((1 / 4 : ℝ) : ℂ) • (ρ + σX * ρ * σX + σY * ρ * σY + σZ * ρ * σZ) := by
  apply ext_bits <;>
    simp only [depolOp, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, b0_eq_b1,
      b1_eq_b0, ↓reduceIte, smul_eq_mul, trace_bits, mul_apply_bits, σX_00, σX_01, σX_10, σX_11,
      σY_00, σY_01, σY_10, σY_11, σZ_00, σZ_01, σZ_10, σZ_11] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem depolOp_eq_Φ (ρ : Q1) :
    depolOp ρ = Φ (fun j l => if j = l then 1 / 4 else 0) ρ := by
  rw [depolOp_eq_pauliAvg]
  have hX : σXᴴ = σX := (isHermitian_sig 0).eq
  have hY : σYᴴ = σY := (isHermitian_sig 1).eq
  have hZ : σZᴴ = σZ := (isHermitian_sig 2).eq
  have hτ : ∀ (A : Q1), (-Complex.I • A) * ρ * (-Complex.I • A)ᴴ = A * ρ * Aᴴ := fun A => by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    simp [Complex.I_mul_I]
  simp only [Φ, Fin.sum_univ_four, Fin.isValue, ↓reduceIte, Fin.reduceEq, Complex.ofReal_zero,
    zero_smul, add_zero, zero_add, τ, Matrix.one_mul, Matrix.mul_one, conjTranspose_one, hτ,
    hX, hY, hZ, smul_add]

theorem isCliffordMixture_depolOp : IsCliffordMixture depolOp := by
  let n : Fin 4 → Fin 4 → Fin 3 := fun k j => if j = k then 1 else 0
  let e : Fin 4 → Fin 4 → ℝ := fun k j => cT 0 * dec (n k j)
  have he : ∀ k, IsV (e k) := fun k => ⟨0, n k, by fin_cases k <;> decide, rfl⟩
  refine ⟨4, fun _ => 1 / 4, fun k => Uv (he k), fun k => Uv_mem_clifford (he k),
    fun _ => by norm_num, by norm_num [Fin.sum_univ_four], fun ρ => ?_⟩
  change depolOp ρ = ∑ k : Fin 4, ((1 / 4 : ℝ) : ℂ) • (Uq (e k) * ρ * (Uq (e k))ᴴ)
  rw [depolOp_eq_Φ]
  simp only [Uq_conj, Φ_smul, Φ_sum_fin]
  congr 1
  funext j l
  fin_cases j <;> fin_cases l <;>
    simp [e, n, cT, dec, Fin.sum_univ_four]

theorem depolOp_conj_unitary {U : Q1} (hU : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ) (ρ : Q1) :
    depolOp (U * ρ * Uᴴ) = depolOp ρ := by
  simp only [depolOp]
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- Convex combinations of Clifford mixtures are Clifford mixtures. -/
theorem IsCliffordMixture.convex {Φ₁ Φ₂ : Q1 → Q1} (h₁ : IsCliffordMixture Φ₁)
    (h₂ : IsCliffordMixture Φ₂) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsCliffordMixture (fun ρ => ((1 - t : ℝ) : ℂ) • Φ₁ ρ + (t : ℂ) • Φ₂ ρ) := by
  obtain ⟨r₁, q₁, V₁, hV₁, hq₁, hs₁, he₁⟩ := h₁
  obtain ⟨r₂, q₂, V₂, hV₂, hq₂, hs₂, he₂⟩ := h₂
  let e : Fin (r₁ + r₂) ≃ Fin r₁ ⊕ Fin r₂ := finSumFinEquiv.symm
  let q : Fin (r₁ + r₂) → ℝ := fun k => match e k with
    | Sum.inl i => (1 - t) * q₁ i
    | Sum.inr j => t * q₂ j
  let V : Fin (r₁ + r₂) → Matrix.unitaryGroup (Fin 1 → F2) ℂ := fun k => match e k with
    | Sum.inl i => V₁ i
    | Sum.inr j => V₂ j
  refine ⟨r₁ + r₂, q, V, fun k => ?_, fun k => ?_, ?_, fun ρ => ?_⟩
  · simp only [V]; cases e k with
    | inl i => exact hV₁ i
    | inr j => exact hV₂ j
  · simp only [q]; cases e k with
    | inl i => exact mul_nonneg (by linarith) (hq₁ i)
    | inr j => exact mul_nonneg ht0 (hq₂ j)
  · have hsum : ∑ k : Fin (r₁ + r₂), q k =
        ∑ x : Fin r₁ ⊕ Fin r₂,
          match x with | Sum.inl i => (1 - t) * q₁ i | Sum.inr j => t * q₂ j :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum, Fintype.sum_sum_type, ← Finset.mul_sum, ← Finset.mul_sum, hs₁, hs₂]
    ring
  · have hsum : ∑ k : Fin (r₁ + r₂), (q k : ℂ) • ((V k : Q1) * ρ * (V k : Q1)ᴴ) =
        ∑ x : Fin r₁ ⊕ Fin r₂, match x with
          | Sum.inl i => (((1 - t) * q₁ i : ℝ) : ℂ) • ((V₁ i : Q1) * ρ * (V₁ i : Q1)ᴴ)
          | Sum.inr j => ((t * q₂ j : ℝ) : ℂ) • ((V₂ j : Q1) * ρ * (V₂ j : Q1)ᴴ) :=
      Fintype.sum_equiv e _ _ fun k => by simp only [q, V]; cases e k <;> rfl
    dsimp only
    rw [hsum, Fintype.sum_sum_type, he₁ ρ, he₂ ρ, Finset.smul_sum, Finset.smul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by
      dsimp only; rw [Complex.ofReal_mul, smul_smul]

/-- Monotonicity of `IsCliffordMixture (depolNoisy U p)` in `p ≤ 1`. -/
theorem isCliffordMixture_depolNoisy_mono {U : Q1} {p p' : ℝ}
    (hp : IsCliffordMixture (depolNoisy U p)) (hle : p ≤ p') (hp'1 : p' ≤ 1) :
    IsCliffordMixture (depolNoisy U p') := by
  by_cases hp1 : p = 1
  · have : p' = 1 := le_antisymm hp'1 (hp1 ▸ hle)
    rwa [this, ← hp1]
  · have hpos : 0 < 1 - p := by
      have : p < 1 := lt_of_le_of_ne (hle.trans hp'1) hp1
      linarith
    let t := (p' - p) / (1 - p)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).2 (by linarith)
    have hmix := hp.convex isCliffordMixture_depolOp ht0 ht1
    convert hmix using 1
    funext ρ
    simp only [depolNoisy, smul_add, smul_smul, ← Complex.ofReal_mul]
    rw [add_assoc, ← add_smul, ← Complex.ofReal_add]
    congr 2
    · congr 1; simp only [t]; field_simp; ring
    · congr 1; simp only [t]; field_simp; ring

theorem rzGate_mem_specialUnitaryGroup (θ : ℝ) :
    rzGate θ ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ := by
  have hnorm :
      ∑ j : Fin 4, (![Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)] : Fin 4 → ℝ) j ^ 2 = 1 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sq, mul_zero, add_zero]
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Uq_mem hnorm, ?_⟩
  rw [rzGate, det_bits, Uq_00, Uq_01, Uq_10, Uq_11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.ofReal_zero,
    neg_zero, mul_zero, sub_zero]
  have hcs : ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-! ### Bloch witness functional and exact lower bound -/

/-- Entry `(a, b)` of the Bloch representation of a one-qubit map `Ψ`:
`B_{ab}(Ψ) = Re(tr(σ_a Ψ(σ_b)) / 2)`. -/
noncomputable def blochEntry (Ψ : Q1 → Q1) (a b : Fin 3) : ℝ :=
  ((sig a * Ψ (sig b)).trace / 2).re

/-- The linear witness functional `F_T(Ψ) = B_{00} - B_{01} + B_{10} + B_{11} - B_{22}`
separating the depolarized `T` gate (and every `Z`-rotation `rzGate θ`, `θ ∈ [0, π/4]`) from the
24-vertex Clifford polytope. -/
noncomputable def witnessFT (Ψ : Q1 → Q1) : ℝ :=
  blochEntry Ψ 0 0 - blochEntry Ψ 0 1 + blochEntry Ψ 1 0 + blochEntry Ψ 1 1 - blochEntry Ψ 2 2

private theorem trace_sig_mul_sig (a b : Fin 3) :
    (sig a * sig b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [trace_bits, mul_apply_bits]

theorem blochEntry_Uq (q : Fin 4 → ℝ) (a b : Fin 3) :
    blochEntry (fun ρ => Uq q * ρ * (Uq q)ᴴ) a b = rot q a b := by
  simp only [blochEntry, Uq_conj_sig, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, trace_sig_mul_sig, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [mul_div_cancel_right₀ _ two_ne_zero, Complex.ofReal_re]

private theorem sig_mul_sig_01 : sig 0 * sig 1 = Complex.I • sig 2 := by
  apply ext_bits <;> simp [mul_apply_bits]

private theorem sig_mul_sig_12 : sig 1 * sig 2 = Complex.I • sig 0 := by
  apply ext_bits <;> simp [mul_apply_bits]

private theorem sig_mul_sig_20 : sig 2 * sig 0 = Complex.I • sig 1 := by
  apply ext_bits <;> simp [mul_apply_bits]

private theorem sig_mul_sig_10 : sig 1 * sig 0 = (-Complex.I) • sig 2 := by
  apply ext_bits <;> simp [mul_apply_bits]

private theorem sig_mul_sig_21 : sig 2 * sig 1 = (-Complex.I) • sig 0 := by
  apply ext_bits <;> simp [mul_apply_bits]

private theorem sig_mul_sig_02 : sig 0 * sig 2 = (-Complex.I) • sig 1 := by
  apply ext_bits <;> simp [mul_apply_bits]

private theorem sig_mul_sig_perm (x y z : Fin 3) (h01 : x ≠ y) (h02 : x ≠ z) (h12 : y ≠ z) :
    sig x * sig y =
      ((if (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1)
        then (1 : ℝ) else -1 : ℝ) : ℂ) • (Complex.I • sig z) := by
  match x, y, z with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => simpa using sig_mul_sig_01
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ => simpa using sig_mul_sig_12
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ => simpa using sig_mul_sig_20
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ => simpa [neg_smul] using sig_mul_sig_10
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ => simpa [neg_smul] using sig_mul_sig_21
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => simpa [neg_smul] using sig_mul_sig_02
  | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ => exact absurd rfl h01
  | ⟨0, _⟩, _, ⟨0, _⟩ | ⟨1, _⟩, _, ⟨1, _⟩ | ⟨2, _⟩, _, ⟨2, _⟩ => exact absurd rfl h02
  | _, ⟨0, _⟩, ⟨0, _⟩ | _, ⟨1, _⟩, ⟨1, _⟩ | _, ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl h12
  | ⟨n + 3, h⟩, _, _ | _, ⟨n + 3, h⟩, _ | _, _, ⟨n + 3, h⟩ => omega

private theorem witnessFT_perm_le_one (x y z : Fin 3) (h01 : x ≠ y) (h02 : x ≠ z) (h12 : y ≠ z)
    (e0 e1 e2 : ℝ) (he0 : e0 = 1 ∨ e0 = -1) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (hdet : e0 * e1 * e2 =
      if (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨ (x = 2 ∧ y = 0 ∧ z = 1)
      then 1 else -1) :
    (if (0 : Fin 3) = x then e0 else 0) - (if (0 : Fin 3) = y then e1 else 0) +
      (if (1 : Fin 3) = x then e0 else 0) + (if (1 : Fin 3) = y then e1 else 0) -
      (if (2 : Fin 3) = z then e2 else 0) ≤ 1 := by
  match x, y, z with
  | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ =>
    have hdet' : e0 * e1 * e2 = 1 := by simpa using hdet
    have hlhs : (if (0 : Fin 3) = ⟨0, by decide⟩ then e0 else 0) -
        (if (0 : Fin 3) = ⟨1, by decide⟩ then e1 else 0) +
        (if (1 : Fin 3) = ⟨0, by decide⟩ then e0 else 0) +
        (if (1 : Fin 3) = ⟨1, by decide⟩ then e1 else 0) -
        (if (2 : Fin 3) = ⟨2, by decide⟩ then e2 else 0) = e0 + e1 - e2 := by simp
    rw [hlhs]
    rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
      linarith
  | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩ =>
    have hdet' : e0 * e1 * e2 = -1 := by simpa using hdet
    have hlhs : (if (0 : Fin 3) = ⟨1, by decide⟩ then e0 else 0) -
        (if (0 : Fin 3) = ⟨0, by decide⟩ then e1 else 0) +
        (if (1 : Fin 3) = ⟨1, by decide⟩ then e0 else 0) +
        (if (1 : Fin 3) = ⟨0, by decide⟩ then e1 else 0) -
        (if (2 : Fin 3) = ⟨2, by decide⟩ then e2 else 0) = -e1 + e0 - e2 := by simp
    rw [hlhs]
    rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
      linarith
  | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩ =>
    have hlhs : (if (0 : Fin 3) = ⟨1, by decide⟩ then e0 else 0) -
        (if (0 : Fin 3) = ⟨2, by decide⟩ then e1 else 0) +
        (if (1 : Fin 3) = ⟨1, by decide⟩ then e0 else 0) +
        (if (1 : Fin 3) = ⟨2, by decide⟩ then e1 else 0) -
        (if (2 : Fin 3) = ⟨0, by decide⟩ then e2 else 0) = e0 := by simp
    rw [hlhs]; rcases he0 with rfl | rfl <;> linarith
  | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
    have hlhs : (if (0 : Fin 3) = ⟨2, by decide⟩ then e0 else 0) -
        (if (0 : Fin 3) = ⟨0, by decide⟩ then e1 else 0) +
        (if (1 : Fin 3) = ⟨2, by decide⟩ then e0 else 0) +
        (if (1 : Fin 3) = ⟨0, by decide⟩ then e1 else 0) -
        (if (2 : Fin 3) = ⟨1, by decide⟩ then e2 else 0) = -e1 := by simp
    rw [hlhs]; rcases he1 with rfl | rfl <;> linarith
  | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
    have hlhs : (if (0 : Fin 3) = ⟨2, by decide⟩ then e0 else 0) -
        (if (0 : Fin 3) = ⟨1, by decide⟩ then e1 else 0) +
        (if (1 : Fin 3) = ⟨2, by decide⟩ then e0 else 0) +
        (if (1 : Fin 3) = ⟨1, by decide⟩ then e1 else 0) -
        (if (2 : Fin 3) = ⟨0, by decide⟩ then e2 else 0) = e1 := by simp
    rw [hlhs]; rcases he1 with rfl | rfl <;> linarith
  | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ =>
    have hlhs : (if (0 : Fin 3) = ⟨0, by decide⟩ then e0 else 0) -
        (if (0 : Fin 3) = ⟨2, by decide⟩ then e1 else 0) +
        (if (1 : Fin 3) = ⟨0, by decide⟩ then e0 else 0) +
        (if (1 : Fin 3) = ⟨2, by decide⟩ then e1 else 0) -
        (if (2 : Fin 3) = ⟨1, by decide⟩ then e2 else 0) = e0 := by simp
    rw [hlhs]; rcases he0 with rfl | rfl <;> linarith
  | ⟨0, _⟩, ⟨0, _⟩, _ | ⟨1, _⟩, ⟨1, _⟩, _ | ⟨2, _⟩, ⟨2, _⟩, _ => exact absurd rfl h01
  | ⟨0, _⟩, _, ⟨0, _⟩ | ⟨1, _⟩, _, ⟨1, _⟩ | ⟨2, _⟩, _, ⟨2, _⟩ => exact absurd rfl h02
  | _, ⟨0, _⟩, ⟨0, _⟩ | _, ⟨1, _⟩, ⟨1, _⟩ | _, ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl h12
  | ⟨n + 3, h⟩, _, _ | _, ⟨n + 3, h⟩, _ | _, _, ⟨n + 3, h⟩ => omega

/-- **Every one-qubit Clifford unitary satisfies `F_T(V · V†) ≤ 1`.** -/
theorem witnessFT_clifford_le_one {V : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hV : V ∈ Clifford (Fin 1)) :
    witnessFT (fun ρ => (V : Q1) * ρ * (V : Q1)ᴴ) ≤ 1 := by
  choose b ε hε hb using exists_conj_sig hV
  have hVV : (V : Q1) * (V : Q1)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 V.property
  have hVV' : (V : Q1)ᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 V.property
  have hbinj : Function.Injective b := by
    intro a a' h
    by_contra hne
    apply sig_ne_smul_sig hne (ε a * ε a')
    have e1 : sig a = (V : Q1)ᴴ * (ε a • sig (b a)) * V := by
      rw [← hb a]; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    have e2 : sig a' = (V : Q1)ᴴ * (ε a' • sig (b a')) * V := by
      rw [← hb a']; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    have hsq : ε a' * ε a' = 1 := by rcases hε a' with h | h <;> rw [h] <;> norm_num
    rw [e1, e2, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_assoc (ε a), hsq, mul_one]
  have horient : (ε 0 * ε 1) • (sig (b 0) * sig (b 1)) = (Complex.I * ε 2) • sig (b 2) := by
    calc (ε 0 * ε 1) • (sig (b 0) * sig (b 1))
        = (ε 0 • sig (b 0)) * (ε 1 • sig (b 1)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = ((V : Q1) * sig 0 * (V : Q1)ᴴ) * ((V : Q1) * sig 1 * (V : Q1)ᴴ) := by
          rw [hb 0, hb 1]
      _ = (V : Q1) * (sig 0 * sig 1) * (V : Q1)ᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (V : Q1)ᴴ (V : Q1), hVV', Matrix.one_mul]
      _ = (Complex.I * ε 2) • sig (b 2) := by
          rw [sig_mul_sig_01, Matrix.mul_smul, Matrix.smul_mul, hb 2, smul_smul]
  have hεr : ∀ a, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (e : ℂ) = ε a := fun a => by
    rcases hε a with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  choose er her1 her2 using hεr
  have hbloch : ∀ a c : Fin 3,
      blochEntry (fun ρ => (V : Q1) * ρ * (V : Q1)ᴴ) a c = if a = b c then er c else 0 := by
    intro a c
    simp only [blochEntry, hb c, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_sig_mul_sig, ← her2 c]
    split_ifs <;> simp
  have h01 := hbinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hbinj.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hbinj.ne (show (1 : Fin 3) ≠ 2 by decide)
  set s : ℝ := if (b 0 = 0 ∧ b 1 = 1 ∧ b 2 = 2) ∨ (b 0 = 1 ∧ b 1 = 2 ∧ b 2 = 0) ∨
      (b 0 = 2 ∧ b 1 = 0 ∧ b 2 = 1) then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
  have hdet : er 0 * er 1 * er 2 = s := by
    have hmul := sig_mul_sig_perm (b 0) (b 1) (b 2) h01 h02 h12
    rw [hmul, smul_smul, smul_smul] at horient
    have htr := congrArg (fun M => (sig (b 2) * M).trace) horient
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_sig_mul_sig, ↓reduceIte,
      ← her2] at htr
    have hI2 : Complex.I * 2 ≠ 0 := mul_ne_zero Complex.I_ne_zero two_ne_zero
    have h0 : ((er 0 : ℂ) * (er 1 : ℂ) * (s : ℂ) - (er 2 : ℂ)) * (Complex.I * 2) = 0 := by
      linear_combination htr
    have h1 : (er 0 : ℂ) * (er 1 : ℂ) * (s : ℂ) = (er 2 : ℂ) :=
      sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right hI2)
    have h1r : er 0 * er 1 * s = er 2 := by exact_mod_cast h1
    have h0sq : er 0 * er 0 = 1 := by rcases her1 0 with h | h <;> rw [h] <;> norm_num
    have h1sq : er 1 * er 1 = 1 := by rcases her1 1 with h | h <;> rw [h] <;> norm_num
    rw [← h1r]
    linear_combination (er 1 * er 1 * s) * h0sq + s * h1sq
  simp only [witnessFT, hbloch]
  exact witnessFT_perm_le_one (b 0) (b 1) (b 2) h01 h02 h12 (er 0) (er 1) (er 2)
    (her1 0) (her1 1) (her1 2) hdet

/-- **Every mixture of Clifford unitaries satisfies `F_T(Ψ) ≤ 1`.** -/
theorem witnessFT_le_one_of_isCliffordMixture {Ψ : Q1 → Q1} (hΨ : IsCliffordMixture Ψ) :
    witnessFT Ψ ≤ 1 := by
  obtain ⟨r, q, V, hV, hq, hq1, heq⟩ := hΨ
  have hlin : ∀ a b : Fin 3, blochEntry Ψ a b =
      ∑ j, q j * blochEntry (fun ρ => (V j : Q1) * ρ * (V j : Q1)ᴴ) a b := fun a b => by
    simp only [blochEntry, heq, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Finset.sum_div, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hFT : witnessFT Ψ = ∑ j, q j * witnessFT (fun ρ => (V j : Q1) * ρ * (V j : Q1)ᴴ) := by
    simp only [witnessFT, hlin, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hFT, ← hq1]
  refine Finset.sum_le_sum fun j _ => ?_
  have hle := witnessFT_clifford_le_one (hV j)
  nlinarith [hq j]

theorem witnessFT_depolNoisy_rzGate (θ p : ℝ) :
    witnessFT (depolNoisy (rzGate θ) p) = (1 - p) * (2 * Real.cos θ + 2 * Real.sin θ - 1) := by
  have htr : ∀ a b : Fin 3, (sig a * depolOp (sig b)).trace = 0 := fun a b => by
    have htb : (sig b).trace = 0 := by fin_cases b <;> simp [trace_bits]
    simp [depolOp, htb]
  have hbloch : ∀ a b : Fin 3, blochEntry (depolNoisy (rzGate θ) p) a b =
      (1 - p) * rot ![Real.cos (θ / 2), 0, 0, Real.sin (θ / 2)] a b := fun a b => by
    have h1 : blochEntry (depolNoisy (rzGate θ) p) a b =
        (1 - p) * blochEntry (fun ρ => rzGate θ * ρ * (rzGate θ)ᴴ) a b := by
      simp only [blochEntry, depolNoisy, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, htr, mul_zero, add_zero, mul_div_assoc, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [h1, rzGate, blochEntry_Uq]
  have hcos : Real.cos (θ / 2) * Real.cos (θ / 2) - Real.sin (θ / 2) * Real.sin (θ / 2) =
      Real.cos θ := by
    have h1 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith
  have hsin : 2 * (Real.cos (θ / 2) * Real.sin (θ / 2)) = Real.sin θ := by
    have h1 := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h1
    linarith
  have hcs : Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
    simpa [sq] using Real.cos_sq_add_sin_sq (θ / 2)
  simp only [witnessFT, hbloch, rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero, zero_add, sub_zero]
  linear_combination (1 - p) * (2 * hcos + 2 * hsin - hcs)

/-! ### Exact depolarizing threshold for every `Z`-rotation `rzGate θ` (`θ ∈ [0, π/4]`) -/

private noncomputable def rzVec : Fin 5 → Fin 4 → ℝ
  | 0 => v4 1 0 0 0
  | 1 => v4 0 1 0 0
  | 2 => v4 0 0 1 0
  | 3 => v4 0 0 0 1
  | 4 => v4 (Real.sqrt 2 / 2) 0 0 (Real.sqrt 2 / 2)

private theorem rzVec_isV (k : Fin 5) : IsV (rzVec k) := by
  fin_cases k
  · exact ⟨0, ![1, 0, 0, 0], by decide, funext fun j => by
      fin_cases j <;> simp [rzVec, v4, cT, dec]⟩
  · exact ⟨0, ![0, 1, 0, 0], by decide, funext fun j => by
      fin_cases j <;> simp [rzVec, v4, cT, dec]⟩
  · exact ⟨0, ![0, 0, 1, 0], by decide, funext fun j => by
      fin_cases j <;> simp [rzVec, v4, cT, dec]⟩
  · exact ⟨0, ![0, 0, 0, 1], by decide, funext fun j => by
      fin_cases j <;> simp [rzVec, v4, cT, dec]⟩
  · exact ⟨2, ![1, 0, 0, 1], by decide, funext fun j => by
      fin_cases j <;> simp [rzVec, v4, cT, dec]⟩

/-- **Exact depolarizing Clifford-mixture threshold for every `Z`-rotation `rzGate θ`**
(`θ ∈ [0, π/4]`): for every `p ≤ 1`, `D_p ∘ rzGate θ` is a mixture of Clifford unitaries if and
only if `p ≥ 2 (cos θ + sin θ - 1) / (2 (cos θ + sin θ) - 1)`. -/
theorem rzGate_depolNoisy_isCliffordMixture_iff {θ p : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ Real.pi / 4) (hp1 : p ≤ 1) :
    IsCliffordMixture (depolNoisy (rzGate θ) p) ↔
      2 * (Real.cos θ + Real.sin θ - 1) / (2 * (Real.cos θ + Real.sin θ) - 1) ≤ p := by
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hcs_ge1 : 1 ≤ Real.cos θ + Real.sin θ := by
    have hsq := Real.cos_sq_add_sin_sq θ
    nlinarith [mul_nonneg hc0 hs0]
  have hden : 0 < 2 * (Real.cos θ + Real.sin θ) - 1 := by linarith
  constructor
  · intro hmix
    have hle := witnessFT_le_one_of_isCliffordMixture hmix
    rw [witnessFT_depolNoisy_rzGate] at hle
    rw [div_le_iff₀ hden]
    nlinarith
  · intro hp
    have hp0 : 0 ≤ p := le_trans (div_nonneg (by linarith) hden.le) hp
    have hθ2_0 : 0 ≤ θ / 2 := by linarith
    have hc2 : 0 ≤ Real.cos (θ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hs2 : 0 ≤ Real.sin (θ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ2_0 (by linarith [Real.pi_pos])
    have hsle : Real.sin (θ / 2) ≤ Real.cos (θ / 2) := by
      have hsub : Real.cos (θ / 2) - Real.sin (θ / 2) =
          Real.sqrt 2 * Real.sin (Real.pi / 4 - θ / 2) := by
        rw [Real.sin_sub, Real.sin_pi_div_four, Real.cos_pi_div_four]
        have hs2sq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
          rw [mul_div_assoc', Real.mul_self_sqrt (by norm_num)]; norm_num
        linear_combination (Real.cos (θ / 2) - Real.sin (θ / 2)) * hs2sq.symm
      have hsin_nn : 0 ≤ Real.sin (Real.pi / 4 - θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      linarith [mul_nonneg (Real.sqrt_nonneg 2) hsin_nn]
    let q0 := Real.cos (θ / 2)
    let q3 := Real.sin (θ / 2)
    have hq_sq : q0 ^ 2 + q3 ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
    have hcos_eq : q0 ^ 2 - q3 ^ 2 = Real.cos θ := by
      have h1 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have hsin_eq : 2 * q0 * q3 = Real.sin θ := by
      have h1 := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h1
      linarith
    have hs2_sq : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    let w : Fin 5 → ℝ
      | 0 => p / 4 + (1 - p) * (q0 ^ 2 - q0 * q3)
      | 1 => p / 4
      | 2 => p / 4
      | 3 => p / 4 + (1 - p) * (q3 ^ 2 - q0 * q3)
      | 4 => 2 * (1 - p) * q0 * q3
    have hw_nn : ∀ k, 0 ≤ w k := fun k => by
      fin_cases k
      · change 0 ≤ p / 4 + (1 - p) * (q0 ^ 2 - q0 * q3)
        have : 0 ≤ q0 ^ 2 - q0 * q3 := by nlinarith
        nlinarith
      · change 0 ≤ p / 4; linarith
      · change 0 ≤ p / 4; linarith
      · change 0 ≤ p / 4 + (1 - p) * (q3 ^ 2 - q0 * q3)
        have hmul : 2 * (Real.cos θ + Real.sin θ - 1) ≤ p * (2 * (Real.cos θ + Real.sin θ) - 1) :=
          (div_le_iff₀ hden).1 hp
        have hdiff : q0 * q3 - q3 ^ 2 = (Real.cos θ + Real.sin θ - 1) / 2 := by linarith
        nlinarith
      · change 0 ≤ 2 * (1 - p) * q0 * q3
        have : 0 ≤ q0 * q3 := mul_nonneg hc2 hs2
        nlinarith
    have hw_sum : ∑ k, w k = 1 := by
      simp only [Fin.sum_univ_five, w]
      linear_combination (1 - p) * hq_sq
    refine ⟨5, w, fun k => Uv (rzVec_isV k), fun k => Uv_mem_clifford (rzVec_isV k),
      hw_nn, hw_sum, fun ρ => ?_⟩
    change depolNoisy (rzGate θ) p ρ = ∑ k : Fin 5, (w k : ℂ) • (Uq (rzVec k) * ρ * (Uq (rzVec k))ᴴ)
    simp only [depolNoisy, rzGate_eq_v4, depolOp_eq_Φ, Uq_conj, Φ_smul, Φ_add, Φ_sum_fin]
    congr 1
    funext j l
    fin_cases j <;> fin_cases l <;>
      simp only [Fin.sum_univ_five, w, rzVec, v4, q0, q3, hs2_sq, Fin.mk.injEq,
        Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
      ring

/-- Exact closed-form `p_dep(rzGate θ)` for every `θ ∈ [0, π/4]`. -/
theorem pDep_rzGate_eq {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ Real.pi / 4) :
    pDep (rzGate θ) = 2 * (Real.cos θ + Real.sin θ - 1) / (2 * (Real.cos θ + Real.sin θ) - 1) := by
  have hc0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hcs_ge1 : 1 ≤ Real.cos θ + Real.sin θ := by
    have hsq := Real.cos_sq_add_sin_sq θ
    nlinarith [mul_nonneg hc0 hs0]
  have hden : 0 < 2 * (Real.cos θ + Real.sin θ) - 1 := by linarith
  set p₀ := 2 * (Real.cos θ + Real.sin θ - 1) / (2 * (Real.cos θ + Real.sin θ) - 1)
  have hp₀0 : 0 ≤ p₀ := div_nonneg (by linarith) hden.le
  have hp₀1 : p₀ ≤ 1 := (div_le_one hden).2 (by linarith)
  have hmem : p₀ ∈ depolAdmissible (rzGate θ) :=
    ⟨hp₀0, hp₀1, (rzGate_depolNoisy_isCliffordMixture_iff hθ0 hθ1 hp₀1).2 le_rfl⟩
  refine le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hmem) ?_
  exact le_csInf ⟨p₀, hmem⟩ fun p ⟨_, hp1, hmix⟩ =>
    (rzGate_depolNoisy_isCliffordMixture_iff hθ0 hθ1 hp1).1 hmix

/-- **Exact depolarizing Clifford-mixture threshold for the `T` (`π/8`) gate**: `(6 - 2√2)/7`. -/
theorem tGate_depolNoisy_isCliffordMixture_iff {p : ℝ} (hp1 : p ≤ 1) :
    IsCliffordMixture (depolNoisy (rzGate (Real.pi / 4)) p) ↔ pHat ≤ p := by
  rw [rzGate_depolNoisy_isCliffordMixture_iff (by positivity) le_rfl hp1]
  have hval : 2 * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4) - 1) /
      (2 * (Real.cos (Real.pi / 4) + Real.sin (Real.pi / 4)) - 1) = pHat := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, pHat]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : 2 * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) - 1 ≠ 0 := by
      have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    rw [div_eq_div_iff h1 (by norm_num)]
    nlinarith [hs]
  rw [hval]

theorem pDep_T_eq : pDep (rzGate (Real.pi / 4)) = pHat := by
  rw [pDep_rzGate_eq (by positivity) le_rfl, Real.cos_pi_div_four, Real.sin_pi_div_four, pHat]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : 2 * (Real.sqrt 2 / 2 + Real.sqrt 2 / 2) - 1 ≠ 0 := by
    have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  rw [div_eq_div_iff h1 (by norm_num)]
  nlinarith [hs]

/-! ### Universal 11-Clifford Gram decomposition for every `U ∈ SU(2)` at `pHat = (6 - 2√2)/7` -/

/-- A Gram-matrix covering certificate of `(1 - pHat) q qᵀ + (pHat / 4) I_4` by 11 Clifford
quaternions `v_k ∈ IsV`. -/
def GramCover (q : Fin 4 → ℝ) : Prop :=
  ∃ (μ : Fin 11 → ℝ) (v : Fin 11 → Fin 4 → ℝ),
    (∀ k, IsV (v k)) ∧ (∀ k, 0 ≤ μ k) ∧ ∑ k, μ k = 1 ∧
      ∀ j l, ∑ k, μ k * (v k j * v k l) =
        (1 - pHat) * (q j * q l) + pHat * (if j = l then 1 / 4 else 0)

theorem GramCover.transport {q : Fin 4 → ℝ} (hq : GramCover q) (σ : Equiv.Perm (Fin 4))
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    GramCover fun j => s j * q (σ.symm j) := by
  obtain ⟨μ, v, hv, hμ, hμ1, heq⟩ := hq
  refine ⟨μ, fun k j => s j * v k (σ.symm j), fun k => (hv k).signedPerm σ.symm s hs, hμ, hμ1,
    fun j l => ?_⟩
  have hrew : ∑ k, μ k * (s j * v k (σ.symm j) * (s l * v k (σ.symm l))) =
      s j * s l * ∑ k, μ k * (v k (σ.symm j) * v k (σ.symm l)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hrew, heq (σ.symm j) (σ.symm l)]
  by_cases hjl : j = l
  · subst hjl
    simp only [↓reduceIte]
    rcases hs j with h | h <;> rw [h] <;> ring
  · have hne : σ.symm j ≠ σ.symm l := fun h => hjl (σ.symm.injective h)
    simp only [hjl, hne, ↓reduceIte, mul_zero, add_zero]
    ring

private theorem pHat_div_four_eq : pHat / 4 = (1 - pHat) * ((Real.sqrt 2 - 1) / 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [pHat]
  nlinarith [hs]

private theorem two_var_sos (a b : ℝ) :
    a * b - b ^ 2 ≤ (Real.sqrt 2 - 1) / 2 * (a ^ 2 + b ^ 2) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 + 1 := by positivity
  have hsq : 0 ≤ (a - (Real.sqrt 2 + 1) * b) ^ 2 := sq_nonneg _
  have hid : (Real.sqrt 2 + 1) * ((Real.sqrt 2 - 1) / 2 * (a ^ 2 + b ^ 2) - (a * b - b ^ 2)) =
      (a - (Real.sqrt 2 + 1) * b) ^ 2 / 2 := by
    nlinarith [hs]
  nlinarith

private noncomputable def gramVec : Fin 11 → Fin 4 → ℝ
  | 0 => v4 1 0 0 0
  | 1 => v4 0 1 0 0
  | 2 => v4 0 0 1 0
  | 3 => v4 0 0 0 1
  | 4 => v4 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) 0 0
  | 5 => v4 (Real.sqrt 2 / 2) 0 (Real.sqrt 2 / 2) 0
  | 6 => v4 (Real.sqrt 2 / 2) 0 0 (Real.sqrt 2 / 2)
  | 7 => v4 0 (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) 0
  | 8 => v4 (1 / 2) (1 / 2) (1 / 2) (1 / 2)
  | 9 => v4 (1 / 2) (1 / 2) (1 / 2) (-(1 / 2))
  | 10 => v4 (1 / 2) (1 / 2) (-(1 / 2)) (1 / 2)

private theorem gramVec_isV (k : Fin 11) : IsV (gramVec k) := by
  fin_cases k
  · exact ⟨0, ![1, 0, 0, 0], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨0, ![0, 1, 0, 0], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨0, ![0, 0, 1, 0], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨0, ![0, 0, 0, 1], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨2, ![1, 1, 0, 0], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨2, ![1, 0, 1, 0], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨2, ![1, 0, 0, 1], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨2, ![0, 1, 1, 0], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨1, ![1, 1, 1, 1], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨1, ![1, 1, 1, 2], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩
  · exact ⟨1, ![1, 1, 2, 1], by decide, funext fun j => by
      fin_cases j <;> simp [gramVec, v4, cT, dec]⟩

/-- Sum-of-squares certificate for sorted unit quaternions `q₀ ≥ q₁ ≥ q₂ ≥ q₃ ≥ 0`. -/
theorem gramCover_sorted {q : Fin 4 → ℝ} (h01 : q 1 ≤ q 0) (h12 : q 2 ≤ q 1)
    (h23 : q 3 ≤ q 2) (h3 : 0 ≤ q 3) (hnorm : ∑ i, q i ^ 2 = 1) : GramCover q := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs14 : (7 : ℝ) / 5 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp_pos : 0 < 1 - pHat := by rw [pHat]; linarith
  let T : ℝ := (Real.sqrt 2 - 1) / 2
  have hT_gt : (1 : ℝ) / 5 < T := by change (1 : ℝ) / 5 < (Real.sqrt 2 - 1) / 2; linarith
  have hT0 : 0 ≤ T := by linarith
  have hP_eq : pHat / 4 = (1 - pHat) * T := pHat_div_four_eq
  let q0 := q 0; let q1 := q 1; let q2 := q 2; let q3 := q 3
  have hS : q0 ^ 2 + q1 ^ 2 + q2 ^ 2 + q3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_four, q0, q1, q2, q3] using hnorm
  -- Nonnegative gap coordinates `a, b, c, d ≥ 0`
  let a := q0 - q1; let b := q1 - q2; let c := q2 - q3; let d := q3
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  have hd : 0 ≤ d := h3
  have hq0 : q0 = a + b + c + d := by simp [a, b, c, d]
  have hq1 : q1 = b + c + d := by simp [b, c, d]
  have hq2 : q2 = c + d := by simp [c, d]
  have hq3 : q3 = d := rfl
  let d0 := q0 * (q1 + q2 + q3) - q0 ^ 2 - q1 * q2 - q1 * q3
  let d1 := q0 * q1 - q1 ^ 2
  let d2 := q0 * q2 - q2 ^ 2 + q1 * q3 - q2 * q3
  let d3 := q0 * q3 - q3 ^ 2 + q1 * q2 - q2 * q3
  -- The 7 algebraic inequalities (all 1-line SOS!)
  have hd0_le : d0 ≤ T := by
    have h5 : 0 ≤ 1 - 5 * d0 := by
      have hid : 1 - 5 * d0 = (2 * a - d) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2 +
          7 * a * b + 2 * a * c + a * d + 4 * b * c + 4 * b * d + 6 * c * d := by
        rw [← hS]; simp only [d0, hq0, hq1, hq2, hq3]; ring
      rw [hid]; positivity
    linarith
  have hd1_le : d1 ≤ T := by
    have h := two_var_sos q0 q1
    have hrem : q0 ^ 2 + q1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q2, sq_nonneg q3]
    change q0 * q1 - q1 ^ 2 ≤ (Real.sqrt 2 - 1) / 2
    nlinarith
  have hd2_le : d2 ≤ T := by
    have h02 := two_var_sos q0 q2
    have h13 := two_var_sos q1 q3
    have hextra : 0 ≤ q3 * (q2 - q3) := mul_nonneg h3 (sub_nonneg.2 h23)
    have hrew : d2 = (q0 * q2 - q2 ^ 2) + (q1 * q3 - q3 ^ 2) - q3 * (q2 - q3) := by
      simp only [d2]; ring
    change d2 ≤ (Real.sqrt 2 - 1) / 2
    linarith [show (Real.sqrt 2 - 1) / 2 * (q0 ^ 2 + q2 ^ 2) +
        (Real.sqrt 2 - 1) / 2 * (q1 ^ 2 + q3 ^ 2) = (Real.sqrt 2 - 1) / 2 by
      rw [← mul_add, show q0 ^ 2 + q2 ^ 2 + (q1 ^ 2 + q3 ^ 2) = 1 by linarith, mul_one]]
  have hd3_sub : d3 - q2 * (q1 - q3) ≤ T := by
    have h := two_var_sos q0 q3
    have hrem : q0 ^ 2 + q3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q1, sq_nonneg q2]
    have hrew : d3 - q2 * (q1 - q3) = q0 * q3 - q3 ^ 2 := by simp only [d3]; ring
    change d3 - q2 * (q1 - q3) ≤ (Real.sqrt 2 - 1) / 2
    nlinarith
  have hS_gap : (a + b + c + d) ^ 2 + (b + c + d) ^ 2 + (c + d) ^ 2 + d ^ 2 = 1 := by
    simpa only [hq0, hq1, hq2, hq3] using hS
  have hd03_le : d0 + d3 ≤ 2 * T := by
    have h5 : 0 ≤ 2 - 5 * (d0 + d3) := by
      have hid : 2 - 5 * (d0 + d3) = (a - 2 * d) ^ 2 + (a - d) ^ 2 + (b - d) ^ 2 + 5 * a ^ 2 +
          3 * b ^ 2 + c ^ 2 + 2 * d ^ 2 + 9 * a * b + 4 * a * c + 3 * b * c + 2 * c * d := by
        simp only [d0, d3, hq0, hq1, hq2, hq3]; linear_combination -2 * hS_gap
      rw [hid]; positivity
    linarith
  have hd13_le : d1 + d3 ≤ 2 * T := by
    have h5 : 0 ≤ 8 * (2 - 5 * (d1 + d3)) := by
      have hid : 8 * (2 - 5 * (d1 + d3)) = (4 * a - b - c - 6 * d) ^ 2 + (3 * b - 4 * d) ^ 2 +
          (b - 2 * d) ^ 2 + 21 * b ^ 2 + 7 * c ^ 2 + 8 * d ^ 2 + 22 * b * c + 4 * c * d := by
        simp only [d1, d3, hq0, hq1, hq2, hq3]; linear_combination -16 * hS_gap
      rw [hid]; positivity
    linarith
  have hd23_le : d2 + d3 ≤ 2 * T := by
    have h := two_var_sos (q0 + q1) (q2 + q3)
    have hrew : d2 + d3 = (q0 + q1) * (q2 + q3) - (q2 + q3) ^ 2 := by simp only [d2, d3]; ring
    have hsq : (q0 + q1) ^ 2 + (q2 + q3) ^ 2 ≤ 2 := by
      have h01' : 0 ≤ (q0 - q1) ^ 2 := sq_nonneg _
      have h23' : 0 ≤ (q2 - q3) ^ 2 := sq_nonneg _
      linarith
    change d2 + d3 ≤ 2 * ((Real.sqrt 2 - 1) / 2)
    have hTpos : 0 ≤ (Real.sqrt 2 - 1) / 2 := hT0
    nlinarith
  -- Single parameter `t = max 0 (d3 - T)`
  let t := max 0 (d3 - T)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht_ge : d3 - T ≤ t := le_max_right _ _
  have ht_le_gap : t ≤ q2 * (q1 - q3) := max_le (by nlinarith) (by linarith)
  have hd0t : d0 + t ≤ T := by rw [add_max]; exact max_le (by linarith) (by linarith)
  have hd1t : d1 + t ≤ T := by rw [add_max]; exact max_le (by linarith) (by linarith)
  have hd2t : d2 + t ≤ T := by rw [add_max]; exact max_le (by linarith) (by linarith)
  let c2 := q1 * q2 - t
  let c3 := q1 * q3
  let c23 := q2 * q3
  let c01 := c2 + c3 - c23
  let μ : Fin 11 → ℝ
    | 0 => (1 - pHat) * (T - (d0 + t))
    | 1 => (1 - pHat) * (T - (d1 + t))
    | 2 => (1 - pHat) * (T - (d2 + t))
    | 3 => (1 - pHat) * (T - (d3 - t))
    | 4 => 2 * (1 - pHat) * (q0 * q1 - c01)
    | 5 => 2 * (1 - pHat) * (q0 * q2 - c2)
    | 6 => 2 * (1 - pHat) * (q0 * q3 - c3)
    | 7 => 2 * (1 - pHat) * t
    | 8 => 2 * (1 - pHat) * (c2 + c3)
    | 9 => 2 * (1 - pHat) * (c2 - c23)
    | 10 => 2 * (1 - pHat) * (c3 - c23)
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k => by
    have hq1_nn : 0 ≤ q1 := le_trans h3 (le_trans h23 h12)
    have hq2_nn : 0 ≤ q2 := le_trans h3 h23
    have h2p : 0 ≤ 2 * (1 - pHat) := by linarith
    fin_cases k
    · exact mul_nonneg hp_pos.le (by linarith)
    · exact mul_nonneg hp_pos.le (by linarith)
    · exact mul_nonneg hp_pos.le (by linarith)
    · exact mul_nonneg hp_pos.le (by linarith)
    · change 0 ≤ 2 * (1 - pHat) * (q0 * q1 - c01)
      have h01_ge : 0 ≤ q0 * q1 - c01 := by
        have h1 : 0 ≤ (q1 - q2) * (q1 - q3) := mul_nonneg (sub_nonneg.2 h12) (by linarith)
        have h2 : 0 ≤ (q0 - q1) * q1 := mul_nonneg (sub_nonneg.2 h01) hq1_nn
        have h3' : q0 * q1 - c01 = (q0 - q1) * q1 + (q1 - q2) * (q1 - q3) + t := by
          simp only [c01, c2, c3, c23]; ring
        linarith
      exact mul_nonneg h2p h01_ge
    · change 0 ≤ 2 * (1 - pHat) * (q0 * q2 - c2)
      have h02_ge : 0 ≤ q0 * q2 - c2 := by
        have h1 : 0 ≤ (q0 - q1) * q2 := mul_nonneg (sub_nonneg.2 h01) hq2_nn
        have h2 : q0 * q2 - c2 = (q0 - q1) * q2 + t := by simp only [c2]; ring
        linarith
      exact mul_nonneg h2p h02_ge
    · change 0 ≤ 2 * (1 - pHat) * (q0 * q3 - c3)
      have h03_ge : 0 ≤ q0 * q3 - c3 := by
        have h1 : 0 ≤ (q0 - q1) * q3 := mul_nonneg (sub_nonneg.2 h01) h3
        have h2 : q0 * q3 - c3 = (q0 - q1) * q3 := by simp only [c3]; ring
        linarith
      exact mul_nonneg h2p h03_ge
    · change 0 ≤ 2 * (1 - pHat) * t; exact mul_nonneg h2p ht0
    · change 0 ≤ 2 * (1 - pHat) * (c2 + c3)
      have hc2_ge : c23 ≤ c2 := by simp only [c2, c23]; linarith
      have hc23_nn : 0 ≤ c23 := mul_nonneg hq2_nn h3
      have hc3_nn : 0 ≤ c3 := mul_nonneg hq1_nn h3
      exact mul_nonneg h2p (by linarith)
    · change 0 ≤ 2 * (1 - pHat) * (c2 - c23)
      have hc2_ge : c23 ≤ c2 := by simp only [c2, c23]; linarith
      exact mul_nonneg h2p (sub_nonneg.2 hc2_ge)
    · change 0 ≤ 2 * (1 - pHat) * (c3 - c23)
      have h1 : 0 ≤ (q1 - q2) * q3 := mul_nonneg (sub_nonneg.2 h12) h3
      have h2 : c3 - c23 = (q1 - q2) * q3 := by simp only [c3, c23]; ring
      exact mul_nonneg h2p (by linarith)
  have hs2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsum11 : ∀ f : Fin 11 → ℝ, ∑ k : Fin 11, f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f => by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
    ring
  have hq_eq : ∀ i : Fin 4, q i = v4 q0 q1 q2 q3 i := fun i => by fin_cases i <;> rfl
  have hgram : ∀ j l, ∑ k, μ k * (gramVec k j * gramVec k l) =
      (1 - pHat) * (q j * q l) + pHat * (if j = l then 1 / 4 else 0) := by
    intro j l
    rw [hsum11, hq_eq j, hq_eq l]
    fin_cases j <;> fin_cases l <;>
      dsimp only [μ, gramVec, v4] <;>
      simp only [hs2, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, mul_zero, zero_mul, add_zero,
        zero_add, mul_one] <;>
      dsimp only [c01, c2, c3, c23, d0, d1, d2, d3, q0, q1, q2, q3] <;>
      first
      | (ring; done)
      | linear_combination -hP_eq
  have hμ_sum : ∑ k, μ k = 1 := by
    have htr :
        ∑ j : Fin 4, ∑ k : Fin 11, μ k * (gramVec k j * gramVec k j) = ∑ k : Fin 11, μ k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]
      have hvn : ∑ j : Fin 4, gramVec k j * gramVec k j = 1 := by
        simpa [sq] using (gramVec_isV k).norm
      rw [hvn, mul_one]
    rw [← htr]
    simp only [hgram, ↓reduceIte]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hqq : ∑ j : Fin 4, q j * q j = 1 := by simpa [sq] using hnorm
    rw [hqq]
    ring
  exact ⟨μ, gramVec, gramVec_isV, hμ_nn, hμ_sum, hgram⟩

/-- **Every unit quaternion admits an 11-Clifford Gram decomposition at `pHat = (6 - 2√2)/7`.** -/
theorem gramCover {q : Fin 4 → ℝ} (hq : ∑ i, q i ^ 2 = 1) : GramCover q := by
  set σ := Tuple.sort fun i => -|q i|
  have hmono := Tuple.monotone_sort fun i => -|q i|
  set w : Fin 4 → ℝ := fun i => |q (σ i)|
  have hanti : ∀ i j, i ≤ j → w j ≤ w i := fun i j hij => by
    have := hmono hij; simp only [Function.comp_apply, neg_le_neg_iff] at this; exact this
  have hw : ∑ i, w i ^ 2 = 1 := by
    simp only [w, sq_abs]
    rw [Equiv.sum_comp σ fun i => q i ^ 2]; exact hq
  have hc := gramCover_sorted (hanti 0 1 (by decide)) (hanti 1 2 (by decide))
    (hanti 2 3 (by decide)) (abs_nonneg _) hw
  have ht := hc.transport σ (fun j => if 0 ≤ q j then 1 else -1)
    (fun j => by split_ifs <;> simp)
  convert ht using 1
  funext j
  simp only [w, Equiv.apply_symm_apply]
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-- **Universal BCLLSU upper bound (Lemma 2)**: for every `U ∈ SU(2)`, depolarizing noise
`pHat = (6 - 2√2)/7` makes `D_{pHat} ∘ U` a mixture of at most 11 Clifford unitaries. -/
theorem pHat_mem_depolAdmissible {U : Q1} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) :
    pHat ∈ depolAdmissible U := by
  obtain ⟨q, hq, rfl⟩ := exists_Uq_of_mem hU
  obtain ⟨μ, v, hv, hμ, hμ1, hgram⟩ := gramCover hq
  have hp0 : 0 ≤ pHat := by
    rw [pHat]; have : Real.sqrt 2 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hp1 : pHat ≤ 1 := by
    rw [pHat]; have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num); linarith
  refine ⟨hp0, hp1, 11, μ, fun k => Uv (hv k), fun k => Uv_mem_clifford (hv k), hμ, hμ1,
    fun ρ => ?_⟩
  change depolNoisy (Uq q) pHat ρ = ∑ k : Fin 11, (μ k : ℂ) • (Uq (v k) * ρ * (Uq (v k))ᴴ)
  simp only [depolNoisy, depolOp_eq_Φ, Uq_conj, Φ_smul, Φ_add, Φ_sum_fin]
  congr 1
  funext j l
  exact (hgram j l).symm

/-- For every `U ∈ SU(2)` and every `p ∈ [(6 - 2√2)/7, 1]`, `D_p ∘ U` is a mixture of Clifford
unitaries. -/
theorem isCliffordMixture_depolNoisy_of_ge_pHat {U : Q1}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) {p : ℝ} (hp : pHat ≤ p) (hp1 : p ≤ 1) :
    IsCliffordMixture (depolNoisy U p) :=
  isCliffordMixture_depolNoisy_mono (pHat_mem_depolAdmissible hU).2.2 hp hp1

theorem pDep_le_pHat {U : Q1} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) :
    pDep U ≤ pHat :=
  csInf_le ⟨0, fun _ h => h.1⟩ (pHat_mem_depolAdmissible hU)

/-- **Buhrman–Cleve–Laurent–Linden–Schrijver–Unger (arXiv:quant-ph/0604141v2, Lemma 2 &
Theorem 1)**: the worst-case depolarizing noise threshold making every one-qubit gate a mixture
of Clifford unitaries is `θ̂ = (6 - 2√2)/7 ≈ 45.3%`. -/
theorem thetaHat_eq : thetaHat = (6 - 2 * Real.sqrt 2) / 7 := by
  change thetaHat = pHat
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, rzGate (Real.pi / 4), rzGate_mem_specialUnitaryGroup _, rfl⟩
      fun _ ⟨_, hU, h⟩ => h ▸ pDep_le_pHat hU
  · rw [← pDep_T_eq]
    exact le_csSup ⟨pHat, fun _ ⟨_, hU, h⟩ => h ▸ pDep_le_pHat hU⟩
      ⟨rzGate (Real.pi / 4), rzGate_mem_specialUnitaryGroup _, rfl⟩

/-! ### The BCLLSU Section 5 bridge `θ̃ ≤ (3/4) θ̂` and exact `T`-gate adversarial threshold -/

/-- For every `U ∈ SU(2)`, `p_U ≤ (3/4) p_dep(U)` (BCLLSU, Section 5): depolarizing noise of rate
`p` has weight `1 - (3/4) p` on `U · U†` and `(3/4) p` on the CPTP error channel
`(1/3) ∑_{P ∈ {X, Y, Z}} P U · U† P`. -/
theorem pU_le_three_fourths_pDep {U : Q1} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) :
    pU U ≤ (3 / 4 : ℝ) * pDep U := by
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.1 hU).1
  have hne : (depolAdmissible U).Nonempty := ⟨pHat, pHat_mem_depolAdmissible hU⟩
  have hmem : ∀ p ∈ depolAdmissible U, (3 / 4 : ℝ) * p ∈ admissible U := by
    rintro p ⟨hp0, hp1, hmix⟩
    let E : Q1 → Q1 := fun ρ =>
      ((1 / 3 : ℝ) : ℂ) • (σX * (U * ρ * Uᴴ) * σX + σY * (U * ρ * Uᴴ) * σY +
        σZ * (U * ρ * Uᴴ) * σZ)
    have hE_cp : BoundMagic.IsKraus E := by
      let K : Fin 3 → Q1 := ![((1 / Real.sqrt 3 : ℝ) : ℂ) • (σX * U),
        ((1 / Real.sqrt 3 : ℝ) : ℂ) • (σY * U),
        ((1 / Real.sqrt 3 : ℝ) : ℂ) • (σZ * U)]
      refine ⟨3, K, fun X => ?_⟩
      have hX : σXᴴ = σX := (isHermitian_sig 0).eq
      have hY : σYᴴ = σY := (isHermitian_sig 1).eq
      have hZ : σZᴴ = σZ := (isHermitian_sig 2).eq
      have h3 : (1 / Real.sqrt 3 : ℝ) * (1 / Real.sqrt 3 : ℝ) = 1 / 3 := by
        rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
      simp only [E, K, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hX, hY, hZ,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, h3, ← smul_add, Matrix.mul_assoc]
    have hE_tp : ∀ ρ, (E ρ).trace = ρ.trace := fun ρ => by
      have htrP : ∀ a : Fin 3, (sig a * (U * ρ * Uᴴ) * sig a).trace = ρ.trace := fun a => by
        have haa : sig a * sig a = 1 := by
          fin_cases a <;> apply ext_bits <;> simp [mul_apply_bits]
        have hUU : Uᴴ * U = 1 := by
          rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU_unit
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, haa, Matrix.one_mul,
          Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
      simp only [E, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
      have h0 := htrP 0; have h1 := htrP 1; have h2 := htrP 2
      simp only [sig_zero, sig_one, sig_two] at h0 h1 h2
      rw [h0, h1, h2]
      push_cast; ring
    have heq : noisy U ((3 / 4 : ℝ) * p) E = depolNoisy U p := by
      funext ρ
      ext r c
      simp only [noisy, depolNoisy, E]
      rw [← depolOp_conj_unitary hU_unit ρ, depolOp_eq_pauliAvg]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    exact ⟨by linarith, by linarith, E, ⟨hE_cp, hE_tp⟩, heq.symm ▸ hmix⟩
  have hle_all : ∀ p ∈ depolAdmissible U, pU U ≤ (3 / 4 : ℝ) * p := fun p hp =>
    csInf_le ⟨0, fun _ h => h.1⟩ (hmem p hp)
  have hdiv : (4 / 3 : ℝ) * pU U ≤ pDep U :=
    le_csInf hne fun p hp => by linarith [hle_all p hp]
  linarith

/-- BCLLSU Section 5 bridge: `θ̃ ≤ (3/4) θ̂ = (9 - 3√2)/14 ≈ 34.0%`. -/
theorem thetaTilde_le_three_fourths_thetaHat : thetaTilde ≤ (3 / 4 : ℝ) * thetaHat := by
  rw [thetaTilde_eq, thetaHat_eq]
  have hs : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

private theorem choiFunctional_noisy_eq {U : Q1} (hUU : Uᴴ * U = 1) (p : ℝ) (E : Q1 → Q1) :
    BoundMagic.choiFunctional (noisy U p E) U =
      ((1 - p : ℝ) : ℂ) * 4 + (p : ℂ) * BoundMagic.choiFunctional E U := by
  change BoundMagic.choiFunctional
    (fun ρ => ((1 - p : ℝ) : ℂ) • (U * ρ * Uᴴ) + (p : ℂ) • E ρ) U = _
  rw [choiFunctional_add_smul, choiFunctional_ad, hUU, trace_bits]
  simp only [Matrix.one_apply_eq]; norm_num

private theorem choiFunctional_cliffordMix_eq {U : Q1} {r : ℕ} {q : Fin r → ℝ}
    {V : Fin r → Matrix.unitaryGroup (Fin 1 → F2) ℂ} {Ψ : Q1 → Q1}
    (heq : ∀ ρ, Ψ ρ = ∑ j, (q j : ℂ) • ((V j : Q1) * ρ * (V j : Q1)ᴴ)) :
    BoundMagic.choiFunctional Ψ U =
      ∑ j, (q j : ℂ) * (Complex.normSq ((Uᴴ * (V j : Q1)).trace) : ℂ) := by
  have hfun : Ψ = fun ρ => ∑ j, (q j : ℂ) • ((V j : Q1) * ρ * (V j : Q1)ᴴ) := funext heq
  rw [hfun, choiFunctional_sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [choiFunctional_ad, Complex.star_def, Complex.mul_conj]

/-- Lower bound on the adversarial noise threshold of the `T` gate: `p_T ≥ (2 - √2)/4`. -/
theorem pU_T_ge : (2 - Real.sqrt 2) / 4 ≤ pU (rzGate (Real.pi / 4)) := by
  let U := rzGate (Real.pi / 4)
  have hU_mem : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ :=
    rzGate_mem_specialUnitaryGroup _
  have hU_unit : U ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.1 hU_mem).1
  have hUU : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 hU_unit
  have hB : ∀ i j : Fin 3, |blochEntry (fun ρ => U * ρ * Uᴴ) i j| ≤
      if i = 2 ∧ j = 2 then 1 else if i ≠ 2 ∧ j ≠ 2 then Real.sqrt 2 / 2 else 0 := by
    have hcos : Real.cos (Real.pi / 4 / 2) * Real.cos (Real.pi / 4 / 2) -
        Real.sin (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2) = Real.sqrt 2 / 2 := by
      have h1 := Real.cos_two_mul (Real.pi / 4 / 2)
      rw [show 2 * (Real.pi / 4 / 2) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h1
      have hcs := Real.cos_sq_add_sin_sq (Real.pi / 4 / 2)
      nlinarith
    have hsin : 2 * (Real.cos (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2)) =
        Real.sqrt 2 / 2 := by
      have h1 := Real.sin_two_mul (Real.pi / 4 / 2)
      rw [show 2 * (Real.pi / 4 / 2) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h1
      linarith
    have hcs : Real.cos (Real.pi / 4 / 2) * Real.cos (Real.pi / 4 / 2) +
        Real.sin (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2) = 1 := by
      simpa [sq] using Real.cos_sq_add_sin_sq (Real.pi / 4 / 2)
    intro i j
    rw [show (fun ρ => U * ρ * Uᴴ) = fun ρ =>
      Uq ![Real.cos (Real.pi / 4 / 2), 0, 0, Real.sin (Real.pi / 4 / 2)] * ρ *
        (Uq ![Real.cos (Real.pi / 4 / 2), 0, 0, Real.sin (Real.pi / 4 / 2)])ᴴ from rfl,
      blochEntry_Uq]
    fin_cases i <;> fin_cases j <;>
      simp only [rot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_mul, add_zero, zero_add,
        sub_zero, zero_sub, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
        not_true_eq_false, not_false_eq_true, ne_eq] <;>
      first
      | (rw [abs_zero])
      | (rw [hcos, abs_of_nonneg (by positivity)])
      | (rw [show 2 * -(Real.cos (Real.pi / 4 / 2) * Real.sin (Real.pi / 4 / 2)) =
          -(Real.sqrt 2 / 2) by linarith, abs_neg, abs_of_nonneg (by positivity)])
      | (rw [hsin, abs_of_nonneg (by positivity)])
      | (rw [hcs, abs_one])
  have hnormSq : ∀ {V : Matrix.unitaryGroup (Fin 1 → F2) ℂ}, V ∈ Clifford (Fin 1) →
      Complex.normSq ((Uᴴ * (V : Q1)).trace) ≤ 2 + Real.sqrt 2 := by
    intro V hV
    choose b ε hε hb using exists_conj_sig hV
    have hVV : (V : Q1) * (V : Q1)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 V.property
    have hVV' : (V : Q1)ᴴ * V = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 V.property
    have hbinj : Function.Injective b := by
      intro a a' h
      by_contra hne
      apply sig_ne_smul_sig hne (ε a * ε a')
      have e1 : sig a = (V : Q1)ᴴ * (ε a • sig (b a)) * V := by
        rw [← hb a]; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
        rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
      have e2 : sig a' = (V : Q1)ᴴ * (ε a' • sig (b a')) * V := by
        rw [← hb a']; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
        rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
      have hsq : ε a' * ε a' = 1 := by rcases hε a' with h | h <;> rw [h] <;> norm_num
      rw [e1, e2, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_assoc (ε a), hsq, mul_one]
    have hεr : ∀ a, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (e : ℂ) = ε a := fun a => by
      rcases hε a with h | h
      · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
    choose er her1 her2 using hεr
    have hterm : ∀ a, ((sig a * (Uᴴ * (V : Q1)) * sig a * (Uᴴ * (V : Q1))ᴴ).trace).re =
        er a * (2 * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a) := fun a => by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have e : sig a * (Uᴴ * (V : Q1)) * sig a * ((V : Q1)ᴴ * U) =
          (sig a * Uᴴ * ((V : Q1) * sig a * (V : Q1)ᴴ)) * U := by
        simp only [Matrix.mul_assoc]
      rw [e, Matrix.trace_mul_comm, hb a, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, ← her2 a]
      have hcyc : (U * (sig a * Uᴴ * sig (b a))).trace =
          (sig (b a) * (U * sig a * Uᴴ)).trace := by
        rw [Matrix.trace_mul_comm (sig (b a))]
        simp only [Matrix.mul_assoc]
      rw [hcyc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        blochEntry]
      simp only [Complex.div_ofNat_re]; ring
    have hWW : ((Uᴴ * (V : Q1)) * (Uᴴ * (V : Q1))ᴴ).trace = 2 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        show Uᴴ * (V : Q1) * ((V : Q1)ᴴ * U) = Uᴴ * ((V : Q1) * (V : Q1)ᴴ) * U by
          simp only [Matrix.mul_assoc], hVV, Matrix.mul_one, hUU, trace_bits]
      simp only [Matrix.one_apply_eq]; norm_num
    have key := congrArg Complex.re (two_mul_normSq_trace (Uᴴ * (V : Q1)))
    rw [hWW, Complex.star_def, Complex.mul_conj] at key
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.re_sum, hterm] at key
    have hsum_le : ∑ a : Fin 3, er a * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a ≤
        1 + Real.sqrt 2 := by
      have h1 : ∀ a : Fin 3, er a * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a ≤
          |blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a| := fun a => by
        rcases her1 a with h | h <;> rw [h]
        · simpa using le_abs_self _
        · simpa using neg_le_abs _
      refine (Finset.sum_le_sum fun a _ => (h1 a).trans (hB (b a) a)).trans ?_
      rw [Fin.sum_univ_three]
      have h01 := hbinj.ne (show (0 : Fin 3) ≠ 1 by decide)
      have h02 := hbinj.ne (show (0 : Fin 3) ≠ 2 by decide)
      have h12 := hbinj.ne (show (1 : Fin 3) ≠ 2 by decide)
      generalize b 0 = x at h01 h02
      generalize b 1 = y at h01 h12
      generalize b 2 = z at h02 h12
      fin_cases x <;> fin_cases y <;> fin_cases z <;>
        first
        | exact absurd rfl h01
        | exact absurd rfl h02
        | exact absurd rfl h12
        | (simp; linarith [Real.sqrt_nonneg 2])
    have hrew : ∑ a : Fin 3, er a * (2 * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a) =
        2 * ∑ a : Fin 3, er a * blochEntry (fun ρ => U * ρ * Uᴴ) (b a) a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hrew] at key
    norm_num at key
    linarith
  have hne : (admissible U).Nonempty := ⟨pStar, pStar_mem_admissible hU_mem⟩
  refine le_csInf hne fun p ⟨hp0, _, E, hE, hmix⟩ => ?_
  obtain ⟨r, q, V, hV, hq, hq1, heq⟩ := hmix
  have hL := choiFunctional_noisy_eq hUU p E
  have hR := choiFunctional_cliffordMix_eq (U := U) heq
  have hE_nn : 0 ≤ (BoundMagic.choiFunctional E U).re :=
    (BoundMagic.IsKraus.choiFunctional_nonneg hE.1 U).1
  have hLre := congrArg Complex.re (hL.symm.trans hR)
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
    zero_mul, sub_zero, Complex.re_ofNat] at hLre
  have hsum_ub : ∑ j, q j * Complex.normSq ((Uᴴ * (V j : Q1)).trace) ≤ 2 + Real.sqrt 2 := by
    calc ∑ j, q j * Complex.normSq ((Uᴴ * (V j : Q1)).trace)
        ≤ ∑ j, q j * (2 + Real.sqrt 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hnormSq (hV j)) (hq j)
      _ = 2 + Real.sqrt 2 := by rw [← Finset.sum_mul, hq1, one_mul]
  nlinarith [mul_nonneg hp0 hE_nn]

/-- Upper bound on the adversarial noise threshold of the `T` gate: `p_T ≤ (2 - √2)/4`, attained
by the equal-weight mixture of the two Clifford unitaries `I` and `S`. -/
theorem pU_T_le : pU (rzGate (Real.pi / 4)) ≤ (2 - Real.sqrt 2) / 4 := by
  let U := rzGate (Real.pi / 4)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let pT := (2 - Real.sqrt 2) / 4
  have hpT_pos : 0 < pT := by simp only [pT]; linarith
  have hpT_le1 : pT ≤ 1 := by simp only [pT]; linarith
  let q : Fin 4 → ℝ := v4 (Real.cos (Real.pi / 8)) 0 0 (Real.sin (Real.pi / 8))
  have hU_eq : U = Uq q := by
    rw [show U = rzGate (Real.pi / 4) from rfl, rzGate_eq_v4]
    simp only [q, show Real.pi / 4 / 2 = Real.pi / 8 by ring]
  have hq_sq : ∑ j, q j ^ 2 = 1 := by
    simp only [q, v4, Fin.sum_univ_four, sq, mul_zero, add_zero]
    simpa [sq] using Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hcos_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have h1 := Real.cos_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four] at h1
    linarith
  have hsin_cos : Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = Real.sqrt 2 / 4 := by
    have h1 := Real.sin_two_mul (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h1
    linarith
  let hT := Real.cos (Real.pi / 8)
  have hhT_sq : 1 - hT ^ 2 = pT := by simp only [hT, pT, hcos_sq]; ring
  let v : Fin 2 → Fin 4 → ℝ
    | 0 => v4 1 0 0 0
    | 1 => v4 (Real.sqrt 2 / 2) 0 0 (Real.sqrt 2 / 2)
  have hv : ∀ k, IsV (v k) := fun k => by
    fin_cases k
    · exact ⟨0, ![1, 0, 0, 0], by decide, funext fun j => by fin_cases j <;> simp [v, v4, cT, dec]⟩
    · exact ⟨2, ![1, 0, 0, 1], by decide, funext fun j => by fin_cases j <;> simp [v, v4, cT, dec]⟩
  let μ : Fin 2 → ℝ := fun _ => 1 / 2
  have hμ : ∀ k, 0 ≤ μ k := fun _ => by norm_num
  have hμ1 : ∑ k, μ k = 1 := by norm_num [μ, Fin.sum_univ_two]
  have hcov : ∀ j, ∑ k, μ k * v k j = hT * q j := fun j => by
    rw [Fin.sum_univ_two]
    fin_cases j <;> dsimp only [μ, v, q, v4, hT]
    · rw [← sq, hcos_sq]; ring
    · ring
    · ring
    · rw [hsin_cos]; ring
  let d : Fin 2 → Fin 4 → ℝ := fun k j => v k j - hT * q j
  have hdd : ∑ k, μ k * ∑ j, d k j ^ 2 = pT := by
    have e : ∀ k, ∑ j, d k j ^ 2 = 1 - 2 * hT * ∑ j, v k j * q j + hT ^ 2 := fun k => by
      have hvn := (hv k).norm
      simp only [d, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
        ← Finset.mul_sum, hq_sq, hvn]
      rw [Finset.sum_congr rfl fun i _ =>
        show 2 * v k i * (hT * q i) = 2 * hT * (v k i * q i) by ring, ← Finset.mul_sum]
      ring
    have hm : ∑ k, μ k * (2 * hT * ∑ j, v k j * q j) = 2 * hT ^ 2 := by
      have e2 : ∀ k, μ k * (2 * hT * ∑ j, v k j * q j) =
          ∑ j, 2 * hT * q j * (μ k * v k j) := fun k => by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_comm]
      simp only [← Finset.mul_sum, hcov]
      rw [show ∑ j, 2 * hT * q j * (hT * q j) = 2 * hT ^ 2 * ∑ j, q j ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hq_sq, mul_one]
    rw [Finset.sum_congr rfl fun k _ => by rw [e k]]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one,
      hμ1, hm, ← Finset.sum_mul, ← hhT_sq]
    ring
  let E : Q1 → Q1 := fun ρ => ∑ k, ((μ k / pT : ℝ) : ℂ) • (Uq (d k) * ρ * (Uq (d k))ᴴ)
  have hadm : pT ∈ admissible U := by
    refine ⟨hpT_pos.le, hpT_le1, E, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨2, fun k => ((Real.sqrt (μ k / pT) : ℝ) : ℂ) • Uq (d k), fun X => ?_⟩
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (div_nonneg (hμ k) hpT_pos.le)]
    · intro ρ
      simp only [E, Matrix.trace_sum, Matrix.trace_smul, trace_Uq_conj, smul_eq_mul]
      have h1 : ∑ k, μ k / pT * ∑ j, d k j ^ 2 = 1 := by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, hdd, div_self hpT_pos.ne']
      calc ∑ k, ((μ k / pT : ℝ) : ℂ) * (((∑ j, d k j ^ 2 : ℝ) : ℂ) * ρ.trace)
          = ((∑ k, μ k / pT * ∑ j, d k j ^ 2 : ℝ) : ℂ) * ρ.trace := by
            push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ρ.trace := by rw [h1]; simp
    · refine ⟨2, μ, fun k => Uv (hv k), fun k => Uv_mem_clifford (hv k), hμ, hμ1, fun ρ => ?_⟩
      have key : ∀ j l, (1 - pT) * (q j * q l) +
          ∑ k, pT * (μ k / pT * (d k j * d k l)) = ∑ k, μ k * (v k j * v k l) := fun j l => by
        have e1 : ∀ k, pT * (μ k / pT * (d k j * d k l)) = μ k * (v k j * v k l) -
            hT * q l * (μ k * v k j) - hT * q j * (μ k * v k l) + hT ^ 2 * q j * q l * μ k :=
          fun k => by simp only [d]; field_simp; ring
        rw [Finset.sum_congr rfl fun k _ => e1 k]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcov, hμ1,
          ← hhT_sq]
        ring
      change noisy U pT E ρ = ∑ k, ((μ k : ℝ) : ℂ) • (Uq (v k) * ρ * (Uq (v k))ᴴ)
      rw [hU_eq]
      simp only [noisy, E, Uq_conj, Φ_smul, Φ_sum_fin, Φ_add]
      congr 1
      funext j l
      rw [Finset.mul_sum]
      exact key j l
  exact csInf_le ⟨0, fun _ h => h.1⟩ hadm

/-- **Exact adversarial noise threshold for the `T` (`π/8`) gate**: `p_T = (2 - √2)/4 ≈ 14.64%`
(Buhrman et al., Section 5; Reichardt, arXiv:quant-ph/0608085). -/
theorem pU_T_eq : pU (rzGate (Real.pi / 4)) = (2 - Real.sqrt 2) / 4 :=
  le_antisymm pU_T_le pU_T_ge

end WorstCaseNoise

end Clifford
