/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErrorModels
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Dynamical decoupling

Dynamical decoupling (Gottesman, Chapter 18, Section 18.5) suppresses the coupling of a system to
its environment by applying fast control pulses to the system alone. Let the system and the bath
evolve under a Hamiltonian `H` on `ℂ^n ⊗ ℂ^b`, and apply after each period `τ` of free evolution
a pulse `P_k ⊗ 1`. Writing `g_k = P_k ⋯ P_1` for the *toggling frames*, the evolution is

`P_K e^{-iτH} ⋯ P_1 e^{-iτH} = g_K · ∏_k g_k⁻¹ e^{-iτH} g_k = g_K · ∏_k e^{-iτ g_k⁻¹ H g_k}`,

and to first order in `τ` this is `g_K e^{-iKτ H̄}` with the *average Hamiltonian*
`H̄ = K⁻¹ ∑_k g_k⁻¹ H g_k` (Viola–Knill–Lloyd). When the frames run over a group whose twirl kills
every system operator except the identity (a *decoupling group*), `H̄` acts on the bath only,
so the system evolves trivially up to `O(τ²)`.

The file proves:

* the exponential estimates in a complete normed algebra that make "first order" precise:
  `‖e^{x_1} ⋯ e^{x_K} - e^{x_1 + ⋯ + x_K}‖ ≤ 2 (e^s - 1 - s)` with `s = ∑ ‖x_k‖`, and hence
  `≤ 2 s²` for `s ≤ 1`;
* the toggling-frame estimate for unitary frames in a C⋆-algebra;
* the decoupling identity for any Hermitian error basis (in particular the Pauli group):
  `∑_u (σ_u ⊗ 1) (∑_v σ_v ⊗ B_v) (σ_u ⊗ 1) = |V| (1 ⊗ B_0)`, valid for every system–bath
  Hamiltonian since every operator has such an expansion; cycling through all the frames of the
  basis therefore decouples the system from any bath to first order;
* the XY4 (Pauli-group) sequence `X τ Y τ X τ Y τ` on one qubit coupled to an arbitrary bath:
  its evolution is `-e^{-4iτ (1 ⊗ B_I)}` up to an explicit `O(τ²)` error;
* the CPMG / spin-echo sequence `X τ X τ`: its average Hamiltonian keeps only `1 ⊗ B_I` and
  `X ⊗ B_X`, and for pure dephasing `1 ⊗ B_I + Z ⊗ B_Z` with commuting bath terms (in
  particular a static field) the echo is exact: `X e^{-iτH} X e^{-iτH} = e^{-2iτ (1 ⊗ B_I)}`.

The norm on matrices is the operator norm (`Matrix.Norms.L2Operator`), for which conjugation by a
unitary is an isometry.

## Main definitions

* `DynamicalDecoupling.freeEvolution H τ`: `e^{-iτH}`.
* `DynamicalDecoupling.togglingEvolution H τ g`: `∏_k g_k⋆ e^{-iτH} g_k` for unitary frames.
* `DynamicalDecoupling.sysOp A`: the system operator `A ⊗ 1` on system ⊗ bath.
* `DynamicalDecoupling.pauliHamiltonian B`: `∑_σ σ ⊗ B_σ` on one qubit and a bath.
* `DynamicalDecoupling.sysUnitary`, `DynamicalDecoupling.basisFrames F`: the pulses `σ ⊗ 1` as
  unitaries, and the frames running through a Hermitian error basis.
* `DynamicalDecoupling.xy4Evolution H τ`, `DynamicalDecoupling.echoEvolution H τ`: the physical
  pulse sequences, with frames `xy4Frames` and `echoFrames`.

## Main statements

* `DynamicalDecoupling.norm_exp_le`, `norm_exp_sub_one_sub_le`: `‖e^x‖ ≤ e^{‖x‖}` and
  `‖e^x - 1 - x‖ ≤ e^{‖x‖} - 1 - ‖x‖`.
* `DynamicalDecoupling.norm_prod_exp_sub_exp_sum_le`: the first-order product formula.
* `DynamicalDecoupling.norm_togglingEvolution_sub_le`: the average-Hamiltonian estimate.
* `DynamicalDecoupling.sum_conj_eq_card_smul`, `sum_conj_eq_card_smul_partialTrace`: the
  decoupling identity for a Hermitian error basis; `eq_sum_kronecker`: every system–bath
  operator has a Pauli expansion on the system.
* `DynamicalDecoupling.norm_togglingEvolution_basisFrames_sub_le`: universal first-order
  decoupling by the frames of a Hermitian error basis (the `4^n` Pauli operators of `n` qubits).
* `DynamicalDecoupling.commute_exp_one_kronecker`: the bath-only evolution acts trivially on the
  system.
* `DynamicalDecoupling.pauli_twirl_hamiltonian`: the Pauli group is a decoupling group for one
  qubit.
* `DynamicalDecoupling.xy4Evolution_eq`, `DynamicalDecoupling.norm_xy4Evolution_add_le`,
  `DynamicalDecoupling.norm_xy4Evolution_add_le_sq`: XY4 decouples to first order.
* `DynamicalDecoupling.echo_average`, `DynamicalDecoupling.norm_echoEvolution_sub_le`,
  `DynamicalDecoupling.echoEvolution_eq_of_commute`,
  `DynamicalDecoupling.echoEvolution_static_field`: CPMG / spin echo.

## References

* L. Viola, E. Knill, S. Lloyd, *Dynamical decoupling of open quantum systems*, Phys. Rev. Lett.
  82, 2417 (1999).
* L. Viola, S. Lloyd, *Dynamical suppression of decoherence in two-state quantum systems*, Phys.
  Rev. A 58, 2733 (1998).
* E. L. Hahn, *Spin echoes*, Phys. Rev. 80, 580 (1950); H. Y. Carr, E. M. Purcell, Phys. Rev. 94,
  630 (1954); S. Meiboom, D. Gill, Rev. Sci. Instrum. 29, 688 (1958).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 18, Section 18.5.
-/

open Matrix
open NormedSpace (exp)
open scoped Kronecker Nat

namespace DynamicalDecoupling

/-! ### Exponential estimates in a complete normed algebra -/

section ExpBounds

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

/-- The tail of the exponential series is bounded by the tail of the real exponential series:
`‖e^x - ∑_{i < k} x^i / i!‖ ≤ e^{‖x‖} - ∑_{i < k} ‖x‖^i / i!`. -/
theorem norm_exp_sub_sum_range_le (x : 𝔸) (k : ℕ) :
    ‖exp x - ∑ i ∈ Finset.range k, ((i ! : ℂ)⁻¹) • x ^ i‖ ≤
      Real.exp ‖x‖ - ∑ i ∈ Finset.range k, (i ! : ℝ)⁻¹ * ‖x‖ ^ i := by
  have hx := (hasSum_nat_add_iff' k).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x)
  have ht := (hasSum_nat_add_iff' k).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖)
  rw [← Real.exp_eq_exp_ℝ] at ht
  simp only [smul_eq_mul] at ht
  refine hx.norm_le_of_bounded ht fun i ↦ ?_
  refine (norm_smul_le _ _).trans ?_
  rw [norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

/-- `‖e^x‖ ≤ e^{‖x‖}`. -/
theorem norm_exp_le (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  simpa using norm_exp_sub_sum_range_le x 0

/-- `‖e^x - 1‖ ≤ e^{‖x‖} - 1`. -/
theorem norm_exp_sub_one_le (x : 𝔸) : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  simpa using norm_exp_sub_sum_range_le x 1

/-- **Second-order remainder of the exponential**: `‖e^x - 1 - x‖ ≤ e^{‖x‖} - 1 - ‖x‖`. -/
theorem norm_exp_sub_one_sub_le (x : 𝔸) : ‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have h := norm_exp_sub_sum_range_le x 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    inv_one, pow_zero, one_smul, zero_add, pow_one, Nat.succ_eq_add_one, one_mul] at h
  rwa [sub_add_eq_sub_sub, sub_add_eq_sub_sub] at h

/-- The real function `t ↦ e^t - 1 - t` is nonnegative. -/
theorem exp_sub_one_sub_nonneg (t : ℝ) : 0 ≤ Real.exp t - 1 - t := by
  linarith [Real.add_one_le_exp t]

/-- The real function `t ↦ e^t - 1 - t` is monotone on `[0, ∞)`. -/
theorem exp_sub_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.exp a - 1 - a ≤ Real.exp b - 1 - b := by
  have h1 : 1 + (b - a) ≤ Real.exp (b - a) := by linarith [Real.add_one_le_exp (b - a)]
  have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 ≤ Real.exp a := Real.one_le_exp ha
  rw [h2]
  nlinarith

/-- `e^s - 1 - s ≤ s²` for `0 ≤ s ≤ 1`. -/
theorem exp_sub_one_sub_le_sq {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 - s ≤ s ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := s) (by rw [abs_of_nonneg hs]; exact hs1)
  exact (le_abs_self _).trans h

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- The norm of a list sum is at most the sum of the norms. -/
theorem norm_list_sum_le' (l : List 𝔸) : ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

/-- **Product of exponentials to first order.** For `x_1, …, x_K` in a complete normed algebra,
with `s = ∑ ‖x_k‖`,
`‖e^{x_1} ⋯ e^{x_K} - 1‖ ≤ e^s - 1` and
`‖e^{x_1} ⋯ e^{x_K} - 1 - (x_1 + ⋯ + x_K)‖ ≤ e^s - 1 - s`. -/
theorem norm_prod_exp_sub_le (l : List 𝔸) :
    ‖(l.map exp).prod - 1‖ ≤ Real.exp (l.map norm).sum - 1 ∧
      ‖(l.map exp).prod - 1 - l.sum‖ ≤
        Real.exp (l.map norm).sum - 1 - (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set P := (l.map exp).prod
    set s := (l.map norm).sum
    set t := ‖x‖
    have hE1 := norm_exp_sub_one_le x
    have hE2 := norm_exp_sub_one_sub_le x
    have hs : 0 ≤ s := List.sum_nonneg fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
      exact norm_nonneg b
    have ht : 0 ≤ t := norm_nonneg x
    have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
    have het : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hexp : Real.exp (t + s) = Real.exp t * Real.exp s := Real.exp_add t s
    have hP : ‖P‖ ≤ Real.exp s := by
      have : ‖P‖ ≤ ‖P - 1‖ + ‖(1 : 𝔸)‖ := by
        simpa using norm_add_le (P - 1) 1
      rw [norm_one] at this
      linarith
    constructor
    · have heq : exp x * P - 1 = (exp x - 1) * P + (P - 1) := by noncomm_ring
      rw [heq, hexp]
      calc ‖(exp x - 1) * P + (P - 1)‖ ≤ ‖exp x - 1‖ * ‖P‖ + ‖P - 1‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
        _ ≤ (Real.exp t - 1) * Real.exp s + (Real.exp s - 1) := by
            gcongr
        _ = Real.exp t * Real.exp s - 1 := by ring
    · have heq : exp x * P - 1 - (x + l.sum) =
          (exp x - 1 - x) + (P - 1 - l.sum) + (exp x - 1) * (P - 1) := by noncomm_ring
      rw [heq, hexp]
      have hPs : ‖P - 1‖ ≤ Real.exp s - 1 := ih1
      calc ‖(exp x - 1 - x) + (P - 1 - l.sum) + (exp x - 1) * (P - 1)‖
          ≤ ‖exp x - 1 - x‖ + ‖P - 1 - l.sum‖ + ‖exp x - 1‖ * ‖P - 1‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_mul_le _ _))
        _ ≤ (Real.exp t - 1 - t) + (Real.exp s - 1 - s) +
              (Real.exp t - 1) * (Real.exp s - 1) := by
            gcongr
        _ = Real.exp t * Real.exp s - 1 - (t + s) := by ring

/-- **The first-order product formula.** With `s = ∑ ‖x_k‖`,
`‖e^{x_1} ⋯ e^{x_K} - e^{x_1 + ⋯ + x_K}‖ ≤ 2 (e^s - 1 - s)`. The right side is `O(s²)`
(`norm_prod_exp_sub_exp_sum_le_sq`). -/
theorem norm_prod_exp_sub_exp_sum_le (l : List 𝔸) :
    ‖(l.map exp).prod - exp l.sum‖ ≤
      2 * (Real.exp (l.map norm).sum - 1 - (l.map norm).sum) := by
  have h1 := (norm_prod_exp_sub_le l).2
  have h2 := norm_exp_sub_one_sub_le l.sum
  have h3 := exp_sub_one_sub_mono (norm_nonneg l.sum) (norm_list_sum_le' l)
  have heq : (l.map exp).prod - exp l.sum =
      ((l.map exp).prod - 1 - l.sum) - (exp l.sum - 1 - l.sum) := by abel
  rw [heq]
  calc _ ≤ ‖(l.map exp).prod - 1 - l.sum‖ + ‖exp l.sum - 1 - l.sum‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- The first-order product formula with a quadratic bound: if `s = ∑ ‖x_k‖ ≤ 1` then
`‖e^{x_1} ⋯ e^{x_K} - e^{x_1 + ⋯ + x_K}‖ ≤ 2 s²`. -/
theorem norm_prod_exp_sub_exp_sum_le_sq (l : List 𝔸) (hs : (l.map norm).sum ≤ 1) :
    ‖(l.map exp).prod - exp l.sum‖ ≤ 2 * (l.map norm).sum ^ 2 := by
  have h0 : 0 ≤ (l.map norm).sum := List.sum_nonneg fun a ha ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg b
  have := exp_sub_one_sub_le_sq h0 hs
  linarith [norm_prod_exp_sub_exp_sum_le l]

end ExpBounds

/-! ### Toggling frames and the average Hamiltonian -/

section Defs

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
  [StarRing 𝔸]

/-- The free evolution `e^{-iτH}` for a time `τ`. -/
noncomputable def freeEvolution (H : 𝔸) (τ : ℝ) : 𝔸 :=
  exp ((-(Complex.I * τ)) • H)

/-- The evolution in the toggling frames `g_1, …, g_K` (unitary):
`∏_k g_k⋆ e^{-iτH} g_k`, the product taken in list order (the first factor of the list acts
last). -/
noncomputable def togglingEvolution (H : 𝔸) (τ : ℝ) (g : List (unitary 𝔸)) : 𝔸 :=
  (g.map fun u : unitary 𝔸 ↦ star (u : 𝔸) * freeEvolution H τ * u).prod

end Defs

section Toggling

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]
  [StarRing 𝔸] [CStarRing 𝔸]

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- Powers of a unitary conjugate: `(u⋆ x u)^k = u⋆ x^k u`. -/
theorem star_mul_mul_pow (u : unitary 𝔸) (x : 𝔸) (k : ℕ) :
    (star (u : 𝔸) * x * u) ^ k = star (u : 𝔸) * x ^ k * u := by
  induction k with
  | zero => simp [Unitary.star_mul_self_of_mem u.property]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    have h : (u : 𝔸) * star (u : 𝔸) = 1 := Unitary.mul_star_self_of_mem u.property
    calc star (u : 𝔸) * x ^ k * u * (star (u : 𝔸) * x * u) =
        star (u : 𝔸) * x ^ k * ((u : 𝔸) * star (u : 𝔸)) * x * u := by noncomm_ring
      _ = _ := by rw [h, mul_one, mul_assoc (star (u : 𝔸)) (x ^ k) x]

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- Conjugating an exponential by a unitary: `u⋆ e^x u = e^{u⋆ x u}`. -/
theorem star_mul_exp_mul (u : unitary 𝔸) (x : 𝔸) :
    star (u : 𝔸) * exp x * u = exp (star (u : 𝔸) * x * u) := by
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_left
    (star (u : 𝔸))).mul_right (u : 𝔸)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (star (u : 𝔸) * x * u)
  refine h1.unique ?_
  convert h2 using 1
  funext k
  rw [star_mul_mul_pow, mul_smul_comm, smul_mul_assoc]

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- Conjugation by a unitary preserves the norm in a C⋆-algebra. -/
theorem norm_star_mul_mul (u : unitary 𝔸) (x : 𝔸) : ‖star (u : 𝔸) * x * u‖ = ‖x‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ u.property,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem u.property)]

omit [NormOneClass 𝔸] [CStarRing 𝔸] in
/-- The toggling-frame evolution is the product of the exponentials of the conjugated
Hamiltonians, `∏_k e^{-iτ g_k⋆ H g_k}`. -/
theorem togglingEvolution_eq (H : 𝔸) (τ : ℝ) (g : List (unitary 𝔸)) :
    togglingEvolution H τ g =
      ((g.map fun u : unitary 𝔸 ↦ (-(Complex.I * τ)) • (star (u : 𝔸) * H * u)).map exp).prod := by
  simp only [togglingEvolution, freeEvolution, List.map_map]
  congr 1
  refine List.map_congr_left fun u _ ↦ ?_
  simp only [Function.comp_apply]
  rw [star_mul_exp_mul, mul_smul_comm, smul_mul_assoc]

/-- **The average-Hamiltonian estimate** (Viola–Knill–Lloyd). For unitary frames
`g_1, …, g_K`, the toggling-frame evolution differs from `e^{-iτ ∑_k g_k⋆ H g_k}` (that is,
`e^{-iKτ H̄}` with `H̄` the average Hamiltonian) by at most `2 (e^s - 1 - s)` with
`s = K |τ| ‖H‖`. -/
theorem norm_togglingEvolution_sub_le (H : 𝔸) (τ : ℝ) (g : List (unitary 𝔸)) :
    ‖togglingEvolution H τ g -
        exp ((-(Complex.I * τ)) • (g.map fun u : unitary 𝔸 ↦ star (u : 𝔸) * H * u).sum)‖ ≤
      2 * (Real.exp (g.length * (|τ| * ‖H‖)) - 1 - g.length * (|τ| * ‖H‖)) := by
  rw [togglingEvolution_eq]
  have h := norm_prod_exp_sub_exp_sum_le
    (g.map fun u : unitary 𝔸 ↦ (-(Complex.I * τ)) • (star (u : 𝔸) * H * u))
  have hsum : (g.map fun u : unitary 𝔸 ↦ (-(Complex.I * τ)) • (star (u : 𝔸) * H * u)).sum =
      (-(Complex.I * τ)) • (g.map fun u : unitary 𝔸 ↦ star (u : 𝔸) * H * u).sum := by
    rw [List.smul_sum, List.map_map]
    rfl
  have hnorm :
      ((g.map fun u : unitary 𝔸 ↦ (-(Complex.I * τ)) • (star (u : 𝔸) * H * u)).map norm).sum =
        g.length * (|τ| * ‖H‖) := by
    rw [List.map_map]
    have : ∀ u ∈ g, (norm ∘ fun u : unitary 𝔸 ↦ (-(Complex.I * τ)) • (star (u : 𝔸) * H * u)) u =
        |τ| * ‖H‖ := fun u _ ↦ by
      rw [Function.comp_apply, norm_smul, norm_star_mul_mul]
      simp
    rw [List.map_congr_left this, List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [hsum, hnorm] at h
  exact h

end Toggling

/-! ### Decoupling groups on system ⊗ bath -/

section Decoupling

variable {n b : Type}

/-- The operator `A ⊗ 1` on system ⊗ bath: a control pulse acting on the system alone. -/
def sysOp [DecidableEq b] (A : Matrix n n ℂ) : Matrix (n × b) (n × b) ℂ :=
  A ⊗ₖ (1 : Matrix b b ℂ)

theorem sysOp_mul_kronecker [Fintype n] [Fintype b] [DecidableEq b] (A C : Matrix n n ℂ)
    (B : Matrix b b ℂ) : sysOp A * (C ⊗ₖ B) = (A * C) ⊗ₖ B := by
  rw [sysOp, ← mul_kronecker_mul, Matrix.one_mul]

theorem kronecker_mul_sysOp [Fintype n] [Fintype b] [DecidableEq b] (A C : Matrix n n ℂ)
    (B : Matrix b b ℂ) : (C ⊗ₖ B) * sysOp A = (C * A) ⊗ₖ B := by
  rw [sysOp, ← mul_kronecker_mul, Matrix.mul_one]

theorem sysOp_mul [Fintype n] [Fintype b] [DecidableEq b] (A C : Matrix n n ℂ) :
    sysOp (b := b) A * sysOp C = sysOp (A * C) :=
  sysOp_mul_kronecker A C 1

@[simp]
theorem sysOp_one [DecidableEq n] [DecidableEq b] :
    sysOp (b := b) (1 : Matrix n n ℂ) = 1 :=
  one_kronecker_one

theorem sysOp_smul [DecidableEq b] (c : ℂ) (A : Matrix n n ℂ) :
    sysOp (b := b) (c • A) = c • sysOp A :=
  smul_kronecker c A 1

theorem star_sysOp [DecidableEq b] (A : Matrix n n ℂ) : star (sysOp (b := b) A) = sysOp Aᴴ := by
  rw [star_eq_conjTranspose, sysOp, sysOp, conjTranspose_kronecker, conjTranspose_one]

/-- Conjugating a product operator `C ⊗ B` by a pulse `A ⊗ 1` conjugates the system factor. -/
theorem sysOp_conj_kronecker [Fintype n] [Fintype b] [DecidableEq b] (A C : Matrix n n ℂ)
    (B : Matrix b b ℂ) : sysOp A * (C ⊗ₖ B) * sysOp A = (A * C * A) ⊗ₖ B := by
  rw [sysOp_mul_kronecker, kronecker_mul_sysOp]

/-- A unitary system operator gives a unitary pulse on system ⊗ bath. -/
theorem sysOp_mem_unitary [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {A : Matrix n n ℂ} (hA : A ∈ unitaryGroup n ℂ) :
    sysOp (b := b) A ∈ unitary (Matrix (n × b) (n × b) ℂ) := by
  rw [Matrix.mem_unitaryGroup_iff] at hA
  change sysOp (b := b) A ∈ unitaryGroup (n × b) ℂ
  rw [Matrix.mem_unitaryGroup_iff, star_sysOp, sysOp_mul, ← star_eq_conjTranspose, hA, sysOp_one]

/-- The pulse `A ⊗ 1` as a unitary of system ⊗ bath. -/
def sysUnitary [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] (A : Matrix n n ℂ)
    (hA : A ∈ unitaryGroup n ℂ) : unitary (Matrix (n × b) (n × b) ℂ) :=
  ⟨sysOp A, sysOp_mem_unitary hA⟩

@[simp]
theorem coe_sysUnitary [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    (A : Matrix n n ℂ) (hA : A ∈ unitaryGroup n ℂ) :
    ((sysUnitary (b := b) A hA : unitary (Matrix (n × b) (n × b) ℂ)) :
      Matrix (n × b) (n × b) ℂ) = sysOp A :=
  rfl

theorem sum_kronecker {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) (B : Matrix b b ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext x y
  simp [Matrix.sum_apply, Finset.sum_mul]

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **Every system–bath operator has a Pauli expansion on the system**:
`H = ∑_v σ_v ⊗ B_v`, with `B_v` the coefficient of `σ_v` in the blocks of `H`. -/
theorem eq_sum_kronecker [Fintype n] [DecidableEq n] [Nonempty n]
    (F : HermitianErrorBasis V n) (H : Matrix (n × b) (n × b) ℂ) :
    H = ∑ v, F.op v ⊗ₖ Matrix.of fun k l ↦ F.coeff (Matrix.of fun i j ↦ H (i, k) (j, l)) v := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have h := congr_fun (congr_fun (F.eq_sum_coeff (Matrix.of fun i j ↦ H (i, k) (j, l))) i) j
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [kronecker_apply, Matrix.of_apply, mul_comm]

/-- The sign of conjugating the identity element of a Hermitian error basis is `1`. -/
theorem sign_eq_one_of_op_eq_one [Fintype n] [DecidableEq n] [Nonempty n]
    (F : HermitianErrorBasis V n) {v₀ : V} (h₀ : F.op v₀ = 1) (u : V) : F.sign u v₀ = 1 := by
  have h := F.op_mul_op_mul_op u v₀
  rw [h₀, Matrix.mul_one, F.op_mul_self] at h
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congr_fun (congr_fun h i) i
  simpa using this.symm

/-- The sign characters sum to `|V|` at the identity and to `0` elsewhere. -/
theorem sum_sign_eq [Fintype n] [DecidableEq n] [Nonempty n] (F : HermitianErrorBasis V n)
    {v₀ : V} (h₀ : F.op v₀ = 1) (v : V) :
    ∑ u, F.sign u v = if v = v₀ then (Fintype.card V : ℂ) else 0 := by
  rw [← F.sum_sign_mul_star v v₀]
  simp [sign_eq_one_of_op_eq_one F h₀]

/-- **The decoupling identity** (Viola–Knill–Lloyd, the decoupling-group condition). Averaging
a system–bath Hamiltonian `∑_v σ_v ⊗ B_v` over conjugation by the system operators `σ_u ⊗ 1` of a
Hermitian error basis (for qubits, the Pauli group) kills every term except the bath-only one:
`∑_u (σ_u ⊗ 1) H (σ_u ⊗ 1) = |V| (1 ⊗ B_{v₀})`. -/
theorem sum_conj_eq_card_smul [Fintype n] [DecidableEq n] [Nonempty n] [Fintype b]
    [DecidableEq b] (F : HermitianErrorBasis V n) {v₀ : V} (h₀ : F.op v₀ = 1)
    (B : V → Matrix b b ℂ) :
    ∑ u, sysOp (F.op u) * (∑ v, F.op v ⊗ₖ B v) * sysOp (F.op u) =
      (Fintype.card V : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ B v₀) := by
  calc ∑ u, sysOp (F.op u) * (∑ v, F.op v ⊗ₖ B v) * sysOp (F.op u)
      = ∑ u, ∑ v, F.sign u v • (F.op v ⊗ₖ B v) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [sysOp_conj_kronecker, F.op_mul_op_mul_op, smul_kronecker]
    _ = ∑ v, (∑ u, F.sign u v) • (F.op v ⊗ₖ B v) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
    _ = _ := by
        simp only [sum_sign_eq F h₀, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, h₀]

/-- **A Hermitian error basis is a decoupling group for every system–bath Hamiltonian**: the
twirl of any `H` is `|V| (1 ⊗ B)`, where `B` is `|n|⁻¹` times the partial trace of `H` over the
system. -/
theorem sum_conj_eq_card_smul_partialTrace [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype b] [DecidableEq b] (F : HermitianErrorBasis V n) {v₀ : V} (h₀ : F.op v₀ = 1)
    (H : Matrix (n × b) (n × b) ℂ) :
    ∑ u, sysOp (F.op u) * H * sysOp (F.op u) =
      (Fintype.card V : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ
        Matrix.of fun k l ↦ (Fintype.card n : ℂ)⁻¹ * ∑ i, H (i, k) (i, l)) := by
  conv_lhs => rw [eq_sum_kronecker F H]
  rw [sum_conj_eq_card_smul F h₀]
  congr 3
  ext k l
  simp [HermitianErrorBasis.coeff, h₀, Matrix.trace]

/-- The bath-only evolution `e^{c (1 ⊗ B)}` commutes with every system operator `A ⊗ 1`: it
leaves the system untouched. -/
theorem commute_exp_one_kronecker [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    (c : ℂ) (B : Matrix b b ℂ) (A : Matrix n n ℂ) :
    Commute (exp (c • ((1 : Matrix n n ℂ) ⊗ₖ B))) (sysOp A) := by
  refine Commute.exp_left (Commute.smul_left ?_ c)
  change (1 ⊗ₖ B) * sysOp A = sysOp A * (1 ⊗ₖ B)
  rw [kronecker_mul_sysOp, sysOp_mul_kronecker, Matrix.one_mul, Matrix.mul_one]

/-- The operators of a Hermitian error basis are unitary. -/
theorem op_mem_unitaryGroup [Fintype n] [DecidableEq n] (F : HermitianErrorBasis V n) (u : V) :
    F.op u ∈ unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, F.conjTranspose_op, F.op_mul_self]

/-- The toggling frames running once through a Hermitian error basis (for `n` qubits, the
`4^n` Pauli operators), in any fixed order. -/
noncomputable def basisFrames [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    (F : HermitianErrorBasis V n) : List (unitary (Matrix (n × b) (n × b) ℂ)) :=
  Finset.univ.toList.map fun u ↦ sysUnitary (F.op u) (op_mem_unitaryGroup F u)

/-- The average Hamiltonian over the basis frames is bath-only. -/
theorem basisFrames_average [Fintype n] [DecidableEq n] [Nonempty n] [Fintype b]
    [DecidableEq b] (F : HermitianErrorBasis V n) {v₀ : V} (h₀ : F.op v₀ = 1)
    (H : Matrix (n × b) (n × b) ℂ) :
    ((basisFrames (b := b) F).map fun g : unitary (Matrix (n × b) (n × b) ℂ) ↦
        star (g : Matrix (n × b) (n × b) ℂ) * H * g).sum =
      (Fintype.card V : ℂ) • ((1 : Matrix n n ℂ) ⊗ₖ
        Matrix.of fun k l ↦ (Fintype.card n : ℂ)⁻¹ * ∑ i, H (i, k) (i, l)) := by
  rw [← sum_conj_eq_card_smul_partialTrace F h₀ H, basisFrames, List.map_map]
  have : ∀ u, ((fun g : unitary (Matrix (n × b) (n × b) ℂ) ↦
      star (g : Matrix (n × b) (n × b) ℂ) * H * g) ∘
        fun u ↦ sysUnitary (F.op u) (op_mem_unitaryGroup F u)) u =
      sysOp (F.op u) * H * sysOp (F.op u) := fun u ↦ by
    simp [star_sysOp, F.conjTranspose_op]
  rw [List.map_congr_left fun u _ ↦ this u, Finset.sum_map_toList]

open scoped Matrix.Norms.L2Operator in
/-- **Universal dynamical decoupling by a Hermitian error basis** (Viola–Knill–Lloyd). Cycling
the system through all the toggling frames `σ_u ⊗ 1` of a Hermitian error basis (for `n` qubits,
the `4^n`-pulse Pauli-group sequence) decouples it from an arbitrary bath to first order: the
evolution differs from the bath-only `e^{-i|V|τ (1 ⊗ B)}` by at most `2 (e^s - 1 - s)` with
`s = |V| |τ| ‖H‖`, where `B` is the normalized partial trace of `H` over the system. -/
theorem norm_togglingEvolution_basisFrames_sub_le [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype b] [DecidableEq b] [Nonempty b] (F : HermitianErrorBasis V n) {v₀ : V}
    (h₀ : F.op v₀ = 1) (H : Matrix (n × b) (n × b) ℂ) (τ : ℝ) :
    ‖togglingEvolution H τ (basisFrames F) -
        exp ((-(Complex.I * (Fintype.card V * τ : ℝ))) • ((1 : Matrix n n ℂ) ⊗ₖ
          Matrix.of fun k l ↦ (Fintype.card n : ℂ)⁻¹ * ∑ i, H (i, k) (i, l)))‖ ≤
      2 * (Real.exp (Fintype.card V * (|τ| * ‖H‖)) - 1 - Fintype.card V * (|τ| * ‖H‖)) := by
  have h := norm_togglingEvolution_sub_le H τ (basisFrames (b := b) F)
  rw [basisFrames_average F h₀] at h
  have hlen : ((basisFrames (b := b) F).length : ℝ) = Fintype.card V := by
    simp [basisFrames]
  rw [hlen, smul_smul] at h
  convert h using 5
  push_cast
  ring

end Decoupling

/-! ### One qubit: the Pauli group, XY4 and spin echo -/

section Qubit

variable {b : Type}

/-- A system–bath Hamiltonian of one qubit in Pauli form,
`H = I ⊗ B_I + X ⊗ B_X + Y ⊗ B_Y + Z ⊗ B_Z`. -/
noncomputable def pauliHamiltonian (B : Fin 4 → Matrix b b ℂ) :
    Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ :=
  ∑ v, qubitPauli v ⊗ₖ B v

theorem pauliHamiltonian_eq (B : Fin 4 → Matrix b b ℂ) :
    pauliHamiltonian B = (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0 + pauliX ⊗ₖ B 1 +
      pauliY ⊗ₖ B 2 + pauliZ ⊗ₖ B 3 := by
  simp [pauliHamiltonian, Fin.sum_univ_four, qubitPauli]

/-- Every Hamiltonian of a qubit and a bath is in Pauli form. -/
theorem exists_eq_pauliHamiltonian (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :
    ∃ B : Fin 4 → Matrix b b ℂ, H = pauliHamiltonian B :=
  ⟨_, eq_sum_kronecker qubitBasis H⟩

variable [Fintype b] [DecidableEq b]

/-- **The Pauli group decouples a qubit** (Viola–Lloyd): `∑_σ (σ ⊗ 1) H (σ ⊗ 1) = 4 (I ⊗ B_I)`
over `σ ∈ {I, X, Y, Z}`. -/
theorem pauli_twirl_hamiltonian (B : Fin 4 → Matrix b b ℂ) :
    ∑ u, sysOp (qubitPauli u) * pauliHamiltonian B * sysOp (qubitPauli u) =
      (4 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0) := by
  have h := sum_conj_eq_card_smul (b := b) qubitBasis (v₀ := 0) rfl B
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  exact h

omit [Fintype b] [DecidableEq b] in
theorem qubitPauli_mem_unitaryGroup (v : Fin 4) : qubitPauli v ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h1 := qubitBasis.conjTranspose_op v
  have h2 := qubitBasis.op_mul_self v
  simp only [qubitBasis_op] at h1 h2
  rw [h1, h2]

/-- The Pauli pulse `σ_v ⊗ 1` as a unitary. -/
noncomputable def pauliPulse (v : Fin 4) : unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :=
  sysUnitary (qubitPauli v) (qubitPauli_mem_unitaryGroup v)

theorem star_pauliPulse_mul_mul (v : Fin 4) (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) :
    star (pauliPulse (b := b) v : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) * H *
        (pauliPulse (b := b) v : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) =
      sysOp (qubitPauli v) * H * sysOp (qubitPauli v) := by
  have h1 := qubitBasis.conjTranspose_op v
  simp only [qubitBasis_op] at h1
  simp [pauliPulse, star_sysOp, h1]

/-- The toggling frames `Y, Z, X, I` (up to phases) of the XY4 sequence. -/
noncomputable def xy4Frames : List (unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ)) :=
  [pauliPulse 2, pauliPulse 3, pauliPulse 1, pauliPulse 0]

/-- The XY4 sequence: free evolution for `τ`, pulse `X`, free evolution, pulse `Y`, free
evolution, pulse `X`, free evolution, pulse `Y`. -/
noncomputable def xy4Evolution (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) (τ : ℝ) :
    Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ :=
  sysOp pauliY * freeEvolution H τ * sysOp pauliX * freeEvolution H τ *
    sysOp pauliY * freeEvolution H τ * sysOp pauliX * freeEvolution H τ

/-- **The XY4 sequence in the toggling frame**: up to the global phase `-1` it is
`∏_{g ∈ (Y, Z, X, I)} g e^{-iτH} g`. -/
theorem xy4Evolution_eq (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) (τ : ℝ) :
    xy4Evolution H τ = -togglingEvolution H τ xy4Frames := by
  have hYZ : sysOp (b := b) pauliY * sysOp pauliZ = Complex.I • sysOp pauliX := by
    rw [sysOp_mul, pauliY_mul_pauliZ, sysOp_smul]
  have hZX : sysOp (b := b) pauliZ * sysOp pauliX = Complex.I • sysOp pauliY := by
    rw [sysOp_mul, pauliZ_mul_pauliX, sysOp_smul]
  simp only [togglingEvolution, xy4Frames, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, star_pauliPulse_mul_mul]
  simp only [qubitPauli, Matrix.cons_val, sysOp_one, Matrix.one_mul, Matrix.mul_one]
  set e := freeEvolution H τ
  have : sysOp pauliY * e * sysOp pauliY * (sysOp pauliZ * e * sysOp pauliZ *
      (sysOp pauliX * e * sysOp pauliX * e)) =
      sysOp pauliY * e * (sysOp (b := b) pauliY * sysOp pauliZ) * e *
        (sysOp pauliZ * sysOp pauliX) * e * sysOp pauliX * e := by
    simp only [mul_assoc]
  rw [this, hYZ, hZX]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, neg_mul,
    neg_neg]
  simp only [xy4Evolution, e, mul_assoc]

/-- The average of a Pauli-form Hamiltonian over the XY4 frames is `4 (I ⊗ B_I)`. -/
theorem xy4_average (B : Fin 4 → Matrix b b ℂ) :
    ((xy4Frames (b := b)).map fun u : unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) ↦
        star (u : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) * pauliHamiltonian B * u).sum =
      (4 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0) := by
  rw [← pauli_twirl_hamiltonian B]
  simp only [xy4Frames, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    star_pauliPulse_mul_mul, Fin.sum_univ_four]
  abel

open scoped Matrix.Norms.L2Operator in
/-- **XY4 decouples a qubit from its bath to first order** (Viola–Knill–Lloyd). For every
system–bath Hamiltonian `H = I ⊗ B_I + X ⊗ B_X + Y ⊗ B_Y + Z ⊗ B_Z`, the evolution under the
XY4 sequence with pulse spacing `τ` is `-e^{-4iτ (I ⊗ B_I)}` (the system is untouched) up to an
error at most `2 (e^s - 1 - s)` with `s = 4 |τ| ‖H‖` (operator norm). -/
theorem norm_xy4Evolution_add_le [Nonempty b] (B : Fin 4 → Matrix b b ℂ) (τ : ℝ) :
    ‖xy4Evolution (pauliHamiltonian B) τ +
        exp ((-(Complex.I * (4 * τ : ℝ))) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0))‖ ≤
      2 * (Real.exp (4 * (|τ| * ‖pauliHamiltonian B‖)) - 1 -
        4 * (|τ| * ‖pauliHamiltonian B‖)) := by
  have h := norm_togglingEvolution_sub_le (pauliHamiltonian B) τ xy4Frames
  rw [xy4_average] at h
  have hlen : ((xy4Frames (b := b)).length : ℝ) = 4 := by simp [xy4Frames]
  rw [hlen] at h
  have harg : (-(Complex.I * (4 * τ : ℝ))) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0) =
      (-(Complex.I * τ)) • ((4 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0)) := by
    rw [smul_smul]
    congr 1
    push_cast
    ring
  rw [xy4Evolution_eq, harg, ← norm_neg]
  convert h using 2
  abel

open scoped Matrix.Norms.L2Operator in
/-- XY4 with a quadratic bound: if `4 |τ| ‖H‖ ≤ 1` the error is at most `32 τ² ‖H‖²`. -/
theorem norm_xy4Evolution_add_le_sq [Nonempty b] (B : Fin 4 → Matrix b b ℂ) (τ : ℝ)
    (hτ : 4 * (|τ| * ‖pauliHamiltonian B‖) ≤ 1) :
    ‖xy4Evolution (pauliHamiltonian B) τ +
        exp ((-(Complex.I * (4 * τ : ℝ))) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0))‖ ≤
      32 * (τ ^ 2 * ‖pauliHamiltonian B‖ ^ 2) := by
  have h0 : 0 ≤ 4 * (|τ| * ‖pauliHamiltonian B‖) := by positivity
  have h1 := exp_sub_one_sub_le_sq h0 hτ
  have h2 := norm_xy4Evolution_add_le B τ
  have h3 : (4 * (|τ| * ‖pauliHamiltonian B‖)) ^ 2 =
      16 * (τ ^ 2 * ‖pauliHamiltonian B‖ ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]
    ring
  linarith

/-- The spin-echo (CPMG) cycle: free evolution for `τ`, pulse `X`, free evolution, pulse `X`. -/
noncomputable def echoEvolution (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) (τ : ℝ) :
    Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ :=
  sysOp pauliX * freeEvolution H τ * sysOp pauliX * freeEvolution H τ

/-- The toggling frames `X, I` of the echo cycle. -/
noncomputable def echoFrames : List (unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ)) :=
  [pauliPulse 1, pauliPulse 0]

/-- The echo cycle in the toggling frame: `(X e^{-iτH} X) e^{-iτH}`. -/
theorem echoEvolution_eq (H : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) (τ : ℝ) :
    echoEvolution H τ = togglingEvolution H τ echoFrames := by
  simp only [togglingEvolution, echoFrames, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, star_pauliPulse_mul_mul]
  simp [qubitPauli, echoEvolution, mul_assoc]

/-- **The average Hamiltonian of the echo cycle**: conjugation by `X` flips the signs of the
`Y` and `Z` couplings, so `H + X H X = 2 (I ⊗ B_I + X ⊗ B_X)`. The echo removes dephasing
(`Z ⊗ B_Z`) and `Y` couplings to first order, but not `X ⊗ B_X`. -/
theorem echo_average (B : Fin 4 → Matrix b b ℂ) :
    ((echoFrames (b := b)).map fun u : unitary (Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) ↦
        star (u : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ) * pauliHamiltonian B * u).sum =
      (2 : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0 + pauliX ⊗ₖ B 1) := by
  have hX1 : pauliX * (1 : Matrix (ZMod 2) (ZMod 2) ℂ) * pauliX = 1 := by
    rw [Matrix.mul_one, pauliX_mul_self]
  have hXX : pauliX * pauliX * pauliX = pauliX := by
    rw [pauliX_mul_self, Matrix.one_mul]
  have hXY : pauliX * pauliY * pauliX = (-1 : ℂ) • pauliY :=
    qubit_ext (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply,
        F2.sum_univ_two])
      (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply, F2.sum_univ_two])
  have hXZ : pauliX * pauliZ * pauliX = (-1 : ℂ) • pauliZ :=
    qubit_ext (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply,
        F2.sum_univ_two])
      (by simp [Matrix.mul_apply, F2.sum_univ_two]) (by simp [Matrix.mul_apply, F2.sum_univ_two])
  rw [pauliHamiltonian_eq]
  simp only [echoFrames, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    star_pauliPulse_mul_mul, add_zero]
  have h1 : qubitPauli 1 = pauliX := rfl
  have h0 : qubitPauli 0 = 1 := rfl
  rw [h1, h0, sysOp_one, Matrix.one_mul, Matrix.mul_one]
  simp only [Matrix.mul_add, Matrix.add_mul, sysOp_conj_kronecker, hX1, hXX, hXY, hXZ,
    smul_kronecker]
  module

open scoped Matrix.Norms.L2Operator in
/-- **The echo cycle to first order**: with `s = 2 |τ| ‖H‖`,
`‖X e^{-iτH} X e^{-iτH} - e^{-2iτ (I ⊗ B_I + X ⊗ B_X)}‖ ≤ 2 (e^s - 1 - s)`. For pure dephasing
(`B_X = B_Y = 0`) the system is decoupled to first order. -/
theorem norm_echoEvolution_sub_le [Nonempty b] (B : Fin 4 → Matrix b b ℂ) (τ : ℝ) :
    ‖echoEvolution (pauliHamiltonian B) τ -
        exp ((-(Complex.I * (2 * τ : ℝ))) •
          ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B 0 + pauliX ⊗ₖ B 1))‖ ≤
      2 * (Real.exp (2 * (|τ| * ‖pauliHamiltonian B‖)) - 1 -
        2 * (|τ| * ‖pauliHamiltonian B‖)) := by
  have h := norm_togglingEvolution_sub_le (pauliHamiltonian B) τ echoFrames
  rw [echo_average] at h
  have hlen : ((echoFrames (b := b)).length : ℝ) = 2 := by simp [echoFrames]
  rw [hlen, smul_smul] at h
  rw [echoEvolution_eq]
  convert h using 5
  push_cast
  ring

/-- **The spin echo is exact for quasi-static dephasing** (Hahn). If
`H = I ⊗ B_I + Z ⊗ B_Z` with `B_I` and `B_Z` commuting (for instance a static, possibly unknown,
field `ω Z`), then `X e^{-iτH} X e^{-iτH} = e^{-2iτ (I ⊗ B_I)}`: the dephasing is refocused
exactly. -/
theorem echoEvolution_eq_of_commute (B₀ B₃ : Matrix b b ℂ) (h : Commute B₀ B₃) (τ : ℝ) :
    echoEvolution ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B₀ + pauliZ ⊗ₖ B₃) τ =
      exp ((-(Complex.I * (2 * τ : ℝ))) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B₀)) := by
  set a : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ := (1 : Matrix (ZMod 2) (ZMod 2) ℂ) ⊗ₖ B₀
  set c : Matrix (ZMod 2 × b) (ZMod 2 × b) ℂ := pauliZ ⊗ₖ B₃
  have hac : Commute a c := by
    change a * c = c * a
    simp only [a, c, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h.eq]
  have hXa : sysOp pauliX * a * sysOp pauliX = a := by
    rw [sysOp_conj_kronecker, Matrix.mul_one, pauliX_mul_self]
  have hXc : sysOp pauliX * c * sysOp pauliX = -c := by
    rw [sysOp_conj_kronecker, pauliX_mul_pauliZ, neg_mul, mul_assoc, pauliX_mul_self,
      Matrix.mul_one, show -pauliZ = (-1 : ℂ) • pauliZ by simp, smul_kronecker, neg_one_smul]
  have hX : sysOp (b := b) pauliX * sysOp pauliX = 1 := by
    rw [sysOp_mul, pauliX_mul_self, sysOp_one]
  have hconj : sysOp pauliX * freeEvolution (a + c) τ * sysOp pauliX =
      freeEvolution (a - c) τ := by
    have hu : IsUnit (sysOp (b := b) pauliX) := ⟨⟨_, _, hX, hX⟩, rfl⟩
    have hinv : (sysOp (b := b) pauliX)⁻¹ = sysOp pauliX := Matrix.inv_eq_left_inv hX
    have := Matrix.exp_conj (sysOp (b := b) pauliX) ((-(Complex.I * τ)) • (a + c)) hu
    rw [hinv] at this
    rw [freeEvolution, freeEvolution, ← this, mul_smul_comm, smul_mul_assoc, Matrix.mul_add,
      Matrix.add_mul, hXa, hXc, sub_eq_add_neg]
  have hcomm : Commute (a - c) (a + c) :=
    (Commute.add_right (Commute.refl a) hac).sub_left (Commute.add_right hac.symm (Commute.refl c))
  rw [echoEvolution, hconj, freeEvolution, freeEvolution,
    ← Matrix.exp_add_of_commute _ _ ((hcomm.smul_left _).smul_right _), ← smul_add,
    show a - c + (a + c) = (2 : ℂ) • a by rw [two_smul]; abel, smul_smul]
  congr 2
  push_cast
  ring

/-- **A static field is refocused exactly by the echo**: for `H = ω Z ⊗ 1`, whatever the value
of `ω`, `X e^{-iτH} X e^{-iτH} = 1`. -/
theorem echoEvolution_static_field (ω : ℝ) (τ : ℝ) :
    echoEvolution ((ω : ℂ) • sysOp (b := b) pauliZ) τ = 1 := by
  have h := echoEvolution_eq_of_commute (b := b) 0 ((ω : ℂ) • 1) (Commute.zero_left _) τ
  rw [kronecker_zero, zero_add, smul_zero, NormedSpace.exp_zero] at h
  rw [← h, sysOp, kronecker_smul]

end Qubit

end DynamicalDecoupling
