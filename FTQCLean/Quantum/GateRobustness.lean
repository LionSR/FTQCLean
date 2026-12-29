/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import QICLean.Analysis.TraceNorm.TraceNormContractivity

/-!
# Gate robustness can exceed the robustness of the Choi state

Harrow and Nielsen, "Robustness of quantum gates in the presence of noise"
(arXiv:quant-ph/0301108, Phys. Rev. A 68, 012308 (2003)), compare robustness measures of a gate
`E` on a bipartite system `AB` with the robustness of its state
`ρ(E) ≡ (I_{R_A} ⊗ E_{AB} ⊗ I_{R_B}) ∘ (|α⟩⟨α| ⊗ |β⟩⟨β|)` (eq. (5)), where `|α⟩`, `|β⟩` are
normalized maximally entangled states of `R_A A` and `B R_B`. The quotes below are verbatim from
the arXiv text, with the PDF's subscripts flattened.

Section IV defines the robustness of a state relative to another:

> Vidal and Tarrach [12] define the robustness of ρ relative to σ, R(ρ‖σ), to be the smallest
> non-negative number t such that the state
> 1/(1+t) ρ + t/(1+t) σ   (38)
> is separable. Equivalently, we can define R(ρ‖σ) to be the smallest non-negative number t such
> that ρ + tσ is separable

and

> We now define the robustness of ρ, R(ρ), to be the minimum relative robustness R(ρ‖σ) over
> all separable σ.

Section V defines `R(E‖F)` as the least `t` such that `E + tF` is separable, and notes:

> Applying the operation-separability theorem we immediately find the useful formula
> R(E‖F) = R_{R_A A:B R_B}(ρ(E)‖ρ(F)).   (51)

Section V.B:

> The separable robustness, Rs (E), is defined to be the minimum relative robustness R(E‖F) over
> all separable, trace-preserving quantum operations F. [...] The global robustness, Rg (E), is
> defined to be the minimum relative robustness R(E‖F) over all trace-preserving quantum
> operations F.

> R(ρ(E)) ≤ Rs (E),   (73)
> R(ρ(U)) ≤ Rg (U).   (74)

> Do the inequalities (73) and (74) hold with equality? We do not know the answer to this
> question, but suspect that the answer is, in general, "no", in both cases.

## Formalization

By (51), `R_g(U)` and `R_s(U)` are robustnesses of `ρ(U)` relative to the states `ρ(F)`. Which
states these are is given by HN's Theorems 2 and 3:

> Theorem 2 The set of density matrices, σ, of R_A A B R_B such that σ = ρ(E) for some
> trace-preserving quantum operation E is precisely the set such that tr_AB(σ) is the completely
> mixed state of R_A R_B.

> Theorem 3 The set of density matrices, σ, of R_A A B R_B such that σ = ρ(E) for some
> trace-preserving and separable quantum operation E is precisely the set such that (a) σ is
> separable with respect to the R_A A : B R_B cut; and (b) tr_AB(σ) is the completely mixed
> state of R_A R_B.

The definitions below use these characterizations; this file does not prove Theorems 1–3. Trace
preservation of `F` enters only through `IsChoiTP`: `ρ(F)` is positive semidefinite and its
marginal on the references `R_A R_B` is `I/6`.

* `Sep` is the convex hull of the products `α ⊗ β` of density matrices of `R_A A` and `B R_B`.
* `stateRob`, `globalRob` and `sepRob` are `sInf` of the `t ≥ 0` for which the mixture (38)
  is in `Sep`, with `σ` separable, the Choi state of a trace-preserving operation, or both. HN
  write "minimum"; `robustness_sets_nonempty` gives each set an explicit member, so the
  convention `sInf ∅ = 0` plays no role. Separability of the normalized mixture (38) is
  separability of `ρ + tσ` up to the factor `1 + t`.

For the qubit–qutrit gate `U = I - 2|1,2⟩⟨1,2|` (`gateU`, unitary by `gateU_mem_unitary`),
`stateRob_lt_globalRob_eq_sepRob` proves

  `R(ρ(U)) ≤ 379/400`, `R(ρ(U)) < R_g(U)`, `R_g(U) = 1`, `R_s(U) = 1`,

and `stateRob_eq` / `stateRob_exact_lt_globalRob_eq_sepRob` establish the exact Choi-state
robustness

  `R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)`.

So both (73) and (74) are strict for this `U`, as HN suspected.

* Lower bound `R_g(U) ≥ 1`. The functional `wit` (`16 Re tr(W ·)`) is nonnegative on `Sep`,
  because `16 W = Γ(3 q q†)`, where `Γ` is the partial transpose on `B R_B` (`W_cert`). It is at
  most `16` on Choi states of trace-preserving operations: `16(Y ⊗ I - W) ⪰ 0` (`YW_cert`),
  `tr Y = 6`, and the reference marginal is `I/6`. It equals `-16` at `ρ(U)` (`wit_rhoU`).
* Upper bound `R_s(U) ≤ 1`. An explicit separable Choi state `σ_F` with reference marginal `I/6`
  makes `(ρ(U) + σ_F)/2` a mixture of four products (`mix_sigF_mem`).
* `R(ρ(U)) ≤ 379/400`. An explicit separable `σ₀` makes the mixture (38) at `t = 379/400` a
  mixture of four products (`mix_sig0_mem`).

All matrix identities are checked over the Gaussian integers by `decide +kernel`.

## Not proved here

* HN's Theorems 1–3, which identify `ρ(F)` for trace-preserving (separable) `F` with
  `IsChoiTP` (and `Sep`). They are used as the definitions.

The exact value `R(ρ(U)) = 2√2/3` is proved in `stateRob_eq` (with
`stateRob_exact_lt_globalRob_eq_sepRob`), via an explicit four-product optimal decomposition
(`mix_sigOpt_mem`) and the exact partial-transpose spectral witness `WOpt` (`le_stateRob_exact`).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace GateRobustness

/-! ### Systems and the gate -/

/-- The system `R_A A`: the reference of `A` and the qubit `A`. -/
abbrev XA := Fin 2 × Fin 2

/-- The system `B R_B`: the reference of `B` and the qutrit `B`, written `(r_B, b)`. -/
abbrev YB := Fin 3 × Fin 3

/-- The four systems `R_A A B R_B`. -/
abbrev Idx := XA × YB

/-- Matrices on `R_A A B R_B`. -/
abbrev Mat := Matrix Idx Idx ℂ

/-- The qubit–qutrit gate `U = I - 2 |1, 2⟩⟨1, 2|`: the qubit controls `diag(1, 1, -1)`. -/
noncomputable def gateU : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  1 - (2 : ℂ) • Matrix.single (1, 2) (1, 2) 1

/-- `ψ(U) = (I_{R_A} ⊗ U_{AB} ⊗ I_{R_B}) |α⟩|β⟩` with `|α⟩`, `|β⟩` normalized maximally
entangled states of `R_A A` and `B R_B` (Harrow–Nielsen, eq. (5)). -/
noncomputable def choiVec (U : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) (i : Idx) : ℂ :=
  U (i.1.2, i.2.2) (i.1.1, i.2.1) / Real.sqrt 6

/-- `ρ(U) = |ψ(U)⟩⟨ψ(U)|`. -/
noncomputable def rhoU : Mat := vecMulVec (choiVec gateU) (star (choiVec gateU))

/-! ### Robustness -/

/-- A density matrix. -/
def IsDensity {n : Type*} [Fintype n] (α : Matrix n n ℂ) : Prop := α.PosSemidef ∧ α.trace = 1

/-- The states separable across `R_A A : B R_B`: convex combinations of products. -/
noncomputable def Sep : Set Mat :=
  convexHull ℝ {ρ | ∃ (α : Matrix XA XA ℂ) (β : Matrix YB YB ℂ), IsDensity α ∧ IsDensity β ∧
    ρ = α ⊗ₖ β}

/-- The mixture `ρ/(1 + t) + t σ/(1 + t)` of Harrow–Nielsen, eq. (38). -/
noncomputable def mix (ρ σ : Mat) (t : ℝ) : Mat := (1 / (1 + t)) • ρ + (t / (1 + t)) • σ

/-- The marginal `tr_{AB} σ` on the references `R_A R_B`. -/
def refMarg (σ : Mat) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  Matrix.of fun r r' => ∑ a, ∑ b, σ ((r.1, a), (r.2, b)) ((r'.1, a), (r'.2, b))

/-- The Choi states of trace-preserving operations (Harrow–Nielsen, Theorem 2): density matrices
whose marginal on `R_A R_B` is completely mixed. -/
def IsChoiTP (σ : Mat) : Prop := σ.PosSemidef ∧ refMarg σ = (1 / 6 : ℂ) • 1

/-- The robustness `R(ρ)`: the least `t ≥ 0` such that `ρ/(1 + t) + t σ/(1 + t)` is separable for
some separable `σ`. -/
noncomputable def stateRob (ρ : Mat) : ℝ := sInf {t | 0 ≤ t ∧ ∃ σ ∈ Sep, mix ρ σ t ∈ Sep}

/-- The global robustness `R_g`: as `R(ρ)`, with `σ` the Choi state of a trace-preserving
operation. -/
noncomputable def globalRob (ρ : Mat) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ σ, IsChoiTP σ ∧ mix ρ σ t ∈ Sep}

/-- The separable robustness `R_s`: as `R_g`, with `σ` separable as well (Harrow–Nielsen,
Theorem 3). -/
noncomputable def sepRob (ρ : Mat) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ σ ∈ Sep, IsChoiTP σ ∧ mix ρ σ t ∈ Sep}

/-! ### Integer mirrors -/

/-- Gaussian-integer matrices on `R_A A B R_B`. -/
abbrev ZMat := Matrix Idx Idx GaussianInt

/-- The complex matrix of a Gaussian-integer matrix. -/
noncomputable def castM : ZMat →+* Mat := GaussianInt.toComplex.mapMatrix

theorem castM_apply (M : ZMat) (i j : Idx) : castM M i j = GaussianInt.toComplex (M i j) := rfl

/-- Conjugation of a Gaussian integer. -/
def cj (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

theorem toComplex_cj (z : GaussianInt) :
    GaussianInt.toComplex (cj z) = star (GaussianInt.toComplex z) := by
  rw [GaussianInt.toComplex_def, GaussianInt.toComplex_def]
  apply Complex.ext <;> simp [cj]

/-- `u u†` for a Gaussian-integer vector. -/
def vvZ {n : Type*} (u : n → GaussianInt) : Matrix n n GaussianInt :=
  Matrix.of fun i j => u i * cj (u j)

/-- The product vector `a ⊗ b`. -/
def pv (a : XA → GaussianInt) (b : YB → GaussianInt) : Idx → GaussianInt := fun i => a i.1 * b i.2

/-- The index of a configuration of `R_A R_B` on the support of `ψ(U)`. -/
def rc (i : Idx) : Fin 6 := ⟨3 * i.1.1.val + i.2.1.val, by omega⟩

/-- Whether `a = r_A` and `b = r_B`: the support of `ψ(U)`. -/
def supp (i : Idx) : Bool := decide (i.1.2 = i.1.1 ∧ i.2.2 = i.2.1)

/-- A vector on the support of `ψ(U)`. -/
def onS (f : Fin 6 → ℤ) (i : Idx) : GaussianInt := if supp i then (f (rc i) : GaussianInt) else 0

/-- `√6 ψ(U)`. -/
def psiZ : Idx → GaussianInt := onS ![1, 1, 1, 1, 1, -1]

/-- The gate with Gaussian-integer entries. -/
def gateZ : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) GaussianInt :=
  1 - (2 : ℤ) • Matrix.single (1, 2) (1, 2) 1

theorem psiZ_eq_gateZ (i : Idx) : psiZ i = gateZ (i.1.2, i.2.2) (i.1.1, i.2.1) := by
  revert i; decide +kernel

theorem gateU_eq : gateU = GaussianInt.toComplex.mapMatrix gateZ := by
  ext i j
  simp only [gateU, gateZ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> norm_num [GaussianInt.toComplex_def]

theorem sqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)

theorem castM_vvZ {n : Type*} [Fintype n] [DecidableEq n] (u : n → GaussianInt) :
    GaussianInt.toComplex.mapMatrix (vvZ u) =
      vecMulVec (fun i => GaussianInt.toComplex (u i))
        (star fun i => GaussianInt.toComplex (u i)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, vvZ, Matrix.of_apply, vecMulVec_apply,
    Pi.star_apply, map_mul, toComplex_cj]

theorem rhoU_eq : rhoU = (1 / 6 : ℝ) • castM (vvZ psiZ) := by
  have h6 : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [rhoU, gateU_eq]
  ext i j
  simp only [choiVec, vecMulVec_apply, Pi.star_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    ← psiZ_eq_gateZ, Matrix.smul_apply, castM_apply, vvZ, Matrix.of_apply, map_mul, toComplex_cj,
    star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
  have hs : (Real.sqrt 6 : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  field_simp
  rw [sq, h6]
  push_cast
  ring

/-! ### The lower bound `R_g ≥ 1`: a witness -/

/-- The witness on the support. -/
def m6 : Fin 6 → Fin 6 → ℤ :=
  ![![1, 1, -2, -1, -1, 2], ![1, 1, -2, -1, -1, 2], ![-2, -2, 4, -2, -2, 4],
    ![-1, -1, -2, 1, 1, 2], ![-1, -1, -2, 1, 1, 2], ![2, 2, 4, 2, 2, 4]]

/-- Sixteen times the witness `W`. -/
def WZ : ZMat := Matrix.of fun i j => if supp i && supp j then (3 * m6 (rc i) (rc j) : ℤ) else 0

/-- Sixteen times `Y ⊗ I`, with `Y = diag(3/4, 3/4, 3/2, 3/4, 3/4, 3/2)` on `R_A R_B`. -/
def y16 : Fin 6 → ℕ := ![12, 12, 24, 12, 12, 24]

/-- `16 (Y ⊗ I)`. -/
def YIZ : ZMat := Matrix.diagonal fun i => (y16 (rc i) : GaussianInt)

/-- The diagonal part of the certificate for `Y ⊗ I - W ⪰ 0`. -/
def dZ (i : Idx) : GaussianInt := ((if supp i then 0 else y16 (rc i) : ℕ) : GaussianInt)

/-- The partial transpose on `B R_B`. -/
def gam {R : Type*} (M : Matrix Idx Idx R) : Matrix Idx Idx R :=
  Matrix.of fun i j => M (i.1, j.2) (j.1, i.2)

/-- The vector `q` with `16 W = Γ(3 q q†)`. -/
def qZ : Idx → GaussianInt := onS ![-1, -1, 2, 1, 1, 2]

set_option maxRecDepth 100000 in
/-- `16 W = Γ(3 q q†)`: the witness is the partial transpose of a positive matrix. -/
theorem W_cert : WZ = gam ((3 : ℤ) • vvZ qZ) := by decide +kernel

set_option maxRecDepth 100000 in
/-- `16 (Y ⊗ I - W) = D + 6 v₁v₁† + 6 v₂v₂† + 3 z z†`. -/
theorem YW_cert : YIZ - WZ = Matrix.diagonal dZ + (6 : ℤ) • vvZ (onS ![-1, 1, 0, 0, 0, 0]) +
    (6 : ℤ) • vvZ (onS ![0, 0, 0, -1, 1, 0]) + (3 : ℤ) • vvZ (onS ![-1, -1, -2, -1, -1, 2]) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem trace_WZ_psi : trace (WZ * vvZ psiZ) = -96 := by decide +kernel

/-- The witness functional `M ↦ 16 Re tr(W M)`. -/
noncomputable def wit (M : Mat) : ℝ := (trace (castM WZ * M)).re

theorem wit_add (M N : Mat) : wit (M + N) = wit M + wit N := by
  simp only [wit, Matrix.mul_add, trace_add, Complex.add_re]

theorem wit_smul (c : ℝ) (M : Mat) : wit (c • M) = c * wit M := by
  simp only [wit, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

theorem trace_castM (M : ZMat) : trace (castM M) = GaussianInt.toComplex (trace M) := by
  simp only [trace, diag, castM_apply, map_sum]

theorem trace_gam_mul {R : Type*} [CommRing R] (Q S : Matrix Idx Idx R) :
    trace (gam Q * S) = trace (Q * gam S) := by
  simp only [trace, diag, Matrix.mul_apply, gam, Matrix.of_apply]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Fintype.sum_equiv
    ⟨fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)), fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2)),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun p => ?_
  simp only [Equiv.coe_fn_mk]

theorem gam_kron (α : Matrix XA XA ℂ) (β : Matrix YB YB ℂ) : gam (α ⊗ₖ β) = α ⊗ₖ βᵀ := by
  ext i j
  simp [gam, kroneckerMap_apply]

theorem castM_gam (M : ZMat) : castM (gam M) = gam (castM M) := rfl

theorem castM_smul (n : ℤ) (M : ZMat) : castM (n • M) = n • castM M := map_zsmul castM n M

theorem vvZ_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (u : n → GaussianInt) :
    (GaussianInt.toComplex.mapMatrix (vvZ u)).PosSemidef := by
  rw [castM_vvZ]; exact posSemidef_vecMulVec_self_star _

/-- The witness is nonnegative on products of states. -/
theorem wit_nonneg_prod {α : Matrix XA XA ℂ} {β : Matrix YB YB ℂ} (hα : α.PosSemidef)
    (hβ : β.PosSemidef) : 0 ≤ wit (α ⊗ₖ β) := by
  rw [wit, W_cert, castM_gam, trace_gam_mul, gam_kron, castM_smul, Matrix.smul_mul, trace_smul]
  have := (vvZ_posSemidef qZ).re_trace_mul_nonneg (hα.kronecker hβ.transpose)
  rw [zsmul_eq_mul, Complex.mul_re]
  norm_num
  exact this

/-- The witness is nonnegative on separable states. -/
theorem wit_nonneg_sep {M : Mat} (hM : M ∈ Sep) : 0 ≤ wit M := by
  refine convexHull_min (t := {M | 0 ≤ wit M}) ?_ ?_ hM
  · rintro _ ⟨α, β, hα, hβ, rfl⟩
    exact wit_nonneg_prod hα.1 hβ.1
  · intro x hx y hy a b ha hb _
    change 0 ≤ wit (a • x + b • y)
    rw [wit_add, wit_smul, wit_smul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem castM_zsmul_real (n : ℤ) (M : ZMat) : castM (n • M) = (n : ℝ) • castM M := by
  rw [map_zsmul]; exact (Int.cast_smul_eq_zsmul ℝ n _).symm

theorem castM_natsmul_real (n : ℕ) (M : ZMat) :
    castM ((n : GaussianInt) • M) = (n : ℝ) • castM M := by
  ext i j
  simp only [castM_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
    Complex.real_smul, Complex.ofReal_natCast]

theorem castM_diagonal (d : Idx → GaussianInt) :
    castM (Matrix.diagonal d) = Matrix.diagonal fun i => GaussianInt.toComplex (d i) :=
  Matrix.diagonal_map (map_zero _)

theorem toComplex_natCast (n : ℕ) : GaussianInt.toComplex (n : GaussianInt) = n := map_natCast _ n

/-- `16 (Y ⊗ I - W)` is positive semidefinite. -/
theorem YW_posSemidef : (castM YIZ - castM WZ).PosSemidef := by
  rw [← map_sub, YW_cert, map_add, map_add, map_add, castM_zsmul_real, castM_zsmul_real,
    castM_zsmul_real, castM_diagonal]
  refine (((Matrix.posSemidef_diagonal_iff.2 fun i => ?_).add ((vvZ_posSemidef _).smul
    (by norm_num))).add ((vvZ_posSemidef _).smul (by norm_num))).add
    ((vvZ_posSemidef _).smul (by norm_num))
  rw [dZ, toComplex_natCast]
  exact_mod_cast Nat.zero_le _

theorem trace_diag_mul (g : Fin 2 × Fin 3 → ℂ) (σ : Mat) :
    trace (Matrix.diagonal (fun i : Idx => g (i.1.1, i.2.1)) * σ) =
      ∑ r, g r * refMarg σ r r := by
  simp only [trace, diag, diagonal_mul, refMarg, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- On the normalized Choi state of a trace-preserving map the witness is at most `16`:
`tr(W σ) ≤ tr((Y ⊗ I) σ) = tr(Y)/6 = 1`. -/
theorem wit_le_of_TP {σ : Mat} (hσ : IsChoiTP σ) : wit σ ≤ 16 := by
  have h := YW_posSemidef.re_trace_mul_nonneg hσ.1
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re] at h
  have hY : trace (castM YIZ * σ) = 16 := by
    rw [YIZ, castM_diagonal]
    refine (trace_diag_mul
      (fun r => GaussianInt.toComplex (y16 ⟨3 * r.1.val + r.2.val, by omega⟩)) σ).trans ?_
    rw [hσ.2]
    simp [Fintype.sum_prod_type, Fin.sum_univ_succ, y16, Matrix.smul_apply]
    norm_num
  rw [hY] at h
  simpa [wit] using h

theorem wit_rhoU : wit rhoU = -16 := by
  rw [wit, rhoU_eq, Matrix.mul_smul, trace_smul, ← map_mul, trace_castM, trace_WZ_psi]
  simp [GaussianInt.toComplex_def]
  norm_num

/-- Every `t` admissible for `R_g(U)` is at least `1`. -/
theorem one_le_of_global {t : ℝ} (ht : 0 ≤ t) {σ : Mat} (hσ : IsChoiTP σ)
    (hmix : mix rhoU σ t ∈ Sep) : 1 ≤ t := by
  have h0 := wit_nonneg_sep hmix
  have h1 := wit_le_of_TP hσ
  rw [mix, wit_add, wit_smul, wit_smul, wit_rhoU] at h0
  have ht1 : 0 < 1 + t := by linarith
  have : 0 ≤ -16 + t * wit σ := by
    have := mul_nonneg h0 ht1.le
    field_simp at this
    linarith
  nlinarith

/-! ### The upper bounds: explicit separable decompositions -/

theorem castM_vvZ_pv (a : XA → GaussianInt) (b : YB → GaussianInt) :
    castM (vvZ (pv a b)) =
      GaussianInt.toComplex.mapMatrix (vvZ a) ⊗ₖ GaussianInt.toComplex.mapMatrix (vvZ b) := by
  ext i j
  simp only [castM_apply, RingHom.mapMatrix_apply, Matrix.map_apply, kroneckerMap_apply, vvZ,
    Matrix.of_apply, pv, map_mul, toComplex_cj, star_mul']
  ring

theorem isDensity_vvZ {n : Type*} [Fintype n] [DecidableEq n] (a : n → GaussianInt) (na : ℕ)
    (hna : 0 < na) (ha : ∑ x, a x * cj (a x) = na) :
    IsDensity (((1 : ℝ) / na) • GaussianInt.toComplex.mapMatrix (vvZ a)) := by
  refine ⟨(vvZ_posSemidef a).smul (by positivity), ?_⟩
  have ht : trace (GaussianInt.toComplex.mapMatrix (vvZ a)) = na := by
    simp only [trace, diag, RingHom.mapMatrix_apply, Matrix.map_apply, vvZ, Matrix.of_apply,
      ← map_sum, ha, toComplex_natCast]
  rw [trace_smul, ht, Complex.real_smul]
  have : (na : ℂ) ≠ 0 := by exact_mod_cast hna.ne'
  push_cast
  field_simp

/-- A normalized sum of products of rank-one integer projectors is separable. -/
theorem sum_mem_sep {m : ℕ} (A : Fin m → XA → GaussianInt) (B : Fin m → YB → GaussianInt)
    (na nb : Fin m → ℕ) (N : ℕ) (ha : ∀ k, ∑ x, A k x * cj (A k x) = na k)
    (hb : ∀ k, ∑ y, B k y * cj (B k y) = nb k) (hpa : ∀ k, 0 < na k) (hpb : ∀ k, 0 < nb k)
    (hN : ∑ k, na k * nb k = N) (hN0 : 0 < N) :
    ((1 : ℝ) / N) • castM (∑ k, vvZ (pv (A k) (B k))) ∈ Sep := by
  have key : ∀ k, ((1 : ℝ) / (na k * nb k)) • castM (vvZ (pv (A k) (B k))) ∈ Sep := fun k =>
    subset_convexHull ℝ _ ⟨_, _, isDensity_vvZ _ _ (hpa k) (ha k),
      isDensity_vvZ _ _ (hpb k) (hb k), by
        rw [castM_vvZ_pv, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
        congr 1
        field_simp⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  have heq : ((1 : ℝ) / N) • castM (∑ k, vvZ (pv (A k) (B k))) =
      ∑ k, ((na k * nb k : ℝ) / N) • (((1 : ℝ) / (na k * nb k)) •
        castM (vvZ (pv (A k) (B k)))) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (na k * nb k : ℝ) ≠ 0 := by have := hpa k; have := hpb k; positivity
    rw [smul_smul]
    congr 1
    rw [div_mul_div_comm, mul_one, div_mul_cancel_right₀ this, one_div]
  rw [heq]
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => by positivity) ?_ fun k _ => key k
  rw [← Finset.sum_div, div_eq_one_iff_eq hN']
  exact_mod_cast hN

/-- Basis vectors `|00⟩` and `|11⟩` of `R_A A`. -/
def u0 : XA → GaussianInt := fun x => if x = (0, 0) then 1 else 0
/-- `|11⟩` on `R_A A`. -/
def u1 : XA → GaussianInt := fun x => if x = (1, 1) then 1 else 0
/-- `|00⟩ + |11⟩` on `R_B B`. -/
def eB : YB → GaussianInt := fun y => if y = (0, 0) ∨ y = (1, 1) then 1 else 0
/-- `|22⟩` on `R_B B`. -/
def fB : YB → GaussianInt := fun y => if y = (2, 2) then 1 else 0
/-- The four phases `1, i, -1, -i`. -/
def ph : Fin 4 → GaussianInt := ![1, ⟨0, 1⟩, -1, ⟨0, -1⟩]

/-- `6 σ_F`: the Choi matrix (times 6) of a separable trace-preserving map. -/
def SigF : ZMat := vvZ (pv u0 (eB - fB)) + vvZ (pv u1 (eB + fB))

/-- The `R_A A` vectors for `ψ(U) ψ(U)† + σ_F`. -/
def aS (k : Fin 4) : XA → GaussianInt := u0 + ph k • u1
/-- The `R_B B` vectors for `ψ(U) ψ(U)† + σ_F`. -/
def bS (k : Fin 4) : YB → GaussianInt := (eB + fB) + cj (ph k) • (eB - fB)

set_option maxRecDepth 100000 in
theorem SigF_cert : ∑ k, vvZ (pv (aS k) (bS k)) = (4 : ℤ) • (vvZ psiZ + SigF) := by
  rw [Fin.sum_univ_four]; decide +kernel

/-- The reference marginal of a Gaussian-integer matrix. -/
def refMargZ (M : ZMat) : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) GaussianInt :=
  Matrix.of fun r r' => ∑ a, ∑ b, M ((r.1, a), (r.2, b)) ((r'.1, a), (r'.2, b))

set_option maxRecDepth 100000 in
theorem refMargZ_SigF : refMargZ SigF = 1 := by decide +kernel

theorem refMarg_smul_castM (c : ℝ) (M : ZMat) :
    refMarg (c • castM M) = c • GaussianInt.toComplex.mapMatrix (refMargZ M) := by
  ext r r'
  simp only [refMarg, refMargZ, Matrix.of_apply, Matrix.smul_apply, castM_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, Finset.smul_sum]

/-- `σ_F = SigF / 6`. -/
noncomputable def sigF : Mat := ((1 : ℝ) / 6) • castM SigF

theorem sigF_mem : sigF ∈ Sep := by
  have h := sum_mem_sep ![u0, u1] ![eB - fB, eB + fB] ![1, 1] ![3, 3] 6 (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
  rwa [Fin.sum_univ_two] at h

theorem sigF_TP : IsChoiTP sigF := by
  refine ⟨?_, ?_⟩
  · rw [sigF, SigF, map_add]
    exact ((vvZ_posSemidef _).add (vvZ_posSemidef _)).smul (by norm_num)
  · rw [sigF, refMarg_smul_castM, refMargZ_SigF, map_one]
    ext r r'
    simp [Matrix.one_apply]

theorem mix_sigF_mem : mix rhoU sigF 1 ∈ Sep := by
  have h := sum_mem_sep aS bS (fun _ => 2) (fun k => ![8, 6, 4, 6] k) 48 (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
  rw [SigF_cert, castM_zsmul_real, map_add] at h
  convert h using 1
  rw [mix, rhoU_eq, sigF]
  push_cast
  module

/-- `E`: the separable part used for `R(ρ(U))`, `1024 |h⟩⟨h| ⊗ |e⟩⟨e| + 2500 |g⟩⟨g| ⊗ |f⟩⟨f|`
with `g = |00⟩ + |11⟩`, `h = |00⟩ - |11⟩` on `R_A A`. -/
def SigE : ZMat := vvZ (pv ((32 : GaussianInt) • (u0 - u1)) eB) +
  vvZ (pv ((50 : GaussianInt) • (u0 + u1)) fB)

/-- The `R_A A` vectors for `1600 ψψ† + E`. -/
def aR (k : Fin 4) : XA → GaussianInt := (5 : GaussianInt) • (u0 + u1) + (4 * ph k) • (u0 - u1)
/-- The `R_B B` vectors for `1600 ψψ† + E`. -/
def bR (k : Fin 4) : YB → GaussianInt := (4 : GaussianInt) • eB + (5 * cj (ph k)) • fB

set_option maxRecDepth 100000 in
theorem SigE_cert :
    ∑ k, vvZ (pv (aR k) (bR k)) = ((1600 : ℕ) : GaussianInt) • vvZ psiZ + SigE := by
  rw [Fin.sum_univ_four]; decide +kernel

/-- The separable state `σ₀ = E / 9096`. -/
noncomputable def sig0 : Mat := ((1 : ℝ) / 9096) • castM SigE

theorem sig0_mem : sig0 ∈ Sep := by
  have h := sum_mem_sep ![(32 : GaussianInt) • (u0 - u1), (50 : GaussianInt) • (u0 + u1)]
    ![eB, fB] ![2048, 5000] ![2, 1] 9096 (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (by decide) (by norm_num)
  rwa [Fin.sum_univ_two] at h

theorem mix_sig0_mem : mix rhoU sig0 (379 / 400) ∈ Sep := by
  have h := sum_mem_sep aR bR (fun _ => 82) (fun _ => 57) 18696 (by decide +kernel)
    (by decide +kernel) (by decide) (by decide) (by decide) (by norm_num)
  rw [SigE_cert, map_add, castM_natsmul_real] at h
  convert h using 1
  rw [mix, rhoU_eq, sig0]
  push_cast
  module

/-! ### The main theorem -/

set_option maxRecDepth 10000 in
theorem gateZ_mul_self : gateZ * gateZ = 1 := by decide +kernel

/-- `U = I - 2|1,2⟩⟨1,2|` is unitary. -/
theorem gateU_mem_unitary : gateU ∈ unitary (Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) := by
  have hs : star gateU = gateU := by
    ext i j
    simp only [gateU, Matrix.star_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply]
    split_ifs <;> simp_all [eq_comm]
  have hm : gateU * gateU = 1 := by
    rw [gateU_eq, ← map_mul, gateZ_mul_self, map_one]
  rw [Unitary.mem_iff, hs]
  exact ⟨hm, hm⟩

/-- The three sets whose infima define `R(ρ(U))`, `R_g(U)` and `R_s(U)` have explicit members,
so the `sInf ∅ = 0` convention plays no role. -/
theorem robustness_sets_nonempty :
    (379 / 400 : ℝ) ∈ {t | 0 ≤ t ∧ ∃ σ ∈ Sep, mix rhoU σ t ∈ Sep} ∧
    (1 : ℝ) ∈ {t | 0 ≤ t ∧ ∃ σ, IsChoiTP σ ∧ mix rhoU σ t ∈ Sep} ∧
    (1 : ℝ) ∈ {t | 0 ≤ t ∧ ∃ σ ∈ Sep, IsChoiTP σ ∧ mix rhoU σ t ∈ Sep} :=
  ⟨⟨by norm_num, sig0, sig0_mem, mix_sig0_mem⟩, ⟨zero_le_one, sigF, sigF_TP, mix_sigF_mem⟩,
    ⟨zero_le_one, sigF, sigF_mem, sigF_TP, mix_sigF_mem⟩⟩

/-- **Both inequalities (73) and (74) of Harrow–Nielsen are strict for the qubit–qutrit gate
`U = I - 2|1,2⟩⟨1,2|`.** The state robustness of its Choi state is at most `379/400 < 1`,
while its global and separable gate robustnesses both equal `1`. So `R(ρ(U)) < R_g(U)` and
`R(ρ(U)) < R_s(U)`. This answers the question after (74) ("Do the inequalities (73) and (74)
hold with equality?") negatively, as the authors suspected. -/
theorem stateRob_lt_globalRob_eq_sepRob :
    stateRob rhoU ≤ 379 / 400 ∧ stateRob rhoU < globalRob rhoU ∧ globalRob rhoU = 1 ∧
      sepRob rhoU = 1 := by
  obtain ⟨h0, h1, h2⟩ := robustness_sets_nonempty
  have hR : stateRob rhoU ≤ 379 / 400 := csInf_le ⟨0, fun t ht => ht.1⟩ h0
  have hg1 : 1 ≤ globalRob rhoU :=
    le_csInf ⟨1, h1⟩ fun t ⟨ht, σ, hσ, hmix⟩ => one_le_of_global ht hσ hmix
  have hg2 : globalRob rhoU ≤ 1 := csInf_le ⟨0, fun t ht => ht.1⟩ h1
  have hs1 : 1 ≤ sepRob rhoU :=
    le_csInf ⟨1, h2⟩ fun t ⟨ht, σ, _, hσ, hmix⟩ => one_le_of_global ht hσ hmix
  have hs2 : sepRob rhoU ≤ 1 := csInf_le ⟨0, fun t ht => ht.1⟩ h2
  refine ⟨hR, ?_, le_antisymm hg2 hg1, le_antisymm hs2 hs1⟩
  linarith

/-! ### Exact state robustness `R(ρ(U)) = 2√2 / 3` -/

section ExactStateRob

/-- Normalized Schmidt basis vector `|g⟩ = (|00⟩ + |11⟩) / √2` on `R_A A`. -/
noncomputable def gVec : XA → ℂ :=
  fun x => if x = (0, 0) ∨ x = (1, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Normalized Schmidt basis vector `|h⟩ = (|00⟩ - |11⟩) / √2` on `R_A A`. -/
noncomputable def hVec : XA → ℂ :=
  fun x =>
    if x = (0, 0) then ((1 / Real.sqrt 2 : ℝ) : ℂ)
    else if x = (1, 1) then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Normalized Schmidt basis vector `|e⟩ = (|00⟩ + |11⟩) / √2` on `B R_B`. -/
noncomputable def eVec : YB → ℂ :=
  fun y => if y = (0, 0) ∨ y = (1, 1) then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- Normalized Schmidt basis vector `|f⟩ = |22⟩` on `B R_B`. -/
noncomputable def fVec : YB → ℂ := fun y => if y = (2, 2) then 1 else 0

/-- Complex tensor product vector `a ⊗ b` on `R_A A B R_B`. -/
def tvec (a : XA → ℂ) (b : YB → ℂ) : Idx → ℂ := fun i => a i.1 * b i.2

private theorem star_gVec : star gVec = gVec := by
  ext x; simp [gVec]; split_ifs <;> simp

private theorem star_hVec : star hVec = hVec := by
  ext x; simp [hVec]; split_ifs <;> simp

private theorem star_eVec : star eVec = eVec := by
  ext y; simp [eVec]; split_ifs <;> simp

private theorem star_fVec : star fVec = fVec := by
  ext y; simp [fVec]

private theorem conj_gVec (x : XA) : (starRingEnd ℂ) (gVec x) = gVec x :=
  congrFun star_gVec x

private theorem conj_hVec (x : XA) : (starRingEnd ℂ) (hVec x) = hVec x :=
  congrFun star_hVec x

private theorem conj_eVec (y : YB) : (starRingEnd ℂ) (eVec y) = eVec y :=
  congrFun star_eVec y

private theorem conj_fVec (y : YB) : (starRingEnd ℂ) (fVec y) = fVec y :=
  congrFun star_fVec y

private theorem inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    linarith
  have hc : (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
    congrArg Complex.ofReal h
  simpa using hc

private theorem inv_sqrt2_sq_add :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
  rw [inv_sqrt2_mul_self]
  norm_num

private theorem dot_gVec_gVec : star gVec ⬝ᵥ gVec = 1 := by
  rw [star_gVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, gVec]
  norm_num [inv_sqrt2_sq_add]

private theorem dot_hVec_hVec : star hVec ⬝ᵥ hVec = 1 := by
  rw [star_hVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hVec]
  norm_num [inv_sqrt2_sq_add]

private theorem dot_gVec_hVec : star gVec ⬝ᵥ hVec = 0 := by
  rw [star_gVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, gVec, hVec]
  norm_num

private theorem dot_hVec_gVec : star hVec ⬝ᵥ gVec = 0 := by
  rw [star_hVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, gVec, hVec]
  norm_num

private theorem dot_eVec_eVec : star eVec ⬝ᵥ eVec = 1 := by
  rw [star_eVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, eVec]
  norm_num [inv_sqrt2_sq_add]

private theorem dot_fVec_fVec : star fVec ⬝ᵥ fVec = 1 := by
  rw [star_fVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, fVec]
  norm_num

private theorem dot_eVec_fVec : star eVec ⬝ᵥ fVec = 0 := by
  rw [star_eVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, eVec, fVec]
  norm_num

private theorem dot_fVec_eVec : star fVec ⬝ᵥ eVec = 0 := by
  rw [star_fVec]
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, eVec, fVec]
  norm_num

private theorem dot_tvec (a a' : XA → ℂ) (b b' : YB → ℂ) :
    star (tvec a b) ⬝ᵥ tvec a' b' = (star a ⬝ᵥ a') * (star b ⬝ᵥ b') := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [tvec, Pi.star_apply, star_mul']
  ring

private theorem vecMulVec_tvec (a : XA → ℂ) (b : YB → ℂ) :
    vecMulVec (tvec a b) (star (tvec a b)) =
      vecMulVec a (star a) ⊗ₖ vecMulVec b (star b) := by
  ext i j
  simp only [vecMulVec_apply, tvec, Pi.star_apply, star_mul', kroneckerMap_apply]
  ring

private theorem trace_vecMulVec {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    trace (vecMulVec u v) = v ⬝ᵥ u := by
  simp only [trace, diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (u v w z : ι → ℂ) :
    vecMulVec u v * vecMulVec w z = (v ⬝ᵥ w) • vecMulVec u z := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem trace_vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (u v w z : ι → ℂ) :
    trace (vecMulVec u v * vecMulVec w z) = (v ⬝ᵥ w) * (z ⬝ᵥ u) := by
  rw [vecMulVec_mul_vecMulVec, trace_smul, trace_vecMulVec, smul_eq_mul]

/-- The Schmidt decomposition of `|ψ(U)⟩`:
`|ψ(U)⟩ = √(2/3) |g⟩|e⟩ + √(1/3) |h⟩|f⟩`. -/
theorem choiVec_gateU_eq :
    choiVec gateU =
      ((Real.sqrt (2 / 3) : ℝ) : ℂ) • tvec gVec eVec +
        ((Real.sqrt (1 / 3) : ℝ) : ℂ) • tvec hVec fVec := by
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h1c : (Real.sqrt 2 : ℂ) / (Real.sqrt 3 : ℂ) *
      ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 6 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 2).ne'
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 3).ne'
    have h6 : (Real.sqrt 6 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < Real.sqrt 6).ne'
    have h23c : (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) = (Real.sqrt 6 : ℂ) := by exact_mod_cast h23
    rw [← h23c]
    field_simp
  have h2c : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 6 : ℂ)⁻¹ := by
    have h23c : (Real.sqrt 2 : ℂ) * (Real.sqrt 3 : ℂ) = (Real.sqrt 6 : ℂ) := by exact_mod_cast h23
    rw [← mul_inv, mul_comm, h23c]
  have h3c : (1 - 2 : ℂ) / (Real.sqrt 6 : ℂ) = -((Real.sqrt 6 : ℂ)⁻¹) := by ring
  ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
  fin_cases rA <;> fin_cases a <;> fin_cases rB <;> fin_cases b <;>
    simp [choiVec, gateU, tvec, gVec, hVec, eVec, fVec, h1c, h2c, h3c]

private theorem sqrt_two_thirds_mul_one_third :
    Real.sqrt (2 / 3) * Real.sqrt (1 / 3) = Real.sqrt 2 / 3 := by
  rw [← Real.sqrt_mul (by norm_num),
    show (2 / 3 : ℝ) * (1 / 3) = 2 / 9 by norm_num, Real.sqrt_div (by norm_num),
    show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The four fourth roots of unity `1, i, -1, -i` in `ℂ`. -/
def phC : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

/-- Optimal `R_A A` vectors for `R(ρ(U)) = 2√2/3`. -/
noncomputable def aOpt (k : Fin 4) : XA → ℂ :=
  ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) • gVec +
    (phC k * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) • hVec

/-- Optimal `B R_B` vectors for `R(ρ(U)) = 2√2/3`. -/
noncomputable def bOpt (k : Fin 4) : YB → ℂ :=
  ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) • eVec +
    (star (phC k) * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) • fVec

/-- Optimal separable state `σ_* = ½ |h⟩⟨h|⊗|e⟩⟨e| + ½ |g⟩⟨g|⊗|f⟩⟨f|` attaining `R(ρ(U)) = 2√2/3`.
-/
noncomputable def sigOpt : Mat :=
  (1 / 2 : ℝ) •
    (vecMulVec (tvec hVec eVec) (star (tvec hVec eVec)) +
      vecMulVec (tvec gVec fVec) (star (tvec gVec fVec)))

theorem sigOpt_mem : sigOpt ∈ Sep := by
  have h1 : vecMulVec (tvec hVec eVec) (star (tvec hVec eVec)) ∈ Sep :=
    subset_convexHull ℝ _ ⟨vecMulVec hVec (star hVec), vecMulVec eVec (star eVec),
      ⟨posSemidef_vecMulVec_self_star _, by rw [trace_vecMulVec, dot_hVec_hVec]⟩,
      ⟨posSemidef_vecMulVec_self_star _, by rw [trace_vecMulVec, dot_eVec_eVec]⟩,
      vecMulVec_tvec hVec eVec⟩
  have h2 : vecMulVec (tvec gVec fVec) (star (tvec gVec fVec)) ∈ Sep :=
    subset_convexHull ℝ _ ⟨vecMulVec gVec (star gVec), vecMulVec fVec (star fVec),
      ⟨posSemidef_vecMulVec_self_star _, by rw [trace_vecMulVec, dot_gVec_gVec]⟩,
      ⟨posSemidef_vecMulVec_self_star _, by rw [trace_vecMulVec, dot_fVec_fVec]⟩,
      vecMulVec_tvec gVec fVec⟩
  have hconv : (1 / 2 : ℝ) • vecMulVec (tvec hVec eVec) (star (tvec hVec eVec)) +
      (1 / 2 : ℝ) • vecMulVec (tvec gVec fVec) (star (tvec gVec fVec)) ∈ Sep :=
    (convex_convexHull ℝ _) h1 h2 (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
  simpa only [sigOpt, smul_add] using hconv

private theorem phC_mul_star (k : Fin 4) : phC k * star (phC k) = 1 := by
  fin_cases k <;> simp [phC]

private theorem star_phC_mul (k : Fin 4) : star (phC k) * phC k = 1 := by
  fin_cases k <;> simp [phC]

private theorem dot_aOpt (k : Fin 4) :
    star (aOpt k) ⬝ᵥ aOpt k = ((Real.sqrt (2 / 3) + Real.sqrt (1 / 3) : ℝ) : ℂ) := by
  have hsq0 : ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) = ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have hsq1 : ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have hstar : star (aOpt k) =
      ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) • star gVec +
        (star (phC k) * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) • star hVec := by
    ext x
    simp [aOpt, mul_comm]
  rw [hstar, aOpt, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dot_gVec_gVec, dot_gVec_hVec, dot_hVec_gVec, dot_hVec_hVec]
  simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, Complex.ofReal_add]
  rw [hsq0]
  congr 1
  calc star (phC k) * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
        (phC k * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ))
      = (star (phC k) * phC k) * (((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
          ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) := by ring
    _ = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := by rw [star_phC_mul, hsq1, one_mul]

private theorem dot_bOpt (k : Fin 4) :
    star (bOpt k) ⬝ᵥ bOpt k = ((Real.sqrt (2 / 3) + Real.sqrt (1 / 3) : ℝ) : ℂ) := by
  have hsq0 : ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) = ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have hsq1 : ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have hstar : star (bOpt k) =
      ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) • star eVec +
        (phC k * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) • star fVec := by
    ext y
    simp [bOpt, mul_comm]
  rw [hstar, bOpt, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dot_eVec_eVec, dot_eVec_fVec, dot_fVec_eVec, dot_fVec_fVec]
  simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero, Complex.ofReal_add]
  rw [hsq0]
  congr 1
  calc phC k * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
        (star (phC k) * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ))
      = (phC k * star (phC k)) * (((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
          ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) := by ring
    _ = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := by rw [phC_mul_star, hsq1, one_mul]

private theorem tvec_aOpt_bOpt (k : Fin 4) :
    tvec (aOpt k) (bOpt k) =
      choiVec gateU +
        (phC k * ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ)) • tvec hVec eVec +
        (star (phC k) * ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ)) • tvec gVec fVec := by
  have hsq0 : ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) = ((Real.sqrt (2 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have hsq1 : ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) = ((Real.sqrt (1 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (Real.sqrt_nonneg _))
  have hcross : ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) *
      ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) =
      ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Real.sqrt_nonneg _),
      sqrt_two_thirds_mul_one_third]
  rw [choiVec_gateU_eq]
  ext i
  simp only [tvec, aOpt, bOpt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hp : phC k * star (phC k) = 1 := phC_mul_star k
  calc (((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) * gVec i.1 +
          phC k * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) * hVec i.1) *
        (((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) * eVec i.2 +
          star (phC k) * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) * fVec i.2)
      = (((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ)) *
          (gVec i.1 * eVec i.2) +
        (phC k * star (phC k)) *
          (((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) *
          (hVec i.1 * fVec i.2) +
        phC k * (((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) *
          ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) * (hVec i.1 * eVec i.2) +
        star (phC k) * (((Real.sqrt (Real.sqrt (2 / 3)) : ℝ) : ℂ) *
          ((Real.sqrt (Real.sqrt (1 / 3)) : ℝ) : ℂ)) * (gVec i.1 * fVec i.2) := by ring
    _ = ((Real.sqrt (2 / 3) : ℝ) : ℂ) * (gVec i.1 * eVec i.2) +
        ((Real.sqrt (1 / 3) : ℝ) : ℂ) * (hVec i.1 * fVec i.2) +
        phC k * ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) * (hVec i.1 * eVec i.2) +
        star (phC k) * ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) * (gVec i.1 * fVec i.2) := by
          rw [hsq0, hsq1, hcross, hp, one_mul]

/-- The exact four-product decomposition of `ρ(U) + (2√2 / 3) σ_*`. -/
theorem sum_aOpt_bOpt_eq :
    ((1 / 4 : ℝ) : ℝ) • ∑ k : Fin 4, vecMulVec (tvec (aOpt k) (bOpt k))
        (star (tvec (aOpt k) (bOpt k))) =
      rhoU + (2 * Real.sqrt 2 / 3 : ℝ) • sigOpt := by
  have h0 : phC 0 = 1 := rfl
  have h1 : phC 1 = Complex.I := rfl
  have h2 : phC 2 = -1 := rfl
  have h3 : phC 3 = -Complex.I := rfl
  have hconj_c : star ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) =
      ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hconj_I : star (Complex.I : ℂ) = -Complex.I := by
    rw [Complex.star_def, Complex.conj_I]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_four,
    tvec_aOpt_bOpt, rhoU, sigOpt, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply,
    star_add, star_mul', hconj_c, smul_eq_mul, h0, h1, h2, h3, star_one, hconj_I,
    star_neg, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  set c : ℂ := ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ)
  have hsq : c ^ 2 = (Real.sqrt 2 : ℂ) / 3 := by
    have hm : c * c = ((Real.sqrt 2 / 3 : ℝ) : ℂ) := by
      change ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) * ((Real.sqrt (Real.sqrt 2 / 3) : ℝ) : ℂ) = _
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (by positivity))
    rw [sq, hm, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have h1c : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  rw [h1c]
  ring_nf
  rw [hI2, hsq]
  ring

theorem mix_sigOpt_mem : mix rhoU sigOpt (2 * Real.sqrt 2 / 3) ∈ Sep := by
  set L : ℝ := Real.sqrt (2 / 3) + Real.sqrt (1 / 3)
  have hLpos : 0 < L := by positivity
  have hLsq : L ^ 2 = 1 + 2 * Real.sqrt 2 / 3 := by
    have h1 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    have h2 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    calc L ^ 2 = Real.sqrt (2 / 3) ^ 2 + 2 * (Real.sqrt (2 / 3) * Real.sqrt (1 / 3)) +
            Real.sqrt (1 / 3) ^ 2 := by ring
      _ = 2 / 3 + 2 * (Real.sqrt 2 / 3) + 1 / 3 := by
          rw [h1, h2, sqrt_two_thirds_mul_one_third]
      _ = 1 + 2 * Real.sqrt 2 / 3 := by ring
  have hterm : ∀ k : Fin 4,
      (1 / L ^ 2 : ℝ) • vecMulVec (tvec (aOpt k) (bOpt k))
        (star (tvec (aOpt k) (bOpt k))) ∈ Sep := fun k => by
    refine subset_convexHull ℝ _
      ⟨(1 / L : ℝ) • vecMulVec (aOpt k) (star (aOpt k)),
       (1 / L : ℝ) • vecMulVec (bOpt k) (star (bOpt k)), ?_, ?_, ?_⟩
    · refine ⟨(posSemidef_vecMulVec_self_star _).smul (by positivity), ?_⟩
      rw [trace_smul, trace_vecMulVec, dot_aOpt, Complex.real_smul]
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
      simp only [L, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add] at hLc ⊢
      field_simp
    · refine ⟨(posSemidef_vecMulVec_self_star _).smul (by positivity), ?_⟩
      rw [trace_smul, trace_vecMulVec, dot_bOpt, Complex.real_smul]
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hLpos.ne'
      simp only [L, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_add] at hLc ⊢
      field_simp
    · rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← vecMulVec_tvec]
      congr 1
      field_simp
  have hconv : ∑ k : Fin 4, (1 / 4 : ℝ) •
      ((1 / L ^ 2 : ℝ) • vecMulVec (tvec (aOpt k) (bOpt k))
        (star (tvec (aOpt k) (bOpt k)))) ∈ Sep :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) (by norm_num) fun k _ => hterm k
  convert hconv using 1
  have h1 : ∑ k : Fin 4, (1 / 4 : ℝ) •
        ((1 / L ^ 2 : ℝ) • vecMulVec (tvec (aOpt k) (bOpt k))
          (star (tvec (aOpt k) (bOpt k)))) =
      (1 / (1 + 2 * Real.sqrt 2 / 3) : ℝ) •
        ((1 / 4 : ℝ) • ∑ k : Fin 4, vecMulVec (tvec (aOpt k) (bOpt k))
          (star (tvec (aOpt k) (bOpt k)))) := by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, hLsq, mul_comm]
  rw [h1, sum_aOpt_bOpt_eq, mix, smul_add, smul_smul]
  congr 2
  ring

/-- Upper bound: `R(ρ(U)) ≤ 2√2 / 3`. -/
theorem stateRob_le_exact : stateRob rhoU ≤ 2 * Real.sqrt 2 / 3 :=
  csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨by positivity, sigOpt, sigOpt_mem, mix_sigOpt_mem⟩

/-- The vector `|v_-⟩ = (|g⟩|f⟩ - |h⟩|e⟩) / √2` whose partial-transpose projector certifies
`R(ρ(U)) ≥ 2√2 / 3`. -/
noncomputable def vMinus : Idx → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (tvec gVec fVec - tvec hVec eVec)

/-- `|w_+⟩ = (|g⟩|e⟩ + |h⟩|f⟩) / √2`. -/
noncomputable def wPlus : Idx → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (tvec gVec eVec + tvec hVec fVec)

/-- `|w_-⟩ = (|g⟩|e⟩ - |h⟩|f⟩) / √2`. -/
noncomputable def wMinus : Idx → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (tvec gVec eVec - tvec hVec fVec)

/-- The exact witness `W_opt = Γ(|v_-⟩⟨v_-|)`. -/
noncomputable def WOpt : Mat := gam (vecMulVec vMinus (star vMinus))

/-- The rank-3 projection `|gf⟩⟨gf| + |he⟩⟨he| + |w_-⟩⟨w_-|`. -/
noncomputable def P3 : Mat :=
  vecMulVec (tvec gVec fVec) (star (tvec gVec fVec)) +
    vecMulVec (tvec hVec eVec) (star (tvec hVec eVec)) +
    vecMulVec wMinus (star wMinus)

private theorem WOpt_eq_spectral :
    WOpt = (1 / 2 : ℝ) • (P3 - vecMulVec wPlus (star wPlus)) := by
  have hconj2 : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
    exact inv_sqrt2_mul_self
  ext i j
  simp only [WOpt, P3, gam, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    vMinus, wPlus, wMinus, vecMulVec_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    Pi.star_apply, star_smul, star_sub, star_add, tvec, star_mul',
    Complex.star_def, conj_gVec, conj_hVec, conj_eVec, conj_fVec, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hhalf' : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) = (1 / 2 : ℂ) := by
    rw [one_div]
    exact inv_sqrt2_mul_self
  have hconj2' : (starRingEnd ℂ) (1 / (Real.sqrt 2 : ℂ)) = 1 / (Real.sqrt 2 : ℂ) := by
    simp
  rw [hconj2']
  calc 1 / (Real.sqrt 2 : ℂ) * (gVec i.1 * fVec j.2 - hVec i.1 * eVec j.2) *
        (1 / (Real.sqrt 2 : ℂ) * (gVec j.1 * fVec i.2 - hVec j.1 * eVec i.2))
      = (1 / (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt 2 : ℂ))) *
          (gVec i.1 * fVec i.2 * (gVec j.1 * fVec j.2) +
            hVec i.1 * eVec i.2 * (hVec j.1 * eVec j.2) -
            gVec i.1 * eVec i.2 * (hVec j.1 * fVec j.2) -
            hVec i.1 * fVec i.2 * (gVec j.1 * eVec j.2)) := by ring
    _ = (1 / 2 : ℂ) *
          (gVec i.1 * fVec i.2 * (gVec j.1 * fVec j.2) +
            hVec i.1 * eVec i.2 * (hVec j.1 * eVec j.2) +
            (1 / (Real.sqrt 2 : ℂ) * (1 / (Real.sqrt 2 : ℂ))) *
              ((gVec i.1 * eVec i.2 - hVec i.1 * fVec i.2) *
                (gVec j.1 * eVec j.2 - hVec j.1 * fVec j.2) -
              (gVec i.1 * eVec i.2 + hVec i.1 * fVec i.2) *
                (gVec j.1 * eVec j.2 + hVec j.1 * fVec j.2))) := by
          rw [hhalf']; ring
    _ = _ := by ring

private theorem P3_isHermitian : P3ᴴ = P3 := by
  unfold P3
  simp only [conjTranspose_add]
  have hv : ∀ u : Idx → ℂ, (vecMulVec u (star u))ᴴ = vecMulVec u (star u) := fun u => by
    ext i j; simp [vecMulVec_apply, mul_comm]
  rw [hv, hv, hv]

private theorem P3_mul_self : P3 * P3 = P3 := by
  have hw_star : star wMinus = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (star (tvec gVec eVec) - star (tvec hVec fVec)) := by
    ext i; simp [wMinus]
  have h11 : star (tvec gVec fVec) ⬝ᵥ tvec gVec fVec = 1 := by
    rw [dot_tvec, dot_gVec_gVec, dot_fVec_fVec, mul_one]
  have h22 : star (tvec hVec eVec) ⬝ᵥ tvec hVec eVec = 1 := by
    rw [dot_tvec, dot_hVec_hVec, dot_eVec_eVec, mul_one]
  have h12 : star (tvec gVec fVec) ⬝ᵥ tvec hVec eVec = 0 := by
    rw [dot_tvec, dot_gVec_hVec, zero_mul]
  have h21 : star (tvec hVec eVec) ⬝ᵥ tvec gVec fVec = 0 := by
    rw [dot_tvec, dot_hVec_gVec, zero_mul]
  have h13 : star (tvec gVec fVec) ⬝ᵥ wMinus = 0 := by
    rw [wMinus, dotProduct_smul, dotProduct_sub, dot_tvec, dot_tvec,
      dot_fVec_eVec, dot_gVec_hVec, mul_zero, zero_mul, sub_self, smul_zero]
  have h23 : star (tvec hVec eVec) ⬝ᵥ wMinus = 0 := by
    rw [wMinus, dotProduct_smul, dotProduct_sub, dot_tvec, dot_tvec,
      dot_hVec_gVec, dot_eVec_fVec, mul_zero, zero_mul, sub_self, smul_zero]
  have h31 : star wMinus ⬝ᵥ tvec gVec fVec = 0 := by
    rw [hw_star, smul_dotProduct, sub_dotProduct, dot_tvec, dot_tvec,
      dot_eVec_fVec, dot_hVec_gVec, mul_zero, zero_mul, sub_self, smul_zero]
  have h32 : star wMinus ⬝ᵥ tvec hVec eVec = 0 := by
    rw [hw_star, smul_dotProduct, sub_dotProduct, dot_tvec, dot_tvec,
      dot_gVec_hVec, dot_fVec_eVec, mul_zero, zero_mul, sub_self, smul_zero]
  have h33 : star wMinus ⬝ᵥ wMinus = 1 := by
    rw [hw_star, wMinus, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      dotProduct_sub, dot_tvec, dot_tvec, dot_tvec, dot_tvec,
      dot_gVec_gVec, dot_eVec_eVec, dot_gVec_hVec, dot_hVec_gVec, dot_hVec_hVec, dot_fVec_fVec]
    simp only [smul_eq_mul, mul_one, zero_mul, sub_zero, zero_sub, sub_neg_eq_add,
      one_div, Complex.ofReal_inv]
    linear_combination inv_sqrt2_sq_add
  unfold P3
  simp only [Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec,
    h11, h12, h13, h21, h22, h23, h31, h32, h33, one_smul, zero_smul, add_zero, zero_add]

private theorem half_one_sub_WOpt_posSemidef :
    ((1 / 2 : ℝ) • (1 : Mat) - WOpt).PosSemidef := by
  have h1mP : (1 - P3).PosSemidef := by
    have heq : (1 - P3)ᴴ * (1 - P3) = 1 - P3 := by
      rw [conjTranspose_sub, conjTranspose_one, P3_isHermitian,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, P3_mul_self, sub_self, sub_zero]
    rw [← heq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P3)
  have hdecomp : (1 / 2 : ℝ) • (1 : Mat) - WOpt =
      (1 / 2 : ℝ) • (1 - P3) + (1 / 2 : ℝ) • vecMulVec wPlus (star wPlus) := by
    rw [WOpt_eq_spectral, smul_sub, smul_sub]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
    ring
  rw [hdecomp]
  exact (h1mP.smul (by norm_num)).add ((posSemidef_vecMulVec_self_star _).smul (by norm_num))

/-- The exact witness functional `M ↦ Re tr(W_opt M)`. -/
noncomputable def witOpt (M : Mat) : ℝ := (trace (WOpt * M)).re

private theorem witOpt_add (M N : Mat) : witOpt (M + N) = witOpt M + witOpt N := by
  simp only [witOpt, Matrix.mul_add, trace_add, Complex.add_re]

private theorem witOpt_smul (c : ℝ) (M : Mat) : witOpt (c • M) = c * witOpt M := by
  simp only [witOpt, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]

private theorem witOpt_nonneg_sep {M : Mat} (hM : M ∈ Sep) : 0 ≤ witOpt M := by
  refine convexHull_min (t := {M | 0 ≤ witOpt M}) ?_ ?_ hM
  · rintro _ ⟨α, β, hα, hβ, rfl⟩
    change 0 ≤ (trace (WOpt * (α ⊗ₖ β))).re
    rw [WOpt, trace_gam_mul, gam_kron]
    exact (posSemidef_vecMulVec_self_star vMinus).re_trace_mul_nonneg
      (hα.1.kronecker hβ.1.transpose)
  · intro x hx y hy a b ha hb _
    change 0 ≤ witOpt (a • x + b • y)
    rw [witOpt_add, witOpt_smul, witOpt_smul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private theorem isDensity_of_mem_sep {M : Mat} (hM : M ∈ Sep) : IsDensity M := by
  refine convexHull_min (t := {M | IsDensity M}) ?_ ?_ hM
  · rintro _ ⟨α, β, hα, hβ, rfl⟩
    refine ⟨hα.1.kronecker hβ.1, ?_⟩
    rw [Matrix.trace_kronecker, hα.2, hβ.2, mul_one]
  · intro x hx y hy a b ha hb hab
    refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hx.2, hy.2, Complex.real_smul, Complex.real_smul,
      mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

private theorem witOpt_le_half_of_sep {σ : Mat} (hσ : σ ∈ Sep) : witOpt σ ≤ 1 / 2 := by
  have hd := isDensity_of_mem_sep hσ
  have h := half_one_sub_WOpt_posSemidef.re_trace_mul_nonneg hd.1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, hd.2,
    Complex.sub_re, Complex.real_smul, mul_one, Complex.ofReal_re] at h
  linarith [show witOpt σ = (trace (WOpt * σ)).re from rfl]

private theorem witOpt_rhoU : witOpt rhoU = -(Real.sqrt 2 / 3) := by
  have hgf : star (tvec gVec fVec) ⬝ᵥ choiVec gateU = 0 := by
    rw [choiVec_gateU_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, dot_tvec, dot_tvec,
      dot_fVec_eVec, dot_gVec_hVec, mul_zero, zero_mul, smul_zero, smul_zero, add_zero]
  have hhe : star (tvec hVec eVec) ⬝ᵥ choiVec gateU = 0 := by
    rw [choiVec_gateU_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, dot_tvec, dot_tvec,
      dot_hVec_gVec, dot_eVec_fVec, zero_mul, mul_zero, smul_zero, smul_zero, add_zero]
  have hwm_star : star wMinus = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (star (tvec gVec eVec) - star (tvec hVec fVec)) := by
    ext i; simp [wMinus]
  have hwp_star : star wPlus = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      (star (tvec gVec eVec) + star (tvec hVec fVec)) := by
    ext i; simp [wPlus, mul_add]
  have hwm : star wMinus ⬝ᵥ choiVec gateU =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt (2 / 3) : ℝ) : ℂ) -
        ((Real.sqrt (1 / 3) : ℝ) : ℂ)) := by
    rw [hwm_star, choiVec_gateU_eq, smul_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dot_tvec, dot_tvec, dot_tvec, dot_tvec,
      dot_gVec_gVec, dot_eVec_eVec, dot_gVec_hVec, dot_hVec_gVec, dot_hVec_hVec, dot_fVec_fVec]
    simp [smul_eq_mul]
  have hwp : star wPlus ⬝ᵥ choiVec gateU =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt (2 / 3) : ℝ) : ℂ) +
        ((Real.sqrt (1 / 3) : ℝ) : ℂ)) := by
    rw [hwp_star, choiVec_gateU_eq, smul_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dot_tvec, dot_tvec, dot_tvec, dot_tvec,
      dot_gVec_gVec, dot_eVec_eVec, dot_gVec_hVec, dot_hVec_gVec, dot_hVec_hVec, dot_fVec_fVec]
    simp [smul_eq_mul]
  have hpsi_real : star (choiVec gateU) = choiVec gateU := by
    rw [choiVec_gateU_eq]
    ext i
    simp [tvec, conj_gVec, conj_hVec, conj_eVec, conj_fVec]
  have hdot_sym : ∀ u : Idx → ℂ, star u = u →
      star (choiVec gateU) ⬝ᵥ u = star u ⬝ᵥ choiVec gateU := fun u hu => by
    rw [hpsi_real, hu, dotProduct_comm]
  have hwm_r : star wMinus = wMinus := by
    ext i; simp [wMinus, tvec, conj_gVec, conj_hVec, conj_eVec, conj_fVec]
  have hwp_r : star wPlus = wPlus := by
    ext i; simp [wPlus, tvec, conj_gVec, conj_hVec, conj_eVec, conj_fVec, mul_add]
  have htr : trace (WOpt * rhoU) = -((Real.sqrt 2 / 3 : ℝ) : ℂ) := by
    rw [WOpt_eq_spectral, P3, rhoU, Matrix.smul_mul, trace_smul, Matrix.sub_mul,
      Matrix.add_mul, Matrix.add_mul, trace_sub, trace_add, trace_add,
      trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul_vecMulVec,
      trace_vecMulVec_mul_vecMulVec, trace_vecMulVec_mul_vecMulVec,
      hgf, hhe, hdot_sym wMinus hwm_r, hdot_sym wPlus hwp_r, hwm, hwp]
    simp only [zero_mul, zero_add, Complex.real_smul]
    have hhalf : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one, one_div]
      exact inv_sqrt2_mul_self
    have hprod : ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (1 / 3) : ℝ) : ℂ) =
        ((Real.sqrt 2 / 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal sqrt_two_thirds_mul_one_third
    calc ((1 / 2 : ℝ) : ℂ) *
          ((((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((Real.sqrt (2 / 3) : ℝ) : ℂ) - ((Real.sqrt (1 / 3) : ℝ) : ℂ))) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((Real.sqrt (2 / 3) : ℝ) : ℂ) - ((Real.sqrt (1 / 3) : ℝ) : ℂ))) -
          (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((Real.sqrt (2 / 3) : ℝ) : ℂ) + ((Real.sqrt (1 / 3) : ℝ) : ℂ))) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((Real.sqrt (2 / 3) : ℝ) : ℂ) + ((Real.sqrt (1 / 3) : ℝ) : ℂ))))
        = (1 / 2 : ℂ) * ((((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            ((-4 : ℂ) * (((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (1 / 3) : ℝ) : ℂ)))) := by
          push_cast; ring
      _ = -((Real.sqrt 2 / 3 : ℝ) : ℂ) := by
          rw [hhalf, hprod]; ring
  rw [witOpt, htr, Complex.neg_re, Complex.ofReal_re]

/-- Lower bound: `2√2 / 3 ≤ R(ρ(U))`. -/
theorem le_stateRob_exact : 2 * Real.sqrt 2 / 3 ≤ stateRob rhoU := by
  refine le_csInf ⟨2 * Real.sqrt 2 / 3, by positivity, sigOpt, sigOpt_mem, mix_sigOpt_mem⟩ ?_
  rintro t ⟨ht, σ, hσ, hmix⟩
  have h0 := witOpt_nonneg_sep hmix
  have h1 := witOpt_le_half_of_sep hσ
  rw [mix, witOpt_add, witOpt_smul, witOpt_smul, witOpt_rhoU] at h0
  have ht1 : 0 < 1 + t := by linarith
  have h2 : 0 ≤ -(Real.sqrt 2 / 3) + t * witOpt σ := by
    have := mul_nonneg h0 ht1.le
    field_simp at this
    linarith
  nlinarith

/-- **Exact state robustness of the Choi state of `U = I - 2|1,2⟩⟨1,2|`**:
`R(ρ(U)) = 2√2 / 3`. -/
theorem stateRob_eq : stateRob rhoU = 2 * Real.sqrt 2 / 3 :=
  le_antisymm stateRob_le_exact le_stateRob_exact

/-- **Exact form of `stateRob_lt_globalRob_eq_sepRob`**:
`R(ρ(U)) = 2√2 / 3 < 1 = R_g(U) = R_s(U)`. -/
theorem stateRob_exact_lt_globalRob_eq_sepRob :
    stateRob rhoU = 2 * Real.sqrt 2 / 3 ∧ stateRob rhoU < globalRob rhoU ∧
      globalRob rhoU = 1 ∧ sepRob rhoU = 1 :=
  ⟨stateRob_eq, stateRob_lt_globalRob_eq_sepRob.2.1,
    stateRob_lt_globalRob_eq_sepRob.2.2.1, stateRob_lt_globalRob_eq_sepRob.2.2.2⟩

end ExactStateRob

end GateRobustness
