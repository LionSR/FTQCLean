/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageUnital
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Star.Subalgebra

/-!
# Unital qudit noise classification (Theorem `thm:qudit` of `docs/new-results/bgh-dephasing.tex`)

This file formalizes all three parts of Theorem `thm:qudit` from
`docs/new-results/bgh-dephasing.tex` (extending Ben-Or, Gottesman and Hassidim,
*Quantum refrigerator*, arXiv:1301.1995, to `d`-dimensional qudits):

1. **Part (a) — Non-abelian multiplicative domain implies indefinite qubit storage on one qudit**
   (`multDomain`, `qudit_indefinite_storage_of_nonabelian_subalgebra`,
   `qudit_indefinite_storage_of_nonabelian`):
   If a unital CPTP qudit channel `N` acts as a `*`-homomorphism on a non-abelian `*`-subalgebra
   `A` (in particular, if its multiplicative domain `multDomain N` is non-abelian), then an
   elementary spectral-projection construction extracts `2 × 2` matrix units `E_{ab} ∈ A` with
   `E_{00} ≠ 0`, builds a single-qudit recovery unitary `W` with `W N(E_{ab}) Wᴴ = E_{ab}`, an
   entangled initial state `ρ₀` on `Fin 2 × Fin (d ^ 1)`, and a CPTP decoder `Dec` such that
   `quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T = ρ₀` and
   `idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T) = eprMat`
   (fidelity `1`, coherent information `log 2`) for every `T : ℕ`.
2. **Part (b) — Dephasing domination implies `O(n log d / q)` storage**
   (`qudit_storage_bound_dephasing`, `qudit_storage_bound_dephasing_cp`):
   If `N ≥_{cp} q (Ad_W ∘ E_ℬ)` for a unitary `W`, complete dephasing `E_ℬ` in an orthonormal
   basis `ℬ` (represented by a unitary `V`), and `0 ≤ q ≤ 1`, then for arbitrary unital CPTP
   step channels `Φ t` on `n` qudits and any CPTP decoder `Dec`,
   `(1 + q * T) * I_c(R ⟩ Q) ≤ n * log d - S(ρ₀)`.
   The proof uses a direct induction on `n` combining concavity (`stateEntropy_mixture_ge`),
   unital entropy monotonicity (`stateEntropy_le_of_unital`), unitary invariance, and the qudit
   dephasing-gain data processing inequality (`gain_mono_qudit`).
3. **Part (c) — Depolarizing domination implies `O(log n / q)` storage**
   (`qudit_deficit_decay_depolarizing`, `qudit_deficit_decay_depolarizing_cp`,
   `qudit_storage_time_lt_log_div`, `qudit_storage_time_lt_log_div_cp`,
   `qudit_storage_time_lt_log_succ_div_cp`):
   If `N ≥_{cp} q Dep_d` (`0 < q ≤ 1`), then the entropy deficit
   `Δ(ρ) = n log d + S(R)_ρ - S(RC)_ρ` contracts at every step by `1 - q` under arbitrary unital
   operations `Φ t`, so `Δ(ρ_T) ≤ (1 - q)^T Δ(ρ₀)`, and strictly positive decoded coherent
   information forces `T < log (n log d / sR + 1) / q` whenever `0 < sR ≤ S(R)_{ρ₀}` (hence
   `T < log (n + 1) / q` when `log d ≤ S(R)_{ρ₀}`).

Unital qudit channels outside all three cases (such as `½ (id + Ad_V)` on a qutrit with
`V = diag(1, ω, ω²)`) remain open, as documented in `docs/new-results/bgh-dephasing.tex`.
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker Polynomial

namespace DephasingStorageQudit

open EntropyFresh DephasingStorage

/-! ### General qudit tensor powers and storage protocol -/

section TensorPow

/-- Canonical equivalence `Fin (d ^ 1) ≃ Fin d` aligned with `regEquiv d 0`. -/
def finPowOneEquiv (d : ℕ) : Fin (d ^ 1) ≃ Fin d where
  toFun x := ((regEquiv d 0).symm x).1
  invFun a := regEquiv d 0 (a, ⟨0, by norm_num⟩)
  left_inv x := by
    have h2 : ((regEquiv d 0).symm x).2 = ⟨0, by norm_num⟩ := by
      have hlt : (((regEquiv d 0).symm x).2).val < 1 := by
        simpa only [pow_zero] using (((regEquiv d 0).symm x).2).isLt
      exact Fin.ext (by dsimp only; omega)
    conv_rhs => rw [← (regEquiv d 0).apply_symm_apply x]
    exact congrArg (regEquiv d 0) (Prod.ext rfl h2.symm)
  right_inv a := by dsimp only; rw [Equiv.symm_apply_apply]

/-- `n`-fold tensor power of a single-qudit linear map `N` on `Fin (d ^ n)`, defined recursively
via `EntropyFresh.regEquiv d`. -/
noncomputable def tensorPow (d : ℕ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => LinearMap.id
  | n + 1 => equivReindexMap (regEquiv d n) ∘ₗ
      (idTensorMapLM (tensorPow d N n) ∘ₗ tensorMapIdLM N) ∘ₗ
        equivReindexMap (regEquiv d n).symm

theorem tensorPow_zero (d : ℕ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) :
    tensorPow d N 0 X = X := rfl

theorem tensorPow_succ (d : ℕ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (X : Matrix (Fin (d ^ (n + 1))) (Fin (d ^ (n + 1))) ℂ) :
    tensorPow d N (n + 1) X =
      (idTensorMap (tensorPow d N n)
        (tensorMapId N (X.submatrix (regEquiv d n) (regEquiv d n)))).submatrix
        (regEquiv d n).symm (regEquiv d n).symm := rfl

theorem isKrausCPTP_tensorPow {d : ℕ}
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hN : IsKrausCPTP N) :
    ∀ n, IsKrausCPTP (tensorPow d N n)
  | 0 => isKrausCPTP_id
  | n + 1 => isKrausCPTP_comp
      (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _)
        (isKrausCPTP_comp (tensorMapIdLM_isKrausCPTP hN)
          (idTensorMapLM_isKrausCPTP (isKrausCPTP_tensorPow hN n))))
      (equivReindexMap_isKrausCPTP _)

theorem tensorMapId_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ} (hUnital : Φ 1 = 1) :
    tensorMapId (δ := β) Φ 1 = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [tensorMapId_apply]
  by_cases hab : a = b
  · subst hab
    have hsl : bipartiteSlice (1 : Matrix (α × β) (α × β) ℂ) a a = 1 := by
      ext u v; simp [bipartiteSlice, Matrix.one_apply]
    rw [hsl, hUnital]
    simp [Matrix.one_apply]
  · have hsl : bipartiteSlice (1 : Matrix (α × β) (α × β) ℂ) a b = 0 := by
      ext u v; simp [bipartiteSlice, hab]
    rw [hsl, map_zero]
    simp [hab]

theorem equivReindexMap_one {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    equivReindexMap e (1 : Matrix α α ℂ) = 1 := by
  ext i j
  simp [equivReindexMap, Matrix.one_apply]

theorem tensorPow_one_mat {d : ℕ}
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hN1 : N 1 = 1) :
    ∀ n, tensorPow d N n 1 = 1
  | 0 => rfl
  | n + 1 => by
    change equivReindexMap (regEquiv d n)
      (idTensorMap (tensorPow d N n)
        (tensorMapId N (equivReindexMap (regEquiv d n).symm 1))) = 1
    rw [equivReindexMap_one, tensorMapId_one hN1, idTensorMap_one (tensorPow_one_mat hN1 n),
      equivReindexMap_one]

/-- On `n = 1` qudit, `tensorPow d N 1` is `N` conjugated by `finPowOneEquiv d`. -/
theorem tensorPow_one_eq (d : ℕ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ) :
    tensorPow d N 1 X =
      (N (X.submatrix (finPowOneEquiv d).symm (finPowOneEquiv d).symm)).submatrix
        (finPowOneEquiv d) (finPowOneEquiv d) := by
  have hreg : ∀ a : Fin d, regEquiv d 0 (a, ⟨0, by norm_num⟩) = (finPowOneEquiv d).symm a :=
    fun _ => rfl
  have hsymm : ∀ x : Fin (d ^ 1),
      (regEquiv d 0).symm x = (finPowOneEquiv d x, ⟨0, by norm_num⟩) := by
    intro x
    apply (regEquiv d 0).injective
    rw [Equiv.apply_symm_apply, hreg, Equiv.symm_apply_apply]
  ext i j
  rw [tensorPow_succ, Matrix.submatrix_apply, Matrix.submatrix_apply, hsymm i, hsymm j]
  change (tensorMapId N (X.submatrix (regEquiv d 0) (regEquiv d 0)))
    (finPowOneEquiv d i, ⟨0, by norm_num⟩) (finPowOneEquiv d j, ⟨0, by norm_num⟩) = _
  rw [tensorMapId_apply]
  have hsl : bipartiteSlice (X.submatrix (regEquiv d 0) (regEquiv d 0))
      ⟨0, by norm_num⟩ ⟨0, by norm_num⟩ =
      X.submatrix (finPowOneEquiv d).symm (finPowOneEquiv d).symm := by
    ext u v
    simp only [bipartiteSlice_apply, Matrix.submatrix_apply]
    exact congrArg₂ X (hreg u) (hreg v)
  rw [hsl]

/-- Any linear map on the first factor commutes with any linear map on the second factor. -/
theorem tensorMapId_idTensorMap_comm {α β : Type*} [Finite α] [Finite β]
    (A : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) (B : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ)
    (X : Matrix (α × β) (α × β) ℂ) :
    tensorMapId A (idTensorMap B X) = idTensorMap B (tensorMapId A X) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hA : ∀ (M : Matrix α α ℂ) (a a' : α),
      A M a a' = ∑ u : α, ∑ v : α, M u v * A (Matrix.single u v 1) a a' := by
    intro M a a'
    have hM : M = ∑ u : α, ∑ v : α, M u v • Matrix.single u v (1 : ℂ) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro v _ hv; simp [hv]
        · simp
      · intro u _ hu; simp [hu]
      · simp
    conv_lhs => rw [hM]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hB : ∀ (N : Matrix β β ℂ) (b b' : β),
      B N b b' = ∑ x : β, ∑ y : β, N x y * B (Matrix.single x y 1) b b' := by
    intro N b b'
    have hN : N = ∑ x : β, ∑ y : β, N x y • Matrix.single x y (1 : ℂ) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro v _ hv; simp [hv]
        · simp
      · intro u _ hu; simp [hu]
      · simp
    conv_lhs => rw [hN]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hL : tensorMapId A (idTensorMap B X) (a, b) (a', b') =
      ∑ u : α, ∑ v : α, (∑ x : β, ∑ y : β, X (u, x) (v, y) * B (Matrix.single x y 1) b b') *
        A (Matrix.single u v 1) a a' := by
    rw [tensorMapId_apply, hA]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [bipartiteSlice_apply, idTensorMap_apply, hB]; rfl
  have hR : idTensorMap B (tensorMapId A X) (a, b) (a', b') =
      ∑ x : β, ∑ y : β, (∑ u : α, ∑ v : α, X (u, x) (v, y) * A (Matrix.single u v 1) a a') *
        B (Matrix.single x y 1) b b' := by
    rw [idTensorMap_apply, hB]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [bipartiteBlock_apply, tensorMapId_apply, hA]; rfl
  rw [hL, hR]
  simp_rw [Finset.sum_mul]
  calc ∑ u : α, ∑ v : α, ∑ x : β, ∑ y : β,
        X (u, x) (v, y) * B (Matrix.single x y 1) b b' * A (Matrix.single u v 1) a a'
      = ∑ u : α, ∑ x : β, ∑ v : α, ∑ y : β,
          X (u, x) (v, y) * B (Matrix.single x y 1) b b' * A (Matrix.single u v 1) a a' := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ x : β, ∑ u : α, ∑ v : α, ∑ y : β,
          X (u, x) (v, y) * B (Matrix.single x y 1) b b' * A (Matrix.single u v 1) a a' :=
        Finset.sum_comm
    _ = ∑ x : β, ∑ u : α, ∑ y : β, ∑ v : α,
          X (u, x) (v, y) * B (Matrix.single x y 1) b b' * A (Matrix.single u v 1) a a' := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ x : β, ∑ y : β, ∑ u : α, ∑ v : α,
          X (u, x) (v, y) * A (Matrix.single u v 1) a a' * B (Matrix.single x y 1) b b' := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ =>
          Finset.sum_congr rfl fun v _ => by ring

theorem tensorMapId_comp {α β : Type*}
    (A₁ A₂ : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    tensorMapId (A₁ ∘ₗ A₂) X = tensorMapId A₁ (tensorMapId A₂ X) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hsl : bipartiteSlice (tensorMapId A₂ X) b b' = A₂ (bipartiteSlice X b b') := by
    ext u v; rfl
  simp only [tensorMapId_apply, LinearMap.comp_apply, hsl]

theorem idTensorMap_comp {α β : Type*}
    (B₁ B₂ : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    idTensorMap (B₁ ∘ₗ B₂) X = idTensorMap B₁ (idTensorMap B₂ X) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have hbl : bipartiteBlock (idTensorMap B₂ X) a a' = B₂ (bipartiteBlock X a a') := by
    ext u v; rfl
  simp only [idTensorMap_apply, LinearMap.comp_apply, hbl]

theorem tensorPow_comp (d : ℕ)
    (N₁ N₂ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) :
    ∀ n, tensorPow d (N₁ ∘ₗ N₂) n = tensorPow d N₁ n ∘ₗ tensorPow d N₂ n
  | 0 => rfl
  | n + 1 => by
    apply LinearMap.ext; intro X
    rw [tensorPow_succ, LinearMap.comp_apply, tensorPow_succ, tensorPow_succ,
      tensorPow_comp d N₁ N₂ n]
    simp only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    rw [tensorMapId_comp, idTensorMap_comp, ← tensorMapId_idTensorMap_comm N₁ (tensorPow d N₂ n)]

/-- `n`-fold Kronecker power of a `d × d` matrix `V` on `Fin (d ^ n)`. -/
noncomputable def kronPow {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => 1
  | n + 1 => (V ⊗ₖ kronPow V n).submatrix (regEquiv d n).symm (regEquiv d n).symm

theorem kronPow_conjTranspose {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n, (kronPow V n)ᴴ = kronPow Vᴴ n
  | 0 => Matrix.conjTranspose_one
  | n + 1 => by
    rw [kronPow, kronPow, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
      kronPow_conjTranspose V n]

theorem kronPow_mul {d : ℕ} (V W : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n, kronPow V n * kronPow W n = kronPow (V * W) n
  | 0 => Matrix.one_mul 1
  | n + 1 => by
    rw [kronPow, kronPow, kronPow, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      kronPow_mul V W n]

theorem kronPow_unitary {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) (n : ℕ) :
    (kronPow V n)ᴴ * kronPow V n = 1 := by
  rw [kronPow_conjTranspose, kronPow_mul, hV]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [kronPow, ih, Matrix.one_kronecker_one]
    ext i j; simp [Matrix.one_apply]

theorem tensorMapId_singleKrausMap {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (U : Matrix α α ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    tensorMapId (singleKrausMap U) X =
      (U ⊗ₖ (1 : Matrix β β ℂ)) * X * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  have h1 : ∀ c d, ((U ⊗ₖ (1 : Matrix β β ℂ)) * X) (a, b) (c, d) =
      ∑ u : α, U a u * X (u, b) (c, d) := fun c d => by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  have h2 : ((U ⊗ₖ (1 : Matrix β β ℂ)) * X * (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ) (a, b) (a', b') =
      ∑ v : α, ((U ⊗ₖ (1 : Matrix β β ℂ)) * X) (a, b) (v, b') * star (U a' v) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      kroneckerMap_apply, Matrix.one_apply, star_mul']
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single b']
    · simp
    · intro d _ hd; simp [Ne.symm hd]
    · intro h; exact absurd (Finset.mem_univ b') h
  rw [h2]
  simp only [h1, tensorMapId_apply, singleKrausMap_apply, bipartiteSlice, Matrix.mul_apply,
    conjTranspose_apply, Finset.sum_mul]

theorem tensorPow_singleKrausMap {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n, tensorPow d (singleKrausMap V) n = singleKrausMap (kronPow V n)
  | 0 => by
    apply LinearMap.ext; intro X
    change X = 1 * X * 1ᴴ
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  | n + 1 => by
    apply LinearMap.ext; intro X
    rw [tensorPow_succ, tensorPow_singleKrausMap V n, idTensorMap_singleKrausMap,
      tensorMapId_singleKrausMap, singleKrausMap_apply, kronPow, Matrix.conjTranspose_submatrix]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      show ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ kronPow V n) *
          (V ⊗ₖ (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)) = V ⊗ₖ kronPow V n by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one],
      Matrix.mul_assoc ((V ⊗ₖ kronPow V n) * _),
      ← Matrix.conjTranspose_mul,
      show ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ kronPow V n) *
          (V ⊗ₖ (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)) = V ⊗ₖ kronPow V n by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← (regEquiv d n).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← (regEquiv d n).sum_comp]
    simp

/-- Qudit storage protocol with an untouched reference `Fin r`, `n` qudits of dimension `d`,
single-qudit noise channel `N`, and arbitrary CPTP (in particular unital or unitary) step
operations `Φ t` on `Fin (d ^ n)`. -/
noncomputable def quditStorageState (d : ℕ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    {r n : ℕ}
    (Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ))
    (ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ) :
    ℕ → Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ
  | 0 => ρ₀
  | t + 1 =>
    idTensorMap (tensorPow d N n) (idTensorMap (Φ t) (quditStorageState d N Φ ρ₀ t))

theorem quditStorageState_state {d r n : ℕ}
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hN : IsKrausCPTP N)
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t))
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) :
    ∀ t, (quditStorageState d N Φ ρ₀ t).PosSemidef ∧ (quditStorageState d N Φ ρ₀ t).trace = 1
  | 0 => ⟨hρ₀, hρ₀1⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := quditStorageState_state hN hΦ hρ₀ hρ₀1 t
    have hD := idTensorMapLM_isKrausCPTP (δ := Fin r) (isKrausCPTP_tensorPow hN n)
    have hV := idTensorMapLM_isKrausCPTP (δ := Fin r) (hΦ t)
    exact ⟨hD.map_posSemidef (hV.map_posSemidef h1), by
      change (idTensorMapLM (tensorPow d N n) (idTensorMapLM (Φ t) _)).trace = 1
      rw [hD.trace_map, hV.trace_map, h2]⟩

theorem partialTraceRight_quditStorageState {d r n : ℕ}
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ} (hN : IsKrausCPTP N)
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t))
    (ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ) (t : ℕ) :
    partialTraceRight (quditStorageState d N Φ ρ₀ t) = partialTraceRight ρ₀ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [quditStorageState]
    rw [partialTraceRight_idTensorMap (isKrausCPTP_tensorPow hN n),
      partialTraceRight_idTensorMap (hΦ t), ih]

theorem stateEntropy_le_mul_log {κ : Type*} [Fintype κ] [DecidableEq κ] {d n : ℕ}
    (hκ : Fintype.card κ = d ^ n) {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    stateEntropy ρ ≤ n * Real.log d := by
  rw [stateEntropy_eq hρ.isHermitian, ← Real.log_pow]
  exact_mod_cast hκ ▸ Entropy.vonNeumannEntropy_le_log_card hρ hρ1

/-- If `N` and `M` are unital CPTP maps and `N - q M` is CP (`0 ≤ q ≤ 1`), then
`N = q M + (1 - q) Ψ` for some unital CPTP map `Ψ`. -/
theorem exists_unital_decomp_of_cp_dom {d : ℕ}
    {N M : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1) (hM : IsKrausCPTP M) (hM1 : M 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hdom : IsKrausCP (N - (q : ℂ) • M)) :
    ∃ Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      IsKrausCPTP Ψ ∧ Ψ 1 = 1 ∧ N = (q : ℂ) • M + (((1 - q : ℝ) : ℂ) • Ψ) := by
  rcases hq1.eq_or_lt with rfl | hqlt
  · refine ⟨LinearMap.id, isKrausCPTP_id, rfl, ?_⟩
    obtain ⟨m, K, hK⟩ := hdom
    have htr0 : ((N - (1 : ℂ) • M) 1).trace = 0 := by
      simp [hN1, hM1]
    have hK0 : ∀ k, K k = 0 := by
      have hsum : ∑ k : Fin m, ∑ i : Fin d, ∑ j : Fin d, ‖K k i j‖ ^ 2 = 0 := by
        have h1 : (∑ k : Fin m, K k * (1 : Matrix (Fin d) (Fin d) ℂ) * (K k)ᴴ).trace = 0 := by
          rw [← hK 1]; exact htr0
        have hre := congrArg Complex.re h1
        simp only [Matrix.mul_one, trace_sum, Complex.re_sum, Complex.zero_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      intro k
      have hk0 : ∑ i : Fin d, ∑ j : Fin d, ‖K k i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1
          hsum k (Finset.mem_univ k)
      ext i j
      have hi0 : ∑ j' : Fin d, ‖K k i j'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          Finset.sum_nonneg fun j' _ => sq_nonneg _).1 hk0 i (Finset.mem_univ i)
      have hij0 : ‖K k i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => sq_nonneg _).1 hi0 j (Finset.mem_univ j)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hij0)
    have hNM : N = M := by
      apply LinearMap.ext; intro X
      have hsub : (N - ((1 : ℝ) : ℂ) • M) X = 0 := by rw [hK X]; simp [hK0]
      simp only [LinearMap.sub_apply, Complex.ofReal_one, one_smul, sub_eq_zero] at hsub
      exact hsub
    simp [hNM]
  · have h1q : 0 < 1 - q := sub_pos.2 hqlt
    have h1qC : (1 : ℂ) - (q : ℂ) ≠ 0 := by exact_mod_cast h1q.ne'
    let Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
      ((1 - q : ℝ)⁻¹ : ℂ) • (N - (q : ℂ) • M)
    have hΨcp : IsKrausCP Ψ := by
      simpa only [Ψ, Complex.ofReal_inv] using hdom.nonneg_smul (inv_nonneg.2 h1q.le)
    have hΨtr : ∀ X, (Ψ X).trace = X.trace := fun X => by
      simp only [Ψ, LinearMap.smul_apply, LinearMap.sub_apply, trace_smul, trace_sub,
        hN.trace_map, hM.trace_map, smul_eq_mul]
      push_cast
      field_simp [h1qC]
    have hΨ1 : Ψ 1 = 1 := by
      simp only [Ψ, LinearMap.smul_apply, LinearMap.sub_apply, hN1, hM1]
      rw [show (1 : Matrix (Fin d) (Fin d) ℂ) - (q : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
          ((1 - q : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul], smul_smul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ h1q.ne',
        Complex.ofReal_one, one_smul]
    refine ⟨Ψ, isKrausCPTP_of_isKrausCP_trace_preserving hΨcp hΨtr, hΨ1, ?_⟩
    apply LinearMap.ext; intro X
    change N X = (q : ℂ) • M X + ((1 - q : ℝ) : ℂ) • (((1 - q : ℝ)⁻¹ : ℂ) • (N X - (q : ℂ) • M X))
    rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ h1q.ne',
      Complex.ofReal_one, one_smul, add_sub_cancel]

end TensorPow

/-! ### Part (a): Non-abelian multiplicative domain gives indefinite qubit storage on one qudit -/

section NonAbelianMultDomain

variable {d : ℕ}

/-- Every Kraus-CP map preserves `conjTranspose` (`N (Xᴴ) = (N X)ᴴ`). -/
theorem map_conjTranspose_of_isKrausCP
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCP N) (X : Matrix (Fin d) (Fin d) ℂ) : N Xᴴ = (N X)ᴴ := by
  obtain ⟨m, K, hK⟩ := hN
  rw [hK Xᴴ, hK X, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The **multiplicative domain** `ℳ_N` of a unital CPTP channel `N` on `ℂ^d`: the
`*`-subalgebra of operators `X` satisfying `N(XY) = N(X)N(Y)`, `N(YX) = N(Y)N(X)`,
`N(Xᴴ Y) = N(X)ᴴ N(Y)`, and `N(Y Xᴴ) = N(Y) N(X)ᴴ` for all `Y`. -/
def multDomain (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1) : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {X | (∀ Y, N (X * Y) = N X * N Y ∧ N (Y * X) = N Y * N X) ∧
    (∀ Y, N (Xᴴ * Y) = (N X)ᴴ * N Y ∧ N (Y * Xᴴ) = N Y * (N X)ᴴ)}
  mul_mem' := by
    intro X Z hX hZ
    have hXZ : N (X * Z) = N X * N Z := (hX.1 Z).1
    refine ⟨fun Y => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩
    · rw [Matrix.mul_assoc, (hX.1 (Z * Y)).1, (hZ.1 Y).1, hXZ, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, (hZ.1 (Y * X)).2, (hX.1 Y).2, hXZ, Matrix.mul_assoc]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, (hZ.2 (Xᴴ * Y)).1, (hX.2 Y).1,
        hXZ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, (hX.2 (Y * Zᴴ)).2, (hZ.2 Y).2,
        hXZ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  add_mem' := by
    intro X Z hX hZ
    refine ⟨fun Y => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩
    · rw [Matrix.add_mul, map_add, map_add, Matrix.add_mul, (hX.1 Y).1, (hZ.1 Y).1]
    · rw [Matrix.mul_add, map_add, map_add, Matrix.mul_add, (hX.1 Y).2, (hZ.1 Y).2]
    · rw [Matrix.conjTranspose_add, Matrix.add_mul, map_add, map_add, Matrix.conjTranspose_add,
        Matrix.add_mul, (hX.2 Y).1, (hZ.2 Y).1]
    · rw [Matrix.conjTranspose_add, Matrix.mul_add, map_add, map_add, Matrix.conjTranspose_add,
        Matrix.mul_add, (hX.2 Y).2, (hZ.2 Y).2]
  algebraMap_mem' := fun c => by
    have h1 : N (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) c) = c • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hN1]
    have hstar : (algebraMap ℂ (Matrix (Fin d) (Fin d) ℂ) c)ᴴ =
        (star c) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    refine ⟨fun Y => ⟨?_, ?_⟩, fun Y => ⟨?_, ?_⟩⟩
    · rw [h1, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, map_smul,
        Matrix.smul_mul, Matrix.one_mul]
    · rw [h1, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, map_smul,
        Matrix.mul_smul, Matrix.mul_one]
    · rw [hstar, h1, Matrix.smul_mul, Matrix.one_mul, map_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul]
    · rw [hstar, h1, Matrix.mul_smul, Matrix.mul_one, map_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one]
  star_mem' := by
    intro X hX
    have hst : N Xᴴ = (N X)ᴴ := map_conjTranspose_of_isKrausCP hN.isKrausCP X
    refine ⟨fun Y => ?_, fun Y => ?_⟩
    · simpa only [Matrix.star_eq_conjTranspose, hst] using hX.2 Y
    · simpa only [Matrix.star_eq_conjTranspose, hst, Matrix.conjTranspose_conjTranspose]
        using hX.1 Y

theorem multDomain_mul {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1) {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ multDomain N hN hN1) : N (X * Y) = N X * N Y :=
  (hX.1 Y).1

private theorem aeval_mem_starSubalgebra (A : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H ∈ A) (p : ℂ[X]) :
    Polynomial.aeval H p ∈ A := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C]
    exact A.algebraMap_mem c
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X]
    exact mul_mem ih hH

private theorem conj_aeval_eq {U H : Matrix (Fin d) (Fin d) ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (p : ℂ[X]) :
    Uᴴ * Polynomial.aeval H p * U = Polynomial.aeval (Uᴴ * H * U) p := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU1]
  | add p q hp hq =>
    rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval H),
      map_mul (Polynomial.aeval (Uᴴ * H * U)), Polynomial.aeval_X, Polynomial.aeval_X]
    calc Uᴴ * (Polynomial.aeval H (Polynomial.C c * Polynomial.X ^ n) * H) * U
        = (Uᴴ * Polynomial.aeval H (Polynomial.C c * Polynomial.X ^ n) * U) *
            (Uᴴ * H * U) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
      _ = Polynomial.aeval (Uᴴ * H * U) (Polynomial.C c * Polynomial.X ^ n) * (Uᴴ * H * U) := by
          rw [ih]

private theorem aeval_diagonal (f : Fin d → ℂ) (p : ℂ[X]) :
    Polynomial.aeval (Matrix.diagonal f) p = Matrix.diagonal (fun i => p.eval (f i)) := by
  induction p using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ih, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]

/-- Lagrange interpolation spectral projection of a Hermitian matrix `H` onto eigenspace `lam`. -/
noncomputable def specProj {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues
  let p : ℂ[X] := ∏ μ ∈ S.erase lam,
    Polynomial.C (((lam - μ : ℝ) : ℂ)⁻¹) * (Polynomial.X - Polynomial.C (μ : ℂ))
  Polynomial.aeval H p

private theorem specProj_conj_diag {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * specProj hH lam *
        (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mem := hH.eigenvectorUnitary.property
  have hUUH : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
  have hUHU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have hdiag : Uᴴ * H * U = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
    have hsp := hH.spectral_theorem
    have h1 : H = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using hsp
    calc Uᴴ * H * U
        = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
          conv_lhs => rw [h1]
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) := by
          rw [hUHU, Matrix.one_mul, Matrix.mul_one]; rfl
  rw [specProj, conj_aeval_eq hUHU hUUH, hdiag, aeval_diagonal]
  congr 1; funext i
  rw [Polynomial.eval_prod]
  by_cases hi : hH.eigenvalues i = lam
  · rw [ite_eq_left hi]
    refine Finset.prod_eq_one fun μ hμ => ?_
    have hne : lam - μ ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
    have hneC : ((lam - μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, hi]
    rw [← Complex.ofReal_sub, inv_mul_cancel₀ hneC]
  · rw [ite_eq_right hi]
    refine Finset.prod_eq_zero (i := hH.eigenvalues i) ?_ ?_
    · exact Finset.mem_erase.2 ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    · simp

private theorem specProj_eq_conj {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    specProj hH lam =
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
        Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) *
        (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mem := hH.eigenvectorUnitary.property
  have hUUH : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
  calc specProj hH lam
      = (U * Uᴴ) * specProj hH lam * (U * Uᴴ) := by rw [hUUH, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * specProj hH lam * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) * Uᴴ := by
        rw [specProj_conj_diag hH lam]

private theorem specProj_mem (A : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (hHA : H ∈ A) (lam : ℝ) :
    specProj hH lam ∈ A :=
  aeval_mem_starSubalgebra A hHA _

private theorem specProj_isHermitian {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (lam : ℝ) : (specProj hH lam).IsHermitian := by
  rw [Matrix.IsHermitian, specProj_eq_conj hH lam, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  have hd : Matrix.diagonal (star fun i => if hH.eigenvalues i = lam then (1 : ℂ) else 0) =
      Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (1 : ℂ) else 0) := by
    congr 1; funext i; simp only [Pi.star_apply]; split_ifs <;> simp
  rw [hd]

private theorem specProj_mul_self {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    specProj hH lam * specProj hH lam = specProj hH lam := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUHU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  rw [specProj_eq_conj hH lam]
  have hsq : Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (1 : ℂ) else 0) *
      Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (1 : ℂ) else 0) =
      Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (1 : ℂ) else 0) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; split_ifs <;> simp
  calc U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (1 : ℂ) else 0) * Uᴴ *
        (U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) * Uᴴ)
      = U * (Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) * (Uᴴ * U) *
          Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) * Uᴴ := by
        rw [hUHU, Matrix.mul_one, hsq]

private theorem specProj_ne_zero {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    {k : Fin d} : specProj hH (hH.eigenvalues k) ≠ 0 := by
  intro h0
  have h := specProj_conj_diag hH (hH.eigenvalues k)
  rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h
  have hkk := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M k k) h
  simp at hkk

private theorem sum_smul_specProj {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ∑ lam ∈ Finset.univ.image hH.eigenvalues, (lam : ℂ) • specProj hH lam = H := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hsp : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, Function.comp_def]
      using hH.spectral_theorem
  have h1 : ∀ lam : ℝ, (lam : ℂ) • specProj hH lam =
      U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (lam : ℂ) else 0) * Uᴴ := by
    intro lam
    rw [specProj_eq_conj hH lam, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  calc ∑ lam ∈ Finset.univ.image hH.eigenvalues, (lam : ℂ) • specProj hH lam
      = U * (∑ lam ∈ Finset.univ.image hH.eigenvalues,
          Matrix.diagonal (fun i => if hH.eigenvalues i = lam then (lam : ℂ) else 0)) * Uᴴ := by
        simp_rw [h1, ← Matrix.sum_mul, ← Matrix.mul_sum]
    _ = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
        congr 2; ext i j
        simp only [Matrix.sum_apply, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single (hH.eigenvalues i)]
          · simp
          · intro lam _ hlam; simp [Ne.symm hlam]
          · intro hnot; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hnot
        · simp [hij]
    _ = H := hsp.symm

private theorem mul_specProj {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (lam : ℝ) :
    H * specProj hH lam = (lam : ℂ) • specProj hH lam := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUHU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property
  have hsp : H = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, Function.comp_def]
      using hH.spectral_theorem
  rw [specProj_eq_conj hH lam]
  calc H * (U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) * Uᴴ)
      = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0)) * Uᴴ := by
        conv_lhs => arg 1; rw [hsp]
        simp only [Matrix.mul_assoc]
    _ = U * ((lam : ℂ) •
          Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0)) * Uᴴ := by
        rw [hUHU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          by_cases he : hH.eigenvalues i = lam <;> simp [he]
        · simp [hij]
    _ = (lam : ℂ) •
        (U * Matrix.diagonal (fun i => if hH.eigenvalues i = lam then 1 else 0) * Uᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem starSubalg_smul_mem {A : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ)}
    {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z ∈ A) (c : ℂ) : c • Z ∈ A := by
  rw [Algebra.smul_def]
  exact mul_mem (A.algebraMap_mem c) hZ

private theorem pack_matrixUnits {A : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ)}
    (E₀₀ E₀₁ E₁₀ E₁₁ : Matrix (Fin d) (Fin d) ℂ)
    (h00A : E₀₀ ∈ A) (h01A : E₀₁ ∈ A) (h10A : E₁₀ ∈ A) (h11A : E₁₁ ∈ A)
    (h00H : E₀₀ᴴ = E₀₀) (h11H : E₁₁ᴴ = E₁₁) (h01H : E₀₁ᴴ = E₁₀)
    (h0000 : E₀₀ * E₀₀ = E₀₀) (h0001 : E₀₀ * E₀₁ = E₀₁) (h0010 : E₀₀ * E₁₀ = 0)
    (h0011 : E₀₀ * E₁₁ = 0) (h0100 : E₀₁ * E₀₀ = 0) (h0101 : E₀₁ * E₀₁ = 0)
    (h0110 : E₀₁ * E₁₀ = E₀₀) (h0111 : E₀₁ * E₁₁ = E₀₁) (h1000 : E₁₀ * E₀₀ = E₁₀)
    (h1001 : E₁₀ * E₀₁ = E₁₁) (h1010 : E₁₀ * E₁₀ = 0) (h1011 : E₁₀ * E₁₁ = 0)
    (h1100 : E₁₁ * E₀₀ = 0) (h1101 : E₁₁ * E₀₁ = 0) (h1110 : E₁₁ * E₁₀ = E₁₀)
    (h1111 : E₁₁ * E₁₁ = E₁₁) (h00ne : E₀₀ ≠ 0) :
    ∃ E : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ,
      (∀ a b, E a b ∈ A) ∧ (∀ a b, (E a b)ᴴ = E b a) ∧
      (∀ a b c e, E a b * E c e = if b = c then E a e else 0) ∧ E 0 0 ≠ 0 := by
  let E : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ := ![![E₀₀, E₀₁], ![E₁₀, E₁₁]]
  refine ⟨E, ?_, ?_, ?_, h00ne⟩
  · intro a b; fin_cases a <;> fin_cases b <;> assumption
  · intro a b
    have h10H : E₁₀ᴴ = E₀₁ := by rw [← h01H, Matrix.conjTranspose_conjTranspose]
    fin_cases a <;> fin_cases b <;> simp [E, h00H, h11H, h01H, h10H]
  · intro a b c e
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
      simp [E, h0000, h0001, h0010, h0011, h0100, h0101, h0110, h0111,
        h1000, h1001, h1010, h1011, h1100, h1101, h1110, h1111]

/-- Every non-abelian `*`-subalgebra of `M_d(ℂ)` contains a nonzero system of `2 × 2` matrix
units `E : Fin 2 → Fin 2 → M_d(ℂ)`. -/
theorem exists_matrixUnits_of_nonabelian (A : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hnonab : ∃ X ∈ A, ∃ Y ∈ A, X * Y ≠ Y * X) :
    ∃ E : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ,
      (∀ a b, E a b ∈ A) ∧
      (∀ a b, (E a b)ᴴ = E b a) ∧
      (∀ a b c e, E a b * E c e = if b = c then E a e else 0) ∧
      E 0 0 ≠ 0 := by
  -- Step 1: Extract two non-commuting Hermitian elements H, K ∈ A
  obtain ⟨H, hHA, K, hKA, hH, hK, hHK⟩ :
      ∃ H ∈ A, ∃ K ∈ A, H.IsHermitian ∧ K.IsHermitian ∧ H * K ≠ K * H := by
    obtain ⟨X, hXA, Y, hYA, hXY⟩ := hnonab
    let decomp : ∀ Z ∈ A, ∃ A₁ ∈ A, ∃ A₂ ∈ A,
        A₁.IsHermitian ∧ A₂.IsHermitian ∧ Z = A₁ + Complex.I • A₂ := fun Z hZ => by
      refine ⟨(2 : ℂ)⁻¹ • (Z + Zᴴ), starSubalg_smul_mem (add_mem hZ (star_mem hZ)) _,
        (2 * Complex.I)⁻¹ • (Z - Zᴴ), starSubalg_smul_mem (sub_mem hZ (star_mem hZ)) _, ?_, ?_, ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, add_comm]
        congr 1; simp
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose]
        ext i j
        simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_inv₀, star_mul',
          Complex.star_def, Complex.conj_I, map_ofNat]
        ring
      · ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
        field_simp [hI]; ring
    obtain ⟨H₁, hH₁A, H₂, hH₂A, hH₁, hH₂, rfl⟩ := decomp X hXA
    obtain ⟨K₁, hK₁A, K₂, hK₂A, hK₁, hK₂, rfl⟩ := decomp Y hYA
    by_contra hall
    push Not at hall
    have c11 := hall H₁ hH₁A K₁ hK₁A hH₁ hK₁
    have c12 := hall H₁ hH₁A K₂ hK₂A hH₁ hK₂
    have c21 := hall H₂ hH₂A K₁ hK₁A hH₂ hK₁
    have c22 := hall H₂ hH₂A K₂ hK₂A hH₂ hK₂
    apply hXY
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      c11, c12, c21, c22]
    abel
  -- Step 2: Find a spectral projection P of H that does not commute with K
  obtain ⟨P, hPA, hPH, hPP, hPK⟩ :
      ∃ P ∈ A, P.IsHermitian ∧ P * P = P ∧ P * K ≠ K * P := by
    by_contra hall
    push Not at hall
    apply hHK
    rw [← sum_smul_specProj hH, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul,
      hall (specProj hH lam) (specProj_mem A hH hHA lam)
        (specProj_isHermitian hH lam) (specProj_mul_self hH lam)]
  -- Step 3: Set Q = 1 - P, B = P K Q ≠ 0, M = Bᴴ B
  let Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  have hQA : Q ∈ A := sub_mem (one_mem A) hPA
  have hQH : Qᴴ = Q := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH.eq]
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hPP]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hPP]
  have hQQ : Q * Q = Q := by simp [Q, Matrix.mul_sub, Matrix.sub_mul, hPP]
  let B : Matrix (Fin d) (Fin d) ℂ := P * K * Q
  have hBA : B ∈ A := mul_mem (mul_mem hPA hKA) hQA
  have hBne : B ≠ 0 := by
    intro h0
    have h0' : Q * K * P = 0 := by
      have := congrArg Matrix.conjTranspose h0
      simp only [B, Matrix.conjTranspose_mul, hQH, hK.eq, hPH.eq, Matrix.conjTranspose_zero,
        Matrix.mul_assoc] at this
      simpa only [Matrix.mul_assoc] using this
    apply hPK
    calc P * K = P * K * (P + Q) := by simp [Q]
      _ = P * K * P + B := by rw [Matrix.mul_add]
      _ = P * K * P + Q * K * P := by rw [h0, h0']
      _ = (P + Q) * K * P := by rw [Matrix.add_mul, Matrix.add_mul]
      _ = K * P := by simp [Q]
  have hPB : P * B = B := by simp only [B, ← Matrix.mul_assoc, hPP]
  have hBQ : B * Q = B := by simp only [B, Matrix.mul_assoc, hQQ]
  let M : Matrix (Fin d) (Fin d) ℂ := Bᴴ * B
  have hMA : M ∈ A := mul_mem (star_mem hBA) hBA
  have hMpsd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  have hMH : M.IsHermitian := hMpsd.isHermitian
  -- Step 4: Pick a strictly positive eigenvalue μ of M = Bᴴ B
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, 0 < hMH.eigenvalues k₀ := by
    have htr_pos : 0 < M.trace.re := by
      have hne_entry : ∃ i j : Fin d, B i j ≠ 0 := by
        by_contra h; push Not at h; exact hBne (Matrix.ext fun i j => h i j)
      obtain ⟨i₀, j₀, hij₀⟩ := hne_entry
      have hre : M.trace.re = ∑ j : Fin d, ∑ i : Fin d, ‖B i j‖ ^ 2 := by
        simp only [M, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      rw [hre]
      exact Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, Finset.sum_pos' (fun i _ => sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.2 hij₀)⟩⟩
    by_contra hall
    push Not at hall
    have htr_le : M.trace.re ≤ 0 := by
      rw [hMH.trace_eq_sum_eigenvalues, Complex.re_sum]
      exact Finset.sum_nonpos fun k _ => by simpa using hall k
    linarith
  set μ : ℝ := hMH.eigenvalues k₀
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hk₀.ne'
  -- Step 5: Construct the 2×2 matrix units from E₁₁ = specProj M μ and E₀₁ = μ^{-1/2} B E₁₁
  let E₁₁ : Matrix (Fin d) (Fin d) ℂ := specProj hMH μ
  have hE₁₁A : E₁₁ ∈ A := specProj_mem A hMH hMA μ
  have hE₁₁H : E₁₁ᴴ = E₁₁ := (specProj_isHermitian hMH μ).eq
  have hE₁₁_sq : E₁₁ * E₁₁ = E₁₁ := specProj_mul_self hMH μ
  have hE₁₁_ne : E₁₁ ≠ 0 := specProj_ne_zero hMH
  have hME₁₁ : M * E₁₁ = (μ : ℂ) • E₁₁ := mul_specProj hMH μ
  have hQM : Q * M = M := by
    calc Q * M = (B * Q)ᴴ * B := by
          simp only [M, Matrix.conjTranspose_mul, hQH, Matrix.mul_assoc]
      _ = M := by rw [hBQ]
  have hQE₁₁ : Q * E₁₁ = E₁₁ := by
    calc Q * E₁₁ = (μ : ℂ)⁻¹ • (Q * ((μ : ℂ) • E₁₁)) := by
          rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμC, one_smul]
      _ = (μ : ℂ)⁻¹ • ((Q * M) * E₁₁) := by rw [← hME₁₁, ← Matrix.mul_assoc]
      _ = E₁₁ := by rw [hQM, hME₁₁, smul_smul, inv_mul_cancel₀ hμC, one_smul]
  have hPE₁₁ : P * E₁₁ = 0 := by
    calc P * E₁₁ = P * (Q * E₁₁) := by rw [hQE₁₁]
      _ = (P * Q) * E₁₁ := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hPQ, Matrix.zero_mul]
  let c : ℂ := ((Real.sqrt μ)⁻¹ : ℝ)
  have hc_star : star c = c := by simp [c]
  have hc_sq : c * c = (μ : ℂ)⁻¹ := by
    simp only [c, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hk₀.le, Complex.ofReal_inv]
  let E₀₁ : Matrix (Fin d) (Fin d) ℂ := c • (B * E₁₁)
  let E₁₀ : Matrix (Fin d) (Fin d) ℂ := E₀₁ᴴ
  let E₀₀ : Matrix (Fin d) (Fin d) ℂ := E₀₁ * E₁₀
  have hE₀₁A : E₀₁ ∈ A := starSubalg_smul_mem (mul_mem hBA hE₁₁A) c
  have hE₁₀A : E₁₀ ∈ A := star_mem hE₀₁A
  have hE₀₀A : E₀₀ ∈ A := mul_mem hE₀₁A hE₁₀A
  have hE₁₀_eq : E₁₀ = c • (E₁₁ * Bᴴ) := by
    simp only [E₁₀, E₀₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hE₁₁H, hc_star]
  have hE₁₀E₀₁ : E₁₀ * E₀₁ = E₁₁ := by
    rw [hE₁₀_eq]
    simp only [E₀₁, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq]
    calc (μ : ℂ)⁻¹ • (E₁₁ * Bᴴ * (B * E₁₁))
        = (μ : ℂ)⁻¹ • (E₁₁ * (M * E₁₁)) := by simp only [M, Matrix.mul_assoc]
      _ = E₁₁ := by
          rw [hME₁₁, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμC, one_smul, hE₁₁_sq]
  have hPE₀₁ : P * E₀₁ = E₀₁ := by
    simp only [E₀₁, Matrix.mul_smul, ← Matrix.mul_assoc, hPB]
  have hE₀₁E₁₁ : E₀₁ * E₁₁ = E₀₁ := by
    simp only [E₀₁, Matrix.smul_mul, Matrix.mul_assoc, hE₁₁_sq]
  have hE₀₀H : E₀₀ᴴ = E₀₀ := by
    simp only [E₀₀, E₁₀, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPE₀₀ : P * E₀₀ = E₀₀ := by simp only [E₀₀, ← Matrix.mul_assoc, hPE₀₁]
  have hE₀₀P : E₀₀ * P = E₀₀ := by
    have := congrArg Matrix.conjTranspose hPE₀₀
    simpa only [Matrix.conjTranspose_mul, hE₀₀H, hPH.eq] using this
  have hE₀₀E₁₁ : E₀₀ * E₁₁ = 0 := by
    calc E₀₀ * E₁₁ = (E₀₀ * P) * E₁₁ := by rw [hE₀₀P]
      _ = E₀₀ * (P * E₁₁) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hPE₁₁, Matrix.mul_zero]
  have hE₁₁E₀₀ : E₁₁ * E₀₀ = 0 := by
    have := congrArg Matrix.conjTranspose hE₀₀E₁₁
    simpa only [Matrix.conjTranspose_mul, hE₀₀H, hE₁₁H, Matrix.conjTranspose_zero] using this
  have hE₀₀E₀₁ : E₀₀ * E₀₁ = E₀₁ := by
    calc E₀₀ * E₀₁ = E₀₁ * (E₁₀ * E₀₁) := by simp only [E₀₀, Matrix.mul_assoc]
      _ = E₀₁ := by rw [hE₁₀E₀₁, hE₀₁E₁₁]
  have hE₁₀E₀₀ : E₁₀ * E₀₀ = E₁₀ := by
    have := congrArg Matrix.conjTranspose hE₀₀E₀₁
    simpa only [Matrix.conjTranspose_mul, hE₀₀H, E₁₀] using this
  have hE₁₁E₁₀ : E₁₁ * E₁₀ = E₁₀ := by
    have := congrArg Matrix.conjTranspose hE₀₁E₁₁
    simpa only [Matrix.conjTranspose_mul, hE₁₁H, E₁₀] using this
  have hE₀₀_sq : E₀₀ * E₀₀ = E₀₀ := by
    calc E₀₀ * E₀₀ = E₀₁ * (E₁₀ * E₀₁) * E₁₀ := by simp only [E₀₀, Matrix.mul_assoc]
      _ = E₀₀ := by rw [hE₁₀E₀₁, hE₀₁E₁₁]
  have hE₀₁E₀₀ : E₀₁ * E₀₀ = 0 := by
    calc E₀₁ * E₀₀ = (E₀₁ * E₁₁) * E₀₀ := by rw [hE₀₁E₁₁]
      _ = 0 := by rw [Matrix.mul_assoc, hE₁₁E₀₀, Matrix.mul_zero]
  have hE₀₀E₁₀ : E₀₀ * E₁₀ = 0 := by
    calc E₀₀ * E₁₀ = E₀₀ * (E₁₁ * E₁₀) := by rw [hE₁₁E₁₀]
      _ = 0 := by rw [← Matrix.mul_assoc, hE₀₀E₁₁, Matrix.zero_mul]
  have hE₁₁E₀₁ : E₁₁ * E₀₁ = 0 := by
    calc E₁₁ * E₀₁ = E₁₁ * (E₀₀ * E₀₁) := by rw [hE₀₀E₀₁]
      _ = 0 := by rw [← Matrix.mul_assoc, hE₁₁E₀₀, Matrix.zero_mul]
  have hE₁₀E₁₁ : E₁₀ * E₁₁ = 0 := by
    calc E₁₀ * E₁₁ = (E₁₀ * E₀₀) * E₁₁ := by rw [hE₁₀E₀₀]
      _ = 0 := by rw [Matrix.mul_assoc, hE₀₀E₁₁, Matrix.mul_zero]
  have hE₀₁E₀₁ : E₀₁ * E₀₁ = 0 := by
    calc E₀₁ * E₀₁ = (E₀₁ * E₁₁) * E₀₁ := by rw [hE₀₁E₁₁]
      _ = 0 := by rw [Matrix.mul_assoc, hE₁₁E₀₁, Matrix.mul_zero]
  have hE₁₀E₁₀ : E₁₀ * E₁₀ = 0 := by
    have := congrArg Matrix.conjTranspose hE₀₁E₀₁
    simpa only [Matrix.conjTranspose_mul, E₁₀, Matrix.conjTranspose_zero] using this
  have hE₀₀_ne : E₀₀ ≠ 0 := by
    intro h0
    apply hE₁₁_ne
    calc E₁₁ = E₁₀ * E₀₁ := hE₁₀E₀₁.symm
      _ = (E₁₀ * E₀₀) * E₀₁ := by rw [hE₁₀E₀₀]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  exact pack_matrixUnits E₀₀ E₀₁ E₁₀ E₁₁ hE₀₀A hE₀₁A hE₁₀A hE₁₁A hE₀₀H hE₁₁H rfl
    hE₀₀_sq hE₀₀E₀₁ hE₀₀E₁₀ hE₀₀E₁₁ hE₀₁E₀₀ hE₀₁E₀₁ rfl hE₀₁E₁₁
    hE₁₀E₀₀ hE₁₀E₀₁ hE₁₀E₁₀ hE₁₀E₁₁ hE₁₁E₀₀ hE₁₁E₀₁ hE₁₁E₁₀ hE₁₁_sq hE₀₀_ne

/-- Spectral decomposition of a Hermitian projection `P` (`Pᴴ = P`, `P * P = P`) into an
orthonormal set of `S.card` vectors summing to `P`, with `P.trace = S.card`. -/
private theorem proj_orthonormal_decomp {P : Matrix (Fin d) (Fin d) ℂ}
    (hPH : P.IsHermitian) (hPP : P * P = P) :
    ∃ (S : Finset (Fin d)) (u : Fin d → Fin d → ℂ),
      (∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      P = ∑ i ∈ S, vecMulVec (u i) (star (u i)) ∧
      P.trace = (S.card : ℂ) ∧
      (∀ i ∈ S, P *ᵥ u i = u i) := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hPH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hU_mem := hPH.eigenvectorUnitary.property
  have hUHU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hU_mem
  have hsp : P = U * Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, Function.comp_def]
      using hPH.spectral_theorem
  have heig : ∀ i, hPH.eigenvalues i = 0 ∨ hPH.eigenvalues i = 1 := by
    have hdiag_sq : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hPP]
    have hdiag : Uᴴ * P * U = Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) := by
      conv_lhs => rw [hsp]
      calc Uᴴ * (U * Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) := by
            rw [hUHU, Matrix.one_mul, Matrix.mul_one]
    have hUUH : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hU_mem
    have hsq : Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) =
        Matrix.diagonal (fun i => (hPH.eigenvalues i : ℂ)) := by
      rw [← hdiag]
      calc (Uᴴ * P * U) * (Uᴴ * P * U)
          = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hUUH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * P * U := hdiag_sq
    intro i
    have hii := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i i) hsq
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ↓reduceIte] at hii
    have hre : hPH.eigenvalues i * hPH.eigenvalues i = hPH.eigenvalues i := by
      have := congrArg Complex.re hii
      simpa using this
    have hfac : hPH.eigenvalues i * (hPH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.1 hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  let S : Finset (Fin d) := Finset.univ.filter (fun i => hPH.eigenvalues i = 1)
  let u : Fin d → Fin d → ℂ := fun i a => U a i
  have horth : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0 := fun i j => by
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hUHU
    simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, u] using hij
  have hPsum : P = ∑ i ∈ S, vecMulVec (u i) (star (u i)) := by
    ext a b
    have hab := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M a b) hsp
    rw [hab, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
      vecMulVec_apply, Pi.star_apply, u, S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases heig i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hPtr : P.trace = (S.card : ℂ) := by
    rw [hPsum, Matrix.trace_sum]
    calc ∑ i ∈ S, (vecMulVec (u i) (star (u i))).trace
        = ∑ i ∈ S, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : (vecMulVec (u i) (star (u i))).trace = star (u i) ⬝ᵥ u i := by
            simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct, Pi.star_apply]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _
          rw [h1, horth i i, ite_eq_left rfl]
      _ = (S.card : ℂ) := by simp
  have hPvec : ∀ i ∈ S, P *ᵥ u i = u i := fun i hi => by
    rw [hPsum, Matrix.sum_mulVec]
    rw [Finset.sum_eq_single i]
    · ext a
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
      calc ∑ b, u i a * star (u i b) * u i b
          = u i a * (star (u i) ⬝ᵥ u i) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by simp only [Pi.star_apply]; ring
        _ = u i a := by rw [horth i i, ite_eq_left rfl, mul_one]
    · intro j _ hji
      ext a
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.zero_apply, Pi.star_apply]
      calc ∑ b, u j a * star (u j b) * u i b
          = u j a * (star (u j) ⬝ᵥ u i) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by simp only [Pi.star_apply]; ring
        _ = 0 := by rw [horth j i, ite_eq_right hji, mul_zero]
    · intro hnot; exact absurd hi hnot
  exact ⟨S, u, horth, hPsum, hPtr, hPvec⟩

private theorem vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (a b c e : ι → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star e) = (star b ⬝ᵥ c) • vecMulVec a (star e) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private theorem conjTranspose_vecMulVec_star {ι : Type*} (a b : ι → ℂ) :
    (vecMulVec a (star b))ᴴ = vecMulVec b (star a) := by
  ext i j; simp [Matrix.conjTranspose_apply, vecMulVec_apply, mul_comm]

/-- Construct a partial isometry `W_P = ∑ j ∈ S₁, |u₁ j⟩⟨u₂ (e j)|` intertwining two Hermitian
projections of equal rank. -/
private theorem exists_partial_isometry_between_proj {P Q : Matrix (Fin d) (Fin d) ℂ}
    (hPH : P.IsHermitian) (hPP : P * P = P) (hQH : Q.IsHermitian) (hQQ : Q * Q = Q)
    (htr : P.trace = Q.trace) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ,
      Wᴴ * W = Q ∧ W * Wᴴ = P ∧ P * W = W ∧ W * Q = W := by
  obtain ⟨S₁, u₁, ho₁, hP₁, htr₁, _⟩ := proj_orthonormal_decomp hPH hPP
  obtain ⟨S₂, u₂, ho₂, hQ₂, htr₂, _⟩ := proj_orthonormal_decomp hQH hQQ
  have hcard : S₁.card = S₂.card := by
    have h : (S₁.card : ℂ) = (S₂.card : ℂ) := by rw [← htr₁, ← htr₂, htr]
    exact Nat.cast_injective h
  have e : ↥S₁ ≃ ↥S₂ := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard])
  let W : Matrix (Fin d) (Fin d) ℂ :=
    ∑ i : ↥S₁, vecMulVec (u₁ i.val) (star (u₂ (e i).val))
  have hWH : Wᴴ = ∑ i : ↥S₁, vecMulVec (u₂ (e i).val) (star (u₁ i.val)) := by
    simp only [W, Matrix.conjTranspose_sum, conjTranspose_vecMulVec_star]
  have hWHW : Wᴴ * W = Q := by
    rw [hWH, Finset.sum_mul]
    dsimp only [W]
    simp_rw [Finset.mul_sum, vecMulVec_mul_vecMulVec]
    have hinner : ∀ i : ↥S₁,
        ∑ j : ↥S₁,
          (star (u₁ i.val) ⬝ᵥ u₁ j.val) • vecMulVec (u₂ (e i).val) (star (u₂ (e j).val)) =
        vecMulVec (u₂ (e i).val) (star (u₂ (e i).val)) := fun i => by
      rw [Finset.sum_eq_single i]
      · rw [ho₁ i.val i.val, ite_eq_left rfl, one_smul]
      · intro j _ hji
        have hne : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
        rw [ho₁ i.val j.val, ite_eq_right hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    rw [hQ₂, ← Finset.sum_coe_sort S₂ (fun j => vecMulVec (u₂ j) (star (u₂ j)))]
    exact Equiv.sum_comp e (fun j : ↥S₂ => vecMulVec (u₂ j.val) (star (u₂ j.val)))
  have hWWH : W * Wᴴ = P := by
    rw [hWH, Finset.sum_mul]
    simp_rw [Finset.mul_sum, vecMulVec_mul_vecMulVec]
    have hinner : ∀ i : ↥S₁,
        ∑ j : ↥S₁,
          (star (u₂ (e i).val) ⬝ᵥ u₂ (e j).val) • vecMulVec (u₁ i.val) (star (u₁ j.val)) =
        vecMulVec (u₁ i.val) (star (u₁ i.val)) := fun i => by
      rw [Finset.sum_eq_single i]
      · rw [ho₂ _ _, ite_eq_left rfl, one_smul]
      · intro j _ hji
        have hne : (e i).val ≠ (e j).val := fun h =>
          hji (e.injective (Subtype.ext h)).symm
        rw [ho₂ _ _, ite_eq_right hne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    rw [hP₁, ← Finset.sum_coe_sort S₁ (fun i => vecMulVec (u₁ i) (star (u₁ i)))]
  have hPW : P * W = W := by
    rw [hP₁, Finset.sum_mul]
    dsimp only [W]
    simp_rw [Finset.mul_sum, vecMulVec_mul_vecMulVec]
    rw [← Finset.sum_coe_sort S₁, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [ho₁ j.val j.val, ite_eq_left rfl, one_smul]
    · intro i _ hij
      have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      rw [ho₁ i.val j.val, ite_eq_right hne, zero_smul]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hWQ : W * Q = W := by
    rw [hQ₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum, vecMulVec_mul_vecMulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (e i).val]
    · rw [ho₂ _ _, ite_eq_left rfl, one_smul]
    · intro k _ hki
      rw [ho₂ _ _, ite_eq_right (Ne.symm hki), zero_smul]
    · intro hnot; exact absurd (e i).property hnot
  exact ⟨W, hWHW, hWWH, hPW, hWQ⟩

/-- Given two `2 × 2` matrix-unit systems `E, F` in `M_d(ℂ)` with `(E 0 0).trace = (F 0 0).trace`,
there exists a unitary `W` (`Wᴴ * W = 1`, `W * Wᴴ = 1`) such that `W * F a b * Wᴴ = E a b`
for all `a, b : Fin 2`. -/
private theorem exists_unitary_intertwining_matrixUnits
    {E F : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    (hEH : ∀ a b, (E a b)ᴴ = E b a)
    (hEmul : ∀ a b c e, E a b * E c e = if b = c then E a e else 0)
    (hFH : ∀ a b, (F a b)ᴴ = F b a)
    (hFmul : ∀ a b c e, F a b * F c e = if b = c then F a e else 0)
    (htr0 : (E 0 0).trace = (F 0 0).trace) :
    ∃ W : Matrix (Fin d) (Fin d) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ a b, W * F a b * Wᴴ = E a b := by
  let PE : Matrix (Fin d) (Fin d) ℂ := 1 - E 0 0 - E 1 1
  let PF : Matrix (Fin d) (Fin d) ℂ := 1 - F 0 0 - F 1 1
  have hE11_tr : (E 1 1).trace = (E 0 0).trace := by
    have h1 : E 1 1 = E 1 0 * E 0 1 := by simpa using (hEmul 1 0 0 1).symm
    have h2 : E 0 0 = E 0 1 * E 1 0 := by simpa using (hEmul 0 1 1 0).symm
    rw [h1, h2, Matrix.trace_mul_comm]
  have hF11_tr : (F 1 1).trace = (F 0 0).trace := by
    have h1 : F 1 1 = F 1 0 * F 0 1 := by simpa using (hFmul 1 0 0 1).symm
    have h2 : F 0 0 = F 0 1 * F 1 0 := by simpa using (hFmul 0 1 1 0).symm
    rw [h1, h2, Matrix.trace_mul_comm]
  have hPE_tr : PE.trace = PF.trace := by
    simp only [PE, PF, Matrix.trace_sub, hE11_tr, hF11_tr, htr0]
  have hPE_H : PE.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [PE, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hEH]
  have hPF_H : PF.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [PF, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hFH]
  have hPE_E : ∀ a b, PE * E a b = 0 ∧ E a b * PE = 0 := fun a b => by
    constructor <;> fin_cases a <;> fin_cases b <;>
      simp [PE, Matrix.sub_mul, Matrix.mul_sub, hEmul]
  have hPF_F : ∀ a b, PF * F a b = 0 ∧ F a b * PF = 0 := fun a b => by
    constructor <;> fin_cases a <;> fin_cases b <;>
      simp [PF, Matrix.sub_mul, Matrix.mul_sub, hFmul]
  have hPE_sq : PE * PE = PE := by
    calc PE * (1 - E 0 0 - E 1 1)
        = PE - PE * E 0 0 - PE * E 1 1 := by simp [Matrix.mul_sub]
      _ = PE := by rw [(hPE_E 0 0).1, (hPE_E 1 1).1, sub_zero, sub_zero]
  have hPF_sq : PF * PF = PF := by
    calc PF * (1 - F 0 0 - F 1 1)
        = PF - PF * F 0 0 - PF * F 1 1 := by simp [Matrix.mul_sub]
      _ = PF := by rw [(hPF_F 0 0).1, (hPF_F 1 1).1, sub_zero, sub_zero]
  obtain ⟨W₀, hW₀HW₀, hW₀W₀H, hE₀W₀, hW₀F₀⟩ := exists_partial_isometry_between_proj
    (hEH 0 0) (by simpa using hEmul 0 0 0 0) (hFH 0 0) (by simpa using hFmul 0 0 0 0) htr0
  obtain ⟨W₂, hW₂HW₂, hW₂W₂H, hPEW₂, hW₂PF⟩ :=
    exists_partial_isometry_between_proj hPE_H hPE_sq hPF_H hPF_sq hPE_tr
  let W₁ : Matrix (Fin d) (Fin d) ℂ := E 1 0 * W₀ * F 0 1
  have hW₁H : W₁ᴴ = F 1 0 * W₀ᴴ * E 0 1 := by
    simp only [W₁, Matrix.conjTranspose_mul, hEH, hFH, Matrix.mul_assoc]
  have hW₁HW₁ : W₁ᴴ * W₁ = F 1 1 := by
    rw [hW₁H]
    calc (F 1 0 * W₀ᴴ * E 0 1) * (E 1 0 * W₀ * F 0 1)
        = F 1 0 * (W₀ᴴ * ((E 0 1 * E 1 0) * W₀)) * F 0 1 := by simp only [Matrix.mul_assoc]
      _ = F 1 0 * (W₀ᴴ * W₀) * F 0 1 := by rw [hEmul 0 1 1 0, ite_eq_left rfl, hE₀W₀]
      _ = (F 1 0 * F 0 0) * F 0 1 := by rw [hW₀HW₀]
      _ = F 1 1 := by rw [hFmul 1 0 0 0, ite_eq_left rfl, hFmul 1 0 0 1, ite_eq_left rfl]
  have hW₁W₁H : W₁ * W₁ᴴ = E 1 1 := by
    rw [hW₁H]
    calc (E 1 0 * W₀ * F 0 1) * (F 1 0 * W₀ᴴ * E 0 1)
        = E 1 0 * (W₀ * ((F 0 1 * F 1 0) * W₀ᴴ)) * E 0 1 := by simp only [Matrix.mul_assoc]
      _ = E 1 0 * ((W₀ * F 0 0) * W₀ᴴ) * E 0 1 := by
          rw [hFmul 0 1 1 0, ite_eq_left rfl]; simp only [Matrix.mul_assoc]
      _ = (E 1 0 * E 0 0) * E 0 1 := by rw [hW₀F₀, hW₀W₀H]
      _ = E 1 1 := by rw [hEmul 1 0 0 0, ite_eq_left rfl, hEmul 1 0 0 1, ite_eq_left rfl]
  have hE₁W₁ : E 1 1 * W₁ = W₁ := by
    simp only [W₁, ← Matrix.mul_assoc, hEmul 1 1 1 0, ↓reduceIte]
  have hW₁F₁ : W₁ * F 1 1 = W₁ := by
    simp only [W₁, Matrix.mul_assoc, hFmul 0 1 1 1, ↓reduceIte]
  have hW₀HW₁ : W₀ᴴ * W₁ = 0 := by
    calc W₀ᴴ * W₁ = (E 0 0 * W₀)ᴴ * (E 1 1 * W₁) := by rw [hE₀W₀, hE₁W₁]
      _ = W₀ᴴ * (E 0 0 * E 1 1) * W₁ := by
          rw [Matrix.conjTranspose_mul, hEH]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hEmul 0 0 1 1]; simp
  have hW₀HW₂ : W₀ᴴ * W₂ = 0 := by
    calc W₀ᴴ * W₂ = (E 0 0 * W₀)ᴴ * (PE * W₂) := by rw [hE₀W₀, hPEW₂]
      _ = W₀ᴴ * (E 0 0 * PE) * W₂ := by
          rw [Matrix.conjTranspose_mul, hEH]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [(hPE_E 0 0).2]; simp
  have hW₁HW₂ : W₁ᴴ * W₂ = 0 := by
    calc W₁ᴴ * W₂ = (E 1 1 * W₁)ᴴ * (PE * W₂) := by rw [hE₁W₁, hPEW₂]
      _ = W₁ᴴ * (E 1 1 * PE) * W₂ := by
          rw [Matrix.conjTranspose_mul, hEH]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [(hPE_E 1 1).2]; simp
  have hW₁HW₀ : W₁ᴴ * W₀ = 0 := by
    have := congrArg Matrix.conjTranspose hW₀HW₁
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using this
  have hW₂HW₀ : W₂ᴴ * W₀ = 0 := by
    have := congrArg Matrix.conjTranspose hW₀HW₂
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using this
  have hW₂HW₁ : W₂ᴴ * W₁ = 0 := by
    have := congrArg Matrix.conjTranspose hW₁HW₂
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using this
  have hW₀W₁H : W₀ * W₁ᴴ = 0 := by
    calc W₀ * W₁ᴴ = (W₀ * F 0 0) * (W₁ * F 1 1)ᴴ := by rw [hW₀F₀, hW₁F₁]
      _ = W₀ * (F 0 0 * F 1 1) * W₁ᴴ := by
          rw [Matrix.conjTranspose_mul, hFH]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hFmul 0 0 1 1]; simp
  have hW₀W₂H : W₀ * W₂ᴴ = 0 := by
    calc W₀ * W₂ᴴ = (W₀ * F 0 0) * (W₂ * PF)ᴴ := by rw [hW₀F₀, hW₂PF]
      _ = W₀ * (F 0 0 * PF) * W₂ᴴ := by
          rw [Matrix.conjTranspose_mul, hPF_H.eq]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [(hPF_F 0 0).2]; simp
  have hW₁W₂H : W₁ * W₂ᴴ = 0 := by
    calc W₁ * W₂ᴴ = (W₁ * F 1 1) * (W₂ * PF)ᴴ := by rw [hW₁F₁, hW₂PF]
      _ = W₁ * (F 1 1 * PF) * W₂ᴴ := by
          rw [Matrix.conjTranspose_mul, hPF_H.eq]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [(hPF_F 1 1).2]; simp
  have hW₁W₀H : W₁ * W₀ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW₀W₁H
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using this
  have hW₂W₀H : W₂ * W₀ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW₀W₂H
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using this
  have hW₂W₁H : W₂ * W₁ᴴ = 0 := by
    have := congrArg Matrix.conjTranspose hW₁W₂H
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using this
  let W : Matrix (Fin d) (Fin d) ℂ := W₀ + W₁ + W₂
  have hWHW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      hW₀HW₀, hW₁HW₁, hW₂HW₂, hW₀HW₁, hW₀HW₂, hW₁HW₀, hW₁HW₂, hW₂HW₀, hW₂HW₁,
      add_zero, zero_add, PF]
    abel
  have hWWH : W * Wᴴ = 1 := by
    simp only [W, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      hW₀W₀H, hW₁W₁H, hW₂W₂H, hW₀W₁H, hW₀W₂H, hW₁W₀H, hW₁W₂H, hW₂W₀H, hW₂W₁H,
      add_zero, zero_add, PE]
    abel
  have hWF : ∀ a b, W * F a b * Wᴴ = E a b := by
    have hW₀Fab : ∀ b, W₀ * F 1 b = 0 := fun b => by
      rw [← hW₀F₀, Matrix.mul_assoc, hFmul 0 0 1 b]; simp
    have hW₁Fab : ∀ b, W₁ * F 0 b = 0 := fun b => by
      rw [← hW₁F₁, Matrix.mul_assoc, hFmul 1 1 0 b]; simp
    have hW₂Fab : ∀ a b, W₂ * F a b = 0 := fun a b => by
      rw [← hW₂PF, Matrix.mul_assoc, (hPF_F a b).1, Matrix.mul_zero]
    have hFabW₀H : ∀ a, F a 1 * W₀ᴴ = 0 := fun a => by
      have := congrArg Matrix.conjTranspose (hW₀Fab a)
      simpa only [Matrix.conjTranspose_mul, hFH, Matrix.conjTranspose_zero] using this
    have hFabW₁H : ∀ a, F a 0 * W₁ᴴ = 0 := fun a => by
      have := congrArg Matrix.conjTranspose (hW₁Fab a)
      simpa only [Matrix.conjTranspose_mul, hFH, Matrix.conjTranspose_zero] using this
    have hFabW₂H : ∀ a b, F a b * W₂ᴴ = 0 := fun a b => by
      have := congrArg Matrix.conjTranspose (hW₂Fab b a)
      simpa only [Matrix.conjTranspose_mul, hFH, Matrix.conjTranspose_zero] using this
    have h00 : W * F 0 0 * Wᴴ = E 0 0 := by
      simp only [W, Matrix.add_mul, hW₁Fab, hW₂Fab, add_zero, hW₀F₀, Matrix.conjTranspose_add,
        Matrix.mul_add, hW₀W₀H, hW₀W₁H, hW₀W₂H]
    have h11 : W * F 1 1 * Wᴴ = E 1 1 := by
      simp only [W, Matrix.add_mul, hW₀Fab, hW₂Fab, zero_add, add_zero, hW₁F₁,
        Matrix.conjTranspose_add, Matrix.mul_add, hW₁W₀H, hW₁W₁H, hW₁W₂H]
    have h01 : W * F 0 1 * Wᴴ = E 0 1 := by
      have h1 : W * F 0 1 = W₀ * F 0 1 := by
        simp only [W, Matrix.add_mul, hW₁Fab, hW₂Fab, add_zero]
      rw [h1, show Wᴴ = W₀ᴴ + W₁ᴴ + W₂ᴴ by simp [W, Matrix.conjTranspose_add], Matrix.mul_add,
        Matrix.mul_add, Matrix.mul_assoc W₀ (F 0 1) W₀ᴴ, hFabW₀H, Matrix.mul_zero, zero_add,
        Matrix.mul_assoc W₀ (F 0 1) W₂ᴴ, hFabW₂H, Matrix.mul_zero, add_zero, hW₁H]
      calc W₀ * F 0 1 * (F 1 0 * W₀ᴴ * E 0 1)
          = (W₀ * (F 0 1 * F 1 0)) * W₀ᴴ * E 0 1 := by simp only [Matrix.mul_assoc]
        _ = (W₀ * W₀ᴴ) * E 0 1 := by rw [hFmul 0 1 1 0, ite_eq_left rfl, hW₀F₀]
        _ = E 0 1 := by rw [hW₀W₀H, hEmul 0 0 0 1, ite_eq_left rfl]
    have h10 : W * F 1 0 * Wᴴ = E 1 0 := by
      have := congrArg Matrix.conjTranspose h01
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hFH, hEH,
        Matrix.mul_assoc] using this
    intro a b
    fin_cases a <;> fin_cases b <;> assumption
  exact ⟨W, hWHW, hWWH, hWF⟩

/-- Construct a CPTP decoder `Dec : M_d(ℂ) → M_2(ℂ)` mapping `F a b ↦ k • |a⟩⟨b|` for a nonzero
system of `2 × 2` matrix units `F` of rank `k = (F 0 0).trace`. -/
private theorem exists_decoder_for_matrixUnits
    {F : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ}
    (hFH : ∀ a b, (F a b)ᴴ = F b a)
    (hFmul : ∀ a b c e, F a b * F c e = if b = c then F a e else 0) :
    ∃ Dec : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      IsKrausCPTP Dec ∧
      ∀ a b, Dec (F a b) = (F 0 0).trace • Matrix.single a b 1 := by
  let PF : Matrix (Fin d) (Fin d) ℂ := 1 - F 0 0 - F 1 1
  have hPF_H : PF.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [PF, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hFH]
  have hPF_F : ∀ a b, PF * F a b = 0 ∧ F a b * PF = 0 := fun a b => by
    constructor <;> fin_cases a <;> fin_cases b <;>
      simp [PF, Matrix.sub_mul, Matrix.mul_sub, hFmul]
  have hPF_sq : PF * PF = PF := by
    calc PF * (1 - F 0 0 - F 1 1)
        = PF - PF * F 0 0 - PF * F 1 1 := by simp [Matrix.mul_sub]
      _ = PF := by rw [(hPF_F 0 0).1, (hPF_F 1 1).1, sub_zero, sub_zero]
  obtain ⟨SF, uF, huF_orth, hF00_sum, hF00_tr, huF_fix⟩ :=
    proj_orthonormal_decomp (hFH 0 0) (by simpa using hFmul 0 0 0 0)
  obtain ⟨SP, uP, huP_orth, hPF_sum, _, huP_fix⟩ :=
    proj_orthonormal_decomp hPF_H hPF_sq
  let v : Fin 2 → Fin d → Fin d → ℂ := fun s j => F s 0 *ᵥ uF j
  let K : Fin d → Matrix (Fin 2) (Fin d) ℂ := fun j => Matrix.of fun s x => star (v s j x)
  let L : Fin d → Matrix (Fin 2) (Fin d) ℂ :=
    fun j => Matrix.of fun s x => if s = 0 then star (uP j x) else 0
  let Dec : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun X => (∑ j ∈ SF, K j * X * (K j)ᴴ) + ∑ j ∈ SP, L j * X * (L j)ᴴ
      map_add' := fun X Y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]; abel
      map_smul' := fun c X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, smul_add,
          RingHom.id_apply] }
  have hKHK : ∀ j, (K j)ᴴ * K j =
      vecMulVec (v 0 j) (star (v 0 j)) + vecMulVec (v 1 j) (star (v 1 j)) := fun j => by
    ext x y
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, K, Matrix.of_apply, star_star, Matrix.add_apply,
      vecMulVec_apply, Pi.star_apply]
  have hK_sum : ∑ j ∈ SF, (K j)ᴴ * K j = F 0 0 + F 1 1 := by
    simp_rw [hKHK, Finset.sum_add_distrib]
    have h0 : ∑ j ∈ SF, vecMulVec (v 0 j) (star (v 0 j)) = F 0 0 := by
      rw [hF00_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [v, huF_fix j hj]
    have h1 : ∑ j ∈ SF, vecMulVec (v 1 j) (star (v 1 j)) = F 1 1 := by
      have hvec : ∀ j, vecMulVec (v 1 j) (star (v 1 j)) =
          F 1 0 * vecMulVec (uF j) (star (uF j)) * F 0 1 := fun j => by
        ext x y
        simp only [v, vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
          Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
        have hqp : star (F 1 0 y q) = F 0 1 q y := by
          have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M q y) (hFH 1 0)
          simpa [Matrix.conjTranspose_apply] using this
        rw [hqp]; ring
      simp_rw [hvec]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← hF00_sum,
        hFmul 1 0 0 0, ite_eq_left rfl, hFmul 1 0 0 1, ite_eq_left rfl]
    rw [h0, h1]
  have hL_sum : ∑ j ∈ SP, (L j)ᴴ * L j = PF := by
    rw [hPF_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x y
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.conjTranspose_apply, L, vecMulVec_apply]
  have hDec_cptp : IsKrausCPTP Dec := by
    let idx := ↥SF ⊕ ↥SP
    let e := Fintype.equivFin idx
    let op : idx → Matrix (Fin 2) (Fin d) ℂ :=
      fun s => Sum.elim (fun j : ↥SF => K j.val) (fun j : ↥SP => L j.val) s
    refine ⟨Fintype.card idx, fun k => op (e.symm k), fun X => ?_, ?_⟩
    · dsimp only
      rw [Equiv.sum_comp e.symm (fun s => op s * X * (op s)ᴴ), Fintype.sum_sum_type]
      simp only [op, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort SF (fun j => K j * X * (K j)ᴴ),
        Finset.sum_coe_sort SP (fun j => L j * X * (L j)ᴴ)]
      rfl
    · dsimp only
      rw [Equiv.sum_comp e.symm (fun s => (op s)ᴴ * op s), Fintype.sum_sum_type]
      simp only [op, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort SF (fun j => (K j)ᴴ * K j),
        Finset.sum_coe_sort SP (fun j => (L j)ᴴ * L j), hK_sum, hL_sum]
      simp only [PF]
      abel
  refine ⟨Dec, hDec_cptp, fun a b => ?_⟩
  have hLF : ∀ j ∈ SP, L j * F a b * (L j)ᴴ = 0 := fun j hj => by
    have h0 : F a b *ᵥ uP j = 0 := by
      rw [← huP_fix j hj, Matrix.mulVec_mulVec, (hPF_F a b).2, Matrix.zero_mulVec]
    ext r s
    rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [L, Matrix.of_apply]
    by_cases hs : s = 0
    · subst hs
      have hinner : ∀ x, ∑ y, F a b x y * uP j y = 0 := fun x => congrFun h0 x
      have : ∑ y, (∑ x, (if r = 0 then star (uP j x) else 0) * F a b x y) * uP j y =
          ∑ x, (if r = 0 then star (uP j x) else 0) * (∑ y, F a b x y * uP j y) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      simpa only [↓reduceIte, star_star, hinner, mul_zero, Finset.sum_const_zero] using this
    · simp [hs]
  have hKF : ∀ j ∈ SF, K j * F a b * (K j)ᴴ = Matrix.single a b 1 := fun j hj => by
    ext r s
    have hmul : (K j * F a b * (K j)ᴴ) r s = star (v r j) ⬝ᵥ (F a b *ᵥ v s j) := by
      rw [Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp only [K, Matrix.of_apply, star_star, dotProduct, Matrix.mulVec, Pi.star_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [hmul]
    have h1 : F a b *ᵥ v s j = if b = s then v a j else 0 := by
      simp only [v, Matrix.mulVec_mulVec, hFmul a b s 0]
      split_ifs <;> simp
    rw [h1]
    by_cases hbs : b = s
    · rw [ite_eq_left hbs]
      have h2 : star (v r j) ⬝ᵥ v a j = star (uF j) ⬝ᵥ ((F 0 r * F a 0) *ᵥ uF j) := by
        simp only [v, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hFH r 0,
          Matrix.mulVec_mulVec]
      rw [h2, hFmul 0 r a 0]
      by_cases hra : r = a
      · rw [ite_eq_left hra, huF_fix j hj, huF_orth j j, ite_eq_left rfl]
        simp [hra.symm, hbs]
      · rw [ite_eq_right hra, Matrix.zero_mulVec, dotProduct_zero]
        simp [Ne.symm hra]
    · rw [ite_eq_right hbs, dotProduct_zero]
      simp [hbs]
  change (∑ j ∈ SF, K j * F a b * (K j)ᴴ) + ∑ j ∈ SP, L j * F a b * (L j)ᴴ = _
  rw [Finset.sum_congr rfl hKF, Finset.sum_eq_zero hLF, add_zero, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ, hF00_tr]

/-- **Theorem `thm:qudit`(a) (general `*`-subalgebra form)** of `bgh-dephasing.tex`:
if a unital CPTP channel `N` on `ℂ^d` is multiplicative on a non-abelian `*`-subalgebra `A`, then
one qubit (half of an EPR pair) can be stored forever on `n = 1` qudit using a fixed recovery
unitary `W` at every step, with exact entanglement fidelity `1` and coherent information `log 2`
for every `T : ℕ`. -/
theorem qudit_indefinite_storage_of_nonabelian_subalgebra
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N)
    (A : StarSubalgebra ℂ (Matrix (Fin d) (Fin d) ℂ))
    (hNmul : ∀ X ∈ A, ∀ Y ∈ A, N (X * Y) = N X * N Y)
    (hnonab : ∃ X ∈ A, ∃ Y ∈ A, X * Y ≠ Y * X) :
    ∃ (ρ₀ : Matrix (Fin 2 × Fin (d ^ 1)) (Fin 2 × Fin (d ^ 1)) ℂ)
      (W : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ)
      (Dec : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Wᴴ * W = 1 ∧ IsKrausCPTP Dec ∧
      ∀ T : ℕ,
        quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T = ρ₀ ∧
        idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T) = eprMat ∧
        (star eprVec ⬝ᵥ
          (idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T) *ᵥ eprVec)).re
          = 1 ∧
        coherentInfo (idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T)) =
          Real.log 2 := by
  obtain ⟨E, hEA, hEH, hEmul, hE00_ne⟩ := exists_matrixUnits_of_nonabelian A hnonab
  let F : Fin 2 → Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun a b => N (E a b)
  have hFH : ∀ a b, (F a b)ᴴ = F b a := fun a b => by
    simp only [F, ← map_conjTranspose_of_isKrausCP hN.isKrausCP, hEH]
  have hFmul : ∀ a b c e, F a b * F c e = if b = c then F a e else 0 := fun a b c e => by
    simp only [F, ← hNmul (E a b) (hEA a b) (E c e) (hEA c e), hEmul]
    split_ifs <;> simp
  have htr0 : (E 0 0).trace = (F 0 0).trace := (hN.trace_map (E 0 0)).symm
  obtain ⟨S₀, _, _, hF00_sum, hF00_tr, _⟩ :=
    proj_orthonormal_decomp (hFH 0 0) (by simpa using hFmul 0 0 0 0)
  have hF00_ne : F 0 0 ≠ 0 := by
    intro h0
    have htr : (E 0 0).trace = 0 := by rw [htr0, h0, Matrix.trace_zero]
    obtain ⟨SE, _, _, hE00_sum, hE00_tr, _⟩ :=
      proj_orthonormal_decomp (hEH 0 0) (by simpa using hEmul 0 0 0 0)
    have hSE0 : SE.card = 0 := by
      have : (SE.card : ℂ) = 0 := by rw [← hE00_tr, htr]
      exact Nat.cast_injective this
    have hSE_empty : SE = ∅ := Finset.card_eq_zero.1 hSE0
    exact hE00_ne (by rw [hE00_sum, hSE_empty, Finset.sum_empty])
  have hk_pos : 0 < S₀.card := by
    by_contra h0
    have hS0 : S₀ = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_not_pos h0)
    exact hF00_ne (by rw [hF00_sum, hS0, Finset.sum_empty])
  set k : ℕ := S₀.card
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
  obtain ⟨W₀, hW₀HW₀, _, hWF⟩ :=
    exists_unitary_intertwining_matrixUnits hEH hEmul hFH hFmul htr0
  obtain ⟨Dec₀, hDec₀_cptp, hDec₀_F⟩ := exists_decoder_for_matrixUnits hFH hFmul
  -- Build the initial state ρ_d on Fin 2 × Fin d with (a, b)-block = (2 k)⁻¹ • F a b
  let ρd : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
    fun p q => (((2 * k : ℝ)⁻¹ : ℝ) : ℂ) * F p.1 q.1 p.2 q.2
  have hρd_psd : ρd.PosSemidef := by
    let R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ :=
      Matrix.of fun p q => if p.1 = 0 then F 0 q.1 p.2 q.2 else 0
    have hRR : Rᴴ * R = Matrix.of fun p q => F p.1 q.1 p.2 q.2 := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.conjTranspose_apply, R, Matrix.of_apply, ↓reduceIte, h10, star_zero,
        zero_mul, Finset.sum_const_zero, add_zero]
      have hterm : ∀ x : Fin d, star (F 0 a x i) = F a 0 i x := fun x => by
        have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i x) (hFH 0 a)
        simpa [Matrix.conjTranspose_apply] using this
      simp_rw [hterm]
      have hmul : (F a 0 * F 0 b) i j = F a b i j := by rw [hFmul a 0 0 b, ite_eq_left rfl]
      simpa [Matrix.mul_apply] using hmul
    have hEq : ρd = ((2 * k : ℝ)⁻¹ : ℝ) • (Rᴴ * R) := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [ρd, hRR]
    rw [hEq]
    exact (Matrix.posSemidef_conjTranspose_mul_self R).smul (by positivity)
  have hFtr : ∀ a b, (F a b).trace = if a = b then (k : ℂ) else 0 := fun a b => by
    by_cases hab : a = b
    · subst hab
      fin_cases a
      · simpa [k] using hF00_tr
      · change (F 1 1).trace = if (1 : Fin 2) = 1 then (k : ℂ) else 0
        have h1 : F 1 1 = F 1 0 * F 0 1 := by simpa using (hFmul 1 0 0 1).symm
        have h2 : F 0 0 = F 0 1 * F 1 0 := by simpa using (hFmul 0 1 1 0).symm
        rw [ite_eq_left rfl, h1, Matrix.trace_mul_comm, ← h2]; exact hF00_tr
    · rw [ite_eq_right hab]
      have h1 : F a b = F a a * F a b := by simpa using (hFmul a a a b).symm
      rw [h1, Matrix.trace_mul_comm, hFmul a b a a, ite_eq_right (Ne.symm hab), Matrix.trace_zero]
  have hρd_ptr : partialTraceRight ρd = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b
    have hsum : ∑ i : Fin d, ρd (a, i) (b, i) =
        (((2 * k : ℝ)⁻¹ : ℝ) : ℂ) * (F a b).trace := by
      simp only [ρd, Matrix.trace, Matrix.diag, Finset.mul_sum]
    rw [partialTraceRight_apply, hsum, hFtr a b]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
      push_cast; field_simp [hkC]
    · simp [hab]
  have hρd_tr : ρd.trace = 1 := by
    rw [← trace_partialTraceRight, hρd_ptr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hρd_fix : idTensorMap N (idTensorMap (singleKrausMap W₀) ρd) = ρd := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hblk : bipartiteBlock ρd a b = (((2 * k : ℝ)⁻¹ : ℝ) : ℂ) • F a b := by
      ext u v; rfl
    rw [← idTensorMap_comp, idTensorMap_apply, LinearMap.comp_apply, hblk, map_smul, map_smul,
      singleKrausMap_apply, hWF a b]
    rfl
  have hρd_dec : idTensorMap Dec₀ ρd = eprMat := by
    ext ⟨a, r⟩ ⟨b, s⟩
    have hblk : bipartiteBlock ρd a b = (((2 * k : ℝ)⁻¹ : ℝ) : ℂ) • F a b := by
      ext u v; rfl
    rw [idTensorMap_apply, hblk, map_smul, hDec₀_F a b, hF00_tr, smul_smul]
    have hc : ((((2 * k : ℝ)⁻¹ : ℝ) : ℂ) * (k : ℂ)) = ((2 : ℝ)⁻¹ : ℂ) := by
      push_cast; field_simp [hkC]
    rw [hc]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases s <;>
      simp [eprMat, Matrix.vecMulVec_apply, eprVec, Complex.conj_ofReal, hsq]
  -- Transport along finPowOneEquiv d : Fin (d ^ 1) ≃ Fin d
  let e := finPowOneEquiv d
  let eProd : Fin 2 × Fin (d ^ 1) ≃ Fin 2 × Fin d := Equiv.prodCongr (Equiv.refl (Fin 2)) e
  let ρ₀ : Matrix (Fin 2 × Fin (d ^ 1)) (Fin 2 × Fin (d ^ 1)) ℂ := ρd.submatrix eProd eProd
  let W : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ := W₀.submatrix e e
  let Dec : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    Dec₀ ∘ₗ equivReindexMap e
  have hW_unitary : Wᴴ * W = 1 := by
    rw [show Wᴴ = W₀ᴴ.submatrix e e by rfl, Matrix.submatrix_mul_equiv, hW₀HW₀]
    ext i j; simp [Matrix.one_apply]
  have hDec_cptp : IsKrausCPTP Dec := isKrausCPTP_comp (equivReindexMap_isKrausCPTP e) hDec₀_cptp
  have hstep : idTensorMap (tensorPow d N 1) (idTensorMap (singleKrausMap W) ρ₀) = ρ₀ := by
    ext ⟨a, i⟩ ⟨b, j⟩
    have hblk1 : bipartiteBlock ρ₀ a b = (bipartiteBlock ρd a b).submatrix e e := by
      ext u v; rfl
    have hWsub : singleKrausMap W (bipartiteBlock ρ₀ a b) =
        (singleKrausMap W₀ (bipartiteBlock ρd a b)).submatrix e e := by
      rw [hblk1, singleKrausMap_apply, singleKrausMap_apply,
        show Wᴴ = W₀ᴴ.submatrix e e by rfl, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [← idTensorMap_comp, idTensorMap_apply, LinearMap.comp_apply, hWsub, tensorPow_one_eq]
    simp only [submatrix_submatrix, Matrix.submatrix_apply]
    have hsub : (singleKrausMap W₀ (bipartiteBlock ρd a b)).submatrix
        (e ∘ e.symm) (e ∘ e.symm) = singleKrausMap W₀ (bipartiteBlock ρd a b) := by
      ext u v; simp
    rw [hsub]
    have hfix := congrArg (fun M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ => M (a, e i) (b, e j))
      hρd_fix
    rw [← idTensorMap_comp, idTensorMap_apply, LinearMap.comp_apply] at hfix
    exact hfix
  have hfixT : ∀ T, quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T = ρ₀ := by
    intro T
    induction T with
    | zero => rfl
    | succ T ih => simp only [quditStorageState, ih, hstep]
  have hdec0 : idTensorMap Dec ρ₀ = eprMat := by
    rw [← hρd_dec]
    ext ⟨a, r⟩ ⟨b, s⟩
    have hblk1 : equivReindexMap e (bipartiteBlock ρ₀ a b) = bipartiteBlock ρd a b := by
      ext u v; simp [equivReindexMap, ρ₀, eProd, e]
    simp only [idTensorMap_apply, Dec, LinearMap.comp_apply, hblk1]
  have hfid_epr : (star eprVec ⬝ᵥ (eprMat *ᵥ eprVec)).re = 1 := by
    have hmul : eprMat *ᵥ eprVec = eprVec := by
      ext i
      rw [eprMat, Matrix.mulVec, dotProduct]
      calc ∑ j : Fin 2 × Fin 2, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
          = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by simp [Matrix.vecMulVec_apply, mul_assoc]
        _ = eprVec i := by rw [eprVec_norm, mul_one]
    rw [hmul, eprVec_norm, Complex.one_re]
  have hρ₀_ptr : partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← hρd_ptr]
    ext a b
    simp only [partialTraceRight_apply, ρ₀, Matrix.submatrix_apply, eProd, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map]
    exact Equiv.sum_comp e (fun i => ρd (a, i) (b, i))
  refine ⟨ρ₀, W, Dec, hρd_psd.submatrix eProd,
    by rw [Matrix.trace_submatrix_equiv, hρd_tr], hρ₀_ptr, hW_unitary, hDec_cptp, fun T => ?_⟩
  rw [hfixT T, hdec0, hfid_epr, coherentInfo_eprMat]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Theorem `thm:qudit`(a)** of `docs/new-results/bgh-dephasing.tex`: if the multiplicative domain
`multDomain N hN hN1` of a unital CPTP qudit channel `N` is non-abelian, then one qubit can be
stored forever on `n = 1` qudit with exact entanglement fidelity `1` and coherent information
`log 2`. -/
theorem qudit_indefinite_storage_of_nonabelian
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1)
    (hnonab : ∃ X ∈ multDomain N hN hN1, ∃ Y ∈ multDomain N hN hN1, X * Y ≠ Y * X) :
    ∃ (ρ₀ : Matrix (Fin 2 × Fin (d ^ 1)) (Fin 2 × Fin (d ^ 1)) ℂ)
      (W : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ)
      (Dec : Matrix (Fin (d ^ 1)) (Fin (d ^ 1)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      Wᴴ * W = 1 ∧ IsKrausCPTP Dec ∧
      ∀ T : ℕ,
        quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T = ρ₀ ∧
        idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T) = eprMat ∧
        (star eprVec ⬝ᵥ
          (idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T) *ᵥ eprVec)).re
          = 1 ∧
        coherentInfo (idTensorMap Dec (quditStorageState d N (fun _ => singleKrausMap W) ρ₀ T)) =
          Real.log 2 :=
  qudit_indefinite_storage_of_nonabelian_subalgebra hN (multDomain N hN hN1)
    (fun _ hX _ _ => multDomain_mul hN hN1 hX) hnonab

end NonAbelianMultDomain

/-! ### Part (b): Dephasing-dominated unital qudit channels give `O(n log d / q)` storage -/

section QuditDephasing

/-- Complete computational-basis dephasing on a `d`-dimensional qudit. -/
noncomputable def qDeph (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  schur fun a b => if a = b then 1 else 0

/-- Complete dephasing of a `d`-dimensional qudit in the orthonormal basis given by the columns of
a unitary `V`: `E_ℬ(X) = V qDeph(Vᴴ X V) Vᴴ`. -/
noncomputable def dephBasis (d : ℕ) (V : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  singleKrausMap V ∘ₗ qDeph d ∘ₗ singleKrausMap Vᴴ

/-- Complete computational-basis dephasing on `n` qudits of dimension `d`. -/
noncomputable def dephND (d n : ℕ) :
    Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ :=
  tensorPow d (qDeph d) n

theorem isKrausCPTP_qDeph (d : ℕ) : IsKrausCPTP (qDeph d) := by
  refine ⟨d, fun a => Matrix.single a a 1, fun X => ?_, ?_⟩
  · ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_single, star_one,
      Matrix.single_apply, qDeph, schur_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hki; simp [Ne.symm hki]
        · simp
      · intro k _ hki; simp [Ne.symm hki]
      · simp
    · intro a _ hai; simp [hai]
    · simp
  · ext i j
    simp only [Matrix.sum_apply, Matrix.conjTranspose_single, star_one, single_mul_single_same,
      one_mul, Matrix.single_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hai; simp [hai]
      · simp
    · rw [ite_eq_right hij]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases hai : a = i
      · subst hai; simp [hij]
      · simp [hai]

theorem qDeph_one (d : ℕ) : qDeph d 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [qDeph, Matrix.one_apply, h]

theorem isKrausCPTP_dephBasis {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) :
    IsKrausCPTP (dephBasis d V) := by
  have hVVH : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hVH : (Vᴴ)ᴴ * Vᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  exact isKrausCPTP_comp (isKrausCPTP_comp (singleKrausMap_isKrausCPTP Vᴴ hVH)
    (isKrausCPTP_qDeph d)) (singleKrausMap_isKrausCPTP V hV)

theorem dephBasis_one {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : Vᴴ * V = 1) :
    dephBasis d V 1 = 1 := by
  have hVVH : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  simp only [dephBasis, LinearMap.comp_apply, singleKrausMap_apply,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_one, hV, qDeph_one, hVVH]

theorem isKrausCPTP_dephND (d n : ℕ) : IsKrausCPTP (dephND d n) :=
  isKrausCPTP_tensorPow (isKrausCPTP_qDeph d) n

theorem dephND_one (d n : ℕ) : dephND d n 1 = 1 :=
  tensorPow_one_mat (qDeph_one d) n

theorem dephND_eq_schur (d : ℕ) :
    ∀ n, dephND d n = schur (fun x y : Fin (d ^ n) => if x = y then 1 else 0)
  | 0 => by
    apply LinearMap.ext; intro X; ext x y
    have hx : x.val < 1 := by simpa only [pow_zero] using x.isLt
    have hy : y.val < 1 := by simpa only [pow_zero] using y.isLt
    have hxy : x = y := Fin.ext (by omega)
    rw [dephND, tensorPow_zero, hxy, schur_apply, ite_eq_left rfl, one_mul]
  | n + 1 => by
    apply LinearMap.ext; intro X; ext x y
    change tensorPow d (qDeph d) (n + 1) X x y = _
    rw [tensorPow_succ]
    change (idTensorMap (dephND d n) (tensorMapId (qDeph d)
      (X.submatrix (regEquiv d n) (regEquiv d n)))).submatrix
      (regEquiv d n).symm (regEquiv d n).symm x y = _
    rw [dephND_eq_schur d n, idTensorMap_schur, qDeph, tensorMapId_schur, schur_schur,
      Matrix.submatrix_apply, schur_apply, schur_apply, Matrix.submatrix_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : (regEquiv d n).symm x ≠ (regEquiv d n).symm y := fun h =>
        hxy ((regEquiv d n).symm.injective h)
      rw [ite_eq_right hxy]
      by_cases h2 : ((regEquiv d n).symm x).2 = ((regEquiv d n).symm y).2
      · have h1 : ((regEquiv d n).symm x).1 ≠ ((regEquiv d n).symm y).1 := fun h1 =>
          hne (Prod.ext h1 h2)
        simp [h1]
      · simp [h2]

/-- Stinespring copy isometry for complete dephasing of a `d`-dimensional qudit. -/
def copyVQ (d : ℕ) (β : Type*) [DecidableEq β] :
    Matrix (Fin d × (Fin d × β)) (Fin d × β) ℂ :=
  fun p q => if p.1 = p.2.1 ∧ p.2 = q then 1 else 0

theorem copyVQ_isometry {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β] :
    (copyVQ d β)ᴴ * copyVQ d β = 1 := by
  ext q q'
  simp only [Matrix.mul_apply, conjTranspose_apply, copyVQ, Matrix.one_apply]
  rw [Fintype.sum_eq_single (q.1, q)]
  · by_cases h : q = q' <;> simp [h]
  · rintro ⟨f, r⟩ hp
    by_cases h1 : f = r.1
    · by_cases h2 : r = q
      · subst h1 h2; exact absurd rfl hp
      · simp [h2]
    · simp [h1]

theorem copyVQ_conj_apply {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin d × β) (Fin d × β) ℂ) (p p' : Fin d × (Fin d × β)) :
    (copyVQ d β * X * (copyVQ d β)ᴴ) p p' =
      if p.1 = p.2.1 ∧ p'.1 = p'.2.1 then X p.2 p'.2 else 0 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, copyVQ]
  rw [Finset.sum_eq_single p'.2]
  · rw [Finset.sum_eq_single p.2]
    · by_cases h1 : p.1 = p.2.1 <;> by_cases h2 : p'.1 = p'.2.1 <;> simp [h1, h2]
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  · intro q _ hq; simp [Ne.symm hq]
  · simp

theorem partialTraceLeft_copyVQ {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin d × β) (Fin d × β) ℂ) :
    partialTraceLeft (copyVQ d β * X * (copyVQ d β)ᴴ) = tensorMapId (qDeph d) X := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [partialTraceLeft_apply, copyVQ_conj_apply, tensorMapId_apply, qDeph, schur_apply,
    bipartiteSlice_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = a' <;> simp [h]
  · intro f _ hf; simp [hf]
  · simp

theorem idTensorMap_copyVQ {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ} (X : Matrix (Fin d × β) (Fin d × β) ℂ) :
    idTensorMap (idTensorMapLM (δ := Fin d) T) (copyVQ d β * X * (copyVQ d β)ᴴ) =
      copyVQ d β * idTensorMap T X * (copyVQ d β)ᴴ := by
  ext ⟨f, a, b⟩ ⟨f', a', b'⟩
  rw [copyVQ_conj_apply]
  simp only [idTensorMap_apply, idTensorMapLM_apply]
  by_cases h : f = a ∧ f' = a'
  · have hb : bipartiteBlock (bipartiteBlock (copyVQ d β * X * (copyVQ d β)ᴴ) f f') a a' =
        bipartiteBlock X a a' := by
      ext u v; simp [copyVQ_conj_apply, h]
    rw [hb, ite_eq_left h]
  · have hb : bipartiteBlock (bipartiteBlock (copyVQ d β * X * (copyVQ d β)ᴴ) f f') a a' = 0 := by
      ext u v; simp only [bipartiteBlock_apply, copyVQ_conj_apply]; simp [h]
    rw [hb, ite_eq_right h, map_zero]; rfl

theorem stateEntropy_copyVQ {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {X : Matrix (Fin d × β) (Fin d × β) ℂ} (hX : X.IsHermitian) :
    stateEntropy (copyVQ d β * X * (copyVQ d β)ᴴ) = stateEntropy X := by
  have h := vonNeumannEntropy_singleKraus_isometry (copyVQ d β) copyVQ_isometry X hX
  rw [stateEntropy_eq hX, ← h, stateEntropy_eq (isHermitian_mul_mul_conjTranspose _ hX)]
  rfl

/-- **Qudit dephasing-gain data processing** (Lemma `lem:gain` of `bgh-dephasing.tex` for a
`d`-dimensional qudit): for any CPTP channel `T` on `β`,
`S(E_0 (id ⊗ T) σ) - S((id ⊗ T) σ) ≤ S(E_0 σ) - S(σ)`. -/
theorem gain_mono_qudit {d : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    {T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ} (hT : IsKrausCPTP T)
    {σ : Matrix (Fin d × β) (Fin d × β) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    stateEntropy (tensorMapId (qDeph d) (idTensorMap T σ)) - stateEntropy (idTensorMap T σ) ≤
      stateEntropy (tensorMapId (qDeph d) σ) - stateEntropy σ := by
  have hT2 : IsKrausCPTP (idTensorMapLM (δ := Fin d) T) := idTensorMapLM_isKrausCPTP hT
  have hω : (copyVQ d β * σ * (copyVQ d β)ᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same _
  have hω1 : (copyVQ d β * σ * (copyVQ d β)ᴴ).trace = 1 := by
    rw [trace_mul_cycle, copyVQ_isometry, one_mul, hσ1]
  have hTσ : (idTensorMap T σ).IsHermitian :=
    ((idTensorMapLM_isKrausCPTP (δ := Fin d) hT).map_posSemidef hσ).isHermitian
  have h := condEntropy_le_idTensorMap_gen hT2 hω hω1
  rw [idTensorMap_copyVQ] at h
  simp only [condEntropy, partialTraceLeft_copyVQ, stateEntropy_copyVQ hσ.isHermitian,
    stateEntropy_copyVQ hTσ] at h
  linarith

/-- Reindexing `Fin d × (γ × Fin (d ^ n)) ≃ γ × Fin (d ^ (n + 1))` splitting off the first qudit. -/
def splitEquivQ (d : ℕ) (γ : Type*) (n : ℕ) :
    Fin d × (γ × Fin (d ^ n)) ≃ γ × Fin (d ^ (n + 1)) where
  toFun p := (p.2.1, regEquiv d n (p.1, p.2.2))
  invFun q := (((regEquiv d n).symm q.2).1, (q.1, ((regEquiv d n).symm q.2).2))
  left_inv p := by simp
  right_inv q := by simp

private theorem idTensorMap_tensorPow_succ_split {d : ℕ} {γ : Type*} [Finite γ]
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (ρ : Matrix (γ × Fin (d ^ (n + 1))) (γ × Fin (d ^ (n + 1))) ℂ) :
    (idTensorMap (tensorPow d N (n + 1)) ρ).submatrix (splitEquivQ d γ n) (splitEquivQ d γ n) =
      tensorMapId N (idTensorMap (idTensorMapLM (δ := γ) (tensorPow d N n))
        (ρ.submatrix (splitEquivQ d γ n) (splitEquivQ d γ n))) := by
  classical
  have := Fintype.ofFinite γ
  rw [tensorMapId_idTensorMap_comm]
  ext ⟨a, g₁, u⟩ ⟨b, g₂, v⟩
  set B : Matrix (Fin d × Fin (d ^ n)) (Fin d × Fin (d ^ n)) ℂ :=
    (bipartiteBlock ρ g₁ g₂).submatrix (regEquiv d n) (regEquiv d n)
  have hblk : bipartiteBlock (bipartiteBlock
      (tensorMapId N (ρ.submatrix (splitEquivQ d γ n) (splitEquivQ d γ n))) a b) g₁ g₂ =
      bipartiteBlock (tensorMapId N B) a b := by
    ext u' v'
    have hsl : bipartiteSlice (ρ.submatrix (splitEquivQ d γ n) (splitEquivQ d γ n))
        (g₁, u') (g₂, v') = bipartiteSlice B u' v' := by ext i j; rfl
    simp only [bipartiteBlock_apply, tensorMapId_apply, hsl]
  change (tensorPow d N (n + 1) (bipartiteBlock ρ g₁ g₂))
      (regEquiv d n (a, u)) (regEquiv d n (b, v)) =
    tensorPow d N n (bipartiteBlock (bipartiteBlock
      (tensorMapId N (ρ.submatrix (splitEquivQ d γ n) (splitEquivQ d γ n))) a b) g₁ g₂) u v
  rw [tensorPow_succ, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hblk]
  rfl

/-- **Qudit dephasing-dominated entropy production** (key inequality of Theorem `thm:qudit`(b) in
the computational basis): if `N = q (Ad_W ∘ qDeph d) + (1 - q) Ψ` with `W` unitary and `Ψ` unital
CPTP (`0 ≤ q ≤ 1`), then for every state `ρ` on `γ × Fin (d ^ n)`,
`(1 - q) S(ρ) + q S((id ⊗ E) ρ) ≤ S((id ⊗ N^{⊗ n}) ρ)`. -/
theorem entropy_tensorPow_quditDom_ge {d : ℕ}
    {N Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    {W : Matrix (Fin d) (Fin d) ℂ} (hW : Wᴴ * W = 1)
    (hΨ : IsKrausCPTP Ψ) (hΨ1 : Ψ 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_eq : N = (q : ℂ) • (singleKrausMap W ∘ₗ qDeph d) + (((1 - q : ℝ) : ℂ) • Ψ)) :
    ∀ (n : ℕ) (γ : Type) [Fintype γ] [DecidableEq γ]
      (ρ : Matrix (γ × Fin (d ^ n)) (γ × Fin (d ^ n)) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      (1 - q) * stateEntropy ρ + q * stateEntropy (idTensorMap (dephND d n) ρ) ≤
        stateEntropy (idTensorMap (tensorPow d N n) ρ) := by
  have hN_cptp : IsKrausCPTP N := by
    have h1 : IsKrausCPTP (singleKrausMap W ∘ₗ qDeph d) :=
      isKrausCPTP_comp (isKrausCPTP_qDeph d) (singleKrausMap_isKrausCPTP W hW)
    refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ fun X => ?_
    · rw [hN_eq]
      exact (h1.isKrausCP.nonneg_smul hq0).add (hΨ.isKrausCP.nonneg_smul (by linarith))
    · rw [hN_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        trace_add, trace_smul, trace_smul, h1.trace_map, hΨ.trace_map, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  intro n
  induction n with
  | zero =>
    intro γ _ _ ρ _ _
    have h1 : idTensorMap (tensorPow d N 0) ρ = ρ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
    have h2 : idTensorMap (dephND d 0) ρ = ρ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
    rw [h1, h2]; linarith
  | succ n ih =>
    intro γ _ _ ρ hρ hρ1
    set e := splitEquivQ d γ n
    set σ := ρ.submatrix e e with hσdef
    have hσ : σ.PosSemidef := hρ.submatrix e
    have hσ1 : σ.trace = 1 := by rw [hσdef, Matrix.trace_submatrix_equiv, hρ1]
    set Nr : Matrix (Fin d × (γ × Fin (d ^ n))) (Fin d × (γ × Fin (d ^ n))) ℂ →ₗ[ℂ] _ :=
      idTensorMapLM (δ := Fin d) (idTensorMapLM (δ := γ) (tensorPow d N n)) with hNr
    set Er : Matrix (Fin d × (γ × Fin (d ^ n))) (Fin d × (γ × Fin (d ^ n))) ℂ →ₗ[ℂ] _ :=
      idTensorMapLM (δ := Fin d) (idTensorMapLM (δ := γ) (dephND d n)) with hEr
    have hNr_cptp : IsKrausCPTP Nr :=
      idTensorMapLM_isKrausCPTP (idTensorMapLM_isKrausCPTP (isKrausCPTP_tensorPow hN_cptp n))
    have hEr_inner : IsKrausCPTP (idTensorMapLM (δ := γ) (dephND d n)) :=
      idTensorMapLM_isKrausCPTP (isKrausCPTP_dephND d n)
    have hE0_cptp : IsKrausCPTP (tensorMapIdLM (δ := γ × Fin (d ^ n)) (qDeph d)) :=
      tensorMapIdLM_isKrausCPTP (isKrausCPTP_qDeph d)
    have hΨ0_cptp : IsKrausCPTP (tensorMapIdLM (δ := γ × Fin (d ^ n)) Ψ) :=
      tensorMapIdLM_isKrausCPTP hΨ
    have hW0_cptp : IsKrausCPTP (tensorMapIdLM (δ := γ × Fin (d ^ n)) (singleKrausMap W)) :=
      tensorMapIdLM_isKrausCPTP (singleKrausMap_isKrausCPTP W hW)
    set τ := Nr σ with hτdef
    have hτ : τ.PosSemidef := hNr_cptp.map_posSemidef hσ
    have hτ1 : τ.trace = 1 := by rw [hτdef, hNr_cptp.trace_map, hσ1]
    have hΨτ : (tensorMapId Ψ τ).PosSemidef := hΨ0_cptp.map_posSemidef hτ
    have hΨτ1 : (tensorMapId Ψ τ).trace = 1 := by
      change (tensorMapIdLM Ψ τ).trace = 1; rw [hΨ0_cptp.trace_map, hτ1]
    have hE0τ : (tensorMapId (qDeph d) τ).PosSemidef := hE0_cptp.map_posSemidef hτ
    have hE0τ1 : (tensorMapId (qDeph d) τ).trace = 1 := by
      change (tensorMapIdLM (qDeph d) τ).trace = 1; rw [hE0_cptp.trace_map, hτ1]
    have hWE0τ : (tensorMapId (singleKrausMap W) (tensorMapId (qDeph d) τ)).PosSemidef :=
      hW0_cptp.map_posSemidef hE0τ
    have hWE0τ1 : (tensorMapId (singleKrausMap W) (tensorMapId (qDeph d) τ)).trace = 1 := by
      change (tensorMapIdLM (singleKrausMap W) _).trace = 1; rw [hW0_cptp.trace_map, hE0τ1]
    -- (1) Convex decomposition on site 0: concavity + unitality of Ψ + unitary invariance of W
    have hmix : tensorMapId N τ =
        (1 - q) • tensorMapId Ψ τ +
          q • tensorMapId (singleKrausMap W) (tensorMapId (qDeph d) τ) := by
      ext ⟨a, p⟩ ⟨b, p'⟩
      rw [tensorMapId_apply, hN_eq, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, add_comm]
      have hsl : bipartiteSlice (tensorMapId (qDeph d) τ) p p' =
          qDeph d (bipartiteSlice τ p p') := by ext u v; rfl
      simp only [Matrix.add_apply, Matrix.smul_apply, tensorMapId_apply, hsl, Complex.real_smul,
        smul_eq_mul]
    have hconc := stateEntropy_mixture_ge hq0 hq1 hΨτ hWE0τ hΨτ1 hWE0τ1
    rw [← hmix] at hconc
    have hunital : stateEntropy τ ≤ stateEntropy (tensorMapId Ψ τ) :=
      stateEntropy_le_of_unital hΨ0_cptp (tensorMapId_one hΨ1) hτ
    have hW_inv : stateEntropy (tensorMapId (singleKrausMap W) (tensorMapId (qDeph d) τ)) =
        stateEntropy (tensorMapId (qDeph d) τ) := by
      rw [tensorMapId_singleKrausMap]
      refine stateEntropy_unitary_conj ?_ hE0τ.isHermitian
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hW, Matrix.one_mul, Matrix.one_kronecker_one]
    have hcomm1 : tensorMapId (qDeph d) τ = Nr (tensorMapId (qDeph d) σ) :=
      tensorMapId_idTensorMap_comm (qDeph d) _ σ
    -- (2) Induction hypothesis on remaining n sites for BOTH σ and E₀ σ
    let a := Equiv.prodAssoc (Fin d) γ (Fin (d ^ n))
    have hIH_helper : ∀ (ω : Matrix (Fin d × (γ × Fin (d ^ n))) _ ℂ),
        ω.PosSemidef → ω.trace = 1 →
        (1 - q) * stateEntropy ω + q * stateEntropy (Er ω) ≤ stateEntropy (Nr ω) := by
      intro ω hω hω1
      have hω' := ih (Fin d × γ) (ω.submatrix a a) (hω.submatrix a)
        (by rw [Matrix.trace_submatrix_equiv, hω1])
      have hmap : ∀ (M : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] _),
          idTensorMap M (ω.submatrix a a) =
            (idTensorMapLM (δ := Fin d) (idTensorMapLM (δ := γ) M) ω).submatrix a a := by
        intro M; ext ⟨⟨i, g⟩, u⟩ ⟨⟨j, g'⟩, v⟩; rfl
      have hNrωH : (Nr ω).IsHermitian := (hNr_cptp.map_posSemidef hω).isHermitian
      have hErωH : (Er ω).IsHermitian :=
        ((idTensorMapLM_isKrausCPTP hEr_inner).map_posSemidef hω).isHermitian
      rw [hmap (tensorPow d N n), hmap (dephND d n), ← hNr, ← hEr,
        stateEntropy_submatrix_equiv a hω.isHermitian,
        stateEntropy_submatrix_equiv a hNrωH,
        stateEntropy_submatrix_equiv a hErωH] at hω'
      exact hω'
    have hIH1 := hIH_helper σ hσ hσ1
    have hE0σ : (tensorMapId (qDeph d) σ).PosSemidef := hE0_cptp.map_posSemidef hσ
    have hE0σ1 : (tensorMapId (qDeph d) σ).trace = 1 := by
      change (tensorMapIdLM (qDeph d) σ).trace = 1; rw [hE0_cptp.trace_map, hσ1]
    have hIH2 := hIH_helper (tensorMapId (qDeph d) σ) hE0σ hE0σ1
    -- (3) Dephasing-gain data processing on site 0 against Er on the remaining sites
    have hgain := gain_mono_qudit hEr_inner hσ hσ1
    change stateEntropy (tensorMapId (qDeph d) (Er σ)) - stateEntropy (Er σ) ≤
      stateEntropy (tensorMapId (qDeph d) σ) - stateEntropy σ at hgain
    have hcomm2 : Er (tensorMapId (qDeph d) σ) = tensorMapId (qDeph d) (Er σ) := by
      change idTensorMap (idTensorMapLM (δ := γ) (dephND d n)) (tensorMapId (qDeph d) σ) =
        tensorMapId (qDeph d) (idTensorMap (idTensorMapLM (δ := γ) (dephND d n)) σ)
      exact (tensorMapId_idTensorMap_comm (qDeph d) _ σ).symm
    -- (4) Translate back to ρ
    have hfinalH : (idTensorMap (tensorPow d N (n + 1)) ρ).IsHermitian :=
      ((idTensorMapLM_isKrausCPTP
        (isKrausCPTP_tensorPow hN_cptp (n + 1))).map_posSemidef hρ).isHermitian
    have hdephH : (idTensorMap (dephND d (n + 1)) ρ).IsHermitian :=
      ((idTensorMapLM_isKrausCPTP (isKrausCPTP_dephND d (n + 1))).map_posSemidef hρ).isHermitian
    have hLHS_N : stateEntropy (idTensorMap (tensorPow d N (n + 1)) ρ) =
        stateEntropy (tensorMapId N τ) := by
      rw [← stateEntropy_submatrix_equiv e hfinalH, idTensorMap_tensorPow_succ_split]; rfl
    have hLHS_E : stateEntropy (idTensorMap (dephND d (n + 1)) ρ) =
        stateEntropy (tensorMapId (qDeph d) (Er σ)) := by
      rw [← stateEntropy_submatrix_equiv e hdephH, dephND, idTensorMap_tensorPow_succ_split]; rfl
    have hρσ : stateEntropy ρ = stateEntropy σ :=
      (stateEntropy_submatrix_equiv e hρ.isHermitian).symm
    rw [hLHS_N, hLHS_E, hρσ]
    rw [hW_inv, hcomm1] at hconc
    rw [hcomm2] at hIH2
    have hq1q : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
    nlinarith [hconc, hunital, hIH1, hIH2, hgain]

/-- Complete computational-basis dephasing of `n` qudits satisfies `S(C)_ρ ≤ S(RC)_{E ρ}`
(Lemma `lem:cq` of `bgh-dephasing.tex` for `d`-dimensional qudits). -/
theorem stateEntropy_partialTraceLeft_le_dephND {d : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    {n : ℕ} {ρ : Matrix (γ × Fin (d ^ n)) (γ × Fin (d ^ n)) ℂ}
    (hρ : ρ.PosSemidef) (_hρ1 : ρ.trace = 1) :
    stateEntropy (partialTraceLeft ρ) ≤ stateEntropy (idTensorMap (dephND d n) ρ) := by
  set σ := partialTraceLeft ρ with hσdef
  have hσ : σ.PosSemidef := hρ.partialTraceLeft
  have hi : stateEntropy σ ≤ stateEntropy (dephND d n σ) :=
    stateEntropy_le_of_unital (isKrausCPTP_dephND d n) (dephND_one d n) hσ
  have hdiagσ : dephND d n σ = Matrix.diagonal fun x => ((σ x x).re : ℂ) := by
    rw [dephND_eq_schur]
    ext x y
    simp only [schur_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      have him : (σ x x).im = 0 := Complex.conj_eq_iff_im.mp (hσ.isHermitian.apply x x)
      simp [Complex.ext_iff, him]
    · simp
  have hdH : (Matrix.diagonal fun x => ((σ x x).re : ℂ)).IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro x; exact Complex.conj_ofReal _
  rw [hdiagσ, stateEntropy_eq hdH, vonNeumannEntropy_diagonal] at hi
  let M : Fin (d ^ n) → Matrix γ γ ℂ := fun x => ρ.submatrix (fun r => (r, x)) (fun r => (r, x))
  have hMpsd : ∀ x, (M x).PosSemidef := fun x => hρ.submatrix _
  have hblock : idTensorMap (dephND d n) ρ = blockDiagonal M := by
    rw [dephND_eq_schur, idTensorMap_schur]
    ext ⟨r, x⟩ ⟨r', x'⟩
    simp only [schur_apply, blockDiagonal_apply, M, submatrix_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hBH : (blockDiagonal M).IsHermitian := by
    rw [← hblock]
    exact ((idTensorMapLM_isKrausCPTP (isKrausCPTP_dephND d n)).map_posSemidef hρ).isHermitian
  have hS : stateEntropy (idTensorMap (dephND d n) ρ) = ∑ x, stateEntropy (M x) := by
    rw [hblock, stateEntropy_eq hBH,
      vonNeumannEntropy_blockDiagonal M (fun x => (hMpsd x).isHermitian) hBH]
    exact Finset.sum_congr rfl fun x _ => (stateEntropy_eq (hMpsd x).isHermitian).symm
  have hdiag : ∀ x, (σ x x).re = (M x).trace.re := fun x => by
    simp [hσdef, partialTraceLeft_apply, M, Matrix.trace]
  rw [hS]
  refine hi.trans (Finset.sum_le_sum fun x _ => ?_)
  rw [hdiag]
  exact negMulLog_trace_le_stateEntropy (hMpsd x)

/-- Per-step entropy production against coherent information for any dephasing-dominated unital
qudit channel `N = q (Ad_W ∘ E_ℬ) + (1 - q) Ψ` in an arbitrary orthonormal basis `V`:
`S(ρ) + q I_c(R ⟩ C)_ρ ≤ S((id ⊗ N^{⊗ n}) ρ)`. -/
theorem stateEntropy_add_coherentInfo_le_qudit {d : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    {N Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    {W V : Matrix (Fin d) (Fin d) ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    (hΨ : IsKrausCPTP Ψ) (hΨ1 : Ψ 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_eq : N = (q : ℂ) • (singleKrausMap W ∘ₗ dephBasis d V) + (((1 - q : ℝ) : ℂ) • Ψ))
    {n : ℕ} {ρ : Matrix (γ × Fin (d ^ n)) (γ × Fin (d ^ n)) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    stateEntropy ρ + q * coherentInfo ρ ≤ stateEntropy (idTensorMap (tensorPow d N n) ρ) := by
  have hVVH : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hVH : (Vᴴ)ᴴ * Vᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  let N' : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    singleKrausMap Vᴴ ∘ₗ N ∘ₗ singleKrausMap V
  let W' : Matrix (Fin d) (Fin d) ℂ := Vᴴ * W * V
  let Ψ' : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
    singleKrausMap Vᴴ ∘ₗ Ψ ∘ₗ singleKrausMap V
  have hW' : W'ᴴ * W' = 1 := by
    simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hVVH, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, hW,
      Matrix.one_mul, hV]
  have hΨ' : IsKrausCPTP Ψ' :=
    isKrausCPTP_comp (isKrausCPTP_comp (singleKrausMap_isKrausCPTP V hV) hΨ)
      (singleKrausMap_isKrausCPTP Vᴴ hVH)
  have hΨ'1 : Ψ' 1 = 1 := by
    simp only [Ψ', LinearMap.comp_apply, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_one, hVVH, hΨ1, hV]
  have hN'_eq : N' = (q : ℂ) • (singleKrausMap W' ∘ₗ qDeph d) + (((1 - q : ℝ) : ℂ) • Ψ') := by
    apply LinearMap.ext; intro X
    simp only [N', Ψ', LinearMap.comp_apply, hN_eq, LinearMap.add_apply, LinearMap.smul_apply,
      map_add, map_smul, dephBasis, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
    have hVXV : Vᴴ * (V * X * Vᴴ) * V = X := by
      calc Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV, Matrix.one_mul, Matrix.mul_one]
    have hterm : Vᴴ * (W * (V * qDeph d (Vᴴ * (V * X * Vᴴ) * V) * Vᴴ) * Wᴴ) * V =
        W' * qDeph d X * W'ᴴ := by
      rw [hVXV]
      simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hterm]
  have hN_conj : N = singleKrausMap V ∘ₗ N' ∘ₗ singleKrausMap Vᴴ := by
    apply LinearMap.ext; intro X
    simp only [N', LinearMap.comp_apply, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
    have h1 : V * (Vᴴ * X * V) * Vᴴ = X := by
      calc V * (Vᴴ * X * V) * Vᴴ = (V * Vᴴ) * X * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hVVH, Matrix.one_mul, Matrix.mul_one]
    have h2 : V * (Vᴴ * N X * V) * Vᴴ = N X := by
      calc V * (Vᴴ * N X * V) * Vᴴ = (V * Vᴴ) * N X * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
        _ = N X := by rw [hVVH, Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2]
  have hPow : tensorPow d N n =
      singleKrausMap (kronPow V n) ∘ₗ tensorPow d N' n ∘ₗ singleKrausMap (kronPow V n)ᴴ := by
    rw [hN_conj, tensorPow_comp, tensorPow_comp, tensorPow_singleKrausMap,
      tensorPow_singleKrausMap, kronPow_conjTranspose]
  set U := kronPow V n
  have hU : Uᴴ * U = 1 := kronPow_unitary hV n
  have hUH : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU
  set ρ' := idTensorMap (singleKrausMap Uᴴ) ρ
  have hρ' : ρ'.PosSemidef :=
    (idTensorMapLM_isKrausCPTP (singleKrausMap_isKrausCPTP Uᴴ hUH)).map_posSemidef hρ
  have hρ'1 : ρ'.trace = 1 := by
    change (idTensorMapLM (singleKrausMap Uᴴ) ρ).trace = 1
    rw [(idTensorMapLM_isKrausCPTP (singleKrausMap_isKrausCPTP Uᴴ hUH)).trace_map, hρ1]
  have hSρ' : stateEntropy ρ' = stateEntropy ρ :=
    stateEntropy_idTensorMap_unitary hUH hρ.isHermitian
  have hIρ' : coherentInfo ρ' = coherentInfo ρ := by
    have hpt : partialTraceLeft ρ' = Uᴴ * partialTraceLeft ρ * U := by
      ext i j
      have h1 : partialTraceLeft (idTensorMap (singleKrausMap Uᴴ) ρ) =
          singleKrausMap Uᴴ (partialTraceLeft ρ) := by
        have hsum : partialTraceLeft ρ = ∑ k : γ, bipartiteBlock ρ k k := by
          ext u v; simp [Matrix.sum_apply, bipartiteBlock_apply, partialTraceLeft_apply]
        rw [hsum, map_sum]
        ext u v; simp [Matrix.sum_apply, partialTraceLeft_apply, idTensorMap_apply]
      rw [h1, singleKrausMap_apply, Matrix.conjTranspose_conjTranspose]
    rw [coherentInfo, coherentInfo, hpt, hSρ',
      show Uᴴ * partialTraceLeft ρ * U = Uᴴ * partialTraceLeft ρ * (Uᴴ)ᴴ by
        rw [Matrix.conjTranspose_conjTranspose],
      stateEntropy_unitary_conj hUH hρ.partialTraceLeft.isHermitian]
  have hN'_cptp : IsKrausCPTP N' := by
    have h1 : IsKrausCPTP (singleKrausMap W' ∘ₗ qDeph d) :=
      isKrausCPTP_comp (isKrausCPTP_qDeph d) (singleKrausMap_isKrausCPTP W' hW')
    refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ fun X => ?_
    · rw [hN'_eq]
      exact (h1.isKrausCP.nonneg_smul hq0).add (hΨ'.isKrausCP.nonneg_smul (by linarith))
    · rw [hN'_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        trace_add, trace_smul, trace_smul, h1.trace_map, hΨ'.trace_map, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  have hSN : stateEntropy (idTensorMap (tensorPow d N n) ρ) =
      stateEntropy (idTensorMap (tensorPow d N' n) ρ') := by
    rw [hPow, idTensorMap_comp, idTensorMap_comp]
    have hH : (idTensorMap (tensorPow d N' n) ρ').IsHermitian :=
      ((idTensorMapLM_isKrausCPTP
        (isKrausCPTP_tensorPow hN'_cptp n)).map_posSemidef hρ').isHermitian
    exact stateEntropy_idTensorMap_unitary hU hH
  have h1 := entropy_tensorPow_quditDom_ge hW' hΨ' hΨ'1 hq0 hq1 hN'_eq n γ ρ' hρ' hρ'1
  have h2 := stateEntropy_partialTraceLeft_le_dephND hρ' hρ'1
  have h3 := mul_le_mul_of_nonneg_left h2 hq0
  rw [hSN, ← hSρ', ← hIρ', coherentInfo]
  nlinarith

/-- **Theorem `thm:qudit`(b)** of `docs/new-results/bgh-dephasing.tex` (mixture form, arbitrary
unital operations `Φ t` between noise layers): if `N = q (Ad_W ∘ E_ℬ) + (1 - q) Ψ` (`W, V`
unitary, `Ψ` unital CPTP, `0 ≤ q ≤ 1`), then
`(1 + q * T) * I_c(R ⟩ Q) ≤ n * log d - S(ρ₀)`. -/
theorem qudit_storage_bound_dephasing {d r n : ℕ}
    {N Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    {W V : Matrix (Fin d) (Fin d) ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    (hΨ : IsKrausCPTP Ψ) (hΨ1 : Ψ 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_eq : N = (q : ℂ) • (singleKrausMap W ∘ₗ dephBasis d V) + (((1 - q : ℝ) : ℂ) • Ψ))
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + q * T) * coherentInfo (idTensorMap Dec (quditStorageState d N Φ ρ₀ T)) ≤
      n * Real.log d - stateEntropy ρ₀ := by
  have hN_cptp : IsKrausCPTP N := by
    have h1 : IsKrausCPTP (singleKrausMap W ∘ₗ dephBasis d V) :=
      isKrausCPTP_comp (isKrausCPTP_dephBasis hV) (singleKrausMap_isKrausCPTP W hW)
    refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ fun X => ?_
    · rw [hN_eq]
      exact (h1.isKrausCP.nonneg_smul hq0).add (hΨ.isKrausCP.nonneg_smul (by linarith))
    · rw [hN_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        trace_add, trace_smul, trace_smul, h1.trace_map, hΨ.trace_map, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  have hmid_state : ∀ t,
      (idTensorMap (Φ t) (quditStorageState d N Φ ρ₀ t)).PosSemidef ∧
        (idTensorMap (Φ t) (quditStorageState d N Φ ρ₀ t)).trace = 1 := fun t => by
    obtain ⟨h1, h2⟩ := quditStorageState_state hN_cptp hΦ hρ₀ hρ₀1 t
    have hV' := idTensorMapLM_isKrausCPTP (δ := Fin r) (hΦ t)
    exact ⟨hV'.map_posSemidef h1, by
      change (idTensorMapLM (Φ t) _).trace = 1; rw [hV'.trace_map, h2]⟩
  have hcoh_mono : ∀ t s,
      coherentInfo (quditStorageState d N Φ ρ₀ (t + 1 + s)) ≤
        coherentInfo (idTensorMap (Φ t) (quditStorageState d N Φ ρ₀ t)) := by
    intro t s
    induction s with
    | zero =>
      obtain ⟨h1, h2⟩ := hmid_state t
      exact coherentInfo_idTensorMap_le (isKrausCPTP_tensorPow hN_cptp n) h1 h2
    | succ s ih =>
      obtain ⟨h1, h2⟩ := hmid_state (t + 1 + s)
      obtain ⟨g1, g2⟩ := quditStorageState_state hN_cptp hΦ hρ₀ hρ₀1 (t + 1 + s)
      have a1 := coherentInfo_idTensorMap_le (isKrausCPTP_tensorPow hN_cptp n) h1 h2
      have a2 := coherentInfo_idTensorMap_le (hΦ (t + 1 + s)) g1 g2
      have heq : t + 1 + (s + 1) = (t + 1 + s) + 1 := by ring
      rw [heq]
      exact a1.trans (a2.trans ih)
  have hS_acc : ∀ t,
      stateEntropy ρ₀ + ∑ k ∈ Finset.range t,
          q * coherentInfo (idTensorMap (Φ k) (quditStorageState d N Φ ρ₀ k)) ≤
        stateEntropy (quditStorageState d N Φ ρ₀ t) := by
    intro t
    induction t with
    | zero => simp [quditStorageState]
    | succ t ih =>
      obtain ⟨h1, h2⟩ := hmid_state t
      obtain ⟨g1, _⟩ := quditStorageState_state hN_cptp hΦ hρ₀ hρ₀1 t
      have a := stateEntropy_add_coherentInfo_le_qudit hW hV hΨ hΨ1 hq0 hq1 hN_eq h1 h2
      have hu := stateEntropy_le_idTensorMap_unital (hΦ t) (hUnital t) g1
      rw [Finset.sum_range_succ]
      change _ ≤ stateEntropy (idTensorMap (tensorPow d N n)
        (idTensorMap (Φ t) (quditStorageState d N Φ ρ₀ t)))
      linarith
  obtain ⟨g1, g2⟩ := quditStorageState_state hN_cptp hΦ hρ₀ hρ₀1 T
  set I := coherentInfo (quditStorageState d N Φ ρ₀ T) with hI
  have hdec : coherentInfo (idTensorMap Dec (quditStorageState d N Φ ρ₀ T)) ≤ I :=
    coherentInfo_idTensorMap_le hDec g1 g2
  have hS := hS_acc T
  have hmid : ∀ t ∈ Finset.range T, q * I ≤
      q * coherentInfo (idTensorMap (Φ t) (quditStorageState d N Φ ρ₀ t)) := by
    intro t ht
    have htT : t + 1 + (T - t - 1) = T := by have := Finset.mem_range.mp ht; omega
    have h := hcoh_mono t (T - t - 1)
    rw [htT] at h
    exact mul_le_mul_of_nonneg_left h hq0
  have hsum := Finset.sum_le_sum hmid
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hlog := stateEntropy_le_mul_log (Fintype.card_fin _) g1.partialTraceLeft
    (by rw [trace_partialTraceLeft, g2])
  have hIdef : I = stateEntropy (partialTraceLeft (quditStorageState d N Φ ρ₀ T)) -
      stateEntropy (quditStorageState d N Φ ρ₀ T) := rfl
  have hpos : 0 ≤ 1 + q * (T : ℝ) := by positivity
  calc (1 + q * T) * coherentInfo (idTensorMap Dec (quditStorageState d N Φ ρ₀ T))
      ≤ (1 + q * T) * I := mul_le_mul_of_nonneg_left hdec hpos
    _ ≤ n * Real.log d - stateEntropy ρ₀ := by nlinarith

/-- **Theorem `thm:qudit`(b) (CP-domination form)** of `docs/new-results/bgh-dephasing.tex`:
if a unital CPTP qudit channel `N` satisfies `N ≥_{cp} q (Ad_W ∘ E_ℬ)` (`0 ≤ q ≤ 1`), then
`(1 + q * T) * I_c(R ⟩ Q) ≤ n * log d - S(ρ₀)` for arbitrary unital operations `Φ t` and any
CPTP decoder `Dec`. -/
theorem qudit_storage_bound_dephasing_cp {d r n : ℕ}
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1)
    {W V : Matrix (Fin d) (Fin d) ℂ} (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdom : IsKrausCP (N - (q : ℂ) • (singleKrausMap W ∘ₗ dephBasis d V)))
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec) :
    (1 + q * T) * coherentInfo (idTensorMap Dec (quditStorageState d N Φ ρ₀ T)) ≤
      n * Real.log d - stateEntropy ρ₀ := by
  have hM_cptp : IsKrausCPTP (singleKrausMap W ∘ₗ dephBasis d V) :=
    isKrausCPTP_comp (isKrausCPTP_dephBasis hV) (singleKrausMap_isKrausCPTP W hW)
  have hM1 : (singleKrausMap W ∘ₗ dephBasis d V) 1 = 1 := by
    rw [LinearMap.comp_apply, dephBasis_one hV, singleKrausMap_apply, Matrix.mul_one,
      mul_eq_one_comm.mp hW]
  obtain ⟨Ψ, hΨ, hΨ1, hN_eq⟩ := exists_unital_decomp_of_cp_dom hN hN1 hM_cptp hM1 hq0 hq1 hdom
  exact qudit_storage_bound_dephasing hW hV hΨ hΨ1 hq0 hq1 hN_eq hΦ hUnital hρ₀ hρ₀1 T hDec

end QuditDephasing

/-! ### Part (c): Depolarizing-dominated unital qudit channels give `O(log n / q)` storage -/

section QuditDepolarizing

/-- Single-site entropy contraction for a qudit channel `N = q Dep_d + (1 - q) Ψ` (`Ψ` unital
CPTP, `0 ≤ q ≤ 1`): `S(τ) + q (log d - S(A | B)_τ) ≤ S((N ⊗ id) τ)`. -/
theorem stateEntropy_tensorMapId_quditDep_ge {d : ℕ} [NeZero d]
    {β : Type*} [Fintype β] [DecidableEq β]
    {N Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΨ : IsKrausCPTP Ψ) (hΨ1 : Ψ 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_eq : N = (q : ℂ) • replaceMap d 1 + (((1 - q : ℝ) : ℂ) • Ψ))
    {τ : Matrix (Fin d × β) (Fin d × β) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1) :
    stateEntropy τ + q * (Real.log d - condEntropy τ) ≤ stateEntropy (tensorMapId N τ) := by
  have hΨ0 : IsKrausCPTP (tensorMapIdLM (δ := β) Ψ) := tensorMapIdLM_isKrausCPTP hΨ
  have hΨτ : (tensorMapId Ψ τ).PosSemidef := hΨ0.map_posSemidef hτ
  have hΨτ1 : (tensorMapId Ψ τ).trace = 1 := by
    change (tensorMapIdLM Ψ τ).trace = 1; rw [hΨ0.trace_map, hτ1]
  have hB : (partialTraceLeft τ).PosSemidef := hτ.partialTraceLeft
  have hB1 : (partialTraceLeft τ).trace = 1 := by rw [trace_partialTraceLeft, hτ1]
  have hdep_eq : tensorMapId (replaceMap d 1) τ = siteMixed d ⊗ₖ partialTraceLeft τ := by
    rw [tensorMapId_replaceMap]
    simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add, siteMixed, smul_kronecker]
    congr 1; push_cast; simp
  have hdep_psd : (siteMixed d ⊗ₖ partialTraceLeft τ).PosSemidef :=
    (posSemidef_siteMixed (d := d)).kronecker hB
  have hdep_tr : (siteMixed d ⊗ₖ partialTraceLeft τ).trace = 1 := by
    rw [Matrix.trace_kronecker, trace_siteMixed, hB1, mul_one]
  have hmix : tensorMapId N τ =
      (1 - q) • tensorMapId Ψ τ + q • (siteMixed d ⊗ₖ partialTraceLeft τ) := by
    rw [← hdep_eq]
    ext ⟨a, b⟩ ⟨a', b'⟩
    rw [tensorMapId_apply, hN_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, add_comm]
    simp only [Matrix.add_apply, Matrix.smul_apply, tensorMapId_apply, Complex.real_smul,
      smul_eq_mul]
  have hconc := stateEntropy_mixture_ge hq0 hq1 hΨτ hdep_psd hΨτ1 hdep_tr
  rw [← hmix] at hconc
  have hunital : stateEntropy τ ≤ stateEntropy (tensorMapId Ψ τ) :=
    stateEntropy_le_of_unital hΨ0 (tensorMapId_one hΨ1) hτ
  have hk := vonNeumannEntropy_kronecker (posSemidef_siteMixed (d := d)) hB
    (trace_siteMixed (d := d)) hB1
  rw [← stateEntropy_eq, ← stateEntropy_eq, ← stateEntropy_eq, stateEntropy_siteMixed] at hk
  rw [hk] at hconc
  rw [condEntropy]
  nlinarith

/-- Reindexing `Fin d × (Fin r × Fin (d ^ n)) ≃ Fin r × Fin (d ^ (n + 1))` peeling off the first
qudit while keeping the reference `Fin r` inside the conditioning system. -/
private def peelEquivQ (d r n : ℕ) :
    Fin d × (Fin r × Fin (d ^ n)) ≃ Fin r × Fin (d ^ (n + 1)) where
  toFun p := (p.2.1, regEquiv d n (p.1, p.2.2))
  invFun q := (((regEquiv d n).symm q.2).1, (q.1, ((regEquiv d n).symm q.2).2))
  left_inv p := by simp
  right_inv q := by simp

private theorem partialTraceLeft_idTensorMap_qudit {α β : Type*} [Fintype α]
    (T : Matrix β β ℂ →ₗ[ℂ] Matrix β β ℂ) (X : Matrix (α × β) (α × β) ℂ) :
    partialTraceLeft (idTensorMap T X) = T (partialTraceLeft X) := by
  have hsum : partialTraceLeft X = ∑ k : α, bipartiteBlock X k k := by
    ext i j; simp [Matrix.sum_apply, bipartiteBlock_apply, partialTraceLeft_apply]
  rw [hsum, map_sum]
  ext i j
  simp [Matrix.sum_apply, partialTraceLeft_apply, idTensorMap_apply]

private theorem partialTraceRight_partialTraceLeft_peelEquivQ (d r n : ℕ)
    (ρ : Matrix (Fin r × Fin (d ^ (n + 1))) (Fin r × Fin (d ^ (n + 1))) ℂ) :
    partialTraceRight (partialTraceLeft (ρ.submatrix (peelEquivQ d r n) (peelEquivQ d r n))) =
      partialTraceRight ρ := by
  ext r1 r2
  simp only [partialTraceRight_apply, partialTraceLeft_apply, submatrix_apply, peelEquivQ,
    Equiv.coe_fn_mk]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (regEquiv d n).sum_comp]

private theorem idTensorMap_tensorPow_succ_peelEquivQ (d r n : ℕ)
    (N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin r × Fin (d ^ (n + 1))) (Fin r × Fin (d ^ (n + 1))) ℂ) :
    (idTensorMap (tensorPow d N (n + 1)) ρ).submatrix (peelEquivQ d r n) (peelEquivQ d r n) =
      idTensorMap (idTensorMapLM (tensorPow d N n))
        (tensorMapId N (ρ.submatrix (peelEquivQ d r n) (peelEquivQ d r n))) := by
  ext ⟨a, r1, u⟩ ⟨b, r2, v⟩
  set B : Matrix (Fin d × Fin (d ^ n)) (Fin d × Fin (d ^ n)) ℂ :=
    (bipartiteBlock ρ r1 r2).submatrix (regEquiv d n) (regEquiv d n)
  have h3 : bipartiteBlock (bipartiteBlock
      (tensorMapId N (ρ.submatrix (peelEquivQ d r n) (peelEquivQ d r n))) a b) r1 r2 =
      bipartiteBlock (tensorMapId N B) a b := by
    ext u' v'
    have hslice : bipartiteSlice (ρ.submatrix (peelEquivQ d r n) (peelEquivQ d r n))
        (r1, u') (r2, v') = bipartiteSlice B u' v' := by ext i j; rfl
    simp only [bipartiteBlock_apply, tensorMapId_apply, hslice]
  have hLHS : ((idTensorMap (tensorPow d N (n + 1)) ρ).submatrix
      (peelEquivQ d r n) (peelEquivQ d r n)) (a, (r1, u)) (b, (r2, v)) =
      tensorPow d N n (bipartiteBlock (tensorMapId N B) a b) u v := by
    simp only [submatrix_apply, peelEquivQ, Equiv.coe_fn_mk, idTensorMap_apply, tensorPow_succ,
      Equiv.symm_apply_apply]
    rfl
  have hRHS : (idTensorMap (idTensorMapLM (tensorPow d N n))
      (tensorMapId N (ρ.submatrix (peelEquivQ d r n) (peelEquivQ d r n))))
      (a, (r1, u)) (b, (r2, v)) =
      tensorPow d N n (bipartiteBlock (bipartiteBlock
        (tensorMapId N (ρ.submatrix (peelEquivQ d r n) (peelEquivQ d r n))) a b) r1 r2) u v := rfl
  rw [hLHS, hRHS, h3]

/-- Multi-qudit entropy contraction with untouched reference `Fin r` under a depolarizing-dominated
channel `N = q Dep_d + (1 - q) Ψ`:
`(1 - q) S(RC) + q (n log d + S(R)) ≤ S((id_R ⊗ N^{⊗ n}) ρ)`. -/
theorem entropy_tensorPow_quditDep_ge {d : ℕ} [NeZero d]
    {N Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΨ : IsKrausCPTP Ψ) (hΨ1 : Ψ 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_eq : N = (q : ℂ) • replaceMap d 1 + (((1 - q : ℝ) : ℂ) • Ψ)) {r : ℕ} :
    ∀ (n : ℕ) (ρ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ),
      ρ.PosSemidef → ρ.trace = 1 →
      (1 - q) * stateEntropy ρ + q * (n * Real.log d + stateEntropy (partialTraceRight ρ)) ≤
        stateEntropy (idTensorMap (tensorPow d N n) ρ) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hN_cptp : IsKrausCPTP N := by
    have hD := isKrausCPTP_replaceMap hd (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ fun X => ?_
    · rw [hN_eq]
      exact (hD.isKrausCP.nonneg_smul hq0).add (hΨ.isKrausCP.nonneg_smul (by linarith))
    · rw [hN_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        trace_add, trace_smul, trace_smul, hD.trace_map, hΨ.trace_map, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  intro n
  induction n with
  | zero =>
    intro ρ hρ _
    have hEq : idTensorMap (tensorPow d N 0) ρ = ρ := by ext ⟨_, _⟩ ⟨_, _⟩; rfl
    have hptr : partialTraceRight ρ = ρ.submatrix (fun i => (i, ⟨0, by norm_num⟩))
        (fun j => (j, ⟨0, by norm_num⟩)) := by
      ext i j
      simp only [partialTraceRight_apply, submatrix_apply]
      rw [Finset.sum_eq_single (⟨0, by norm_num⟩ : Fin (d ^ 0))]
      · intro k _ hk
        have hlt : k.val < 1 := by simpa only [pow_zero] using k.isLt
        exact absurd (Fin.ext (by dsimp only; omega)) hk
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    let e0 : Fin r ≃ Fin r × Fin (d ^ 0) :=
      { toFun := fun i => (i, ⟨0, by norm_num⟩)
        invFun := Prod.fst
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, k⟩ => by
          have hlt : k.val < 1 := by simpa only [pow_zero] using k.isLt
          exact Prod.ext rfl (Fin.ext (by dsimp only; omega)) }
    have hS : stateEntropy (partialTraceRight ρ) = stateEntropy ρ := by
      rw [hptr]; exact stateEntropy_submatrix_equiv e0 hρ.isHermitian
    rw [hEq, hS, Nat.cast_zero, zero_mul, zero_add]
    linarith
  | succ n ih =>
    intro ρ hρ hρ1
    set e := peelEquivQ d r n
    set σ := ρ.submatrix e e with hσdef
    have hσ : σ.PosSemidef := hρ.submatrix e
    have hσ1 : σ.trace = 1 := by rw [hσdef, Matrix.trace_submatrix_equiv, hρ1]
    have hN0_cptp : IsKrausCPTP (tensorMapIdLM (δ := Fin r × Fin (d ^ n)) N) :=
      tensorMapIdLM_isKrausCPTP hN_cptp
    set τ := tensorMapId N σ with hτdef
    have hτ : τ.PosSemidef := hN0_cptp.map_posSemidef hσ
    have hτ1 : τ.trace = 1 := by
      change (tensorMapIdLM N σ).trace = 1; rw [hN0_cptp.trace_map, hσ1]
    set T := idTensorMapLM (δ := Fin r) (tensorPow d N n)
    have hT_cptp : IsKrausCPTP T := idTensorMapLM_isKrausCPTP (isKrausCPTP_tensorPow hN_cptp n)
    -- Step 1: Data processing of S(A | B) under T on the remaining n sites + reference
    have hdp := condEntropy_le_idTensorMap_gen hT_cptp hτ hτ1
    -- Step 2: Single-site contraction on the first qudit
    have hsite := stateEntropy_tensorMapId_quditDep_ge hΨ hΨ1 hq0 hq1 hN_eq hσ hσ1
    -- Step 3: Partial trace over site 0 is unchanged by N
    have hptτ : partialTraceLeft τ = partialTraceLeft σ := by
      ext p1 p2
      have h := hN_cptp.trace_map (bipartiteSlice σ p1 p2)
      simp only [trace, Matrix.diag] at h
      simpa [bipartiteSlice, partialTraceLeft_apply, hτdef] using h
    -- Step 4: Induction hypothesis on partialTraceLeft σ
    have hσB : (partialTraceLeft σ).PosSemidef := hσ.partialTraceLeft
    have hσB1 : (partialTraceLeft σ).trace = 1 := by rw [trace_partialTraceLeft, hσ1]
    have hIH := ih (partialTraceLeft σ) hσB hσB1
    rw [partialTraceRight_partialTraceLeft_peelEquivQ] at hIH
    -- Step 5: Combine
    have hfinH : (idTensorMap (tensorPow d N (n + 1)) ρ).IsHermitian :=
      ((idTensorMapLM_isKrausCPTP (isKrausCPTP_tensorPow hN_cptp (n + 1))).map_posSemidef
        hρ).isHermitian
    have hLHS : stateEntropy (idTensorMap (tensorPow d N (n + 1)) ρ) =
        stateEntropy (idTensorMap T τ) := by
      rw [← stateEntropy_submatrix_equiv e hfinH, idTensorMap_tensorPow_succ_peelEquivQ]
    have hpt_fin : partialTraceLeft (idTensorMap T τ) =
        idTensorMap (tensorPow d N n) (partialTraceLeft σ) := by
      rw [partialTraceLeft_idTensorMap_qudit, hptτ]; rfl
    have hρσ : stateEntropy ρ = stateEntropy σ :=
      (stateEntropy_submatrix_equiv e hρ.isHermitian).symm
    rw [hLHS, hρσ]
    rw [condEntropy, condEntropy, hpt_fin, hptτ] at hdp
    rw [condEntropy] at hsite
    push_cast
    linarith

/-- **Theorem `thm:qudit`(c) — Exponential deficit decay** (mixture form, arbitrary unital
operations `Φ t`): if `N = q Dep_d + (1 - q) Ψ` (`Ψ` unital CPTP, `0 ≤ q ≤ 1`), then
`n log d + S(R)_{ρ_T} - S(ρ_T) ≤ (1 - q)^T (n log d + S(R)_{ρ₀} - S(ρ₀))`. -/
theorem qudit_deficit_decay_depolarizing {d r n : ℕ} [NeZero d]
    {N Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hΨ : IsKrausCPTP Ψ) (hΨ1 : Ψ 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hN_eq : N = (q : ℂ) • replaceMap d 1 + (((1 - q : ℝ) : ℂ) • Ψ))
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) :
    n * Real.log d + stateEntropy (partialTraceRight (quditStorageState d N Φ ρ₀ T)) -
        stateEntropy (quditStorageState d N Φ ρ₀ T) ≤
      (1 - q) ^ T * (n * Real.log d + stateEntropy (partialTraceRight ρ₀) - stateEntropy ρ₀) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hN_cptp : IsKrausCPTP N := by
    have hD := isKrausCPTP_replaceMap hd (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ fun X => ?_
    · rw [hN_eq]
      exact (hD.isKrausCP.nonneg_smul hq0).add (hΨ.isKrausCP.nonneg_smul (by linarith))
    · rw [hN_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        trace_add, trace_smul, trace_smul, hD.trace_map, hΨ.trace_map, smul_eq_mul, smul_eq_mul]
      push_cast; ring
  induction T with
  | zero => simp [quditStorageState]
  | succ T ih =>
    obtain ⟨g1, g2⟩ := quditStorageState_state hN_cptp hΦ hρ₀ hρ₀1 T
    have hV := idTensorMapLM_isKrausCPTP (δ := Fin r) (hΦ T)
    have hmid1 : (idTensorMap (Φ T) (quditStorageState d N Φ ρ₀ T)).PosSemidef :=
      hV.map_posSemidef g1
    have hmid2 : (idTensorMap (Φ T) (quditStorageState d N Φ ρ₀ T)).trace = 1 := by
      change (idTensorMapLM (Φ T) _).trace = 1; rw [hV.trace_map, g2]
    have hstep := entropy_tensorPow_quditDep_ge hΨ hΨ1 hq0 hq1 hN_eq n _ hmid1 hmid2
    have hunital := stateEntropy_le_idTensorMap_unital (hΦ T) (hUnital T) g1
    have hptr1 := partialTraceRight_idTensorMap (isKrausCPTP_tensorPow hN_cptp n)
      (idTensorMap (Φ T) (quditStorageState d N Φ ρ₀ T))
    have hptr2 := partialTraceRight_idTensorMap (hΦ T) (quditStorageState d N Φ ρ₀ T)
    change n * Real.log d +
        stateEntropy (partialTraceRight (idTensorMap (tensorPow d N n)
          (idTensorMap (Φ T) (quditStorageState d N Φ ρ₀ T)))) -
        stateEntropy (idTensorMap (tensorPow d N n)
          (idTensorMap (Φ T) (quditStorageState d N Φ ρ₀ T))) ≤ _
    rw [hptr1, hptr2]
    rw [hptr2] at hstep
    rw [pow_succ']
    have h1q : 0 ≤ 1 - q := by linarith
    have hle := mul_le_mul_of_nonneg_left ih h1q
    nlinarith

/-- **Theorem `thm:qudit`(c) — Exponential deficit decay (CP-domination form)**:
if a unital CPTP qudit channel `N` satisfies `N ≥_{cp} q Dep_d` (`0 ≤ q ≤ 1`), then
`n log d + S(R)_{ρ_T} - S(ρ_T) ≤ (1 - q)^T (n log d + S(R)_{ρ₀} - S(ρ₀))`. -/
theorem qudit_deficit_decay_depolarizing_cp {d r n : ℕ} [NeZero d]
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdom : IsKrausCP (N - (q : ℂ) • replaceMap d 1))
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1) (T : ℕ) :
    n * Real.log d + stateEntropy (partialTraceRight (quditStorageState d N Φ ρ₀ T)) -
        stateEntropy (quditStorageState d N Φ ρ₀ T) ≤
      (1 - q) ^ T * (n * Real.log d + stateEntropy (partialTraceRight ρ₀) - stateEntropy ρ₀) := by
  have hd : d ≠ 0 := NeZero.ne d
  have hD := isKrausCPTP_replaceMap hd (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  have hD1 : replaceMap d 1 1 = 1 := by
    rw [replaceMap_apply, sub_self, Complex.ofReal_zero, zero_smul, zero_add, Matrix.trace_one,
      Fintype.card_fin, smul_smul]
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast
    rw [div_mul_cancel₀ _ hdC, one_smul]
  obtain ⟨Ψ, hΨ, hΨ1, hN_eq⟩ := exists_unital_decomp_of_cp_dom hN hN1 hD hD1 hq0 hq1 hdom
  exact qudit_deficit_decay_depolarizing hΨ hΨ1 hq0 hq1 hN_eq hΦ hUnital hρ₀ hρ₀1 T

/-- **Theorem `thm:qudit`(c) — Logarithmic storage time bound** (general reference `sR > 0`):
if `N ≥_{cp} q Dep_d` (`0 < q ≤ 1`), `0 < sR ≤ S(R)_{ρ₀}`, and after `T` steps with arbitrary
unital operations `Φ t` some CPTP decoder `Dec` retains strictly positive coherent information
`I_c(R ⟩ Q) > 0`, then `T < Real.log (n * Real.log d / sR + 1) / q`. -/
theorem qudit_storage_time_lt_log_div_cp {d r n : ℕ} [NeZero d]
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1)
    {q sR : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hsR_pos : 0 < sR)
    (hdom : IsKrausCP (N - (q : ℂ) • replaceMap d 1))
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (hR : sR ≤ stateEntropy (partialTraceRight ρ₀)) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec)
    (hIc : 0 < coherentInfo (idTensorMap Dec (quditStorageState d N Φ ρ₀ T))) :
    (T : ℝ) < Real.log (n * Real.log d / sR + 1) / q := by
  obtain ⟨g1, g2⟩ := quditStorageState_state hN hΦ hρ₀ hρ₀1 T
  have hdp := coherentInfo_idTensorMap_le hDec g1 g2
  have hlogT := stateEntropy_le_mul_log (Fintype.card_fin _) g1.partialTraceLeft
    (by rw [trace_partialTraceLeft, g2])
  have hS_nonneg0 := stateEntropy_nonneg hρ₀ hρ₀1
  have hS_nonnegT := stateEntropy_nonneg g1 g2
  have hIc_pos : 0 < n * Real.log d - stateEntropy (quditStorageState d N Φ ρ₀ T) := by
    rw [coherentInfo, coherentInfo] at hdp
    rw [coherentInfo] at hIc
    linarith
  have hnd_pos : 0 < n * Real.log d := by linarith
  have hdec := qudit_deficit_decay_depolarizing_cp hN hN1 hq0.le hq1 hdom hΦ hUnital hρ₀ hρ₀1 T
  have hptrT := partialTraceRight_quditStorageState hN hΦ ρ₀ T
  rw [hptrT] at hdec
  set S₀ := stateEntropy (partialTraceRight ρ₀)
  have hS₀_pos : 0 < S₀ := lt_of_lt_of_le hsR_pos hR
  have hlt : S₀ < (1 - q) ^ T * (n * Real.log d + S₀) := by
    have h1 : S₀ < n * Real.log d + S₀ - stateEntropy (quditStorageState d N Φ ρ₀ T) := by
      linarith
    have h2 : (1 - q) ^ T * (n * Real.log d + S₀ - stateEntropy ρ₀) ≤
        (1 - q) ^ T * (n * Real.log d + S₀) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) T)
    linarith
  have hratio_pos : 0 < n * Real.log d / sR := div_pos hnd_pos hsR_pos
  have hlog_pos : 0 < Real.log (n * Real.log d / sR + 1) := Real.log_pos (by linarith)
  rcases hq1.eq_or_lt with rfl | hqlt
  · have hT0 : T = 0 := by
      by_contra hne
      have hpow0 : (1 - (1 : ℝ)) ^ T = 0 := by rw [sub_self, zero_pow hne]
      rw [hpow0, zero_mul] at hlt
      linarith
    rw [hT0, Nat.cast_zero, div_one]
    exact hlog_pos
  · have h1q_pos : 0 < 1 - q := sub_pos.2 hqlt
    have hexp_le : (1 - q) ^ T ≤ Real.exp (-q * (T : ℝ)) := by
      have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      calc (1 - q) ^ T ≤ (Real.exp (-q)) ^ T := pow_le_pow_left₀ h1q_pos.le h1 T
        _ = Real.exp ((T : ℝ) * (-q)) := (Real.exp_natCast_mul T (-q)).symm
        _ = Real.exp (-q * (T : ℝ)) := by ring_nf
    have hlt_exp : S₀ < Real.exp (-q * (T : ℝ)) * (n * Real.log d + S₀) := by
      have hpos : 0 ≤ n * Real.log d + S₀ := by linarith
      exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hexp_le hpos)
    have hmono : (n * Real.log d + S₀) / S₀ ≤ n * Real.log d / sR + 1 := by
      rw [add_div, div_self hS₀_pos.ne']
      gcongr
    have hinv : Real.exp (q * (T : ℝ)) < n * Real.log d / sR + 1 := by
      have h1 : Real.exp (q * (T : ℝ)) < (n * Real.log d + S₀) / S₀ := by
        rw [lt_div_iff₀ hS₀_pos]
        have hmul := mul_lt_mul_of_pos_left hlt_exp (Real.exp_pos (q * (T : ℝ)))
        have hcancel : Real.exp (q * (T : ℝ)) * Real.exp (-q * (T : ℝ)) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc Real.exp (q * (T : ℝ)) * S₀
            < Real.exp (q * (T : ℝ)) * (Real.exp (-q * (T : ℝ)) * (n * Real.log d + S₀)) := hmul
          _ = n * Real.log d + S₀ := by rw [← mul_assoc, hcancel, one_mul]
      exact lt_of_lt_of_le h1 hmono
    rw [lt_div_iff₀ hq0, mul_comm]
    calc q * (T : ℝ) = Real.log (Real.exp (q * (T : ℝ))) := (Real.log_exp _).symm
      _ < Real.log (n * Real.log d / sR + 1) := Real.log_lt_log (Real.exp_pos _) hinv

/-- **Theorem `thm:qudit`(c) — Canonical `T < log (n + 1) / q` bound**: when storing a qudit
(`2 ≤ d`, `log d ≤ S(R)_{ρ₀}`), any protocol with `I_c(R ⟩ Q) > 0` under `N ≥_{cp} q Dep_d`
satisfies `T < Real.log (n + 1) / q`. -/
theorem qudit_storage_time_lt_log_succ_div_cp {d r n : ℕ} (hd : 2 ≤ d)
    {N : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ}
    (hN : IsKrausCPTP N) (hN1 : N 1 = 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hdom : IsKrausCP (N - (q : ℂ) • replaceMap d 1))
    {Φ : ℕ → (Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ)}
    (hΦ : ∀ t, IsKrausCPTP (Φ t)) (hUnital : ∀ t, Φ t 1 = 1)
    {ρ₀ : Matrix (Fin r × Fin (d ^ n)) (Fin r × Fin (d ^ n)) ℂ}
    (hρ₀ : ρ₀.PosSemidef) (hρ₀1 : ρ₀.trace = 1)
    (hR : Real.log d ≤ stateEntropy (partialTraceRight ρ₀)) (T : ℕ) {dQ : ℕ}
    {Dec : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ →ₗ[ℂ] Matrix (Fin dQ) (Fin dQ) ℂ}
    (hDec : IsKrausCPTP Dec)
    (hIc : 0 < coherentInfo (idTensorMap Dec (quditStorageState d N Φ ρ₀ T))) :
    (T : ℝ) < Real.log ((n : ℝ) + 1) / q := by
  have : NeZero d := ⟨by omega⟩
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have h := qudit_storage_time_lt_log_div_cp hN hN1 hq0 hq1 hlogd hdom hΦ hUnital hρ₀ hρ₀1 hR T
    hDec hIc
  rwa [mul_div_cancel_right₀ _ hlogd.ne'] at h

end QuditDepolarizing

end DephasingStorageQudit
