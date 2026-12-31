/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.GateRobustness
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# General Vidal–Tarrach robustness of entanglement for finite-dimensional pure states

This file proves the Vidal–Tarrach exact formula for the robustness of entanglement of arbitrary
finite-dimensional bipartite pure states (G. Vidal and R. Tarrach, *Robustness of entanglement*,
Phys. Rev. A 59, 141 (1999), eq. (16); A. W. Harrow and M. A. Nielsen, *Robustness of quantum
gates in the presence of noise*, arXiv:quant-ph/0301108, Phys. Rev. A 68, 012308 (2003),
eqs. (41) and (43)):

* `VidalTarrach.explicit_mix_mem_sep_pure` and `VidalTarrach.exists_mix_mem_sep_pure`:
  explicit four-phase separable decomposition achieving `t = (∑ k, s_k)² - 1`;
* `VidalTarrach.stateRob_pure_eq` and `VidalTarrach.globalStateRob_pure_eq`:
  for every normalized bipartite pure state `|ψ⟩ = ∑ k, s_k |e_k⟩|f_k⟩` on `A × B`, both
  `R(|ψ⟩⟨ψ|)` and `R_g(|ψ⟩⟨ψ|)` equal `(∑ k, s_k)² - 1`;
* `VidalTarrach.exists_schmidt`: every normalized pure state admits a Schmidt decomposition;
* `VidalTarrach.stateRob_pure_eq_sum_sqrt_eigenvalues` and
  `VidalTarrach.globalStateRob_pure_eq_stateRob`: intrinsic eigenvalue formulation
  `R_g(|ψ⟩⟨ψ|) = R(|ψ⟩⟨ψ|) = (∑ a, √λ_a)² - 1`.

See `FTQCLean.Quantum.HarrowNielsenOps` and `FTQCLean.Quantum.HarrowNielsenThm5` for the
corresponding operational gate-robustness theorems (Harrow–Nielsen Theorems 1–3 and 5).
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace VidalTarrach

open GateRobustness (IsDensity)

/-! ### General bipartite definitions -/

/-- Separable states on `A × B`: the convex hull of products `α ⊗ β` of density matrices. -/
noncomputable def Sep (A B : Type*) [Fintype A] [Fintype B] :
    Set (Matrix (A × B) (A × B) ℂ) :=
  convexHull ℝ {ρ | ∃ (α : Matrix A A ℂ) (β : Matrix B B ℂ),
    IsDensity α ∧ IsDensity β ∧ ρ = α ⊗ₖ β}

/-- The mixture `(ρ + t σ) / (1 + t)` of Vidal–Tarrach and Harrow–Nielsen eq. (38). -/
noncomputable def mix {A B : Type*} (ρ σ : Matrix (A × B) (A × B) ℂ) (t : ℝ) :
    Matrix (A × B) (A × B) ℂ :=
  (1 / (1 + t)) • ρ + (t / (1 + t)) • σ

/-- Robustness of entanglement `R(ρ)` relative to separable states `σ ∈ Sep A B`. -/
noncomputable def stateRob {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ σ ∈ Sep A B, mix ρ σ t ∈ Sep A B}

/-- Global robustness of entanglement `R_g(ρ)` relative to arbitrary density matrices `σ`. -/
noncomputable def globalStateRob {A B : Type*} [Fintype A] [Fintype B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∃ σ, IsDensity σ ∧ mix ρ σ t ∈ Sep A B}

/-- Product vector `a ⊗ b` on `A × B`. -/
def tvec {A B : Type*} (a : A → ℂ) (b : B → ℂ) : A × B → ℂ := fun p => a p.1 * b p.2

/-- Rank-one projector `|ψ⟩⟨ψ|`. -/
def pureMat {n : Type*} (ψ : n → ℂ) : Matrix n n ℂ := vecMulVec ψ (star ψ)

theorem pureMat_tvec {A B : Type*} (a : A → ℂ) (b : B → ℂ) :
    pureMat (tvec a b) = pureMat a ⊗ₖ pureMat b := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [pureMat, vecMulVec_apply, tvec, Pi.star_apply, star_mul', kroneckerMap_apply]
  ring

theorem trace_pureMat {n : Type*} [Fintype n] (ψ : n → ℂ) :
    (pureMat ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [pureMat, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pureMat_posSemidef {n : Type*} [Finite n] (ψ : n → ℂ) :
    (pureMat ψ).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ψ

theorem isDensity_pureMat {n : Type*} [Fintype n] {ψ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    IsDensity (pureMat ψ) :=
  ⟨pureMat_posSemidef ψ, by rw [trace_pureMat, hψ]⟩

theorem mem_sep_of_unit_tvec {A B : Type*} [Fintype A] [Fintype B]
    {a : A → ℂ} {b : B → ℂ} (ha : star a ⬝ᵥ a = 1) (hb : star b ⬝ᵥ b = 1) :
    pureMat (tvec a b) ∈ Sep A B := by
  rw [pureMat_tvec]
  exact subset_convexHull ℝ _
    ⟨pureMat a, pureMat b, isDensity_pureMat ha, isDensity_pureMat hb, rfl⟩

theorem isDensity_of_mem_sep {A B : Type*} [Fintype A] [Fintype B]
    {σ : Matrix (A × B) (A × B) ℂ} (hσ : σ ∈ Sep A B) : IsDensity σ := by
  refine convexHull_min (t := {M | IsDensity M}) ?_ ?_ hσ
  · rintro _ ⟨α, β, hα, hβ, rfl⟩
    refine ⟨hα.1.kronecker hβ.1, ?_⟩
    rw [Matrix.trace_kronecker, hα.2, hβ.2, mul_one]
  · intro x hx y hy a b ha hb hab
    refine ⟨(hx.1.smul ha).add (hy.1.smul hb), ?_⟩
    rw [trace_add, trace_smul, trace_smul, hx.2, hy.2, Complex.real_smul, Complex.real_smul,
      mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

theorem dot_tvec {A B : Type*} [Fintype A] [Fintype B]
    (a a' : A → ℂ) (b b' : B → ℂ) :
    star (tvec a b) ⬝ᵥ tvec a' b' = (star a ⬝ᵥ a') * (star b ⬝ᵥ b') := by
  rw [dotProduct, dotProduct, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [tvec, Pi.star_apply, star_mul']
  ring

theorem trace_pureMat_mul_pureMat {n : Type*} [Fintype n] (u v : n → ℂ) :
    (pureMat u * pureMat v).trace = (star u ⬝ᵥ v) * (star v ⬝ᵥ u) := by
  simp only [pureMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct]
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem star_dot_self_eq_sum_normSq {n : Type*} [Fintype n] (u : n → ℂ) :
    (star u ⬝ᵥ u).re = ∑ i, ‖u i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem star_dot_self_nonneg {n : Type*} [Fintype n] (u : n → ℂ) :
    0 ≤ (star u ⬝ᵥ u).re := by
  rw [star_dot_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem star_dot_mul_symm {n : Type*} [Fintype n] (u v : n → ℂ) :
    ((star u ⬝ᵥ v) * (star v ⬝ᵥ u)).re = ‖star u ⬝ᵥ v‖ ^ 2 := by
  have hconj : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hconj, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem globalStateRob_le_stateRob {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ}
    (hne : {t | 0 ≤ t ∧ ∃ σ ∈ Sep A B, mix ρ σ t ∈ Sep A B}.Nonempty) :
    globalStateRob ρ ≤ stateRob ρ := by
  refine csInf_le_csInf ⟨0, fun _ ht => ht.1⟩ hne ?_
  rintro t ⟨ht, σ, hσ, hmix⟩
  exact ⟨ht, σ, isDensity_of_mem_sep hσ, hmix⟩

/-! ### Four-phase averaging identity for the Vidal–Tarrach upper bound -/

section FourPhase

private theorem ph4_mul_star (m : Fin 4) : GateRobustness.phC m * star (GateRobustness.phC m) = 1 :=
    by
  fin_cases m <;> simp [GateRobustness.phC]

private theorem star_mul_ph4 (m : Fin 4) : star (GateRobustness.phC m) * GateRobustness.phC m = 1 :=
    by
  fin_cases m <;> simp [GateRobustness.phC]

private theorem sum_ph4_single (a b c d : Bool) :
    ∑ m : Fin 4,
      (if a then GateRobustness.phC m else 1) * (if b then star (GateRobustness.phC m) else 1) *
        (if c then star (GateRobustness.phC m) else 1) * (if d then GateRobustness.phC m else 1) =
    if ((a == b) && (c == d)) || ((a == c) && (b == d)) then (4 : ℂ) else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Fin.sum_univ_four, GateRobustness.phC] <;> ring

/-- Uniform fourth-moment average of independent `Fin 4` phases: keeps exactly the two
Wick pairings `(j = k ∧ l = r) ∨ (j = l ∧ k = r)`. -/
private theorem avg_ph4_quad {κ : Type*} [Fintype κ] [DecidableEq κ] (j k l r : κ) :
    ∑ φ : κ → Fin 4,
      GateRobustness.phC (φ j) * star (GateRobustness.phC (φ k)) * star (GateRobustness.phC (φ l)) *
          GateRobustness.phC (φ r) =
    if (j = k ∧ l = r) ∨ (j = l ∧ k = r) then (4 : ℂ) ^ Fintype.card κ else 0 := by
  let w : κ → Fin 4 → ℂ := fun x m =>
    (if decide (j = x) then GateRobustness.phC m else 1) * (if decide (k =
        x) then star (GateRobustness.phC m) else 1) *
      (if decide (l = x) then star (GateRobustness.phC m) else 1) * (if decide (r =
          x) then GateRobustness.phC m else 1)
  have hprod : ∀ φ : κ → Fin 4,
      GateRobustness.phC (φ j) * star (GateRobustness.phC (φ k)) * star (GateRobustness.phC (φ l)) *
          GateRobustness.phC (φ r) = ∏ x : κ, w x (φ x) := by
    intro φ
    simp only [w, Finset.prod_mul_distrib, decide_eq_true_eq, Finset.prod_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  simp_rw [hprod]
  rw [← Fintype.prod_sum]
  have hsite : ∀ x : κ,
      (∑ m : Fin 4, w x m) =
        if ((decide (j = x) == decide (k = x)) && (decide (l = x) == decide (r = x))) ||
           ((decide (j = x) == decide (l = x)) && (decide (k = x) == decide (r = x)))
        then (4 : ℂ) else 0 := fun x => sum_ph4_single _ _ _ _
  simp_rw [hsite]
  split_ifs with hpair
  · have hall : ∀ x : κ,
        (((decide (j = x) == decide (k = x)) && (decide (l = x) == decide (r = x))) ||
         ((decide (j = x) == decide (l = x)) && (decide (k = x) == decide (r = x)))) = true := by
      intro x
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp [hall]
  · have hex : ∃ x : κ,
        (((decide (j = x) == decide (k = x)) && (decide (l = x) == decide (r = x))) ||
         ((decide (j = x) == decide (l = x)) && (decide (k = x) == decide (r = x)))) = false := by
      by_cases hjk : j = k
      · subst hjk
        have hlr : l ≠ r := fun h => hpair (Or.inl ⟨rfl, h⟩)
        by_cases hjl : j = l
        · subst hjl
          refine ⟨r, ?_⟩
          simp [hlr]
        · refine ⟨l, ?_⟩
          simp [hjl, Ne.symm hlr]
      · by_cases hjl : j = l
        · subst hjl
          have hkr : k ≠ r := fun h => hpair (Or.inr ⟨rfl, h⟩)
          refine ⟨k, ?_⟩
          simp [hjk, Ne.symm hkr]
        · refine ⟨j, ?_⟩
          simp [Ne.symm hjk, Ne.symm hjl]
    obtain ⟨x₀, hx₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])

end FourPhase

/-! ### General Vidal–Tarrach theorem -/

section MainTheorem

variable {A B κ : Type*} [Fintype A] [Fintype B] [Fintype κ] [DecidableEq κ]

/-- Bessel's inequality for an orthonormal family `{e k}` in `A → ℂ`. -/
theorem sum_normSq_dot_le {e : κ → A → ℂ}
    (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0) (u : A → ℂ) :
    ∑ k : κ, ‖star (e k) ⬝ᵥ u‖ ^ 2 ≤ (star u ⬝ᵥ u).re := by
  let c : κ → ℂ := fun k => star (e k) ⬝ᵥ u
  let w : A → ℂ := u - ∑ k : κ, c k • e k
  have hnonneg : 0 ≤ (star w ⬝ᵥ w).re := star_dot_self_nonneg w
  have hw_star : star w = star u - ∑ k : κ, star (c k) • star (e k) := by
    ext a
    simp [w, star_sum]
  have h1 : star u ⬝ᵥ ∑ k : κ, c k • e k = ∑ k : κ, c k * star (c k) := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [c, dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : (∑ k : κ, star (c k) • star (e k)) ⬝ᵥ u = ∑ k : κ, star (c k) * c k := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
  have h3 : (∑ k : κ, star (c k) • star (e k)) ⬝ᵥ (∑ j : κ, c j • e j) =
      ∑ k : κ, star (c k) * c k := by
    rw [sum_dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dotProduct_sum]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, he, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [mul_comm]
  have hexp : star w ⬝ᵥ w = star u ⬝ᵥ u - ∑ k : κ, star (c k) * c k := by
    rw [hw_star, sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2, h3]
    have hcomm : ∑ k : κ, c k * star (c k) = ∑ k : κ, star (c k) * c k :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    ring
  have hre : (star w ⬝ᵥ w).re = (star u ⬝ᵥ u).re - ∑ k : κ, ‖c k‖ ^ 2 := by
    rw [hexp, Complex.sub_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  linarith

private theorem pureMat_tvec_smul {A B : Type*} (c : ℝ) (u : A → ℂ) (v : B → ℂ) :
    pureMat (tvec ((c : ℂ) • u) ((c : ℂ) • v)) = (c ^ 4 : ℝ) • pureMat (tvec u v) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [pureMat, vecMulVec_apply, tvec, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
    star_mul', Matrix.smul_apply, Complex.real_smul, Complex.star_def, Complex.conj_ofReal,
    Complex.ofReal_pow]
  ring

omit [Fintype A] [Fintype B] in
/-- Four-phase product averaging identity for a Schmidt decomposition. -/
private theorem avg_ph4_pureMat_eq {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k)
    (e : κ → A → ℂ) (f : κ → B → ℂ) :
    ((1 / ((4 : ℝ) ^ Fintype.card κ)) : ℝ) •
        (∑ φ : κ → Fin 4, pureMat (tvec
          (∑ k : κ, (GateRobustness.phC (φ k) * ((Real.sqrt (s k) : ℝ) : ℂ)) • e k)
          (∑ k : κ, (star (GateRobustness.phC (φ k)) * ((Real.sqrt (s k) : ℝ) : ℂ)) • f k))) =
      pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k)) +
        ∑ j : κ, ∑ k ∈ Finset.univ.erase j, (s j * s k) • pureMat (tvec (e j) (f k)) := by
  have h4ne : ((4 : ℂ) ^ Fintype.card κ) ≠ 0 := by positivity
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, pureMat, vecMulVec_apply,
    tvec, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.star_def, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hexpand : ∀ φ : κ → Fin 4,
      (∑ j : κ, GateRobustness.phC (φ j) * ↑(Real.sqrt (s j)) * e j a₁) *
        (∑ k : κ, (starRingEnd ℂ) (GateRobustness.phC (φ k)) * ↑(Real.sqrt (s k)) * f k b₁) *
        ((∑ l : κ, (starRingEnd ℂ) (GateRobustness.phC (φ l)) * ↑(Real.sqrt (s l)) * (starRingEnd ℂ)
            (e l a₂)) *
        (∑ r : κ, GateRobustness.phC (φ r) * ↑(Real.sqrt (s r)) * (starRingEnd ℂ) (f r b₂))) =
      ∑ j : κ, ∑ k : κ, ∑ l : κ, ∑ r : κ,
        (GateRobustness.phC (φ j) * star (GateRobustness.phC (φ k)) * star (GateRobustness.phC (φ
            l)) * GateRobustness.phC (φ r)) *
          (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s r)) *
            (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂))) := by
    intro φ
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by simp only [Complex.star_def]; ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (κ → Fin 4)))]
  have hpull :
      ∑ j : κ, ∑ k : κ, ∑ l : κ, ∑ r : κ, ∑ φ : κ → Fin 4,
        (GateRobustness.phC (φ j) * star (GateRobustness.phC (φ k)) * star (GateRobustness.phC (φ
            l)) * GateRobustness.phC (φ r)) *
          (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s r)) *
            (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂))) =
      (4 : ℂ) ^ Fintype.card κ *
        ∑ j : κ, ∑ k : κ, ∑ l : κ, ∑ r : κ,
          (if (j = k ∧ l = r) ∨ (j = l ∧ k = r) then (1 : ℂ) else 0) *
            (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s r)) *
              (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, avg_ph4_quad]
    split_ifs <;> ring
  rw [hpull, ← mul_assoc, one_div, inv_mul_cancel₀ h4ne, one_mul]
  have hsplit_ind : ∀ j k l r : κ,
      (if (j = k ∧ l = r) ∨ (j = l ∧ k = r) then (1 : ℂ) else 0) =
        (if j = k ∧ l = r then 1 else 0) + (if j = l ∧ k = r ∧ j ≠ k then 1 else 0) := by
    intro j k l r
    by_cases h1 : j = k ∧ l = r <;> by_cases h2 : j = l ∧ k = r <;> by_cases h3 : j = k <;>
      simp_all
  simp_rw [hsplit_ind, add_mul, Finset.sum_add_distrib]
  have hsq : ∀ x : κ, (Real.sqrt (s x) : ℂ) * (Real.sqrt (s x) : ℂ) = (s x : ℂ) := fun x => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs x)]
  congr 1
  · have hlhs :
        ∑ j : κ, ∑ k : κ, ∑ l : κ, ∑ r : κ,
          (if j = k ∧ l = r then (1 : ℂ) else 0) *
            (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s r)) *
              (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂))) =
        ∑ j : κ, ∑ l : κ,
          (s j : ℂ) * (s l : ℂ) *
            (e j a₁ * f j b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f l b₂)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ k : κ, ∑ l : κ, ∑ r : κ,
            (if j = k ∧ l = r then (1 : ℂ) else 0) *
              (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s r)) *
                (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂)))
          = ∑ k : κ, if j = k then
              ∑ l : κ, (s j : ℂ) * (s l : ℂ) *
                (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f l b₂))
            else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hjk : j = k
              · subst hjk
                simp only [true_and, ↓reduceIte]
                refine Finset.sum_congr rfl fun l _ => ?_
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
                  ↓reduceIte]
                calc ↑(Real.sqrt (s j)) * ↑(Real.sqrt (s j)) *
                      ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s l)) *
                      (e j a₁ * f j b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f l b₂))
                    = (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s j))) *
                      (↑(Real.sqrt (s l)) * ↑(Real.sqrt (s l))) *
                      (e j a₁ * f j b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f l b₂)) := by
                        ring
                  _ = _ := by rw [hsq j, hsq l]
              · simp [hjk]
        _ = _ := by simp
    rw [hlhs, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have herase : Finset.univ.erase j = Finset.univ.filter (fun k : κ => k ≠ j) := by
      ext k; simp
    rw [herase]
    have hinner : ∀ k : κ,
        ∑ l : κ, ∑ r : κ,
          (if j = l ∧ k = r ∧ j ≠ k then (1 : ℂ) else 0) *
            (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) * ↑(Real.sqrt (s r)) *
              (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂))) =
        if k ≠ j then
          ((s j * s k : ℝ) : ℂ) *
            (e j a₁ * f k b₁ * ((starRingEnd ℂ) (e j a₂) * (starRingEnd ℂ) (f k b₂)))
        else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp
      · have hjk : j ≠ k := Ne.symm hkj
        simp only [hkj, ne_eq, not_false_eq_true, ↓reduceIte]
        calc ∑ l : κ, ∑ r : κ,
              (if j = l ∧ k = r ∧ j ≠ k then (1 : ℂ) else 0) *
                (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) * ↑(Real.sqrt (s l)) *
                  ↑(Real.sqrt (s r)) *
                  (e j a₁ * f k b₁ * (starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f r b₂)))
            = ∑ l : κ, if j = l then
                ((s j * s k : ℝ) : ℂ) *
                  (e j a₁ * f k b₁ * ((starRingEnd ℂ) (e l a₂) * (starRingEnd ℂ) (f k b₂)))
              else 0 := by
                refine Finset.sum_congr rfl fun l _ => ?_
                by_cases hjl : j = l
                · subst hjl
                  simp only [true_and, hjk, ne_eq, not_false_eq_true, and_true, ite_mul, one_mul,
                    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.ofReal_mul]
                  calc ↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) *
                        ↑(Real.sqrt (s j)) * ↑(Real.sqrt (s k)) *
                        (e j a₁ * f k b₁ * (starRingEnd ℂ) (e j a₂) * (starRingEnd ℂ) (f k b₂))
                      = (↑(Real.sqrt (s j)) * ↑(Real.sqrt (s j))) *
                        (↑(Real.sqrt (s k)) * ↑(Real.sqrt (s k))) *
                        (e j a₁ * f k b₁ *
                          ((starRingEnd ℂ) (e j a₂) * (starRingEnd ℂ) (f k b₂))) := by ring
                    _ = _ := by rw [hsq j, hsq k]
                · simp [hjl]
          _ = _ := by simp
    simp_rw [hinner]
    rw [← Finset.sum_filter]

/-- **Explicit Vidal–Tarrach optimal separable decomposition**: for any normalized bipartite pure
state with Schmidt decomposition `ψ = ∑ k, s_k |e_k⟩|f_k⟩` and `t = (∑ k, s_k)² - 1`, the explicit
state `σ` equal to `pureMat ψ` (when `t = 0`) or
`(1 / t) • ∑_{j ≠ k} (s_j s_k) • |e_j f_k⟩⟨e_j f_k|` (when `0 < t`) belongs to `Sep A B` and
satisfies `mix (pureMat ψ) σ t ∈ Sep A B`. -/
theorem explicit_mix_mem_sep_pure {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    let ψ : A × B → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
    let t : ℝ := (∑ k : κ, s k) ^ 2 - 1
    let σ : Matrix (A × B) (A × B) ℂ :=
      if t = 0 then pureMat ψ
      else (1 / t) • ∑ j : κ, ∑ k ∈ Finset.univ.erase j,
        (s j * s k) • pureMat (tvec (e j) (f k))
    0 ≤ t ∧ σ ∈ Sep A B ∧ mix (pureMat ψ) σ t ∈ Sep A B := by
  set ψ : A × B → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
  set S : ℝ := ∑ k : κ, s k
  set t : ℝ := S ^ 2 - 1
  have hS_sq_ge : 1 ≤ S ^ 2 := by
    rw [← hs2, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mul_sum]
    have hdiag : s j * s j ≤ ∑ k : κ, s j * s k :=
      Finset.single_le_sum (fun k _ => mul_nonneg (hs j) (hs k)) hj
    simpa [sq] using hdiag
  have ht0 : 0 ≤ t := sub_nonneg.2 hS_sq_ge
  have hSpos : 0 < S := by
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hs k
    nlinarith
  have ht1 : 1 + t = S ^ 2 := by ring
  have hoff_sum : ∑ j : κ, ∑ k ∈ Finset.univ.erase j, s j * s k = t := by
    have hfull : ∑ j : κ, ∑ k : κ, s j * s k = S ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    have hsplit : ∑ j : κ, ∑ k : κ, s j * s k =
        ∑ j : κ, s j ^ 2 + ∑ j : κ, ∑ k ∈ Finset.univ.erase j, s j * s k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    linarith
  let aOpt : (κ → Fin 4) → A → ℂ := fun φ =>
    ∑ k : κ, (GateRobustness.phC (φ k) * ((Real.sqrt (s k) : ℝ) : ℂ)) • e k
  let bOpt : (κ → Fin 4) → B → ℂ := fun φ =>
    ∑ k : κ, (star (GateRobustness.phC (φ k)) * ((Real.sqrt (s k) : ℝ) : ℂ)) • f k
  have haOpt_norm : ∀ φ, star (aOpt φ) ⬝ᵥ aOpt φ = (S : ℂ) := by
    intro φ
    have hst : star (aOpt φ) =
        ∑ j : κ, (star (GateRobustness.phC (φ j)) * ((Real.sqrt (s j) : ℝ) : ℂ)) • star (e j) := by
      ext a
      simp [aOpt, star_sum]
    rw [hst, sum_dotProduct, show (S : ℂ) = ∑ k : κ, (s k : ℂ) from Complex.ofReal_sum _ _]
    simp only [aOpt, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, he,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc GateRobustness.phC (φ k) * ↑(Real.sqrt (s k)) * (star (GateRobustness.phC (φ k)) *
        ↑(Real.sqrt (s k)))
        = (GateRobustness.phC (φ k) * star (GateRobustness.phC (φ k))) * (↑(Real.sqrt (s k)) *
            ↑(Real.sqrt (s k))) := by ring
      _ = 1 * ((Real.sqrt (s k) * Real.sqrt (s k) : ℝ) : ℂ) := by
          rw [ph4_mul_star, Complex.ofReal_mul]
      _ = (s k : ℂ) := by rw [one_mul, Real.mul_self_sqrt (hs k)]
  have hbOpt_norm : ∀ φ, star (bOpt φ) ⬝ᵥ bOpt φ = (S : ℂ) := by
    intro φ
    have hst : star (bOpt φ) =
        ∑ j : κ, (GateRobustness.phC (φ j) * ((Real.sqrt (s j) : ℝ) : ℂ)) • star (f j) := by
      ext b
      simp [bOpt, star_sum]
    rw [hst, sum_dotProduct, show (S : ℂ) = ∑ k : κ, (s k : ℂ) from Complex.ofReal_sum _ _]
    simp only [bOpt, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, hf,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc star (GateRobustness.phC (φ k)) * ↑(Real.sqrt (s k)) * (GateRobustness.phC (φ k) *
        ↑(Real.sqrt (s k)))
        = (star (GateRobustness.phC (φ k)) * GateRobustness.phC (φ k)) * (↑(Real.sqrt (s k)) *
            ↑(Real.sqrt (s k))) := by ring
      _ = 1 * ((Real.sqrt (s k) * Real.sqrt (s k) : ℝ) : ℂ) := by
          rw [star_mul_ph4, Complex.ofReal_mul]
      _ = (s k : ℂ) := by rw [one_mul, Real.mul_self_sqrt (hs k)]
  let offMat : Matrix (A × B) (A × B) ℂ :=
    ∑ j : κ, ∑ k ∈ Finset.univ.erase j, (s j * s k) • pureMat (tvec (e j) (f k))
  have havg_eq :
      ((1 / ((4 : ℝ) ^ Fintype.card κ)) : ℝ) •
          (∑ φ : κ → Fin 4, pureMat (tvec (aOpt φ) (bOpt φ))) =
        pureMat ψ + offMat := avg_ph4_pureMat_eq hs e f
  have hnorm_mem :
      ((1 / S ^ 2 : ℝ) • (pureMat ψ + offMat)) ∈ Sep A B := by
    rw [← havg_eq, smul_smul, Finset.smul_sum]
    have hsum_w : ∑ _φ : κ → Fin 4, (1 / ((4 : ℝ) ^ Fintype.card κ)) = 1 := by
      simp [Fintype.card_fin]
    have hpow4 : (1 / Real.sqrt S) ^ 4 = 1 / S ^ 2 := by
      have hsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hSpos.le
      rw [div_pow, one_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    have hrewrite :
        ∑ φ : κ → Fin 4,
          (1 / S ^ 2 * (1 / (4 : ℝ) ^ Fintype.card κ)) • pureMat (tvec (aOpt φ) (bOpt φ)) =
        ∑ φ : κ → Fin 4,
          (1 / (4 : ℝ) ^ Fintype.card κ) •
            pureMat (tvec (((1 / Real.sqrt S : ℝ) : ℂ) • aOpt φ)
              (((1 / Real.sqrt S : ℝ) : ℂ) • bOpt φ)) := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [pureMat_tvec_smul, hpow4, smul_smul, mul_comm]
    rw [hrewrite]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) hsum_w fun φ _ => ?_
    refine mem_sep_of_unit_tvec ?_ ?_
    · have hst : star (((1 / Real.sqrt S : ℝ) : ℂ) • aOpt φ) =
          ((1 / Real.sqrt S : ℝ) : ℂ) • star (aOpt φ) := by
        ext a; simp
      rw [hst, smul_dotProduct, dotProduct_smul, haOpt_norm φ, smul_eq_mul, smul_eq_mul]
      have hr : (1 / Real.sqrt S) * ((1 / Real.sqrt S) * S) = 1 := by
        have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSpos.le
        have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.2 hSpos).ne'
        field_simp; linarith
      exact_mod_cast hr
    · have hst : star (((1 / Real.sqrt S : ℝ) : ℂ) • bOpt φ) =
          ((1 / Real.sqrt S : ℝ) : ℂ) • star (bOpt φ) := by
        ext b; simp
      rw [hst, smul_dotProduct, dotProduct_smul, hbOpt_norm φ, smul_eq_mul, smul_eq_mul]
      have hr : (1 / Real.sqrt S) * ((1 / Real.sqrt S) * S) = 1 := by
        have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hSpos.le
        have hne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.2 hSpos).ne'
        field_simp; linarith
      exact_mod_cast hr
  rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
  · have hoff_zero : offMat = 0 := by
      have hterm0 : ∀ j : κ, ∀ k ∈ Finset.univ.erase j, s j * s k = 0 := by
        intro j k hk
        have hnonneg : ∀ j' : κ, 0 ≤ ∑ k' ∈ Finset.univ.erase j', s j' * s k' := fun j' =>
          Finset.sum_nonneg fun k' _ => mul_nonneg (hs j') (hs k')
        have hrow0 : ∑ k' ∈ Finset.univ.erase j, s j * s k' = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => hnonneg j')).1
            (hoff_sum.trans ht_zero.symm) j (Finset.mem_univ j)
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun k' _ => mul_nonneg (hs j) (hs k'))).1 hrow0 k hk
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => ?_
      rw [hterm0 j k hk, zero_smul]
    have hS1 : S ^ 2 = 1 := by linarith
    have hpsi_sep : pureMat ψ ∈ Sep A B := by
      simpa [hoff_zero, hS1] using hnorm_mem
    have htz : t = 0 := ht_zero.symm
    refine ⟨ht0, ?_, ?_⟩
    · simpa [htz] using hpsi_sep
    · simpa [htz, mix] using hpsi_sep
  · let σOpt : Matrix (A × B) (A × B) ℂ := (1 / t) • offMat
    have hσ_mem : σOpt ∈ Sep A B := by
      let pairs : Finset (κ × κ) := Finset.univ.filter fun p => p.1 ≠ p.2
      have hσ_eq : σOpt =
          ∑ p ∈ pairs, ((s p.1 * s p.2) / t) • pureMat (tvec (e p.1) (f p.2)) := by
        simp only [σOpt, offMat, Finset.smul_sum, smul_smul]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        have herase : Finset.univ.erase j = Finset.univ.filter (fun k : κ => k ≠ j) := by
          ext k; simp
        rw [herase, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hjk : j = k
        · simp [hjk]
        · simp [hjk, Ne.symm hjk, div_eq_inv_mul]
      rw [hσ_eq]
      refine (convex_convexHull ℝ _).sum_mem
        (fun p _ => div_nonneg (mul_nonneg (hs p.1) (hs p.2)) ht0) ?_ fun p _ =>
        mem_sep_of_unit_tvec (by simpa using he p.1 p.1) (by simpa using hf p.2 p.2)
      rw [← Finset.sum_div, Finset.sum_filter, Fintype.sum_prod_type]
      have hnum : ∑ j : κ, ∑ k : κ, (if j ≠ k then s j * s k else 0) = t := by
        rw [← hoff_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have herase : Finset.univ.erase j = Finset.univ.filter (fun k : κ => k ≠ j) := by
          ext k; simp
        rw [herase, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by by_cases h : j = k <;> simp [h, Ne.symm]
      rw [hnum, div_self ht_pos.ne']
    have htne : t ≠ 0 := ht_pos.ne'
    refine ⟨ht0, ?_, ?_⟩
    · simp only [htne, ↓reduceIte]
      exact hσ_mem
    · simp only [htne, ↓reduceIte]
      have hmix_eq : mix (pureMat ψ) σOpt t = (1 / S ^ 2 : ℝ) • (pureMat ψ + offMat) := by
        rw [mix, ht1, smul_add, smul_smul]
        congr 1
        have hcoef : t / S ^ 2 * (1 / t) = 1 / S ^ 2 := by field_simp
        rw [hcoef]
      change mix (pureMat ψ) σOpt t ∈ Sep A B
      rw [hmix_eq]
      exact hnorm_mem

/-- **Vidal–Tarrach optimal separable decomposition**: for any normalized bipartite pure state
with Schmidt decomposition `ψ = ∑ k, s_k |e_k⟩|f_k⟩`, `t = (∑ k, s_k)² - 1 ≥ 0` admits an
explicit separable state `σ ∈ Sep A B` with `mix (pureMat ψ) σ t ∈ Sep A B`. -/
theorem exists_mix_mem_sep_pure {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    0 ≤ (∑ k : κ, s k) ^ 2 - 1 ∧
      ∃ σ ∈ Sep A B,
        mix (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) σ ((∑ k : κ, s k) ^ 2 - 1) ∈
          Sep A B := by
  have h := explicit_mix_mem_sep_pure hs hs2 he hf
  exact ⟨h.1, _, h.2.1, h.2.2⟩

/-- **Vidal–Tarrach upper bound**: for any normalized bipartite pure state with Schmidt
decomposition `ψ = ∑ k, s_k |e_k⟩|f_k⟩`, `R(|ψ⟩⟨ψ|) ≤ (∑ k, s_k)² - 1`. -/
theorem stateRob_pure_le {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    stateRob (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) ≤ (∑ k : κ, s k) ^ 2 - 1 :=
  csInf_le ⟨0, fun _ h => h.1⟩ (exists_mix_mem_sep_pure hs hs2 he hf)

/-- **Vidal–Tarrach lower bound (for global state robustness)**: for any normalized bipartite pure
state with Schmidt decomposition `ψ = ∑ k, s_k |e_k⟩|f_k⟩`,
`(∑ k, s_k)² - 1 ≤ R_g(|ψ⟩⟨ψ|)`. -/
theorem le_globalStateRob_pure {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    (∑ k : κ, s k) ^ 2 - 1 ≤
      globalStateRob (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) := by
  classical
  set ψ : A × B → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
  set S : ℝ := ∑ k : κ, s k
  let Φ : A × B → ℂ := ∑ k : κ, tvec (e k) (f k)
  let W : Matrix (A × B) (A × B) ℂ := 1 - pureMat Φ
  let wit : Matrix (A × B) (A × B) ℂ → ℝ := fun M => (W * M).trace.re
  have hwit_add : ∀ M N, wit (M + N) = wit M + wit N := fun M N => by
    simp only [wit, Matrix.mul_add, trace_add, Complex.add_re]
  have hwit_smul : ∀ (c : ℝ) M, wit (c • M) = c * wit M := fun c M => by
    simp only [wit, Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  have hwit_nonneg_sep : ∀ {M : Matrix (A × B) (A × B) ℂ}, M ∈ Sep A B → 0 ≤ wit M := by
    intro M hM
    refine convexHull_min (t := {N | 0 ≤ wit N}) ?_ ?_ hM
    · rintro _ ⟨α, β, hα, hβ, rfl⟩
      change 0 ≤ ((1 - pureMat Φ) * (α ⊗ₖ β)).trace.re
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Matrix.trace_kronecker, hα.2, hβ.2, mul_one,
        Complex.sub_re, Complex.one_re]
      suffices hle : (pureMat Φ * (α ⊗ₖ β)).trace.re ≤ 1 by linarith
      obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hα.1
      obtain ⟨n, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hβ.1
      have htr_u : ∑ i : Fin m, (star (u i) ⬝ᵥ u i).re = 1 := by
        have h := congrArg Complex.re hα.2
        rw [trace_sum, Complex.re_sum, Complex.one_re] at h
        rw [← h]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := trace_pureMat (u i)
        simpa [pureMat] using congrArg Complex.re this.symm
      have htr_v : ∑ j : Fin n, (star (v j) ⬝ᵥ v j).re = 1 := by
        have h := congrArg Complex.re hβ.2
        rw [trace_sum, Complex.re_sum, Complex.one_re] at h
        rw [← h]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := trace_pureMat (v j)
        simpa [pureMat] using congrArg Complex.re this.symm
      have hkron :
          (∑ i : Fin m, vecMulVec (u i) (star (u i))) ⊗ₖ
            (∑ j : Fin n, vecMulVec (v j) (star (v j))) =
          ∑ i : Fin m, ∑ j : Fin n, pureMat (tvec (u i) (v j)) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        simp only [kroneckerMap_apply, Matrix.sum_apply, vecMulVec_apply, pureMat, tvec,
          Pi.star_apply, star_mul']
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hkron, Matrix.mul_sum, trace_sum, Complex.re_sum]
      have hterm : ∀ (i : Fin m) (j : Fin n),
          (pureMat Φ * pureMat (tvec (u i) (v j))).trace.re ≤
            (star (u i) ⬝ᵥ u i).re * (star (v j) ⬝ᵥ v j).re := by
        intro i j
        rw [trace_pureMat_mul_pureMat, star_dot_mul_symm]
        have hdot : star Φ ⬝ᵥ tvec (u i) (v j) =
            ∑ k : κ, (star (e k) ⬝ᵥ u i) * (star (f k) ⬝ᵥ v j) := by
          have hst : star Φ = ∑ k : κ, star (tvec (e k) (f k)) := by
            ext p; simp [Φ, star_sum]
          rw [hst, sum_dotProduct]
          exact Finset.sum_congr rfl fun k _ => dot_tvec _ _ _ _
        rw [hdot]
        have htri : ‖∑ k : κ, (star (e k) ⬝ᵥ u i) * (star (f k) ⬝ᵥ v j)‖ ≤
            ∑ k : κ, ‖star (e k) ⬝ᵥ u i‖ * ‖star (f k) ⬝ᵥ v j‖ := by
          calc ‖∑ k : κ, (star (e k) ⬝ᵥ u i) * (star (f k) ⬝ᵥ v j)‖
              ≤ ∑ k : κ, ‖(star (e k) ⬝ᵥ u i) * (star (f k) ⬝ᵥ v j)‖ := norm_sum_le _ _
            _ = ∑ k : κ, ‖star (e k) ⬝ᵥ u i‖ * ‖star (f k) ⬝ᵥ v j‖ := by
                refine Finset.sum_congr rfl fun k _ => norm_mul _ _
        have hcs : (∑ k : κ, ‖star (e k) ⬝ᵥ u i‖ * ‖star (f k) ⬝ᵥ v j‖) ^ 2 ≤
            (∑ k : κ, ‖star (e k) ⬝ᵥ u i‖ ^ 2) * (∑ k : κ, ‖star (f k) ⬝ᵥ v j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        calc ‖∑ k : κ, (star (e k) ⬝ᵥ u i) * (star (f k) ⬝ᵥ v j)‖ ^ 2
            ≤ (∑ k : κ, ‖star (e k) ⬝ᵥ u i‖ * ‖star (f k) ⬝ᵥ v j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ (∑ k : κ, ‖star (e k) ⬝ᵥ u i‖ ^ 2) * (∑ k : κ, ‖star (f k) ⬝ᵥ v j‖ ^ 2) := hcs
          _ ≤ (star (u i) ⬝ᵥ u i).re * (star (v j) ⬝ᵥ v j).re :=
              mul_le_mul (sum_normSq_dot_le he (u i)) (sum_normSq_dot_le hf (v j))
                (Finset.sum_nonneg fun _ _ => sq_nonneg _) (star_dot_self_nonneg (u i))
      calc ∑ i : Fin m, (pureMat Φ * ∑ j : Fin n, pureMat (tvec (u i) (v j))).trace.re
          = ∑ i : Fin m, ∑ j : Fin n, (pureMat Φ * pureMat (tvec (u i) (v j))).trace.re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, (star (u i) ⬝ᵥ u i).re * (star (v j) ⬝ᵥ v j).re :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (∑ i : Fin m, (star (u i) ⬝ᵥ u i).re) * (∑ j : Fin n, (star (v j) ⬝ᵥ v j).re) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [htr_u, htr_v, mul_one]
    · intro x hx y hy a b ha hb _
      change 0 ≤ wit (a • x + b • y)
      rw [hwit_add, hwit_smul, hwit_smul]
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hwit_le_one : ∀ {σ : Matrix (A × B) (A × B) ℂ}, IsDensity σ → wit σ ≤ 1 := by
    intro σ hσ
    change ((1 - pureMat Φ) * σ).trace.re ≤ 1
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, hσ.2, Complex.sub_re, Complex.one_re]
    have hnonneg : 0 ≤ (pureMat Φ * σ).trace.re :=
      (pureMat_posSemidef Φ).re_trace_mul_nonneg hσ.1
    linarith
  have hwit_psi : wit (pureMat ψ) = 1 - S ^ 2 := by
    have hpsi_norm : star ψ ⬝ᵥ ψ = 1 := by
      have hst : star ψ = ∑ j : κ, (s j : ℂ) • star (tvec (e j) (f j)) := by
        ext p; simp [ψ, star_sum]
      rw [hst, sum_dotProduct]
      simp only [ψ, dotProduct_sum, smul_dotProduct, dotProduct_smul, dot_tvec, he, hf,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have : ∑ k : κ, (s k : ℂ) * (s k : ℂ) = ((∑ k : κ, s k ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [sq, Complex.ofReal_mul]
      rw [this, hs2, Complex.ofReal_one]
    have hdot : star Φ ⬝ᵥ ψ = (S : ℂ) := by
      have hst : star Φ = ∑ j : κ, star (tvec (e j) (f j)) := by
        ext p; simp [Φ, star_sum]
      rw [hst, sum_dotProduct]
      simp only [ψ, dotProduct_sum, dotProduct_smul, dot_tvec, he, hf, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (Complex.ofReal_sum _ _).symm
    change ((1 - pureMat Φ) * pureMat ψ).trace.re = 1 - S ^ 2
    rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_pureMat, hpsi_norm,
      trace_pureMat_mul_pureMat, Complex.sub_re, Complex.one_re, star_dot_mul_symm, hdot,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hne : {t | 0 ≤ t ∧ ∃ σ, IsDensity σ ∧ mix (pureMat ψ) σ t ∈ Sep A B}.Nonempty := by
    obtain ⟨ht0, σ, hσ, hmix⟩ := exists_mix_mem_sep_pure hs hs2 he hf
    exact ⟨S ^ 2 - 1, ht0, σ, isDensity_of_mem_sep hσ, hmix⟩
  refine le_csInf hne ?_
  rintro t ⟨ht, σ, hσ, hmix⟩
  have h0 := hwit_nonneg_sep hmix
  have h1 := hwit_le_one hσ
  rw [mix, hwit_add, hwit_smul, hwit_smul, hwit_psi] at h0
  have ht1 : 0 < 1 + t := by linarith
  have h2 : 0 ≤ (1 - S ^ 2) + t * wit σ := by
    have := mul_nonneg h0 ht1.le
    field_simp at this
    linarith
  nlinarith

/-- **Vidal–Tarrach exact robustness of entanglement** (Phys. Rev. A 59, 141 (1999), eq. (16);
Harrow–Nielsen, arXiv:quant-ph/0301108, eq. (41)): for every normalized pure bipartite state with
Schmidt decomposition `ψ = ∑ k, s_k |e_k⟩|f_k⟩`, `R(|ψ⟩⟨ψ|) = (∑ k, s_k)² - 1`. -/
theorem stateRob_pure_eq {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    stateRob (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) = (∑ k : κ, s k) ^ 2 - 1 := by
  have hne : {t | 0 ≤ t ∧ ∃ σ ∈ Sep A B,
      mix (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) σ t ∈ Sep A B}.Nonempty :=
    ⟨_, exists_mix_mem_sep_pure hs hs2 he hf⟩
  exact le_antisymm (stateRob_pure_le hs hs2 he hf)
    ((le_globalStateRob_pure hs hs2 he hf).trans (globalStateRob_le_stateRob hne))

/-- **Global state robustness equals separable robustness on pure states** (Harrow–Nielsen,
arXiv:quant-ph/0301108, eq. (43)): `R_g(|ψ⟩⟨ψ|) = (∑ k, s_k)² - 1`. -/
theorem globalStateRob_pure_eq {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k) (hs2 : ∑ k : κ, s k ^ 2 = 1)
    {e : κ → A → ℂ} (he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0)
    {f : κ → B → ℂ} (hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) :
    globalStateRob (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) =
      (∑ k : κ, s k) ^ 2 - 1 := by
  have hne : {t | 0 ≤ t ∧ ∃ σ ∈ Sep A B,
      mix (pureMat (∑ k : κ, (s k : ℂ) • tvec (e k) (f k))) σ t ∈ Sep A B}.Nonempty :=
    ⟨_, exists_mix_mem_sep_pure hs hs2 he hf⟩
  exact le_antisymm ((globalStateRob_le_stateRob hne).trans (stateRob_pure_le hs hs2 he hf))
    (le_globalStateRob_pure hs hs2 he hf)

end MainTheorem

/-! ### Intrinsic Schmidt decomposition for every normalized pure state -/

section Schmidt

universe u v

/-- Coefficient matrix `M_ψ (a, b) = ψ (a, b)` of a bipartite state vector `ψ : A × B → ℂ`. -/
def coeffMat {A B : Type*} (ψ : A × B → ℂ) : Matrix A B ℂ := Matrix.of fun a b => ψ (a, b)

/-- Reduced density matrix `ρ_A = tr_B |ψ⟩⟨ψ| = M_ψ M_ψᴴ`. -/
def reducedLeft {A B : Type*} [Fintype B] (ψ : A × B → ℂ) : Matrix A A ℂ :=
  coeffMat ψ * (coeffMat ψ)ᴴ

theorem reducedLeft_posSemidef {A B : Type*} [Finite A] [Fintype B] (ψ : A × B → ℂ) :
    (reducedLeft ψ).PosSemidef := by
  have h : reducedLeft ψ = ((coeffMat ψ)ᴴ)ᴴ * (coeffMat ψ)ᴴ := by
    simp [reducedLeft]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self (coeffMat ψ)ᴴ

theorem trace_reducedLeft {A B : Type*} [Fintype A] [Fintype B] (ψ : A × B → ℂ) :
    (reducedLeft ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [reducedLeft, coeffMat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    conjTranspose_apply, Matrix.of_apply, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
    Complex.star_def]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- **Existence of the Schmidt decomposition** for every normalized pure bipartite state `ψ`:
there is a finite index type `κ = {k : A // 0 < λ_k}` of positive eigenvalues of `ρ_A`,
with `s_k = √λ_k > 0`, orthonormal vectors `e_k : A → ℂ`, `f_k : B → ℂ`, such that
`ψ = ∑ k : κ, s_k • (e_k ⊗ f_k)` and `∑ k : κ, s_k = ∑ a : A, √λ_a`. -/
theorem exists_schmidt {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq A]
    {ψ : A × B → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (s : κ → ℝ) (e : κ → A → ℂ)
      (f : κ → B → ℂ),
      (∀ k, 0 ≤ s k) ∧
      (∑ k : κ, s k ^ 2 = 1) ∧
      (∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0) ∧
      (∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0) ∧
      (ψ = ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)) ∧
      (∑ k : κ, s k =
        ∑ a : A, Real.sqrt ((reducedLeft_posSemidef ψ).isHermitian.eigenvalues a)) := by
  classical
  have hρ : (reducedLeft ψ).PosSemidef := reducedLeft_posSemidef ψ
  have hH : (reducedLeft ψ).IsHermitian := hρ.isHermitian
  set U : Matrix A A ℂ := (hH.eigenvectorUnitary : Matrix A A ℂ)
  set lam : A → ℝ := hH.eigenvalues
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hlam_nonneg : ∀ a, 0 ≤ lam a := hρ.eigenvalues_nonneg
  have hspec : reducedLeft ψ = U * diagonal (fun a => (lam a : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      using hH.spectral_theorem
  let ev : A → A → ℂ := fun k a => U a k
  have hev_orth : ∀ j k : A, star (ev j) ⬝ᵥ ev k = if j = k then 1 else 0 := by
    intro j k
    have hjk := congrFun (congrFun hU_mul j) k
    simpa [ev, Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply,
      Complex.star_def] using hjk
  let g₀ : A → B → ℂ := fun k => (coeffMat ψ)ᴴ *ᵥ ev k
  let g : A → B → ℂ := fun k => star (g₀ k)
  have hg₀_orth : ∀ j k : A, star (g₀ j) ⬝ᵥ g₀ k = if j = k then (lam k : ℂ) else 0 := by
    intro j k
    have h1 : star (g₀ j) ⬝ᵥ g₀ k = star (ev j) ⬝ᵥ (reducedLeft ψ *ᵥ ev k) := by
      simp only [g₀, reducedLeft, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
        conjTranspose_apply, star_star, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      refine Finset.sum_congr rfl fun b _ => by ring
    have h2 : reducedLeft ψ *ᵥ ev k = (lam k : ℂ) • ev k := by
      ext a
      rw [hspec]
      have hmul : (U * diagonal (fun x => (lam x : ℂ)) * Uᴴ) *ᵥ ev k =
          (U * diagonal (fun x => (lam x : ℂ))) *ᵥ (Uᴴ *ᵥ ev k) := by
        rw [Matrix.mulVec_mulVec]
      have hUk : Uᴴ *ᵥ ev k = Pi.single k 1 := by
        ext j
        have := hev_orth j k
        simpa [ev, mulVec, dotProduct, conjTranspose_apply, Pi.single_apply, eq_comm] using this
      rw [hmul, hUk, ← Matrix.mulVec_mulVec]
      simp [ev, mulVec, dotProduct, diagonal_apply, Pi.single_apply, mul_comm]
    rw [h1, h2, dotProduct_smul, hev_orth j k, smul_eq_mul]
    split_ifs <;> simp
  have hg_orth : ∀ j k : A, star (g j) ⬝ᵥ g k = if j = k then (lam k : ℂ) else 0 := by
    intro j k
    have : star (g j) ⬝ᵥ g k = star (g₀ k) ⬝ᵥ g₀ j := by
      simp only [g, star_star, dotProduct_comm]
    rw [this, hg₀_orth k j]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  have hsum_lam : ∑ a : A, lam a = 1 := by
    have htr : (reducedLeft ψ).trace = ∑ a : A, (lam a : ℂ) := by
      rw [hspec, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
    have htr1 : (reducedLeft ψ).trace = 1 := by rw [trace_reducedLeft, hψ]
    have hre := congrArg Complex.re (htr.symm.trans htr1)
    simpa [Complex.re_sum] using hre
  let κ : Type u := {a : A // 0 < lam a}
  let s : κ → ℝ := fun k => Real.sqrt (lam k.val)
  let e : κ → A → ℂ := fun k => ev k.val
  let f : κ → B → ℂ := fun k => ((s k : ℝ) : ℂ)⁻¹ • g k.val
  refine ⟨κ, inferInstance, inferInstance, s, e, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; exact Real.sqrt_nonneg _
  · calc ∑ k : κ, s k ^ 2 = ∑ k : κ, lam k.val :=
          Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hlam_nonneg k.val)
      _ = ∑ a ∈ Finset.univ.filter (fun a : A => 0 < lam a), lam a := by
          rw [Finset.sum_subtype (Finset.univ.filter (fun a : A => 0 < lam a))
            (p := fun a : A => 0 < lam a) (fun _ => by simp)]
      _ = ∑ a : A, lam a := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
          have hle : lam a ≤ 0 := not_lt.1 (by simpa using ha)
          exact le_antisymm hle (hlam_nonneg a)
      _ = 1 := hsum_lam
  · intro j k
    have := hev_orth j.val k.val
    by_cases hjk : j = k
    · subst hjk; simpa using this
    · have hval : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
      simpa [hjk, hval] using this
  · intro j k
    have hsj : (s j : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 j.property).ne'
    have hsk : (s k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 k.property).ne'
    have hst : star (f j) = ((s j : ℝ) : ℂ)⁻¹ • star (g j.val) := by
      ext b; simp [f]
    rw [hst, smul_dotProduct, dotProduct_smul, hg_orth j.val k.val, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      have hsq : ((s j : ℝ) : ℂ) * ((s j : ℝ) : ℂ) = (lam j.val : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nonneg j.val)]
      rw [← hsq]
      field_simp
    · have hval : j.val ≠ k.val := fun h => hjk (Subtype.ext h)
      simp [hjk, hval]
  · ext ⟨a, b⟩
    simp only [Finset.sum_apply, Pi.smul_apply, tvec, smul_eq_mul]
    have hterm : ∀ k : κ,
        (s k : ℂ) * (e k a * f k b) = ev k.val a * g k.val b := by
      intro k
      have hsk : (s k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 k.property).ne'
      simp only [e, f, Pi.smul_apply, smul_eq_mul]
      field_simp
    simp_rw [hterm]
    have hsub1 : ∑ k : κ, ev k.val a * g k.val b =
        ∑ k ∈ Finset.univ.filter (fun x : A => 0 < lam x), ev k a * g k b :=
      (Finset.sum_subtype (Finset.univ.filter (fun x : A => 0 < lam x))
        (p := fun x : A => 0 < lam x) (fun _ => by simp) (fun k => ev k a * g k b)).symm
    rw [hsub1]
    have hsum_all :
        ∑ k ∈ Finset.univ.filter (fun x : A => 0 < lam x), ev k a * g k b =
        ∑ k : A, ev k a * g k b := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hlam0 : lam k = 0 := le_antisymm (not_lt.1 (by simpa using hk)) (hlam_nonneg k)
      have hgk0 : g k b = 0 := by
        have hnorm := hg_orth k k
        simp only [↓reduceIte, hlam0, Complex.ofReal_zero] at hnorm
        have hre := congrArg Complex.re hnorm
        rw [star_dot_self_eq_sum_normSq, Complex.zero_re] at hre
        have hsq0 : ‖g k b‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hre b (Finset.mem_univ b)
        exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
      rw [hgk0, mul_zero]
    rw [hsum_all]
    have hcomp : ∑ k : A, ev k a * g k b = ((U * Uᴴ) * coeffMat ψ) a b := by
      simp only [ev, g, g₀, mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
        Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hcomp, hUU, Matrix.one_mul]
    rfl
  · have hsub2 : ∑ k : κ, s k =
        ∑ a ∈ Finset.univ.filter (fun x : A => 0 < lam x), Real.sqrt (lam a) :=
      (Finset.sum_subtype (Finset.univ.filter (fun x : A => 0 < lam x))
        (p := fun x : A => 0 < lam x) (fun _ => by simp) (fun a => Real.sqrt (lam a))).symm
    rw [hsub2]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha => ?_
    have hlam0 : lam a = 0 := le_antisymm (not_lt.1 (by simpa using ha)) (hlam_nonneg a)
    simp [hlam0]

/-- **Intrinsic Vidal–Tarrach formula**: for every normalized bipartite pure state `ψ : A × B → ℂ`,
`R(|ψ⟩⟨ψ|) = (∑ a, √λ_a)² - 1`, where `λ_a` are the eigenvalues of `ρ_A = tr_B |ψ⟩⟨ψ|`. -/
theorem stateRob_pure_eq_sum_sqrt_eigenvalues {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {ψ : A × B → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    stateRob (pureMat ψ) =
      (∑ a : A, Real.sqrt ((reducedLeft_posSemidef ψ).isHermitian.eigenvalues a)) ^ 2 - 1 := by
  obtain ⟨κ, _, _, s, e, f, hs, hs2, he, hf, hψeq, hsum⟩ := exists_schmidt hψ
  conv_lhs => rw [hψeq]
  rw [stateRob_pure_eq hs hs2 he hf, hsum]

/-- **Intrinsic global state robustness on pure states** (Harrow–Nielsen, eq. (43)):
`R_g(|ψ⟩⟨ψ|) = R(|ψ⟩⟨ψ|) = (∑ a, √λ_a)² - 1`. -/
theorem globalStateRob_pure_eq_sum_sqrt_eigenvalues {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] {ψ : A × B → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    globalStateRob (pureMat ψ) =
      (∑ a : A, Real.sqrt ((reducedLeft_posSemidef ψ).isHermitian.eigenvalues a)) ^ 2 - 1 := by
  obtain ⟨κ, _, _, s, e, f, hs, hs2, he, hf, hψeq, hsum⟩ := exists_schmidt hψ
  conv_lhs => rw [hψeq]
  rw [globalStateRob_pure_eq hs hs2 he hf, hsum]

theorem globalStateRob_pure_eq_stateRob {A B : Type*} [Fintype A] [Fintype B]
    {ψ : A × B → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    globalStateRob (pureMat ψ) = stateRob (pureMat ψ) := by
  classical
  rw [globalStateRob_pure_eq_sum_sqrt_eigenvalues hψ, stateRob_pure_eq_sum_sqrt_eigenvalues hψ]

end Schmidt

end VidalTarrach
