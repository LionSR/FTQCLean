/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenControlled
import Mathlib.Analysis.Convex.Topology

/-!
# Exact gate robustness and complete separation classification for all qubit-controlled unitaries

This file completely resolves the operational gate robustnesses `R_g(C-V)` and `R_s(C-V)` for
**every** qubit-controlled unitary `C-V = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on `ℂ² ⊗ ℂ^B` in every finite
dimension `|B| ≥ 1`, closing the remaining open case for general `C-V` in Harrow–Nielsen's
inequalities (73)–(74) (arXiv:quant-ph/0301108, §V.B):

1. **Spectral theorem for all finite-dimensional unitary matrices**
   (`HarrowNielsen.exists_unitary_diag_comm_hermitian`,
   `HarrowNielsen.exists_unitary_diag_of_unitary`):
   every pair of commuting Hermitian matrices admits simultaneous unitary diagonalization, so every
   `V ∈ U(B)` factors as `V = U * diagonal lam * Uᴴ` with `U ∈ U(B)` and `‖lam b‖ = 1`.

2. **Product-input monotonicity of operational gate robustness**
   (`HarrowNielsen.globalStateRob_apply_prod_le_opGlobalRob`,
   `HarrowNielsen.stateRob_apply_prod_le_opSepRob`):
   for every CPTP operation `E` and every product density matrix `α ⊗ β`,
   `R_g(E(α ⊗ β)) ≤ R_g(E)` and `R(E(α ⊗ β)) ≤ R_s(E)`. Applied to `E = krausOp (cGate V)` on
   `|+⟩⟨+| ⊗ |x⟩⟨x|`, this gives the universal lower bound
   `√(1 - |⟨x|V|x⟩|²) ≤ R_g(C-V)` for every unit vector `x : B → ℂ`.

3. **Explicit 5-Kraus separable channel upper bound**
   (`HarrowNielsen.opSepRob_cGate_le_of_arc_bound`):
   whenever all eigenvalues `lam b` of `V` lie in a closed circular arc `Re(μ* lam b) ≥ c > 0`,
   an explicit 3-Kraus separable CPTP noise channel `F` (mixing with `U'` into a 5-Kraus
   separable CP map via four-phase polarization and diagonal slack completion) proves
   `R_s(C-V) ≤ √(1 - c²)`.

4. **Complete exact formula for all qubit-controlled unitaries**
   (`HarrowNielsen.cGate_opRob_eq`, `HarrowNielsen.cGate_opGlobalRob_eq_opSepRob`):
   defining the coordinate-free numerical-range origin distance
   `numRangeDistZero V = inf_{‖x‖=1} |⟨x|V|x⟩|` (equal to `dist(0, conv(spec V))`), every
   `V ∈ U(B)` satisfies
   `R_g(C-V) = R_s(C-V) = √(1 - (numRangeDistZero V)²)`.
   In particular, `R_g(C-V) = R_s(C-V)` always holds for every qubit-controlled unitary.

5. **Coordinate-free exact iff classification of strict separation in Harrow–Nielsen (73)–(74)**
   (`HarrowNielsen.cGate_stateRob_eq_opGlobalRob_iff`, `HarrowNielsen.cGate_strict_sep_iff`,
   `HarrowNielsen.cGate_strict_sep_of_odd_card`, `HarrowNielsen.cGate_single_phase_exact_rob`):
   letting `z = tr(V) / |B|`,
   `R(ρ(C-V)) = R_g(C-V) = R_s(C-V)  ↔  z* V + z Vᴴ = 2 ‖z‖² I_B`.
   Consequently, in every odd dimension `|B|`, **every** non-scalar, non-traceless unitary `V`
   exhibits strict separation `R(ρ(C-V)) < R_g(C-V) = R_s(C-V)`, and every single-phase gate
   `V = diag(λ, 1, …, 1)` has exact operational robustness
   `R_g(C-V) = R_s(C-V) = ‖1 - λ‖ / 2`.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder InnerProductSpace

namespace HarrowNielsen

/-! ### Simultaneous unitary diagonalization of commuting Hermitian and unitary matrices -/

section UnitarySpectral

/-- A Hermitian complex matrix induces a symmetric linear operator on `EuclideanSpace ℂ n`. -/
private theorem isSymmetric_toEuclideanLin_complex {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : Aᴴ = A) :
    (Matrix.toEuclideanLin A).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin]
  change y.ofLp ⬝ᵥ star (A *ᵥ x.ofLp) = (A *ᵥ y.ofLp) ⬝ᵥ star x.ofLp
  calc y.ofLp ⬝ᵥ star (A *ᵥ x.ofLp)
      = y.ofLp ⬝ᵥ (star x.ofLp ᵥ* Aᴴ) := by rw [Matrix.star_mulVec]
    _ = (star x.ofLp ᵥ* Aᴴ) ⬝ᵥ y.ofLp := dotProduct_comm _ _
    _ = star x.ofLp ⬝ᵥ (Aᴴ *ᵥ y.ofLp) := by rw [dotProduct_mulVec]
    _ = (A *ᵥ y.ofLp) ⬝ᵥ star x.ofLp := by rw [hA, dotProduct_comm]

/-- Simultaneous orthonormal eigenbasis on an invariant subspace for two commuting Hermitian
operators on a finite-dimensional complex inner product space. -/
private theorem exists_orthonormal_common_eigenvectors_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T₁ T₂ : E →ₗ[ℂ] E} (hT₁ : T₁.IsSymmetric) (hT₂ : T₂.IsSymmetric)
    (hcomm : T₁ ∘ₗ T₂ = T₂ ∘ₗ T₁) :
    ∀ (m : ℕ) (V : Submodule ℂ E),
      Module.finrank ℂ V = m →
      (∀ v ∈ V, T₁ v ∈ V) →
      (∀ v ∈ V, T₂ v ∈ V) →
      ∃ (u : Fin m → E) (μ₁ μ₂ : Fin m → ℝ),
        (∀ i, u i ∈ V) ∧ Orthonormal ℂ u ∧
        (∀ i, T₁ (u i) = (μ₁ i : ℂ) • u i) ∧ (∀ i, T₂ (u i) = (μ₂ i : ℂ) • u i)
  | 0, _, _, _, _ =>
      ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0,
        ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, V, hdim, hV₁, hV₂ => by
      have hsym₁ : (T₁.restrict hV₁).IsSymmetric := hT₁.restrict_invariant hV₁
      let b₁ := hsym₁.eigenvectorBasis hdim
      let a : ℝ := hsym₁.eigenvalues hdim 0
      let v₀ : V := b₁ 0
      have hv₀_eig : T₁ (v₀ : E) = (a : ℂ) • (v₀ : E) :=
        congrArg Subtype.val (hsym₁.apply_eigenvectorBasis hdim 0)
      have hv₀_norm : ‖(v₀ : E)‖ = 1 := b₁.orthonormal.1 0
      have hv₀_ne : (v₀ : E) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
      let W : Submodule ℂ E := V ⊓ LinearMap.ker (T₁ - (a : ℂ) • LinearMap.id)
      have hv₀_W : (v₀ : E) ∈ W := by
        refine ⟨v₀.property, ?_⟩
        simp [LinearMap.mem_ker, hv₀_eig]
      have hW_pos : 0 < Module.finrank ℂ W :=
        Module.finrank_pos_iff.2 ⟨⟨⟨(v₀ : E), hv₀_W⟩, 0, fun h =>
          hv₀_ne (congrArg Subtype.val h)⟩⟩
      have hW₂ : ∀ w ∈ W, T₂ w ∈ W := by
        rintro w ⟨hwV, hwK⟩
        have hT₁w : T₁ w = (a : ℂ) • w := sub_eq_zero.1 (LinearMap.mem_ker.1 hwK)
        refine ⟨hV₂ w hwV, ?_⟩
        have hcomm_w : T₁ (T₂ w) = T₂ (T₁ w) :=
          congrArg (fun f : E →ₗ[ℂ] E => f w) hcomm
        simp [LinearMap.mem_ker, hcomm_w, hT₁w]
      have hsym₂ : (T₂.restrict hW₂).IsSymmetric := hT₂.restrict_invariant hW₂
      let b₂ := hsym₂.eigenvectorBasis rfl
      let i₀ : Fin (Module.finrank ℂ W) := ⟨0, hW_pos⟩
      let b : ℝ := hsym₂.eigenvalues rfl i₀
      let vW : W := b₂ i₀
      let v : E := vW.val
      have hv_V : v ∈ V := vW.property.1
      have hv_eig₁ : T₁ v = (a : ℂ) • v := sub_eq_zero.1 (LinearMap.mem_ker.1 vW.property.2)
      have hv_eig₂ : T₂ v = (b : ℂ) • v :=
        congrArg Subtype.val (hsym₂.apply_eigenvectorBasis rfl i₀)
      have hv_norm : ‖v‖ = 1 := b₂.orthonormal.1 i₀
      let V' : Submodule ℂ E := V ⊓ (Submodule.span ℂ ({v} : Set E))ᗮ
      have hV'₁ : ∀ w ∈ V', T₁ w ∈ V' := by
        rintro w ⟨hwV, hwO⟩
        refine ⟨hV₁ w hwV, (Submodule.mem_orthogonal _ _).2 fun x hx => ?_⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have hvw : ⟪v, w⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hwO v (Submodule.subset_span (Set.mem_singleton v))
        rw [inner_smul_left, ← hT₁ v w, hv_eig₁, inner_smul_left, hvw]
        simp
      have hV'₂ : ∀ w ∈ V', T₂ w ∈ V' := by
        rintro w ⟨hwV, hwO⟩
        refine ⟨hV₂ w hwV, (Submodule.mem_orthogonal _ _).2 fun x hx => ?_⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
        have hvw : ⟪v, w⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ _).1 hwO v (Submodule.subset_span (Set.mem_singleton v))
        rw [inner_smul_left, ← hT₂ v w, hv_eig₂, inner_smul_left, hvw]
        simp
      have hV'_dim : Module.finrank ℂ V' = m := by
        let φ : V →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp V.subtype
        have hφv : φ ⟨v, hv_V⟩ = 1 := by
          change ⟪v, v⟫_ℂ = 1
          rw [inner_self_eq_norm_sq_to_K, hv_norm]
          norm_num
        have hφ_surj : LinearMap.range φ = ⊤ := by
          rw [eq_top_iff]
          intro r _
          refine ⟨r • ⟨v, hv_V⟩, ?_⟩
          rw [map_smul, hφv, smul_eq_mul, mul_one]
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        rw [hφ_surj, finrank_top, Module.finrank_self, hdim] at hrk
        let eKer : V' ≃ₗ[ℂ] LinearMap.ker φ :=
          { toFun := fun x =>
              ⟨⟨x.val, x.property.1⟩, by
                change ⟪v, x.val⟫_ℂ = 0
                exact (Submodule.mem_orthogonal _ _).1 x.property.2 v
                  (Submodule.subset_span (Set.mem_singleton v))⟩
            invFun := fun y =>
              ⟨y.val.val, ⟨y.val.property, (Submodule.mem_orthogonal _ _).2 fun z hz => by
                obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
                have hy0 : ⟪v, y.val.val⟫_ℂ = 0 := y.property
                rw [inner_smul_left, hy0, mul_zero]⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [eKer.finrank_eq]
        omega
      obtain ⟨u', μ₁', μ₂', hu'V', hu'orth, hu'₁, hu'₂⟩ :=
        exists_orthonormal_common_eigenvectors_complex hT₁ hT₂ hcomm m V' hV'_dim hV'₁ hV'₂
      refine ⟨Fin.cons v u', Fin.cons a μ₁', Fin.cons b μ₂', ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hv_V (fun j => (hu'V' j).1) i
      · refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · refine Fin.cases hv_norm (fun j => hu'orth.1 j) i
        · cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j' =>
              exact (Submodule.mem_orthogonal _ _).1 (hu'V' j').2 v
                (Submodule.subset_span (Set.mem_singleton v))
          | succ i' =>
            cases j using Fin.cases with
            | zero =>
              have h0 : ⟪v, u' i'⟫_ℂ = 0 :=
                (Submodule.mem_orthogonal _ _).1 (hu'V' i').2 v
                  (Submodule.subset_span (Set.mem_singleton v))
              simp only [Fin.cons_zero, Fin.cons_succ]
              rw [← inner_conj_symm, h0, map_zero]
            | succ j' =>
              exact hu'orth.2 (fun heq => hij (congrArg Fin.succ heq))
      · intro i
        refine Fin.cases hv_eig₁ (fun j => hu'₁ j) i
      · intro i
        refine Fin.cases hv_eig₂ (fun j => hu'₂ j) i

/-- **Simultaneous unitary diagonalization of commuting Hermitian matrices**:
for any finite type `B` and commuting Hermitian `A, C : Matrix B B ℂ` (`Aᴴ = A`, `Cᴴ = C`,
`A * C = C * A`), there exist `U ∈ U(B)` and `a, c : B → ℝ` such that
`Uᴴ * A * U = diagonal (fun k => (a k : ℂ))` and `Uᴴ * C * U = diagonal (fun k => (c k : ℂ))`. -/
theorem exists_unitary_diag_comm_hermitian {B : Type*} [Fintype B] [DecidableEq B]
    {A C : Matrix B B ℂ} (hA : Aᴴ = A) (hC : Cᴴ = C) (hAC : A * C = C * A) :
    ∃ (U : Matrix B B ℂ) (a c : B → ℝ),
      U ∈ Matrix.unitaryGroup B ℂ ∧
      Uᴴ * A * U = Matrix.diagonal (fun k => (a k : ℂ)) ∧
      Uᴴ * C * U = Matrix.diagonal (fun k => (c k : ℂ)) := by
  have hcomm : Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin C =
      Matrix.toEuclideanLin C ∘ₗ Matrix.toEuclideanLin A := by
    ext x i
    simp only [LinearMap.comp_apply, Matrix.toEuclideanLin]
    change (A *ᵥ (C *ᵥ x.ofLp)) i = (C *ᵥ (A *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAC]
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ B)) = Fintype.card B := by
    rw [finrank_top, finrank_euclideanSpace]
  obtain ⟨u, μ₁, μ₂, _, horth, h₁, h₂⟩ :=
    exists_orthonormal_common_eigenvectors_complex
      (isSymmetric_toEuclideanLin_complex hA) (isSymmetric_toEuclideanLin_complex hC)
      hcomm (Fintype.card B) ⊤ htop (fun _ _ => trivial) (fun _ _ => trivial)
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let U : Matrix B B ℂ := Matrix.of fun i j => (u (e j)).ofLp i
  have hdot : ∀ j k : B,
      star (fun i => U i j) ⬝ᵥ (fun i => U i k) = if j = k then 1 else 0 := by
    intro j k
    have hinner : ⟪u (e j), u (e k)⟫_ℂ = star (fun i => U i j) ⬝ᵥ (fun i => U i k) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, U, Matrix.of_apply]
      exact dotProduct_comm _ _
    rw [← hinner, orthonormal_iff_ite.1 horth]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, e.injective.ne hjk]
  have hU : U ∈ Matrix.unitaryGroup B ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext j k
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply]
    exact hdot j k
  have hAU : ∀ k : B, A *ᵥ (fun i => U i k) = (μ₁ (e k) : ℂ) • (fun i => U i k) := by
    intro k
    have h := congrArg WithLp.ofLp (h₁ (e k))
    simpa [Matrix.toEuclideanLin, U] using h
  have hCU : ∀ k : B, C *ᵥ (fun i => U i k) = (μ₂ (e k) : ℂ) • (fun i => U i k) := by
    intro k
    have h := congrArg WithLp.ofLp (h₂ (e k))
    simpa [Matrix.toEuclideanLin, U] using h
  refine ⟨U, fun k => μ₁ (e k), fun k => μ₂ (e k), hU, ?_, ?_⟩
  · ext j k
    have hmul : (Uᴴ * A * U) j k = star (fun i => U i j) ⬝ᵥ (A *ᵥ (fun i => U i k)) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply]
    rw [hmul, hAU k, dotProduct_smul, hdot j k, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  · ext j k
    have hmul : (Uᴴ * C * U) j k = star (fun i => U i j) ⬝ᵥ (C *ᵥ (fun i => U i k)) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply]
    rw [hmul, hCU k, dotProduct_smul, hdot j k, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]

/-- **Spectral theorem for every finite-dimensional unitary matrix**:
every `V ∈ Matrix.unitaryGroup B ℂ` factors as `V = U * diagonal lam * Uᴴ` with
`U ∈ Matrix.unitaryGroup B ℂ` and `∀ k, ‖lam k‖ = 1`. -/
theorem exists_unitary_diag_of_unitary {B : Type*} [Fintype B] [DecidableEq B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    ∃ (U : Matrix B B ℂ) (lam : B → ℂ),
      U ∈ Matrix.unitaryGroup B ℂ ∧ (∀ k, ‖lam k‖ = 1) ∧
      V = U * Matrix.diagonal lam * Uᴴ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  let A : Matrix B B ℂ := ((2 : ℂ)⁻¹) • (V + Vᴴ)
  let C : Matrix B B ℂ := (-Complex.I * (2 : ℂ)⁻¹) • (V - Vᴴ)
  have hA : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_inv₀, map_ofNat]
    rw [add_comm]
  have hC : Cᴴ = C := by
    simp only [C, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      map_inv₀, map_ofNat, neg_neg]
    ext i j; simp; ring
  have hAC : A * C = C * A := by
    ext i j
    simp only [A, C, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, hVV, hVV', Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul]
    ring
  have hV_eq : V = A + Complex.I • C := by
    ext i j
    simp only [A, C, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * (-Complex.I) = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc V i j = (2 : ℂ)⁻¹ * (V i j + Vᴴ i j) + (2 : ℂ)⁻¹ * (V i j - Vᴴ i j) := by ring
      _ = (2 : ℂ)⁻¹ * (V i j + Vᴴ i j) +
            Complex.I * (-Complex.I * (2 : ℂ)⁻¹ * (V i j - Vᴴ i j)) := by
          rw [show Complex.I * (-Complex.I * (2 : ℂ)⁻¹ * (V i j - Vᴴ i j)) =
              (Complex.I * (-Complex.I)) * ((2 : ℂ)⁻¹ * (V i j - Vᴴ i j)) by ring, hI2, one_mul]
  obtain ⟨U, a, c, hU, hAU, hCU⟩ := exists_unitary_diag_comm_hermitian hA hC hAC
  let lam : B → ℂ := fun k => (a k : ℂ) + Complex.I * (c k : ℂ)
  have hU_mul : Uᴴ * V * U = Matrix.diagonal lam := by
    rw [hV_eq, Matrix.mul_add, Matrix.add_mul, hAU, Matrix.mul_smul, Matrix.smul_mul, hCU]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [lam]
    · simp [hij]
  have hlam : ∀ k, ‖lam k‖ = 1 := by
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hdiag_u : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
      calc (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam
          = (Uᴴ * V * U)ᴴ * (Uᴴ * V * U) := by rw [hU_mul]
        _ = Uᴴ * Vᴴ * (U * Uᴴ) * V * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
        _ = Uᴴ * (Vᴴ * V) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hVV, Matrix.mul_one, hUU]
    intro k
    have hk := congrArg Complex.re (congrFun (congrFun hdiag_u k) k)
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hk
    nlinarith [norm_nonneg (lam k)]
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨U, lam, hU, hlam, ?_⟩
  calc V = (U * Uᴴ) * V * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * V * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal lam * Uᴴ := by rw [hU_mul]

end UnitarySpectral

/-! ### Product-input monotonicity and universal lower bound for `C-V` -/

section ProductInputLowerBound

private theorem posSemidef_sum {ι n : Type*} (s : Finset ι) {f : ι → Matrix n n ℂ}
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem trace_posSemidef_re {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    0 ≤ M.trace.re ∧ M.trace = (M.trace.re : ℂ) := by
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have htr : (∑ i : Fin m, vecMulVec (u i) (star (u i))).trace =
      ((∑ i : Fin m, ∑ x : n, ‖u i x‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (pureMat (u i)).trace = _
    rw [trace_pureMat, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow]
  refine ⟨?_, ?_⟩
  · rw [htr, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [htr, Complex.ofReal_re]

private theorem eq_zero_of_posSemidef_trace_zero {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) (h0 : M.trace.re = 0) : M = 0 := by
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hre : ∑ i : Fin m, ∑ x : n, ‖u i x‖ ^ 2 = 0 := by
    rw [← h0, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ x : n, ‖u i x‖ ^ 2) = (pureMat (u i)).trace.re
    rw [trace_pureMat, Matrix.dotProduct_star_self_re]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : ∑ x : n, ‖u i x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 hre i (Finset.mem_univ i)
  have hu : u i = 0 := by
    ext x
    have hx : ‖u i x‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hi x (Finset.mem_univ x)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
  simp [hu]

private theorem posSemidef_kronecker {A B : Type*} [Finite A] [Finite B]
    {α : Matrix A A ℂ} {β : Matrix B B ℂ} (hα : α.PosSemidef) (hβ : β.PosSemidef) :
    (α ⊗ₖ β).PosSemidef := by
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hα
  obtain ⟨k, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hβ
  have heq : (∑ i : Fin m, vecMulVec (u i) (star (u i))) ⊗ₖ
      (∑ j : Fin k, vecMulVec (v j) (star (v j))) =
      ∑ i : Fin m, ∑ j : Fin k,
        vecMulVec (tvec (u i) (v j)) (star (tvec (u i) (v j))) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, tvec,
      star_mul']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact posSemidef_sum _ fun i _ => posSemidef_sum _ fun j _ =>
    Matrix.posSemidef_vecMulVec_self_star _

/-- Applying a CPTP operation to a density matrix produces a density matrix. -/
theorem isDensity_apply_of_isCPTP {A B : Type*} [Fintype A] [Fintype B]
    {E : OpMap A B} (hE : IsCPTP E) {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensity ρ) :
    IsDensity (E ρ) := by
  refine ⟨?_, by rw [hE.2 ρ, hρ.2]⟩
  obtain ⟨m, K, hK⟩ := hE.1
  rw [hK ρ]
  exact posSemidef_sum _ fun r _ => hρ.1.mul_mul_conjTranspose_same (K r)

/-- Applying a separable CP operation to a product density matrix `α ⊗ β` yields (after normalizing
by its positive trace) a separable state in `VidalTarrach.Sep A B`. -/
theorem mem_sep_apply_prod_of_isSepCP {A B : Type*} [Fintype A] [Fintype B]
    {E : OpMap A B} (hE : IsSepCP E) {α : Matrix A A ℂ} {β : Matrix B B ℂ}
    (hα : IsDensity α) (hβ : IsDensity β) (hc : 0 < (E (α ⊗ₖ β)).trace.re) :
    (((E (α ⊗ₖ β)).trace.re)⁻¹ : ℝ) • E (α ⊗ₖ β) ∈ VidalTarrach.Sep A B := by
  classical
  obtain ⟨m, KA, KB, hK⟩ := hE
  set c : ℝ := (E (α ⊗ₖ β)).trace.re
  let M : Fin m → Matrix A A ℂ := fun r => KA r * α * (KA r)ᴴ
  let N : Fin m → Matrix B B ℂ := fun r => KB r * β * (KB r)ᴴ
  have hM_psd : ∀ r, (M r).PosSemidef := fun r => hα.1.mul_mul_conjTranspose_same (KA r)
  have hN_psd : ∀ r, (N r).PosSemidef := fun r => hβ.1.mul_mul_conjTranspose_same (KB r)
  let a : Fin m → ℝ := fun r => (M r).trace.re
  let b : Fin m → ℝ := fun r => (N r).trace.re
  have ha_nn : ∀ r, 0 ≤ a r := fun r => (trace_posSemidef_re (hM_psd r)).1
  have hb_nn : ∀ r, 0 ≤ b r := fun r => (trace_posSemidef_re (hN_psd r)).1
  have ha_eq : ∀ r, (M r).trace = (a r : ℂ) := fun r => (trace_posSemidef_re (hM_psd r)).2
  have hb_eq : ∀ r, (N r).trace = (b r : ℂ) := fun r => (trace_posSemidef_re (hN_psd r)).2
  have hE_eq : E (α ⊗ₖ β) = ∑ r : Fin m, M r ⊗ₖ N r := by
    rw [hK (α ⊗ₖ β)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [M, N, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  have hc_eq : c = ∑ r : Fin m, a r * b r := by
    change (E (α ⊗ₖ β)).trace.re = _
    rw [hE_eq, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.trace_kronecker, ha_eq r, hb_eq r, ← Complex.ofReal_mul, Complex.ofReal_re]
  let sPos : Finset (Fin m) := Finset.univ.filter fun r => 0 < a r * b r
  have hsum_w : ∑ r ∈ sPos, (a r * b r) / c = 1 := by
    rw [← Finset.sum_div]
    have hsub : ∑ r ∈ sPos, a r * b r = ∑ r : Fin m, a r * b r := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
      have hle : a r * b r ≤ 0 := not_lt.1 (by simpa [sPos] using hr)
      exact le_antisymm hle (mul_nonneg (ha_nn r) (hb_nn r))
    rw [hsub, ← hc_eq, div_self hc.ne']
  have hdecomp : (c⁻¹ : ℝ) • E (α ⊗ₖ β) =
      ∑ r ∈ sPos, ((a r * b r) / c) •
        ((((a r)⁻¹ : ℝ) • M r) ⊗ₖ (((b r)⁻¹ : ℝ) • N r)) := by
    rw [hE_eq, Finset.smul_sum]
    have hzero : ∀ r : Fin m, r ∉ sPos → (c⁻¹ : ℝ) • (M r ⊗ₖ N r) = 0 := by
      intro r hr
      have hle : a r * b r ≤ 0 := not_lt.1 (by simpa [sPos] using hr)
      have h0 : a r * b r = 0 := le_antisymm hle (mul_nonneg (ha_nn r) (hb_nn r))
      rcases mul_eq_zero.1 h0 with ha0 | hb0
      · simp [eq_zero_of_posSemidef_trace_zero (hM_psd r) ha0]
      · simp [eq_zero_of_posSemidef_trace_zero (hN_psd r) hb0]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun r _ hr => hzero r hr)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hpos : 0 < a r * b r := (Finset.mem_filter.1 hr).2
    have ha_ne : a r ≠ 0 := fun h => by simp [h] at hpos
    have hb_ne : b r ≠ 0 := fun h => by simp [h] at hpos
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [hdecomp]
  refine (convex_convexHull ℝ _).sum_mem
    (fun r _ => div_nonneg (mul_nonneg (ha_nn r) (hb_nn r)) hc.le) hsum_w fun r hr => ?_
  have hpos : 0 < a r * b r := (Finset.mem_filter.1 hr).2
  have ha_pos : 0 < a r := lt_of_le_of_ne (ha_nn r) (fun h => by simp [← h] at hpos)
  have hb_pos : 0 < b r := lt_of_le_of_ne (hb_nn r) (fun h => by simp [← h] at hpos)
  refine subset_convexHull ℝ _ ⟨((a r)⁻¹ : ℝ) • M r, ((b r)⁻¹ : ℝ) • N r, ?_, ?_, rfl⟩
  · refine ⟨(hM_psd r).smul (inv_nonneg.2 ha_pos.le), ?_⟩
    rw [trace_smul, ha_eq r, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha_pos.ne',
      Complex.ofReal_one]
  · refine ⟨(hN_psd r).smul (inv_nonneg.2 hb_pos.le), ?_⟩
    rw [trace_smul, hb_eq r, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb_pos.ne',
      Complex.ofReal_one]

/-- **Product-input monotonicity of operational global robustness**:
for every CPTP operation `E` and every product density matrix `α ⊗ β`,
`R_g(E(α ⊗ β)) ≤ R_g(E)`. -/
theorem globalStateRob_apply_prod_le_opGlobalRob {A B : Type*} [Fintype A] [Fintype B]
    {E : OpMap A B} (hE : IsCPTP E) {α : Matrix A A ℂ} {β : Matrix B B ℂ}
    (hα : IsDensity α) (hβ : IsDensity β)
    (hne : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B,
      IsCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty) :
    globalStateRob (E (α ⊗ₖ β)) ≤ opGlobalRob E := by
  have hρ_dens : IsDensity (α ⊗ₖ β) :=
    ⟨posSemidef_kronecker hα.1 hβ.1, by rw [Matrix.trace_kronecker, hα.2, hβ.2, mul_one]⟩
  refine le_csInf hne ?_
  rintro t ⟨ht, F, hF, hSep⟩
  have hF_dens : IsDensity (F (α ⊗ₖ β)) := isDensity_apply_of_isCPTP hF hρ_dens
  have htr : ((E + (t : ℂ) • F) (α ⊗ₖ β)).trace.re = 1 + t := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul,
      hE.2 (α ⊗ₖ β), hF.2 (α ⊗ₖ β), hρ_dens.2, smul_eq_mul, mul_one, Complex.add_re,
      Complex.one_re, Complex.ofReal_re]
  have hsep_mix : mix (E (α ⊗ₖ β)) (F (α ⊗ₖ β)) t ∈ VidalTarrach.Sep A B := by
    have h1 := mem_sep_apply_prod_of_isSepCP hSep hα hβ (by linarith)
    rw [htr] at h1
    have hEq : (((1 + t)⁻¹ : ℝ) • (E + (t : ℂ) • F) (α ⊗ₖ β)) =
        mix (E (α ⊗ₖ β)) (F (α ⊗ₖ β)) t := by
      rw [mix]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, one_div]
      congr 1
      change ((1 + t)⁻¹ : ℝ) • ((t : ℂ) • F (α ⊗ₖ β)) = (t / (1 + t)) • F (α ⊗ₖ β)
      ext p q
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rwa [hEq] at h1
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, F (α ⊗ₖ β), hF_dens, hsep_mix⟩

/-- **Product-input monotonicity of operational separable robustness**:
for every CPTP operation `E` and every product density matrix `α ⊗ β`,
`R(E(α ⊗ β)) ≤ R_s(E)`. -/
theorem stateRob_apply_prod_le_opSepRob {A B : Type*} [Fintype A] [Fintype B]
    {E : OpMap A B} (hE : IsCPTP E) {α : Matrix A A ℂ} {β : Matrix B B ℂ}
    (hα : IsDensity α) (hβ : IsDensity β)
    (hne : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B,
      IsSepCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty) :
    stateRob (E (α ⊗ₖ β)) ≤ opSepRob E := by
  have hρ_dens : IsDensity (α ⊗ₖ β) :=
    ⟨posSemidef_kronecker hα.1 hβ.1, by rw [Matrix.trace_kronecker, hα.2, hβ.2, mul_one]⟩
  refine le_csInf hne ?_
  rintro t ⟨ht, F, hF, hSep⟩
  have hF_tr : (F (α ⊗ₖ β)).trace.re = 1 := by
    rw [hF.2 (α ⊗ₖ β), hρ_dens.2, Complex.one_re]
  have hF_sep : F (α ⊗ₖ β) ∈ VidalTarrach.Sep A B := by
    have h1 := mem_sep_apply_prod_of_isSepCP hF.1 hα hβ (by linarith)
    simpa [hF_tr] using h1
  have htr : ((E + (t : ℂ) • F) (α ⊗ₖ β)).trace.re = 1 + t := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul,
      hE.2 (α ⊗ₖ β), hF.2 (α ⊗ₖ β), hρ_dens.2, smul_eq_mul, mul_one, Complex.add_re,
      Complex.one_re, Complex.ofReal_re]
  have hsep_mix : mix (E (α ⊗ₖ β)) (F (α ⊗ₖ β)) t ∈ VidalTarrach.Sep A B := by
    have h1 := mem_sep_apply_prod_of_isSepCP hSep hα hβ (by linarith)
    rw [htr] at h1
    have hEq : (((1 + t)⁻¹ : ℝ) • (E + (t : ℂ) • F) (α ⊗ₖ β)) =
        mix (E (α ⊗ₖ β)) (F (α ⊗ₖ β)) t := by
      rw [mix]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, one_div]
      congr 1
      change ((1 + t)⁻¹ : ℝ) • ((t : ℂ) • F (α ⊗ₖ β)) = (t / (1 + t)) • F (α ⊗ₖ β)
      ext p q
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring
    rwa [hEq] at h1
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, F (α ⊗ₖ β), hF_sep, hsep_mix⟩

/-- Unnormalized two-branch Schmidt data for `ψ = (1/√2) (u₀ ⊗ v₀ + u₁ ⊗ v₁)`. -/
private theorem pure_two_branch_schmidt {X Y : Type*} [Fintype X] [Fintype Y]
    {u₀ u₁ : X → ℂ} {v₀ v₁ : Y → ℂ}
    (hu00 : star u₀ ⬝ᵥ u₀ = 1) (hu11 : star u₁ ⬝ᵥ u₁ = 1)
    (hu01 : star u₀ ⬝ᵥ u₁ = 0) (hu10 : star u₁ ⬝ᵥ u₀ = 0)
    (hv00 : star v₀ ⬝ᵥ v₀ = 1) (hv11 : star v₁ ⬝ᵥ v₁ = 1) :
    let r : ℝ := ‖star v₀ ⬝ᵥ v₁‖
    ∃ (g h : X → ℂ) (e' f' : Y → ℂ),
      r ≤ 1 ∧ star g ⬝ᵥ g = 1 ∧ star h ⬝ᵥ h = 1 ∧ star g ⬝ᵥ h = 0 ∧ star h ⬝ᵥ g = 0 ∧
      star e' ⬝ᵥ e' = ((2 * (1 + r) : ℝ) : ℂ) ∧ star f' ⬝ᵥ f' = ((2 * (1 - r) : ℝ) : ℂ) ∧
      star e' ⬝ᵥ f' = 0 ∧ star f' ⬝ᵥ e' = 0 ∧
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec u₀ v₀ + tvec u₁ v₁) =
        ((1 / 2 : ℝ) : ℂ) • (tvec g e' + tvec h f') := by
  set z : ℂ := star v₀ ⬝ᵥ v₁
  set r : ℝ := ‖z‖
  have hr_nn : 0 ≤ r := norm_nonneg z
  have hω_ex : ∃ ω : ℂ, ‖ω‖ = 1 ∧ star ω * z = (r : ℂ) := by
    by_cases hz : z = 0
    · exact ⟨1, by simp, by simp [r, hz]⟩
    · refine ⟨z / (r : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_nn,
          div_self (norm_ne_zero_iff.2 hz)]
      · rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', sq]
        have hr_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
        simp only [r]
        field_simp
  obtain ⟨ω, hω_norm, hωz⟩ := hω_ex
  have hω_u : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm, Complex.ofReal_one, one_pow]
  have hω_u' : ω * star ω = 1 := by rw [mul_comm, hω_u]
  have hv10 : star v₁ ⬝ᵥ v₀ = star z := by
    simp only [z, dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hωz_conj : ω * star z = (r : ℂ) := by
    have h := congrArg star hωz
    simpa [star_mul', Complex.star_def] using h
  let g : X → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u₀ + ω • u₁)
  let h : X → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u₀ - ω • u₁)
  let e' : Y → ℂ := v₀ + star ω • v₁
  let f' : Y → ℂ := v₀ - star ω • v₁
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hgg : star g ⬝ᵥ g = 1 := by
    have hst : star g = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u₀ + star ω • star u₁) := by
      ext p; simp [g]; ring
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one, hω_u']
    have h11 : (1 : ℂ) + 1 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hs2_sq]; norm_num
    rw [h11]; field_simp
  have hhh : star h ⬝ᵥ h = 1 := by
    have hst : star h = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u₀ - star ω • star u₁) := by
      ext p; simp [h]
    rw [hst, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one, sub_neg_eq_add, hω_u']
    have h11 : (1 : ℂ) + 1 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hs2_sq]; norm_num
    rw [h11]; field_simp
  have hgh : star g ⬝ᵥ h = 0 := by
    have hst : star g = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u₀ + star ω • star u₁) := by
      ext p; simp [g]; ring
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one]
    rw [hω_u']; ring
  have hhg : star h ⬝ᵥ g = 0 := by
    have := congrArg star hgh
    have hcomm : star (star g ⬝ᵥ h) = star h ⬝ᵥ g := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa [hcomm] using this
  have he'_norm : star e' ⬝ᵥ e' = ((2 * (1 + r) : ℝ) : ℂ) := by
    have hst : star e' = star v₀ + ω • star v₁ := by ext p; simp [e']
    rw [hst, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv11, hv10]
    simp only [smul_eq_mul]
    change 1 + star ω * z + (ω * star z + star ω * (ω * 1)) = _
    rw [hωz, hωz_conj, mul_one, hω_u]; push_cast; ring
  have hf'_norm : star f' ⬝ᵥ f' = ((2 * (1 - r) : ℝ) : ℂ) := by
    have hst : star f' = star v₀ - ω • star v₁ := by ext p; simp [f']
    rw [hst, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv11, hv10]
    simp only [smul_eq_mul]
    change 1 - star ω * z - (ω * star z - star ω * (ω * 1)) = _
    rw [hωz, hωz_conj, mul_one, hω_u]; push_cast; ring
  have hef'_orth : star e' ⬝ᵥ f' = 0 := by
    have hst : star e' = star v₀ + ω • star v₁ := by ext p; simp [e']
    rw [hst, add_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv11, hv10]
    simp only [smul_eq_mul]
    change 1 - star ω * z + (ω * star z - star ω * (ω * 1)) = 0
    rw [hωz, hωz_conj, mul_one, hω_u]; ring
  have hfe'_orth : star f' ⬝ᵥ e' = 0 := by
    have := congrArg star hef'_orth
    have hcomm : star (star e' ⬝ᵥ f') = star f' ⬝ᵥ e' := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa [hcomm] using this
  have hr_le : r ≤ 1 := by
    have hre := congrArg Complex.re hf'_norm
    rw [Matrix.dotProduct_star_self_re] at hre
    have hnn : 0 ≤ ∑ p : Y, ‖f' p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Complex.ofReal_re] at hre
    linarith
  have hψ_raw : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec u₀ v₀ + tvec u₁ v₁) =
      ((1 / 2 : ℝ) : ℂ) • (tvec g e' + tvec h f') := by
    ext ⟨x, y⟩
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, tvec, g, h, e', f', smul_eq_mul]
    calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u₀ x * v₀ y + u₁ x * v₁ y)
        = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u₀ x * v₀ y + (ω * star ω) * (u₁ x * v₁ y)) := by
          rw [hω_u', one_mul]
      _ = ((1 / 2 : ℝ) : ℂ) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u₀ x + ω * u₁ x) * (v₀ y + star ω * v₁ y) +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (u₀ x - ω * u₁ x) * (v₀ y - star ω * v₁ y)) := by
          push_cast; ring
  exact ⟨g, h, e', f', hr_le, hgg, hhh, hgh, hhg, he'_norm, hf'_norm, hef'_orth, hfe'_orth,
    hψ_raw⟩

/-- Exact global state robustness of a balanced two-branch pure bipartite state
`ψ = (1/√2) (u₀ ⊗ v₀ + u₁ ⊗ v₁)`: `R_g(|ψ⟩⟨ψ|) = √(1 - |⟨v₀, v₁⟩|²)`. -/
theorem globalStateRob_pure_two_branch {X Y : Type*} [Fintype X] [Fintype Y]
    {u₀ u₁ : X → ℂ} {v₀ v₁ : Y → ℂ}
    (hu00 : star u₀ ⬝ᵥ u₀ = 1) (hu11 : star u₁ ⬝ᵥ u₁ = 1)
    (hu01 : star u₀ ⬝ᵥ u₁ = 0) (hu10 : star u₁ ⬝ᵥ u₀ = 0)
    (hv00 : star v₀ ⬝ᵥ v₀ = 1) (hv11 : star v₁ ⬝ᵥ v₁ = 1) :
    globalStateRob
        (pureMat (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec u₀ v₀ + tvec u₁ v₁))) =
      Real.sqrt (1 - ‖star v₀ ⬝ᵥ v₁‖ ^ 2) := by
  set r : ℝ := ‖star v₀ ⬝ᵥ v₁‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  set ψ : X × Y → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec u₀ v₀ + tvec u₁ v₁)
  obtain ⟨g, h, e', f', hr_le, hgg, hhh, hgh, hhg, he'_norm, hf'_norm, hef'_orth, hfe'_orth,
    hψ_raw⟩ := pure_two_branch_schmidt hu00 hu11 hu01 hu10 hv00 hv11
  change r ≤ 1 at hr_le
  change star e' ⬝ᵥ e' = ((2 * (1 + r) : ℝ) : ℂ) at he'_norm
  change star f' ⬝ᵥ f' = ((2 * (1 - r) : ℝ) : ℂ) at hf'_norm
  change ψ = ((1 / 2 : ℝ) : ℂ) • (tvec g e' + tvec h f') at hψ_raw
  rcases eq_or_lt_of_le hr_le with hr1 | hr_lt
  · have hf'0 : f' = 0 := by
      ext p
      have hre := congrArg Complex.re hf'_norm
      rw [Matrix.dotProduct_star_self_re, hr1] at hre
      simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.zero_re] at hre
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1
        hre p (Finset.mem_univ p)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hp)
    let e0 : Y → ℂ := ((1 / 2 : ℝ) : ℂ) • e'
    have he0_unit : star e0 ⬝ᵥ e0 = 1 := by
      have hst : star e0 = ((1 / 2 : ℝ) : ℂ) • star e' := by ext p; simp [e0]
      rw [hst, smul_dotProduct, dotProduct_smul, he'_norm, hr1]
      simp only [smul_eq_mul]; norm_num
    have hψ1 : ψ = ∑ _k : Fin 1, ((1 : ℝ) : ℂ) • tvec g e0 := by
      rw [Fin.sum_univ_one, hψ_raw, hf'0]
      ext p; simp [tvec, e0]; ring
    change globalStateRob (pureMat ψ) = Real.sqrt (1 - r ^ 2)
    rw [hψ1, globalStateRob_pure_eq (s := fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by simp)
      (e := fun _ => g) (fun j k => by fin_cases j; fin_cases k; simpa using hgg)
      (f := fun _ => e0) (fun j k => by fin_cases j; fin_cases k; simpa using he0_unit), hr1]
    norm_num
  · have h1p : 0 < 1 + r := by linarith
    have h1m : 0 < 1 - r := sub_pos.2 hr_lt
    let s : Fin 2 → ℝ := ![Real.sqrt ((1 + r) / 2), Real.sqrt ((1 - r) / 2)]
    let eB : Fin 2 → X → ℂ := ![g, h]
    let fB : Fin 2 → Y → ℂ :=
      ![((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • e',
        ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • f']
    have hs_nn : ∀ k, 0 ≤ s k := fun k => by fin_cases k <;> exact Real.sqrt_nonneg _
    have hs_sq : ∑ k : Fin 2, s k ^ 2 = 1 := by
      simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.sq_sqrt (by positivity : 0 ≤ (1 + r) / 2),
        Real.sq_sqrt (by positivity : 0 ≤ (1 - r) / 2)]
      ring
    have heB_orth : ∀ j k : Fin 2, star (eB j) ⬝ᵥ eB k = if j = k then 1 else 0 := by
      intro j k; fin_cases j <;> fin_cases k <;> simp [eB, hgg, hhh, hgh, hhg]
    have hfB_orth : ∀ j k : Fin 2, star (fB j) ⬝ᵥ fB k = if j = k then 1 else 0 := by
      intro j k
      have h2p_ne : ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
      have h2m_ne : ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by linarith)).ne'
      have h2p_sq : ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ) = ((2 * (1 + r) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      have h2m_sq : ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ) = ((2 * (1 - r) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      fin_cases j <;> fin_cases k
      · simp only [fB, Fin.zero_eta, Matrix.cons_val_zero, ↓reduceIte]
        have hst : star (((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • e') =
            ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • star e' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, he'_norm, ← h2p_sq]
        simp only [smul_eq_mul]; field_simp
      · simp only [fB, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          zero_ne_one, ↓reduceIte]
        have hst : star (((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • e') =
            ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ • star e' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, hef'_orth]; simp
      · simp only [fB, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
          one_ne_zero, ↓reduceIte]
        have hst : star (((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • f') =
            ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • star f' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, hfe'_orth]; simp
      · simp only [fB, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
        have hst : star (((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • f') =
            ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ • star f' := by ext p; simp
        rw [hst, smul_dotProduct, dotProduct_smul, hf'_norm, ← h2m_sq]
        simp only [smul_eq_mul]; field_simp
    have hψ2 : ψ = ∑ k : Fin 2, (s k : ℂ) • tvec (eB k) (fB k) := by
      rw [hψ_raw, Fin.sum_univ_two]
      have hcoef : ∀ t : ℝ, 0 < t →
          ((Real.sqrt (t / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * t) : ℝ) : ℂ)⁻¹ =
            ((1 / 2 : ℝ) : ℂ) := by
        intro t ht
        have hr' : Real.sqrt (t / 2) * (Real.sqrt (2 * t))⁻¹ = 1 / 2 := by
          have h1 : Real.sqrt (2 * t) = 2 * Real.sqrt (t / 2) := by
            calc Real.sqrt (2 * t) = Real.sqrt ((2 : ℝ) ^ 2 * (t / 2)) := by congr 1; ring
              _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (t / 2) := Real.sqrt_mul (by norm_num) _
              _ = 2 * Real.sqrt (t / 2) := by rw [Real.sqrt_sq (by norm_num)]
          have hne : Real.sqrt (t / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
          rw [h1]; field_simp
        exact_mod_cast hr'
      ext ⟨x, y⟩
      simp only [Pi.smul_apply, Pi.add_apply, tvec, s, eB, fB, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      calc ((1 / 2 : ℝ) : ℂ) * (g x * e' y + h x * f' y)
          = ((1 / 2 : ℝ) : ℂ) * (g x * e' y) + ((1 / 2 : ℝ) : ℂ) * (h x * f' y) := by ring
        _ = ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ *
              (g x * e' y) +
            ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ *
              (h x * f' y) := by rw [hcoef (1 + r) h1p, hcoef (1 - r) h1m]
        _ = _ := by ring
    change globalStateRob (pureMat ψ) = Real.sqrt (1 - r ^ 2)
    rw [hψ2, globalStateRob_pure_eq hs_nn hs_sq heB_orth hfB_orth]
    simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 - r) / 2) =
        Real.sqrt (1 - r ^ 2) / 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show ((1 + r) / 2) * ((1 - r) / 2) = (1 - r ^ 2) / 4 by ring,
        Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_p : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by positivity)
    have hsq_m : Real.sqrt ((1 - r) / 2) ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by positivity)
    nlinarith [hprod, hsq_p, hsq_m]

/-- **Universal product-input lower bound for `C-V`**:
for every unitary `V ∈ U(B)` and every unit vector `x : B → ℂ`,
`√(1 - |⟨x|V|x⟩|²) ≤ R_g(C-V)`. -/
theorem sqrt_one_sub_sq_norm_expect_le_opGlobalRob_cGate {B : Type*} [Fintype B] [DecidableEq B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ)
    {x : B → ℂ} (hx : star x ⬝ᵥ x = 1) :
    Real.sqrt (1 - ‖star x ⬝ᵥ (V *ᵥ x)‖ ^ 2) ≤ opGlobalRob (krausOp (cGate V)) := by
  let plus : Fin 2 → ℂ := ![((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hplus_u : star plus ⬝ᵥ plus = 1 := by
    simp only [plus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have h11 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
        2 * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by ring
    rw [h11, hs2_sq]; norm_num
  have hα : IsDensity (pureMat plus) :=
    ⟨Matrix.posSemidef_vecMulVec_self_star plus, by rw [trace_pureMat, hplus_u]⟩
  have hβ : IsDensity (pureMat x) :=
    ⟨Matrix.posSemidef_vecMulVec_self_star x, by rw [trace_pureMat, hx]⟩
  have hne_glob : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) B,
      IsCPTP F ∧ IsSepCP (krausOp (cGate V) + (t : ℂ) • F)}.Nonempty := by
    obtain ⟨F, hF, hS⟩ := exists_sepCPTP_cGate_one hV
    exact ⟨1, by norm_num, F, hF.isCPTP, hS⟩
  have hmono := globalStateRob_apply_prod_le_opGlobalRob
    (isCPTP_krausOp_of_unitary (cGate_mem_unitary hV)) hα hβ hne_glob
  let ψ : Fin 2 × B → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (tvec ![1, 0] x + tvec ![0, 1] (V *ᵥ x))
  have hact : krausOp (cGate V) (pureMat plus ⊗ₖ pureMat x) = pureMat ψ := by
    rw [← pureMat_tvec]
    have hmv : cGate V *ᵥ tvec plus x = ψ := by
      ext ⟨a, b⟩
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, cGate, Matrix.add_apply,
        kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, tvec, plus, ψ, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul]
      fin_cases a
      · simp only [Fin.zero_eta, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, ↓reduceIte, zero_ne_one, and_false, one_mul, zero_mul, add_zero,
          zero_add]
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [Fin.mk_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_ne_zero, zero_ne_one, ↓reduceIte, and_false, false_and,
          and_true, zero_mul, zero_add, one_mul, Finset.sum_const_zero]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => by ring
    ext p q
    simp only [krausOp_apply, pureMat, Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply,
      Pi.star_apply]
    have hlhs : ∑ r : Fin 2 × B,
        (∑ s : Fin 2 × B, cGate V p s * (tvec plus x s * star (tvec plus x r))) *
          star (cGate V q r) =
        (∑ s : Fin 2 × B, cGate V p s * tvec plus x s) *
          star (∑ r : Fin 2 × B, cGate V q r * tvec plus x r) := by
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_mul', Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hlhs]
    change (cGate V *ᵥ tvec plus x) p * star ((cGate V *ᵥ tvec plus x) q) = ψ p * star (ψ q)
    rw [hmv]
  have hVx_u : star (V *ᵥ x) ⬝ᵥ (V *ᵥ x) = 1 := by
    have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
    rw [Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hVV, Matrix.vecMul_one]
    exact hx
  have hrob : globalStateRob (pureMat ψ) = Real.sqrt (1 - ‖star x ⬝ᵥ (V *ᵥ x)‖ ^ 2) :=
    globalStateRob_pure_two_branch
      (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
      (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
      hx hVx_u
  rwa [hact, hrob] at hmono

end ProductInputLowerBound

/-! ### Explicit 5-Kraus separable channel upper bound on circular arcs -/

section ArcUpperBound

theorem four_phase_polarization {n : Type*} [Fintype n]
    (M₀ M₁ M₂ X : Matrix n n ℂ) :
    let ω : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
    ∑ r : Fin 4,
        (((2 : ℂ)⁻¹ • (M₀ + ω r • M₁ + star (ω r) • M₂)) * X *
          ((2 : ℂ)⁻¹ • (M₀ + ω r • M₁ + star (ω r) • M₂))ᴴ) =
      M₀ * X * M₀ᴴ + M₁ * X * M₁ᴴ + M₂ * X * M₂ᴴ := by
  intro ω
  have hterm : ∀ r : Fin 4,
      ((2 : ℂ)⁻¹ • (M₀ + ω r • M₁ + star (ω r) • M₂)) * X *
        ((2 : ℂ)⁻¹ • (M₀ + ω r • M₁ + star (ω r) • M₂))ᴴ =
      (4 : ℂ)⁻¹ • (
        M₀ * X * M₀ᴴ +
        (ω r * star (ω r)) • (M₁ * X * M₁ᴴ) +
        (star (ω r) * ω r) • (M₂ * X * M₂ᴴ) +
        star (ω r) • (M₀ * X * M₁ᴴ) +
        ω r • (M₀ * X * M₂ᴴ) +
        ω r • (M₁ * X * M₀ᴴ) +
        (ω r * ω r) • (M₁ * X * M₂ᴴ) +
        star (ω r) • (M₂ * X * M₀ᴴ) +
        (star (ω r) * star (ω r)) • (M₂ * X * M₁ᴴ)) := by
    intro r
    have h4 : star (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by
      simp; norm_num
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      smul_smul, h4]
    congr 1
    ext i j
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_star,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [hterm]
  rw [← Finset.smul_sum, Fin.sum_univ_four]
  ext i j
  simp only [ω, Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smul_eq_mul, Complex.star_def, map_one, map_neg, Complex.conj_I, neg_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Scalar controlled-unitary case (`c = 1`): `cGate (μ • 1)` is a product unitary, so `R_s = 0`. -/
private theorem opSepRob_cGate_le_zero_of_scalar {B : Type*} [Fintype B] [DecidableEq B]
    {V U : Matrix B B ℂ} {lam : B → ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (hlam : ∀ b, ‖lam b‖ = 1) (hV_eq : V = U * Matrix.diagonal lam * Uᴴ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) (harc : ∀ b, 1 ≤ (star μ * lam b).re) :
    opSepRob (krausOp (cGate V)) ≤ 0 := by
  have hμ_u : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hμ, Complex.ofReal_one, one_pow]
  have hμ_u' : μ * star μ = 1 := by rw [mul_comm, hμ_u]
  have hlam_eq : ∀ b, lam b = μ := by
    intro b
    have h1 : 1 ≤ (star μ * lam b).re := harc b
    have hnorm : ‖star μ * lam b‖ = 1 := by simp [hμ, hlam b]
    have hsq : (star μ * lam b).re ^ 2 + (star μ * lam b).im ^ 2 = 1 := by
      have h := Complex.sq_norm (star μ * lam b)
      rw [hnorm, one_pow, Complex.normSq_apply] at h
      linarith
    have hre1 : (star μ * lam b).re = 1 := by nlinarith [sq_nonneg (star μ * lam b).im]
    have him0 : (star μ * lam b).im = 0 := by nlinarith
    have hprod1 : star μ * lam b = 1 := Complex.ext hre1 him0
    calc lam b = μ * (star μ * lam b) := by rw [← mul_assoc, hμ_u', one_mul]
      _ = μ := by rw [hprod1, mul_one]
  have hV_scalar : V = μ • (1 : Matrix B B ℂ) := by
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hdiag : Matrix.diagonal lam = μ • (1 : Matrix B B ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, hlam_eq]
    rw [hV_eq, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
  have hcGate_prod : cGate V = Matrix.diagonal ![1, μ] ⊗ₖ (1 : Matrix B B ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [cGate, hV_scalar, Matrix.one_apply, kroneckerMap_apply]
  have hsep0 : IsSepCP (krausOp (cGate V) + ((0 : ℝ) : ℂ) • krausOp (cGate V)) :=
    ⟨1, fun _ => Matrix.diagonal ![1, μ], fun _ => 1, fun X => by simp [hcGate_prod]⟩
  have hFsep : IsSepCPTP (krausOp (cGate V)) := by
    refine ⟨⟨1, fun _ => Matrix.diagonal ![1, μ], fun _ => 1, fun X => by simp [hcGate_prod]⟩, ?_⟩
    refine isTP_krausOp_of_unitary ?_
    rw [hcGate_prod]
    refine kronecker_mem_unitaryGroup ?_ (one_mem _)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · simp
    · change star μ * μ = 1; exact hμ_u
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_refl 0, krausOp (cGate V), hFsep, hsep0⟩

/-- Core 5-Kraus separable-channel upper bound for `U' = 1 ⊗ C + (-i Z_A) ⊗ S` for any unitary
`Z_A ∈ U(A)` when `α⁴ cos²(φ b / 2) + α⁻⁴ sin²(φ b / 2) ≤ t` with `α > 0` and `t > 0`. -/
theorem opSepRob_arc_core_le {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {ZA : Matrix A A ℂ} (hZA : ZAᴴ * ZA = 1)
    (φ : B → ℝ) {t α : ℝ} (ht_pos : 0 < t) (hα_pos : 0 < α)
    (hd_le : ∀ b, α ^ 4 * Real.cos (φ b / 2) ^ 2 + (α ^ 4)⁻¹ * Real.sin (φ b / 2) ^ 2 ≤ t) :
    let C : Matrix B B ℂ := Matrix.diagonal fun b => (Real.cos (φ b / 2) : ℂ)
    let S : Matrix B B ℂ := Matrix.diagonal fun b => (Real.sin (φ b / 2) : ℂ)
    opSepRob (krausOp ((1 : Matrix A A ℂ) ⊗ₖ C + (-Complex.I • ZA) ⊗ₖ S)) ≤ t := by
  intro C S
  let d : B → ℝ := fun b => α ^ 4 * Real.cos (φ b / 2) ^ 2 + (α ^ 4)⁻¹ * Real.sin (φ b / 2) ^ 2
  let R : Matrix B B ℂ := Matrix.diagonal fun b => (Real.sqrt (t - d b) : ℂ)
  let U' : Matrix (A × B) (A × B) ℂ :=
    (1 : Matrix A A ℂ) ⊗ₖ C + (-Complex.I • ZA) ⊗ₖ S
  have hZAh : (-Complex.I • ZA)ᴴ * (-Complex.I • ZA) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hZA]
    simp
  let KA_F : Fin 3 → Matrix A A ℂ := ![-Complex.I • ZA, 1, 1]
  let KB_F : Fin 3 → Matrix B B ℂ :=
    ![(((Real.sqrt t)⁻¹ * α ^ 2 : ℝ) : ℂ) • C,
      (((Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ : ℝ) : ℂ) • S,
      (((Real.sqrt t)⁻¹ : ℝ) : ℂ) • R]
  let F : OpMap A B :=
    { toFun := fun X => ∑ r : Fin 3, (KA_F r ⊗ₖ KB_F r) * X * (KA_F r ⊗ₖ KB_F r)ᴴ
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun s X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
  have hF_tp : IsTP F := by
    have hsum1 : ∑ r : Fin 3, (KA_F r ⊗ₖ KB_F r)ᴴ * (KA_F r ⊗ₖ KB_F r) = 1 := by
      rw [Fin.sum_univ_three]
      simp only [KA_F, KB_F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hZAh,
        Matrix.conjTranspose_one, Matrix.one_mul, ← Matrix.kronecker_add]
      have hB1 :
          ((((Real.sqrt t)⁻¹ * α ^ 2 : ℝ) : ℂ) • C)ᴴ *
              ((((Real.sqrt t)⁻¹ * α ^ 2 : ℝ) : ℂ) • C) +
            ((((Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ : ℝ) : ℂ) • S)ᴴ *
              ((((Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ : ℝ) : ℂ) • S) +
            ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • R)ᴴ *
              ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • R) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [C, S, R, Matrix.add_apply, Matrix.conjTranspose_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
            Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
          have hreal :
              (Real.sqrt t)⁻¹ * α ^ 2 * ((Real.sqrt t)⁻¹ * α ^ 2 *
                (Real.cos (φ i / 2) * Real.cos (φ i / 2))) +
              (Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ * ((Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ *
                (Real.sin (φ i / 2) * Real.sin (φ i / 2))) +
              (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ *
                (Real.sqrt (t - d i) * Real.sqrt (t - d i))) = 1 := by
            have hrt : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt ht_pos.le]
            have hrtd : Real.sqrt (t - d i) * Real.sqrt (t - d i) = t - d i :=
              Real.mul_self_sqrt (sub_nonneg.2 (hd_le i))
            have hα4_eq : α ^ 2 * α ^ 2 = α ^ 4 := by ring
            have hα4_inv : (α ^ 2)⁻¹ * (α ^ 2)⁻¹ = (α ^ 4)⁻¹ := by
              rw [← mul_inv, hα4_eq]
            calc (Real.sqrt t)⁻¹ * α ^ 2 * ((Real.sqrt t)⁻¹ * α ^ 2 *
                  (Real.cos (φ i / 2) * Real.cos (φ i / 2))) +
                (Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ * ((Real.sqrt t)⁻¹ * (α ^ 2)⁻¹ *
                  (Real.sin (φ i / 2) * Real.sin (φ i / 2))) +
                (Real.sqrt t)⁻¹ * ((Real.sqrt t)⁻¹ *
                  (Real.sqrt (t - d i) * Real.sqrt (t - d i)))
                = ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) *
                    ((α ^ 2 * α ^ 2) * Real.cos (φ i / 2) ^ 2 +
                      ((α ^ 2)⁻¹ * (α ^ 2)⁻¹) * Real.sin (φ i / 2) ^ 2 +
                      Real.sqrt (t - d i) * Real.sqrt (t - d i)) := by ring
              _ = t⁻¹ * (d i + (t - d i)) := by rw [hrt, hα4_eq, hα4_inv, hrtd]
              _ = 1 := by rw [add_sub_cancel, inv_mul_cancel₀ ht_pos.ne']
          have hc := congrArg Complex.ofReal hreal
          simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one] using hc
        · simp [C, S, R, Matrix.diagonal_mul_diagonal, hij]
      rw [hB1, Matrix.one_kronecker_one]
    intro X
    change (∑ r : Fin 3, (KA_F r ⊗ₖ KB_F r) * X * (KA_F r ⊗ₖ KB_F r)ᴴ).trace = X.trace
    rw [trace_sum]
    have hcyc : ∀ r : Fin 3,
        ((KA_F r ⊗ₖ KB_F r) * X * (KA_F r ⊗ₖ KB_F r)ᴴ).trace =
        (((KA_F r ⊗ₖ KB_F r)ᴴ * (KA_F r ⊗ₖ KB_F r)) * X).trace :=
      fun r => Matrix.trace_mul_cycle _ _ _
    simp_rw [hcyc, ← trace_sum, ← Matrix.sum_mul, hsum1, Matrix.one_mul]
  have hsum_sep : IsSepCP (krausOp U' + (t : ℂ) • F) := by
    let ω : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
    let KA5 : Fin 5 → Matrix A A ℂ := fun r =>
      if h : r.val < 4 then
        (2 : ℂ)⁻¹ • (((α⁻¹ : ℝ) : ℂ) • (1 : Matrix A A ℂ) +
          (ω ⟨r.val, h⟩ * (α : ℂ)) • (-Complex.I • ZA))
      else 1
    let KB5 : Fin 5 → Matrix B B ℂ := fun r =>
      if h : r.val < 4 then
        ((α : ℂ) • C + (star (ω ⟨r.val, h⟩) * ((α⁻¹ : ℝ) : ℂ)) • S)
      else R
    refine ⟨5, KA5, KB5, fun X => ?_⟩
    let M₁ : Matrix (A × B) (A × B) ℂ := (-Complex.I • ZA) ⊗ₖ (((α ^ 2 : ℝ) : ℂ) • C)
    let M₂ : Matrix (A × B) (A × B) ℂ := (1 : Matrix A A ℂ) ⊗ₖ
      ((((α ^ 2)⁻¹ : ℝ) : ℂ) • S)
    have hprod4 : ∀ r : Fin 4,
        KA5 r.castSucc ⊗ₖ KB5 r.castSucc =
          (2 : ℂ)⁻¹ • (U' + ω r • M₁ + star (ω r) • M₂) := by
      intro r
      have hlt : r.castSucc.val < 4 := r.isLt
      have hfin : (⟨r.castSucc.val, hlt⟩ : Fin 4) = r := Fin.ext rfl
      have hα1 : ((α⁻¹ : ℝ) : ℂ) * (α : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ hα_pos.ne'
      have hα2c : (α : ℂ) * (α : ℂ) = ((α ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hα2inv : ((α⁻¹ : ℝ) : ℂ) * ((α⁻¹ : ℝ) : ℂ) = (((α ^ 2)⁻¹ : ℝ) : ℂ) := by
        have h : α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ := by rw [← mul_inv, sq]
        exact_mod_cast h
      have hω1 : ω r * star (ω r) = 1 := by fin_cases r <;> simp [ω]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [KA5, KB5, hlt, ↓reduceDIte, hfin, U', M₁, M₂, kroneckerMap_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination
        ((1 : Matrix A A ℂ) a₁ a₂ * C b₁ b₂ * (2 : ℂ)⁻¹) * hα1 +
        ((-Complex.I * ZA a₁ a₂) * S b₁ b₂ * (2 : ℂ)⁻¹) *
          (ω r * star (ω r) * hα1 + hω1) +
        ((-Complex.I * ZA a₁ a₂) * C b₁ b₂ * ω r * (2 : ℂ)⁻¹) * hα2c +
        ((1 : Matrix A A ℂ) a₁ a₂ * S b₁ b₂ * star (ω r) * (2 : ℂ)⁻¹) * hα2inv
    rw [Fin.sum_univ_castSucc]
    have hlast : KA5 (Fin.last 4) ⊗ₖ KB5 (Fin.last 4) =
        (1 : Matrix A A ℂ) ⊗ₖ R := by simp [KA5, KB5]
    rw [hlast]
    simp_rw [hprod4]
    rw [four_phase_polarization U' M₁ M₂ X]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, krausOp_apply, F, LinearMap.coe_mk,
      AddHom.coe_mk, Fin.sum_univ_three, KA_F, KB_F, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_add]
    have hscale : ∀ (s : ℝ) (MA : Matrix A A ℂ) (D : Matrix B B ℂ),
        (t : ℂ) • ((MA ⊗ₖ ((((Real.sqrt t)⁻¹ * s : ℝ) : ℂ) • D)) * X *
          (MA ⊗ₖ ((((Real.sqrt t)⁻¹ * s : ℝ) : ℂ) • D))ᴴ) =
        (MA ⊗ₖ ((s : ℂ) • D)) * X * (MA ⊗ₖ ((s : ℂ) • D))ᴴ := by
      intro s MA D
      simp only [Matrix.kronecker_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal]
      congr 1
      have hr : t * ((Real.sqrt t)⁻¹ * s * ((Real.sqrt t)⁻¹ * s)) = s * s := by
        have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht_pos).ne'
        calc t * ((Real.sqrt t)⁻¹ * s * ((Real.sqrt t)⁻¹ * s))
            = (Real.sqrt t * Real.sqrt t) * ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) * (s * s) := by
              rw [hsq]; ring
          _ = s * s := by field_simp
      exact_mod_cast hr
    have hscale1 :
        (t : ℂ) • (((1 : Matrix A A ℂ) ⊗ₖ ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • R)) * X *
          ((1 : Matrix A A ℂ) ⊗ₖ ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • R))ᴴ) =
        ((1 : Matrix A A ℂ) ⊗ₖ R) * X *
          ((1 : Matrix A A ℂ) ⊗ₖ R)ᴴ := by simpa using hscale 1 1 R
    rw [hscale (α ^ 2) (-Complex.I • ZA) C, hscale ((α ^ 2)⁻¹) 1 S, hscale1]
    simp only [M₁, M₂, add_assoc]
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht_pos.le, F, ⟨⟨3, KA_F, KB_F, fun _ => rfl⟩, hF_tp⟩,
    hsum_sep⟩

/-- **Explicit 5-Kraus separable channel upper bound for arc-confined spectra**:
if `V = U * diagonal lam * Uᴴ` (`U ∈ U(B)`, `∀ b, ‖lam b‖ = 1`) and there exist `μ : ℂ` with
`‖μ‖ = 1` and `0 < c ≤ 1` such that `∀ b, c ≤ (star μ * lam b).re`, then
`R_s(C-V) ≤ √(1 - c²)`. -/
theorem opSepRob_cGate_le_of_arc_bound {B : Type*} [Fintype B] [DecidableEq B]
    {V U : Matrix B B ℂ} {lam : B → ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (hlam : ∀ b, ‖lam b‖ = 1) (hV_eq : V = U * Matrix.diagonal lam * Uᴴ)
    {μ : ℂ} (hμ : ‖μ‖ = 1) {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (harc : ∀ b, c ≤ (star μ * lam b).re) :
    opSepRob (krausOp (cGate V)) ≤ Real.sqrt (1 - c ^ 2) := by
  have hμ_u : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hμ, Complex.ofReal_one, one_pow]
  have hμ_u' : μ * star μ = 1 := by rw [mul_comm, hμ_u]
  rcases eq_or_lt_of_le hc_le with rfl | hc_lt
  · simpa using opSepRob_cGate_le_zero_of_scalar hU hlam hV_eq hμ harc
  · set t : ℝ := Real.sqrt (1 - c ^ 2)
    have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith
    have ht_pos : 0 < t := Real.sqrt_pos.2 h1mc2
    let p : ℝ := (1 - c) / 2
    let q : ℝ := (1 + c) / 2
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hq_pos : 0 < q := by dsimp [q]; linarith
    have hp_lt_q : p < q := by dsimp [p, q]; linarith
    set γ : ℝ := Real.sqrt (p / q)
    have hγ_pos : 0 < γ := Real.sqrt_pos.2 (div_pos hp_pos hq_pos)
    have hγ_sq : γ ^ 2 = p / q := Real.sq_sqrt (div_nonneg hp_pos.le hq_pos.le)
    have hγ_lt1 : γ < 1 := by
      have h1 : p / q < 1 := (div_lt_one hq_pos).2 hp_lt_q
      nlinarith [hγ_sq, hγ_pos]
    set α : ℝ := Real.sqrt (Real.sqrt γ)
    have hα_pos : 0 < α := Real.sqrt_pos.2 (Real.sqrt_pos.2 hγ_pos)
    have hα4 : α ^ 4 = γ := by
      calc α ^ 4 = (α ^ 2) ^ 2 := by ring
        _ = (Real.sqrt γ) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg γ)]
        _ = γ := Real.sq_sqrt hγ_pos.le
    let φ : B → ℝ := fun b => (star μ * lam b).arg
    have hexp_φ : ∀ b, Complex.exp ((φ b : ℂ) * Complex.I) = star μ * lam b := by
      intro b
      have h := Complex.norm_mul_exp_arg_mul_I (star μ * lam b)
      have hn : ‖star μ * lam b‖ = 1 := by simp [hμ, hlam b]
      rwa [hn, Complex.ofReal_one, one_mul] at h
    have hcos_φ : ∀ b, Real.cos (φ b) = (star μ * lam b).re := by
      intro b
      have h := congrArg Complex.re (hexp_φ b)
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im] at h
      linarith
    have hsin2_le : ∀ b, Real.sin (φ b / 2) ^ 2 ≤ p := by
      intro b
      have h1 : Real.cos (φ b) = 1 - 2 * Real.sin (φ b / 2) ^ 2 := by
        have h := Real.cos_two_mul (φ b / 2)
        have hsc := Real.sin_sq_add_cos_sq (φ b / 2)
        rw [show 2 * (φ b / 2) = φ b by ring] at h
        linarith
      have h2 := harc b
      rw [← hcos_φ b, h1] at h2
      dsimp [p]; linarith
    have hd_le : ∀ b, α ^ 4 * Real.cos (φ b / 2) ^ 2 + (α ^ 4)⁻¹ * Real.sin (φ b / 2) ^ 2 ≤ t := by
      intro b
      rw [hα4]
      have hsc : Real.cos (φ b / 2) ^ 2 = 1 - Real.sin (φ b / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (φ b / 2)]
      have hγ_le_inv : γ ≤ γ⁻¹ := by
        rw [le_inv_comm₀ hγ_pos hγ_pos]
        have : γ ^ 2 < 1 := by nlinarith
        nlinarith [inv_mul_cancel₀ hγ_pos.ne']
      have h1 : γ * Real.cos (φ b / 2) ^ 2 + γ⁻¹ * Real.sin (φ b / 2) ^ 2 ≤
          γ * (1 - p) + γ⁻¹ * p := by
        have hdiff : 0 ≤ γ⁻¹ - γ := sub_nonneg.2 hγ_le_inv
        have hmul := mul_le_mul_of_nonneg_left (hsin2_le b) hdiff
        rw [hsc]; linarith
      have h2 : γ * (1 - p) + γ⁻¹ * p = t := by
        have h1mp : 1 - p = q := by dsimp [p, q]; ring
        rw [h1mp]
        have hsq_eq : (γ * q + γ⁻¹ * p) ^ 2 = t ^ 2 := by
          have h4pq : 4 * p * q = 1 - c ^ 2 := by dsimp [p, q]; ring
          have ht2 : t ^ 2 = 1 - c ^ 2 := Real.sq_sqrt h1mc2.le
          have hinv2 : (γ⁻¹) ^ 2 = q / p := by rw [inv_pow, hγ_sq, inv_div]
          calc (γ * q + γ⁻¹ * p) ^ 2
              = γ ^ 2 * q ^ 2 + 2 * (γ * γ⁻¹) * (p * q) + (γ⁻¹) ^ 2 * p ^ 2 := by ring
            _ = (p / q) * q ^ 2 + 2 * 1 * (p * q) + (q / p) * p ^ 2 := by
                rw [hγ_sq, hinv2, mul_inv_cancel₀ hγ_pos.ne']
            _ = 4 * p * q := by field_simp; ring
            _ = t ^ 2 := by rw [h4pq, ht2]
        have hnn : 0 ≤ γ * q + γ⁻¹ * p := by positivity
        nlinarith [hsq_eq, ht_pos]
      exact h1.trans_eq h2
    let C : Matrix B B ℂ := Matrix.diagonal fun b => (Real.cos (φ b / 2) : ℂ)
    let S : Matrix B B ℂ := Matrix.diagonal fun b => (Real.sin (φ b / 2) : ℂ)
    let Z2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let U' : Matrix (Fin 2 × B) (Fin 2 × B) ℂ :=
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ C + (-Complex.I • Z2) ⊗ₖ S
    let Dhalf : Matrix B B ℂ :=
      Matrix.diagonal fun b => Complex.exp (((φ b / 2 : ℝ) : ℂ) * Complex.I)
    have hDhalf_u : Dhalf ∈ Matrix.unitaryGroup B ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext b
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I,
        Complex.ofReal_one, one_pow]
    have hdiagμ_u : Matrix.diagonal ![1, μ] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i
      · simp
      · change star μ * μ = 1; exact hμ_u
    have hcGate_eq : cGate V =
        (Matrix.diagonal ![1, μ] ⊗ₖ (U * Dhalf)) * U' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Uᴴ) := by
      have h0 : Dhalf * (C - Complex.I • S) = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dhalf, C, S, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.diagonal_apply_eq, Matrix.one_apply_eq, smul_eq_mul]
          have hcm : (Real.cos (φ i / 2) : ℂ) - Complex.I * (Real.sin (φ i / 2) : ℂ) =
              Complex.exp (-(((φ i / 2 : ℝ) : ℂ) * Complex.I)) := by
            rw [show -(((φ i / 2 : ℝ) : ℂ) * Complex.I) = ((-(φ i / 2) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg]
            push_cast; ring
          rw [hcm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        · simp [Dhalf, C, S, Matrix.diagonal_mul, hij]
      have h1 : μ • (Dhalf * (C + Complex.I • S)) = Matrix.diagonal lam := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Dhalf, C, S, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.add_apply,
            Matrix.diagonal_apply_eq, smul_eq_mul]
          have hcp : (Real.cos (φ i / 2) : ℂ) + Complex.I * (Real.sin (φ i / 2) : ℂ) =
              Complex.exp (((φ i / 2 : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
          rw [hcp, ← Complex.exp_add]
          have harg : (((φ i / 2 : ℝ) : ℂ) * Complex.I + ((φ i / 2 : ℝ) : ℂ) * Complex.I) =
              (φ i : ℂ) * Complex.I := by push_cast; ring
          rw [harg, hexp_φ i, ← mul_assoc, hμ_u', one_mul]
        · simp [Dhalf, C, S, Matrix.diagonal_mul, hij]
      have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
      have hU'_blk : U' = Matrix.single 0 0 1 ⊗ₖ (C - Complex.I • S) +
          Matrix.single 1 1 1 ⊗ₖ (C + Complex.I • S) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases a₂ <;>
          simp [U', Z2, kroneckerMap_apply, sub_eq_add_neg]
      rw [hU'_blk, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      have hA0 : Matrix.diagonal ![1, μ] * Matrix.single (0 : Fin 2) 0 1 * 1 =
          Matrix.single 0 0 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hA1 : Matrix.diagonal ![1, μ] * Matrix.single (1 : Fin 2) 1 1 * 1 =
          μ • Matrix.single 1 1 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hB0 : U * Dhalf * (C - Complex.I • S) * Uᴴ = 1 := by
        rw [Matrix.mul_assoc U Dhalf, h0, Matrix.mul_one, hUU']
      have hB1 : μ • (U * Dhalf * (C + Complex.I • S) * Uᴴ) = V := by
        rw [Matrix.mul_assoc U Dhalf, ← Matrix.smul_mul, ← Matrix.mul_smul, h1, ← hV_eq]
      rw [hA0, hA1, hB0, Matrix.smul_kronecker, ← Matrix.kronecker_smul, hB1]
      rfl
    have hrob_eq := (localUnitary_equiv_robustness hdiagμ_u (Submonoid.mul_mem _ hU hDhalf_u)
      (one_mem _) (conjTranspose_mem_unitaryGroup hU) U').2.2
    rw [← hcGate_eq] at hrob_eq
    rw [hrob_eq]
    have hZ2_u : Z2ᴴ * Z2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Z2, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two]
    exact opSepRob_arc_core_le hZ2_u φ ht_pos hα_pos hd_le

end ArcUpperBound

/-! ### Exact formula for `R_g(C-V)` and `R_s(C-V)` for every `V ∈ U(B)` -/

section ExactControlledRobustness

/-- Coordinate-free numerical-range distance to the origin:
`numRangeDistZero V = inf {‖⟨x|V|x⟩‖ | ‖x‖ = 1}`.
For a unitary matrix `V`, this equals the Euclidean distance from `0` to the convex hull of the
eigenvalues of `V`. -/
noncomputable def numRangeDistZero {B : Type*} [Fintype B] (V : Matrix B B ℂ) : ℝ :=
  sInf {r : ℝ | ∃ x : B → ℂ, star x ⬝ᵥ x = 1 ∧ r = ‖star x ⬝ᵥ (V *ᵥ x)‖}

/-- Expansion of `‖z + τ δ‖²` for `z, δ : ℂ` and `τ : ℝ`. -/
private theorem norm_add_ofReal_mul_sq (z δ : ℂ) (τ : ℝ) :
    ‖z + (τ : ℂ) * δ‖ ^ 2 = ‖z‖ ^ 2 + 2 * τ * (star z * δ).re + τ ^ 2 * ‖δ‖ ^ 2 := by
  have hns : ((‖z + (τ : ℂ) * δ‖ ^ 2 : ℝ) : ℂ) = star (z + (τ : ℂ) * δ) * (z + (τ : ℂ) * δ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hre := congrArg Complex.re hns
  rw [Complex.ofReal_re] at hre
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, add_mul, mul_add,
    Complex.add_re] at hre
  have h1 : ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h2 : ((τ : ℂ) * (starRingEnd ℂ) δ * ((τ : ℂ) * δ)).re = τ ^ 2 * ‖δ‖ ^ 2 := by
    have : (τ : ℂ) * (starRingEnd ℂ) δ * ((τ : ℂ) * δ) =
        ((τ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) δ * δ) := by push_cast; ring
    rw [this, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h3 : ((starRingEnd ℂ) z * ((τ : ℂ) * δ)).re = τ * (star z * δ).re := by
    have : (starRingEnd ℂ) z * ((τ : ℂ) * δ) = (τ : ℂ) * (star z * δ) := by
      rw [Complex.star_def]; ring
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h4 : ((τ : ℂ) * (starRingEnd ℂ) δ * z).re = τ * (star z * δ).re := by
    have hc : (τ : ℂ) * (starRingEnd ℂ) δ * z = (starRingEnd ℂ) ((τ : ℂ) * (star z * δ)) := by
      simp; ring
    rw [hc, Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [h1, h2, h3, h4] at hre
  linarith

/-- Pullback of any point `z ∈ convexHull ℝ (Set.range lam)` to a unit vector `x : B → ℂ` with
`⟨x|V|x⟩ = z` when `V = U * diagonal lam * Uᴴ`. -/
private theorem exists_unitVec_of_mem_convexHull_eigenvalues {B : Type*} [Fintype B]
    [DecidableEq B] [Nonempty B] {V U : Matrix B B ℂ} {lam : B → ℂ}
    (hU : U ∈ Matrix.unitaryGroup B ℂ) (hV_eq : V = U * Matrix.diagonal lam * Uᴴ)
    {z : ℂ} (hz : z ∈ convexHull ℝ (Set.range lam)) :
    ∃ x : B → ℂ, star x ⬝ᵥ x = 1 ∧ star x ⬝ᵥ (V *ᵥ x) = z := by
  classical
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [_root_.convexHull_eq] at hz
  obtain ⟨ι, s, w, f, hw, hw1, hf, hcomb⟩ := hz
  let bOf : ι → B := fun i => if h : i ∈ s then (hf i h).choose else Classical.arbitrary B
  have hbOf : ∀ i ∈ s, lam (bOf i) = f i := fun i hi => by
    simp only [bOf, hi, ↓reduceDIte]; exact (hf i hi).choose_spec
  let wB : B → ℝ := fun b => ∑ i ∈ s.filter (fun i => bOf i = b), w i
  have hwB_nn : ∀ b, 0 ≤ wB b := fun b =>
    Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
  have hwB_sum : ∑ b : B, wB b = 1 := by
    rw [← hw1]
    simpa [wB] using (Finset.sum_fiberwise_of_maps_to (g := bOf)
      (fun _ _ => Finset.mem_univ _) w)
  have hz_eq : z = ∑ b : B, (wB b) • lam b := by
    rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    rw [(Finset.sum_fiberwise_of_maps_to (g := bOf)
      (fun _ _ => Finset.mem_univ _) (fun i => w i • f i)).symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨his, hbi⟩ := Finset.mem_filter.1 hi
    rw [← hbOf i his, hbi]
  let y : B → ℂ := fun b => (Real.sqrt (wB b) : ℂ)
  let x : B → ℂ := U *ᵥ y
  have hy_u : star y ⬝ᵥ y = 1 := by
    simp only [y, dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    have hsum : ∑ b : B, ((Real.sqrt (wB b) * Real.sqrt (wB b) : ℝ) : ℂ) =
        ((∑ b : B, wB b : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [Real.mul_self_sqrt (hwB_nn b)]
    rw [hsum, hwB_sum, Complex.ofReal_one]
  have hx_u : star x ⬝ᵥ x = 1 := by
    simp only [x, Matrix.star_mulVec, dotProduct_mulVec, vecMul_vecMul, hUU, Matrix.vecMul_one]
    exact hy_u
  have hexp : star x ⬝ᵥ (V *ᵥ x) = z := by
    have hVx : V *ᵥ x = U *ᵥ (Matrix.diagonal lam *ᵥ y) := by
      calc V *ᵥ x = (U * Matrix.diagonal lam * Uᴴ * U) *ᵥ y := by
            simp only [hV_eq, x, Matrix.mulVec_mulVec]
        _ = U *ᵥ (Matrix.diagonal lam *ᵥ y) := by
            rw [Matrix.mul_assoc, hUU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hVx]
    have hdot_y : star x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) =
        star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
      calc star x ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y))
          = (star y ᵥ* Uᴴ) ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ y)) := by
              simp only [x, Matrix.star_mulVec]
        _ = (star y ᵥ* (Uᴴ * U)) ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
              rw [dotProduct_mulVec, vecMul_vecMul]
        _ = star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by rw [hUU, Matrix.vecMul_one]
    rw [hdot_y, hz_eq]
    simp only [dotProduct, Matrix.mulVec_diagonal, y, Pi.star_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.real_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    calc (Real.sqrt (wB b) : ℂ) * (lam b * (Real.sqrt (wB b) : ℂ))
        = ((Real.sqrt (wB b) * Real.sqrt (wB b) : ℝ) : ℂ) * lam b := by push_cast; ring
      _ = (wB b : ℂ) * lam b := by rw [Real.mul_self_sqrt (hwB_nn b)]
  exact ⟨x, hx_u, hexp⟩

/-- For a unitarily diagonalized `V = U * diagonal lam * Uᴴ`, `numRangeDistZero V` is attained by a
unit vector `x₀` whose expectation value `z₀ = ⟨x₀|V|x₀⟩` satisfies the supporting-hyperplane
inequality `‖z₀‖² ≤ Re(z₀* lam b)` for every eigenvalue `lam b`. -/
theorem exists_min_numRange_of_unitary {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {V U : Matrix B B ℂ} {lam : B → ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (hlam : ∀ b, ‖lam b‖ = 1) (hV_eq : V = U * Matrix.diagonal lam * Uᴴ) :
    ∃ x₀ : B → ℂ, star x₀ ⬝ᵥ x₀ = 1 ∧
      ‖star x₀ ⬝ᵥ (V *ᵥ x₀)‖ = numRangeDistZero V ∧
      0 ≤ numRangeDistZero V ∧ numRangeDistZero V ≤ 1 ∧
      (∀ b : B, ‖star x₀ ⬝ᵥ (V *ᵥ x₀)‖ ^ 2 ≤ (star (star x₀ ⬝ᵥ (V *ᵥ x₀)) * lam b).re) := by
  set S : Set ℂ := convexHull ℝ (Set.range lam)
  have hS_comp : IsCompact S := (Set.finite_range lam).isCompact_convexHull ℝ
  have hS_ne : S.Nonempty :=
    ⟨lam (Classical.arbitrary B), subset_convexHull ℝ _ ⟨Classical.arbitrary B, rfl⟩⟩
  have hS_conv : Convex ℝ S := convex_convexHull ℝ _
  have hrange_eq :
      {r : ℝ | ∃ x : B → ℂ, star x ⬝ᵥ x = 1 ∧ r = ‖star x ⬝ᵥ (V *ᵥ x)‖} =
      (fun z : ℂ => ‖z‖) '' S := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      let y : B → ℂ := Uᴴ *ᵥ x
      have hy_u : ∑ b : B, ‖y b‖ ^ 2 = 1 := by
        have hdot : star y ⬝ᵥ y = 1 := by
          have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
          simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, dotProduct_mulVec,
            vecMul_vecMul, hUU', Matrix.vecMul_one]
          exact hx
        have hre := congrArg Complex.re hdot
        rw [Matrix.dotProduct_star_self_re, Complex.one_re] at hre
        exact hre
      have hexp : star x ⬝ᵥ (V *ᵥ x) = ∑ b : B, (‖y b‖ ^ 2) • lam b := by
        have h1 : star x ⬝ᵥ (V *ᵥ x) = star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
          simp only [hV_eq, y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
            ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
        rw [h1]
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.real_smul]
        refine Finset.sum_congr rfl fun b _ => ?_
        calc star (y b) * (lam b * y b) = (star (y b) * y b) * lam b := by ring
          _ = ((‖y b‖ ^ 2 : ℝ) : ℂ) * lam b := by
              rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      refine ⟨star x ⬝ᵥ (V *ᵥ x), ?_, rfl⟩
      rw [hexp]
      exact hS_conv.sum_mem (fun b _ => sq_nonneg _) hy_u fun b _ =>
        subset_convexHull ℝ _ ⟨b, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx_u, hexp⟩ := exists_unitVec_of_mem_convexHull_eigenvalues hU hV_eq hz
      exact ⟨x, hx_u, by rw [hexp]⟩
  obtain ⟨z₀, hz₀_S, hz₀_min⟩ := hS_comp.exists_isMinOn hS_ne continuous_norm.continuousOn
  have hdist_eq : numRangeDistZero V = ‖z₀‖ := by
    rw [numRangeDistZero, hrange_eq]
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg z⟩ ⟨z₀, hz₀_S, rfl⟩
    · refine le_csInf ⟨‖z₀‖, z₀, hz₀_S, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz₀_min hz
  have hz₀_norm_le : ‖z₀‖ ≤ 1 := by
    have h1 : ‖z₀‖ ≤ ‖lam (Classical.arbitrary B)‖ :=
      hz₀_min (subset_convexHull ℝ _ ⟨Classical.arbitrary B, rfl⟩)
    rwa [hlam] at h1
  obtain ⟨x₁, hx₁_u, hx₁_eq⟩ := exists_unitVec_of_mem_convexHull_eigenvalues hU hV_eq hz₀_S
  refine ⟨x₁, hx₁_u, by rw [hx₁_eq, hdist_eq], by rw [hdist_eq]; exact norm_nonneg z₀,
    by rw [hdist_eq]; exact hz₀_norm_le, fun b => ?_⟩
  rw [hx₁_eq]
  by_contra hlt
  push Not at hlt
  set δ : ℂ := lam b - z₀
  have hre_neg : (star z₀ * δ).re < 0 := by
    have h1 : (star z₀ * δ).re = (star z₀ * lam b).re - ‖z₀‖ ^ 2 := by
      simp only [δ, mul_sub, Complex.sub_re, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    linarith
  set τ : ℝ := min 1 (-(star z₀ * δ).re / (‖δ‖ ^ 2 + 1))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos (neg_pos.2 hre_neg) (by positivity))
  have hτ_le1 : τ ≤ 1 := min_le_left _ _
  have hcomb_mem : (1 - τ) • z₀ + τ • lam b ∈ S :=
    hS_conv hz₀_S (subset_convexHull ℝ _ ⟨b, rfl⟩) (by linarith) hτ_pos.le (by ring)
  have hmin_le : ‖z₀‖ ^ 2 ≤ ‖(1 - τ) • z₀ + τ • lam b‖ ^ 2 := by
    have h : ‖z₀‖ ≤ ‖(1 - τ) • z₀ + τ • lam b‖ := hz₀_min hcomb_mem
    nlinarith [norm_nonneg z₀]
  have hcomb_eq : (1 - τ) • z₀ + τ • lam b = z₀ + (τ : ℂ) * δ := by
    simp only [δ, Complex.real_smul]; push_cast; ring
  rw [hcomb_eq, norm_add_ofReal_mul_sq] at hmin_le
  have hτ_le_rhs : τ ≤ -(star z₀ * δ).re / (‖δ‖ ^ 2 + 1) := min_le_right _ _
  have hmul : τ * (‖δ‖ ^ 2 + 1) ≤ -(star z₀ * δ).re :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < ‖δ‖ ^ 2 + 1)).1 hτ_le_rhs
  have hstrict : τ * ‖δ‖ ^ 2 < -2 * (star z₀ * δ).re := by nlinarith
  nlinarith

/-- **Complete exact operational robustness formula for every qubit-controlled unitary `C-V`**:
for every finite nonempty `B` and every unitary `V ∈ U(B)`,
`R_g(C-V) = R_s(C-V) = √(1 - (numRangeDistZero V)²)`. -/
theorem cGate_opRob_eq {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    opGlobalRob (krausOp (cGate V)) = Real.sqrt (1 - numRangeDistZero V ^ 2) ∧
      opSepRob (krausOp (cGate V)) = Real.sqrt (1 - numRangeDistZero V ^ 2) := by
  obtain ⟨U, lam, hU, hlam, hV_eq⟩ := exists_unitary_diag_of_unitary hV
  obtain ⟨x₀, hx₀_u, hx₀_dist, hdist_nn, hdist_le1, hsupp⟩ :=
    exists_min_numRange_of_unitary hU hlam hV_eq
  set z₀ : ℂ := star x₀ ⬝ᵥ (V *ᵥ x₀)
  have hne_sep : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) B,
      IsSepCPTP F ∧ IsSepCP (krausOp (cGate V) + (t : ℂ) • F)}.Nonempty :=
    ⟨1, by norm_num, exists_sepCPTP_cGate_one hV⟩
  have hgl_le_sep : opGlobalRob (krausOp (cGate V)) ≤ opSepRob (krausOp (cGate V)) :=
    opGlobalRob_le_opSepRob hne_sep
  have hlb : Real.sqrt (1 - numRangeDistZero V ^ 2) ≤ opGlobalRob (krausOp (cGate V)) := by
    rw [← hx₀_dist]
    exact sqrt_one_sub_sq_norm_expect_le_opGlobalRob_cGate hV hx₀_u
  have hub : opSepRob (krausOp (cGate V)) ≤ Real.sqrt (1 - numRangeDistZero V ^ 2) := by
    rcases eq_or_lt_of_le hdist_nn with h0 | hpos
    · rw [← h0]; simpa using opSepRob_cGate_le_one hV
    · have hz₀_pos : 0 < ‖z₀‖ := by rwa [hx₀_dist]
      set μ : ℂ := z₀ / (‖z₀‖ : ℂ)
      have hμ_norm : ‖μ‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z₀), div_self hz₀_pos.ne']
      have harc : ∀ b : B, numRangeDistZero V ≤ (star μ * lam b).re := by
        intro b
        have h1 : (star μ * lam b).re = (star z₀ * lam b).re / ‖z₀‖ := by
          have : star μ * lam b = (star z₀ * lam b) / (‖z₀‖ : ℂ) := by
            simp only [μ, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
          rw [this, Complex.div_ofReal_re]
        rw [h1, le_div_iff₀ hz₀_pos, ← hx₀_dist, ← sq]
        exact hsupp b
      exact opSepRob_cGate_le_of_arc_bound hU hlam hV_eq hμ_norm hpos hdist_le1 harc
  exact ⟨le_antisymm (hgl_le_sep.trans hub) hlb, le_antisymm hub (hlb.trans hgl_le_sep)⟩

/-- For every qubit-controlled unitary `C-V` in every dimension, `R_g(C-V) = R_s(C-V)`. -/
theorem cGate_opGlobalRob_eq_opSepRob {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    opGlobalRob (krausOp (cGate V)) = opSepRob (krausOp (cGate V)) :=
  (cGate_opRob_eq hV).1.trans (cGate_opRob_eq hV).2.symm

end ExactControlledRobustness

/-! ### Complete coordinate-free classification of strict separation in Harrow–Nielsen (73)–(74) -/

section ExactSeparationClassification

/-- Equivalence between the coordinate-free matrix identity `z* V + z Vᴴ = 2 ‖z‖² I` and the
eigenvalue condition `∀ b, Re(z* lam b) = ‖z‖²` for `V = U * diagonal lam * Uᴴ`. -/
private theorem cGate_matrix_id_iff_re_eq {B : Type*} [Fintype B] [DecidableEq B]
    {V U : Matrix B B ℂ} {lam : B → ℂ} (hU : U ∈ Matrix.unitaryGroup B ℂ)
    (hV_eq : V = U * Matrix.diagonal lam * Uᴴ) (z : ℂ) :
    (star z • V + z • Vᴴ = ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ)) ↔
      ∀ b : B, (star z * lam b).re = ‖z‖ ^ 2 := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hVh : Vᴴ = U * Matrix.diagonal (fun b => star (lam b)) * Uᴴ := by
    rw [hV_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  have hdiag_lhs :
      Uᴴ * (star z • V + z • Vᴴ) * U =
        Matrix.diagonal fun b => star z * lam b + z * star (lam b) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    have h1 : Uᴴ * V * U = Matrix.diagonal lam := by
      calc Uᴴ * V * U = (Uᴴ * U) * Matrix.diagonal lam * (Uᴴ * U) := by
            rw [hV_eq]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    have h2 : Uᴴ * Vᴴ * U = Matrix.diagonal (fun b => star (lam b)) := by
      calc Uᴴ * Vᴴ * U = (Uᴴ * U) * Matrix.diagonal (fun b => star (lam b)) * (Uᴴ * U) := by
            rw [hVh]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun b => star (lam b)) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    rw [h1, h2]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag_rhs :
      Uᴴ * (((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ)) * U =
        Matrix.diagonal fun _ : B => ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    ext i j; by_cases hij : i = j <;> simp [hij]
  constructor
  · intro heq b
    have h := congrArg (fun M => (Uᴴ * M * U) b b) heq
    rw [hdiag_lhs, hdiag_rhs] at h
    simp only [Matrix.diagonal_apply_eq] at h
    have hre := congrArg Complex.re h
    have hconj : (z * star (lam b)).re = (star z * lam b).re := by
      have : z * star (lam b) = star (star z * lam b) := by simp
      rw [this, Complex.star_def, Complex.conj_re]
    simp only [Complex.add_re, hconj, Complex.ofReal_re] at hre
    linarith
  · intro hall
    have hdiag_eq : Uᴴ * (star z • V + z • Vᴴ) * U =
        Uᴴ * (((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ)) * U := by
      rw [hdiag_lhs, hdiag_rhs]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        have hadd : star z * lam i + z * star (lam i) =
            ((2 * (star z * lam i).re : ℝ) : ℂ) := by
          have hconj : z * star (lam i) = (starRingEnd ℂ) (star z * lam i) := by simp
          rw [hconj, Complex.add_conj]
        rw [hadd, hall i]
      · simp [hij]
    calc star z • V + z • Vᴴ
        = U * (Uᴴ * (star z • V + z • Vᴴ) * U) * Uᴴ := by
          calc star z • V + z • Vᴴ
              = (U * Uᴴ) * (star z • V + z • Vᴴ) * (U * Uᴴ) := by
                rw [hUU', Matrix.one_mul, Matrix.mul_one]
            _ = U * (Uᴴ * (star z • V + z • Vᴴ) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Uᴴ * (((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ)) * U) * Uᴴ := by
          rw [hdiag_eq]
      _ = ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
          calc U * (Uᴴ * (((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ)) * U) * Uᴴ
              = (U * Uᴴ) * (((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ)) * (U * Uᴴ) := by
                simp only [Matrix.mul_assoc]
            _ = ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
                rw [hUU', Matrix.one_mul, Matrix.mul_one]

/-- **Coordinate-free exact characterization of equality vs. strict separation in Harrow–Nielsen
(73)–(74) for all qubit-controlled unitaries**:
for every finite nonempty `B` and every unitary `V ∈ U(B)`, letting `z = tr(V) / |B|`,
`R(ρ(C-V)) = R_g(C-V)  ↔  z* V + z Vᴴ = 2 ‖z‖² I_B`. -/
theorem cGate_stateRob_eq_opGlobalRob_iff {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    stateRob (choiState (krausOp (cGate V))) = opGlobalRob (krausOp (cGate V)) ↔
      star (V.trace / (Fintype.card B : ℂ)) • V + (V.trace / (Fintype.card B : ℂ)) • Vᴴ =
        ((2 * ‖V.trace / (Fintype.card B : ℂ)‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
  set z : ℂ := V.trace / (Fintype.card B : ℂ)
  have hd_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hd_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨U, lam, hU, hlam, hV_eq⟩ := exists_unitary_diag_of_unitary hV
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr_lam : V.trace = ∑ b : B, lam b := by
    rw [hV_eq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hz_norm : ‖z‖ = ‖V.trace‖ / (Fintype.card B : ℝ) := by simp [z]
  have hz_norm_le : ‖z‖ ≤ 1 := by
    rw [hz_norm, div_le_one hd_pos, htr_lam]
    calc ‖∑ b : B, lam b‖ ≤ ∑ b : B, ‖lam b‖ := norm_sum_le _ _
      _ = ∑ _b : B, (1 : ℝ) := Finset.sum_congr rfl fun b _ => hlam b
      _ = (Fintype.card B : ℝ) := by simp
  have hz_mem_conv : z ∈ convexHull ℝ (Set.range lam) := by
    have hz_avg : z = ∑ b : B, ((Fintype.card B : ℝ)⁻¹) • lam b := by
      simp only [z, htr_lam, Complex.real_smul, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by push_cast; ring
    rw [hz_avg]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ => inv_nonneg.2 hd_pos.le) ?_
      (fun b _ => subset_convexHull ℝ _ ⟨b, rfl⟩)
    simp [hd_pos.ne']
  have hdist_le_z : numRangeDistZero V ≤ ‖z‖ := by
    obtain ⟨x, hx_u, hexp⟩ := exists_unitVec_of_mem_convexHull_eigenvalues hU hV_eq hz_mem_conv
    exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx_u, by rw [hexp]⟩
  have hst := stateRob_choiState_cGate hV
  have hop := (cGate_opRob_eq hV).1
  have hdist_nn : 0 ≤ numRangeDistZero V :=
    Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)
  rw [hst, hop, ← hz_norm, cGate_matrix_id_iff_re_eq hU hV_eq z]
  constructor
  · intro heq
    have hsq : 1 - ‖z‖ ^ 2 = 1 - numRangeDistZero V ^ 2 := by
      have h1 := congrArg (fun r => r ^ 2) heq
      rw [Real.sq_sqrt (by nlinarith [hz_norm_le, norm_nonneg z]),
        Real.sq_sqrt (by nlinarith [hdist_le_z, hz_norm_le, hdist_nn])] at h1
      exact h1
    have hdist_eq : numRangeDistZero V = ‖z‖ := by nlinarith [hdist_nn, norm_nonneg z]
    by_cases hz0 : z = 0
    · intro b; simp [hz0]
    · have hge : ∀ b : B, ‖z‖ ^ 2 ≤ (star z * lam b).re := by
        intro b
        by_contra hlt
        push Not at hlt
        set δ : ℂ := lam b - z
        have hre_neg : (star z * δ).re < 0 := by
          have h1 : (star z * δ).re = (star z * lam b).re - ‖z‖ ^ 2 := by
            simp only [δ, mul_sub, Complex.sub_re, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, Complex.ofReal_re]
          linarith
        set τ : ℝ := min 1 (-(star z * δ).re / (‖δ‖ ^ 2 + 1))
        have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos (neg_pos.2 hre_neg) (by positivity))
        have hτ_le1 : τ ≤ 1 := min_le_left _ _
        have hcomb_mem : (1 - τ) • z + τ • lam b ∈ convexHull ℝ (Set.range lam) :=
          (convex_convexHull ℝ _) hz_mem_conv (subset_convexHull ℝ _ ⟨b, rfl⟩)
            (by linarith) hτ_pos.le (by ring)
        obtain ⟨x, hx_u, hexp⟩ :=
          exists_unitVec_of_mem_convexHull_eigenvalues hU hV_eq hcomb_mem
        have hcomb_eq : (1 - τ) • z + τ • lam b = z + (τ : ℂ) * δ := by
          simp only [δ, Complex.real_smul]; push_cast; ring
        have hle_exp : ‖z‖ ≤ ‖z + (τ : ℂ) * δ‖ := by
          rw [← hdist_eq, ← hcomb_eq, ← hexp]
          exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx_u, rfl⟩
        have hsq_le : ‖z‖ ^ 2 ≤ ‖z + (τ : ℂ) * δ‖ ^ 2 := by nlinarith [norm_nonneg z]
        rw [norm_add_ofReal_mul_sq] at hsq_le
        have hτ_le_rhs : τ ≤ -(star z * δ).re / (‖δ‖ ^ 2 + 1) := min_le_right _ _
        have hmul : τ * (‖δ‖ ^ 2 + 1) ≤ -(star z * δ).re :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < ‖δ‖ ^ 2 + 1)).1 hτ_le_rhs
        nlinarith
      have hsum_eq : ∑ b : B, ((star z * lam b).re - ‖z‖ ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, ← Complex.re_sum, ← Finset.mul_sum, ← htr_lam,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hprod : star z * V.trace = ((Fintype.card B : ℝ) * ‖z‖ ^ 2 : ℝ) := by
          have hv : V.trace = (Fintype.card B : ℂ) * z := by simp only [z]; field_simp
          rw [hv, show star z * ((Fintype.card B : ℂ) * z) =
              (Fintype.card B : ℂ) * (star z * z) by ring,
            Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          push_cast; ring
        rw [hprod, Complex.ofReal_re, sub_self]
      intro b
      have hb0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.2 (hge k))).1
        hsum_eq b (Finset.mem_univ b)
      linarith
  · intro hall
    by_cases hz0 : z = 0
    · have hdist0 : numRangeDistZero V = 0 := le_antisymm (by simpa [hz0] using hdist_le_z) hdist_nn
      rw [hz0, hdist0]; simp
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hz_le_dist : ‖z‖ ≤ numRangeDistZero V := by
        obtain ⟨x₀, hx₀_u, _, _, _, _⟩ := exists_min_numRange_of_unitary hU hlam hV_eq
        refine le_csInf ⟨‖star x₀ ⬝ᵥ (V *ᵥ x₀)‖, x₀, hx₀_u, rfl⟩ ?_
        rintro _ ⟨x, hx_u, rfl⟩
        let y : B → ℂ := Uᴴ *ᵥ x
        have hy_u : ∑ b : B, ‖y b‖ ^ 2 = 1 := by
          have hdot : star y ⬝ᵥ y = 1 := by
            simp only [y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
              dotProduct_mulVec, vecMul_vecMul, hUU', Matrix.vecMul_one]
            exact hx_u
          have hre := congrArg Complex.re hdot
          rw [Matrix.dotProduct_star_self_re, Complex.one_re] at hre
          exact hre
        have hexp : star x ⬝ᵥ (V *ᵥ x) = ∑ b : B, ((‖y b‖ ^ 2 : ℝ) : ℂ) * lam b := by
          have h1 : star x ⬝ᵥ (V *ᵥ x) = star y ⬝ᵥ (Matrix.diagonal lam *ᵥ y) := by
            simp only [hV_eq, y, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
              ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
          rw [h1]
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_congr rfl fun b _ => ?_
          calc star (y b) * (lam b * y b) = (star (y b) * y b) * lam b := by ring
            _ = ((‖y b‖ ^ 2 : ℝ) : ℂ) * lam b := by
                rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hre_eq : (star z * (star x ⬝ᵥ (V *ᵥ x))).re = ‖z‖ ^ 2 := by
          rw [hexp, Finset.mul_sum, Complex.re_sum]
          have hterm : ∀ b : B, (star z * (((‖y b‖ ^ 2 : ℝ) : ℂ) * lam b)).re =
              ‖y b‖ ^ 2 * ‖z‖ ^ 2 := by
            intro b
            have : star z * (((‖y b‖ ^ 2 : ℝ) : ℂ) * lam b) =
                ((‖y b‖ ^ 2 : ℝ) : ℂ) * (star z * lam b) := by ring
            rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
              hall b]
          simp_rw [hterm, ← Finset.sum_mul, hy_u, one_mul]
        have hcs : ‖z‖ ^ 2 ≤ ‖z‖ * ‖star x ⬝ᵥ (V *ᵥ x)‖ := by
          calc ‖z‖ ^ 2 = (star z * (star x ⬝ᵥ (V *ᵥ x))).re := hre_eq.symm
            _ ≤ ‖star z * (star x ⬝ᵥ (V *ᵥ x))‖ := Complex.re_le_norm _
            _ = ‖z‖ * ‖star x ⬝ᵥ (V *ᵥ x)‖ := by rw [norm_mul, norm_star]
        exact le_of_mul_le_mul_left (by linarith) hz_pos
      have hdist_eq : numRangeDistZero V = ‖z‖ := le_antisymm hdist_le_z hz_le_dist
      rw [hdist_eq]

/-- **Exact iff characterization of strict separation in Harrow–Nielsen (73)–(74)** for all
qubit-controlled unitaries `C-V`. -/
theorem cGate_strict_sep_iff {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    stateRob (choiState (krausOp (cGate V))) < opGlobalRob (krausOp (cGate V)) ↔
      star (V.trace / (Fintype.card B : ℂ)) • V + (V.trace / (Fintype.card B : ℂ)) • Vᴴ ≠
        ((2 * ‖V.trace / (Fintype.card B : ℂ)‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix B B ℂ) := by
  have hTP := isTP_krausOp_of_unitary (cGate_mem_unitary hV)
  have hne_sep : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) B,
      IsSepCPTP F ∧ IsSepCP (krausOp (cGate V) + (t : ℂ) • F)}.Nonempty :=
    ⟨1, by norm_num, exists_sepCPTP_cGate_one hV⟩
  have hle : stateRob (choiState (krausOp (cGate V))) ≤ opGlobalRob (krausOp (cGate V)) := by
    rw [cGate_opGlobalRob_eq_opSepRob hV]
    exact stateRob_le_opSepRob hTP hne_sep
  rw [lt_iff_le_and_ne]
  exact ⟨fun h => (cGate_stateRob_eq_opGlobalRob_iff hV).not.1 h.2,
    fun h => ⟨hle, (cGate_stateRob_eq_opGlobalRob_iff hV).not.2 h⟩⟩

/-- **Every odd-dimensional non-scalar, non-traceless unitary gives strict separation**:
for every odd `|B|` (in particular every `d = 3, 5, 7, …`) and every unitary `V ∈ U(B)` with
`V.trace ≠ 0` and `V ≠ c • 1`, both Harrow–Nielsen inequalities are strict:
`R(ρ(C-V)) < R_g(C-V) = R_s(C-V)`. -/
theorem cGate_strict_sep_of_odd_card {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ)
    (hodd : Odd (Fintype.card B)) (htr : V.trace ≠ 0)
    (hnonscalar : ∀ c : ℂ, V ≠ c • (1 : Matrix B B ℂ)) :
    stateRob (choiState (krausOp (cGate V))) < opGlobalRob (krausOp (cGate V)) ∧
      opGlobalRob (krausOp (cGate V)) = opSepRob (krausOp (cGate V)) := by
  refine ⟨?_, cGate_opGlobalRob_eq_opSepRob hV⟩
  rw [cGate_strict_sep_iff hV]
  intro heq
  set z : ℂ := V.trace / (Fintype.card B : ℂ)
  have hd_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hz_ne : z ≠ 0 := div_ne_zero htr hd_ne
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
  obtain ⟨U, lam, hU, hlam, hV_eq⟩ := exists_unitary_diag_of_unitary hV
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have htr_lam : V.trace = ∑ b : B, lam b := by
    rw [hV_eq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  have hre_all : ∀ b : B, (star z * lam b).re = ‖z‖ ^ 2 :=
    (cGate_matrix_id_iff_re_eq hU hV_eq z).1 heq
  set μ : ℂ := z / (‖z‖ : ℂ)
  have hμ_norm : ‖μ‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self hz_pos.ne']
  have hμ_u' : μ * star μ = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hμ_norm, Complex.ofReal_one, one_pow]
  let w : B → ℂ := fun b => star μ * lam b
  have hw_norm : ∀ b, ‖w b‖ = 1 := fun b => by simp [w, hμ_norm, hlam b]
  have hw_re : ∀ b, (w b).re = ‖z‖ := by
    intro b
    have hw_div : w b = (star z * lam b) / (‖z‖ : ℂ) := by
      simp only [w, μ, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
    rw [hw_div, Complex.div_ofReal_re, hre_all b, sq, mul_div_cancel_right₀ _ hz_pos.ne']
  have hz_le1 : ‖z‖ ≤ 1 := by
    have h := Complex.re_le_norm (w (Classical.arbitrary B))
    rw [hw_re, hw_norm] at h
    exact h
  rcases eq_or_lt_of_le hz_le1 with hz1 | hz_lt1
  · have hlam_eq : ∀ b, lam b = μ := by
      intro b
      have hsq : (w b).re ^ 2 + (w b).im ^ 2 = 1 := by
        have h := Complex.sq_norm (w b)
        rw [hw_norm b, one_pow, Complex.normSq_apply] at h; linarith
      rw [hw_re b, hz1] at hsq
      have him0 : (w b).im = 0 := by nlinarith
      have hw1 : w b = 1 := Complex.ext (by simp [hw_re b, hz1]) (by simp [him0])
      calc lam b = (μ * star μ) * lam b := by rw [hμ_u', one_mul]
        _ = μ * w b := by dsimp [w]; ring
        _ = μ := by rw [hw1, mul_one]
    have hV_sc : V = μ • (1 : Matrix B B ℂ) := by
      have hdiag : Matrix.diagonal lam = μ • (1 : Matrix B B ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij, hlam_eq]
      rw [hV_eq, hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
    exact hnonscalar μ hV_sc
  · set y : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.2 (by nlinarith)
    have hw_im : ∀ b : B, (w b).im = y ∨ (w b).im = -y := by
      intro b
      have hsq : (w b).re ^ 2 + (w b).im ^ 2 = 1 := by
        have h := Complex.sq_norm (w b)
        rw [hw_norm b, one_pow, Complex.normSq_apply] at h; linarith
      rw [hw_re b] at hsq
      have hy2 : y ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith)
      have hmul : ((w b).im - y) * ((w b).im + y) = 0 := by nlinarith
      rcases mul_eq_zero.1 hmul with h1 | h2
      · left; linarith
      · right; linarith
    let Spos : Finset B := Finset.univ.filter fun b => (w b).im = y
    let Sneg : Finset B := Finset.univ.filter fun b => (w b).im = -y
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_filter]
      intro b _ h1 h2; linarith
    have hunion : Spos ∪ Sneg = Finset.univ := by
      ext b
      simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact hw_im b
    have hcard : Spos.card + Sneg.card = Fintype.card B := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsum_im : ∑ b : B, (w b).im = 0 := by
      rw [← Complex.im_sum]
      have hsum_w : ∑ b : B, w b = ((Fintype.card B : ℝ) * ‖z‖ : ℝ) := by
        simp only [w, ← Finset.mul_sum, ← htr_lam]
        have hv : V.trace = (Fintype.card B : ℂ) * z := by simp only [z]; field_simp
        rw [hv, show star μ * ((Fintype.card B : ℂ) * z) =
            (Fintype.card B : ℂ) * (star μ * z) by ring]
        have hμz : star μ * z = (‖z‖ : ℂ) := by
          simp only [μ, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
            Complex.conj_mul', sq]
          have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz_pos.ne'
          field_simp
        rw [hμz]; push_cast; ring
      rw [hsum_w, Complex.ofReal_im]
    have hsum_split : ∑ b : B, (w b).im = ((Spos.card : ℝ) - (Sneg.card : ℝ)) * y := by
      rw [← hunion, Finset.sum_union hdisj]
      have h1 : ∑ b ∈ Spos, (w b).im = (Spos.card : ℝ) * y := by
        calc ∑ b ∈ Spos, (w b).im = ∑ _b ∈ Spos, y :=
              Finset.sum_congr rfl fun b hb => (Finset.mem_filter.1 hb).2
          _ = (Spos.card : ℝ) * y := by simp
      have h2 : ∑ b ∈ Sneg, (w b).im = (Sneg.card : ℝ) * (-y) := by
        calc ∑ b ∈ Sneg, (w b).im = ∑ _b ∈ Sneg, (-y) :=
              Finset.sum_congr rfl fun b hb => (Finset.mem_filter.1 hb).2
          _ = (Sneg.card : ℝ) * (-y) := by simp
      rw [h1, h2]; ring
    have hcard_eq : Spos.card = Sneg.card := by
      have h0 : ((Spos.card : ℝ) - (Sneg.card : ℝ)) * y = 0 := by linarith
      have hdiff : (Spos.card : ℝ) - (Sneg.card : ℝ) = 0 :=
        (mul_eq_zero.1 h0).resolve_right hy_pos.ne'
      exact_mod_cast sub_eq_zero.1 hdiff
    obtain ⟨k, hk⟩ := hodd
    omega

/-- **Exact operational robustness of every single-phase controlled unitary**:
for every `d ≥ 2` and every `λ ∈ ℂ` with `‖λ‖ = 1`, `V = diag(λ, 1, …, 1)` satisfies
`R_g(C-V) = R_s(C-V) = ‖1 - λ‖ / 2`.
Combined with `cGate_strict_sep_of_single_phase`, this pins down the exact operational value for
every nontrivial single-phase gate in every dimension `d ≥ 3`. -/
theorem cGate_single_phase_exact_rob {d : ℕ} (hd : 2 ≤ d) {lam : ℂ} (hlam : ‖lam‖ = 1) :
    let V : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.diagonal fun i : Fin d => if i.val = 0 then lam else 1
    opGlobalRob (krausOp (cGate V)) = ‖1 - lam‖ / 2 ∧
      opSepRob (krausOp (cGate V)) = ‖1 - lam‖ / 2 := by
  intro V
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hV_u : V ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_mul', hlam,
        Complex.ofReal_one, one_pow]
    · simp [hi]
  have hlb : ‖1 - lam‖ / 2 ≤ opGlobalRob (krausOp (cGate V)) := by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let e0 : Fin d → ℂ := Pi.single i0 1
    let e1 : Fin d → ℂ := Pi.single i1 1
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have he0 : star e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Pi.single_apply]
    have he1 : star e1 ⬝ᵥ e1 = 1 := by simp [e1, dotProduct, Pi.single_apply]
    have he01 : star e0 ⬝ᵥ e1 = 0 := by simp [e0, e1, dotProduct, Pi.single_apply, Ne.symm h01]
    have hVe0 : V *ᵥ e0 = lam • e0 := by
      ext i
      simp only [V, e0, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi : i = i0
      · subst hi; simp [i0]
      · simp [hi]
    have hVe1 : V *ᵥ e1 = (1 : ℂ) • e1 := by
      ext i
      simp only [V, e1, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases hi : i = i1
      · subst hi; simp [i1]
      · simp [hi]
    exact half_norm_sub_eigenvalue_le_opGlobalRob_cGate hV_u he1 he0
      (by
        have hc := congrArg star he01
        have hcomm : star (star e0 ⬝ᵥ e1) = star e1 ⬝ᵥ e0 := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        simpa [hcomm] using hc)
      hVe1 hVe0
  have hub : opSepRob (krausOp (cGate V)) ≤ ‖1 - lam‖ / 2 := by
    set m : ℂ := (1 + lam) / ((2 : ℝ) : ℂ)
    have hlam_sq : lam.re ^ 2 + lam.im ^ 2 = 1 := by
      have h := Complex.sq_norm lam
      rw [hlam, one_pow, Complex.normSq_apply] at h; linarith
    have hm_re : m.re = (1 + lam.re) / 2 := by
      simp only [m, Complex.div_ofReal_re, Complex.add_re, Complex.one_re]
    have hm_im : m.im = lam.im / 2 := by
      simp only [m, Complex.div_ofReal_im, Complex.add_im, Complex.one_im, zero_add]
    have hnorm_id : ‖m‖ ^ 2 + (‖1 - lam‖ / 2) ^ 2 = 1 := by
      have hm_sq : ‖m‖ ^ 2 = ((1 + lam.re) ^ 2 + lam.im ^ 2) / 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hm_re, hm_im]; ring
      have hd_sq : (‖1 - lam‖ / 2) ^ 2 = ((1 - lam.re) ^ 2 + lam.im ^ 2) / 4 := by
        rw [div_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub]
        ring
      rw [hm_sq, hd_sq]; linarith
    by_cases hm0 : m = 0
    · have h1m : ‖1 - lam‖ / 2 = 1 := by
        rw [hm0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at hnorm_id
        nlinarith [norm_nonneg (1 - lam)]
      rw [h1m]; exact opSepRob_cGate_le_one hV_u
    · have hm_pos : 0 < ‖m‖ := norm_pos_iff.2 hm0
      have hm_le1 : ‖m‖ ≤ 1 := by nlinarith [norm_nonneg (1 - lam)]
      set μ : ℂ := m / (‖m‖ : ℂ)
      have hμ_norm : ‖μ‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg m), div_self hm_pos.ne']
      have hm_sq : ‖m‖ ^ 2 = (1 + lam.re) / 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hm_re, hm_im]; linarith
      have hre_1 : (star m * 1).re = ‖m‖ ^ 2 := by
        rw [hm_sq, mul_one, Complex.star_def, Complex.conj_re, hm_re]
      have hre_lam : (star m * lam).re = ‖m‖ ^ 2 := by
        rw [hm_sq]
        have : star m * lam = (lam + 1) / ((2 : ℝ) : ℂ) := by
          simp only [m, Complex.star_def, map_div₀, map_add, map_one, Complex.conj_ofReal,
            div_mul_eq_mul_div, add_mul, one_mul, Complex.conj_mul', hlam, Complex.ofReal_one,
            one_pow]
        rw [this, Complex.div_ofReal_re, Complex.add_re, Complex.one_re]; ring
      have harc : ∀ i : Fin d, ‖m‖ ≤ (star μ * (if i.val = 0 then lam else 1)).re := by
        intro i
        have hdiv : (star μ * (if i.val = 0 then lam else 1)).re =
            (star m * (if i.val = 0 then lam else 1)).re / ‖m‖ := by
          have : star μ * (if i.val = 0 then lam else 1) =
              (star m * (if i.val = 0 then lam else 1)) / (‖m‖ : ℂ) := by
            simp only [μ, Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div]
          rw [this, Complex.div_ofReal_re]
        rw [hdiv, le_div_iff₀ hm_pos, ← sq]
        split_ifs
        · exact hre_lam.ge
        · exact hre_1.ge
      have hsqrt : Real.sqrt (1 - ‖m‖ ^ 2) = ‖1 - lam‖ / 2 := by
        have h1 : 1 - ‖m‖ ^ 2 = (‖1 - lam‖ / 2) ^ 2 := by linarith
        rw [h1, Real.sqrt_sq (by positivity)]
      rw [← hsqrt]
      exact opSepRob_cGate_le_of_arc_bound (one_mem _)
        (fun i => by split_ifs <;> simp [hlam])
        (by simp [V]) hμ_norm hm_pos hm_le1 harc
  have hgl_eq_sep := cGate_opGlobalRob_eq_opSepRob hV_u
  exact ⟨le_antisymm (hgl_eq_sep.le.trans hub) hlb,
    le_antisymm hub (hlb.trans hgl_eq_sep.le)⟩

end ExactSeparationClassification

end HarrowNielsen
