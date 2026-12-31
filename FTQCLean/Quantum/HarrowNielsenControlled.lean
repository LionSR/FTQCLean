/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenThm5

/-!
# Subspace-compression lower bounds and infinite separation families for controlled unitaries

This file proves a general subspace-compression lower bound on the operational global gate
robustness `R_g(C-V)` of any qubit-controlled unitary `C-V = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on
`ℂ² ⊗ ℂ^B`, and deduces infinite families of strict separations in Harrow–Nielsen's inequalities
(73)–(74) (arXiv:quant-ph/0301108, §V.B) across every target dimension `d ≥ 3`:

1. **Invariant-subspace compression bound**
   (`HarrowNielsen.stateRob_choiState_cGate_le_opGlobalRob_of_isometry`):
   for any isometry `J : Matrix B B' ℂ` (`Jᴴ J = 1`) intertwining `V J = J V'` with a unitary
   `V' ∈ U(B')`, compressing any feasible Choi noise matrix `σ` by `I_{R_A A} ⊗ (Jᵀ ⊗ Jᴴ)` gives
   a PSD matrix of trace at most `1` while preserving separability, yielding
   `R(ρ(C-V')) = √(1 - (‖tr V'‖ / |B'|)²) ≤ R_g(C-V)`.

2. **Spectral-diameter lower bound**
   (`HarrowNielsen.half_norm_sub_eigenvalue_le_opGlobalRob_cGate`):
   for any unitary `V ∈ U(B)` and any two orthonormal eigenvectors of `V` with eigenvalues `λ, μ`,
   `‖λ - μ‖ / 2 ≤ R_g(C-V)`.

3. **Exact `R_g = R_s = 1` and strict separation for every unitary with opposite eigenvalues**
   (`HarrowNielsen.cGate_opRob_eq_one_of_opposite_eigenvalues`,
   `HarrowNielsen.cGate_strict_sep_of_opposite_eigenvalues`,
   `HarrowNielsen.cGate_strict_sep_of_diag_opposite`):
   whenever `V ∈ U(B)` has eigenvalues `λ` and `-λ` (for instance, every non-scalar reflection
   or `diag(1, -1, λ_3, ...)`), `R_g(C-V) = R_s(C-V) = 1` holds conceptually without any matrix
   SDP certificate, and whenever `tr V ≠ 0`, both Harrow–Nielsen inequalities are strict:
   `R(ρ(C-V)) = √(1 - (‖tr V‖ / |B|)²) < 1 = R_g(C-V) = R_s(C-V)`.
   This covers all three `d = 3` examples of the referee report (`diag(1, 1, -1)`,
   `diag(1, -1, -1)`, `diag(1, i, -1)`) and every non-traceless reflection in every dimension
   `d ≥ 3`.

4. **Strict separation for every nontrivial controlled-phase gate in every dimension `d ≥ 3`**
   (`HarrowNielsen.cGate_strict_sep_of_single_phase`):
   even without opposite eigenvalues, for every `d ≥ 3` and every `λ ∈ ℂ` with `‖λ‖ = 1` and
   `λ ≠ 1`, `V = diag(λ, 1, …, 1)` satisfies
   `R(ρ(C-V)) < ‖1 - λ‖ / 2 ≤ R_g(C-V) ≤ R_s(C-V) ≤ 1`.

5. **Sharpness of `d = 3`: zero gap for every two-qubit controlled unitary (`d = 2`)**
   (`HarrowNielsen.cGate_twoQubit_robustness_eq`):
   for every `V ∈ U(2)` (even with `tr V ≠ 0`), `C-V` is locally unitarily equivalent to a
   two-term Pauli-diagonal gate `Re(δ)(I ⊗ I) - i Im(δ)(Z ⊗ Z)`, so Theorem 5 forces exact
   equality `R(ρ(C-V)) = R_g(C-V) = R_s(C-V) = √(1 - (‖tr V‖ / 2)²)`. Together with (3)–(4),
   this establishes `d = 3` (`ℂ² ⊗ ℂ³`) as the exact minimal target dimension for strict
   separation among qubit-controlled unitaries.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

section CompressionHelpers

private theorem trace_posSemidef_eq_ofReal_re {n : Type*} [Fintype n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    0 ≤ M.trace.re ∧ M.trace = (M.trace.re : ℂ) := by
  obtain ⟨m, u, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hM
  have hterm : ∀ i : Fin m,
      (vecMulVec (u i) (star (u i))).trace = ((∑ x : n, ‖u i x‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    change (pureMat (u i)).trace = _
    rw [trace_pureMat, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow]
  have htr : (∑ i : Fin m, vecMulVec (u i) (star (u i))).trace =
      ((∑ i : Fin m, ∑ x : n, ‖u i x‖ ^ 2 : ℝ) : ℂ) := by
    rw [trace_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hre : (∑ i : Fin m, vecMulVec (u i) (star (u i))).trace.re =
      ∑ i : Fin m, ∑ x : n, ‖u i x‖ ^ 2 := by
    rw [htr, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [htr, Complex.ofReal_re]

private theorem eq_zero_of_posSemidef_of_trace_re_eq_zero {n : Type*} [Fintype n]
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

/-- Local compression on the right subsystem `Y → Y'` preserves membership in the separable cone:
if `M ∈ Sep X Y` and `c = tr((1 ⊗ W) M (1 ⊗ W)ᴴ).re > 0`, then
`c⁻¹ • ((1 ⊗ W) M (1 ⊗ W)ᴴ) ∈ Sep X Y'`. -/
theorem mem_sep_compressRight {X Y Y' : Type*} [Fintype X] [Fintype Y] [Fintype Y']
    [DecidableEq X]
    (W : Matrix Y' Y ℂ) {M : Matrix (X × Y) (X × Y) ℂ} (hM : M ∈ VidalTarrach.Sep X Y)
    (hc : 0 < (((1 : Matrix X X ℂ) ⊗ₖ W) * M * ((1 : Matrix X X ℂ) ⊗ₖ W)ᴴ).trace.re) :
    (((((1 : Matrix X X ℂ) ⊗ₖ W) * M * ((1 : Matrix X X ℂ) ⊗ₖ W)ᴴ).trace.re)⁻¹ : ℝ) •
        (((1 : Matrix X X ℂ) ⊗ₖ W) * M * ((1 : Matrix X X ℂ) ⊗ₖ W)ᴴ) ∈
      VidalTarrach.Sep X Y' := by
  classical
  set K : Matrix (X × Y') (X × Y) ℂ := (1 : Matrix X X ℂ) ⊗ₖ W
  set c : ℝ := (K * M * Kᴴ).trace.re
  rw [VidalTarrach.Sep, _root_.convexHull_eq] at hM
  obtain ⟨ι, s, w, z, hw, _, hz, hcomb⟩ := hM
  have hM_eq : M = ∑ i : s, w i.val • z i.val := by
    rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ (by assumption),
      Finset.sum_coe_sort s (fun i => w i • z i)]
  have hfac : ∀ i : s, ∃ (α : Matrix X X ℂ) (β : Matrix Y Y ℂ),
      IsDensity α ∧ IsDensity β ∧ z i.val = α ⊗ₖ β := fun i => hz i.val i.property
  choose α β hα hβ hz_eq using hfac
  have hK_prod : ∀ i : s, K * (α i ⊗ₖ β i) * Kᴴ = α i ⊗ₖ (W * β i * Wᴴ) := by
    intro i
    simp only [K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hKM : K * M * Kᴴ = ∑ i : s, w i.val • (α i ⊗ₖ (W * β i * Wᴴ)) := by
    rw [hM_eq, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hz_eq i, hK_prod i]
  let b : s → ℝ := fun i => (W * β i * Wᴴ).trace.re
  have hb_psd : ∀ i : s, (W * β i * Wᴴ).PosSemidef :=
    fun i => (hβ i).1.mul_mul_conjTranspose_same W
  have hb_nn : ∀ i : s, 0 ≤ b i := fun i => (trace_posSemidef_eq_ofReal_re (hb_psd i)).1
  have hb_eq : ∀ i : s, (W * β i * Wᴴ).trace = (b i : ℂ) :=
    fun i => (trace_posSemidef_eq_ofReal_re (hb_psd i)).2
  have hc_eq : c = ∑ i : s, w i.val * b i := by
    change (K * M * Kᴴ).trace.re = _
    rw [hKM, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [trace_smul, Matrix.trace_kronecker, (hα i).2, one_mul, hb_eq i, Complex.real_smul,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  let sPos : Finset s := Finset.univ.filter fun i => 0 < w i.val * b i
  have hsum_w : ∑ i ∈ sPos, (w i.val * b i) / c = 1 := by
    rw [← Finset.sum_div]
    have hsub : ∑ i ∈ sPos, w i.val * b i = ∑ i : s, w i.val * b i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hle : w i.val * b i ≤ 0 := not_lt.1 (by simpa [sPos] using hi)
      exact le_antisymm hle (mul_nonneg (hw i.val i.property) (hb_nn i))
    rw [hsub, ← hc_eq, div_self hc.ne']
  have hdecomp : (c⁻¹ : ℝ) • (K * M * Kᴴ) =
      ∑ i ∈ sPos, ((w i.val * b i) / c) • (α i ⊗ₖ (((b i)⁻¹ : ℝ) • (W * β i * Wᴴ))) := by
    rw [hKM, Finset.smul_sum]
    have hzero : ∀ i : s, i ∉ sPos →
        (c⁻¹ : ℝ) • (w i.val • (α i ⊗ₖ (W * β i * Wᴴ))) = 0 := by
      intro i hi
      have hle : w i.val * b i ≤ 0 := not_lt.1 (by simpa [sPos] using hi)
      have h0 : w i.val * b i = 0 := le_antisymm hle (mul_nonneg (hw i.val i.property) (hb_nn i))
      rcases mul_eq_zero.1 h0 with hw0 | hb0
      · simp [hw0]
      · have hW0 : W * β i * Wᴴ = 0 :=
          eq_zero_of_posSemidef_of_trace_re_eq_zero (hb_psd i) hb0
        simp [hW0]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hi => hzero i hi)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hpos : 0 < w i.val * b i := (Finset.mem_filter.1 hi).2
    have hb_ne : b i ≠ 0 := fun h => by simp [h] at hpos
    rw [Matrix.kronecker_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [hdecomp]
  refine (convex_convexHull ℝ _).sum_mem
    (fun i _ => div_nonneg (mul_nonneg (hw i.val i.property) (hb_nn i)) hc.le)
    hsum_w fun i hi => ?_
  have hpos : 0 < w i.val * b i := (Finset.mem_filter.1 hi).2
  have hb_pos : 0 < b i := lt_of_le_of_ne (hb_nn i) (fun h => by simp [← h] at hpos)
  refine subset_convexHull ℝ _ ⟨α i, ((b i)⁻¹ : ℝ) • (W * β i * Wᴴ), hα i, ?_, rfl⟩
  refine ⟨(hb_psd i).smul (inv_nonneg.2 hb_pos.le), ?_⟩
  rw [trace_smul, hb_eq i, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hb_pos.ne',
    Complex.ofReal_one]

/-- Compression of `choiState (krausOp (cGate V))` along an intertwining isometry `V * J = J * V'`.
-/
private theorem compress_choiState_cGate {B B' : Type*} [Fintype B] [Fintype B']
    [DecidableEq B] [DecidableEq B'] [Nonempty B] [Nonempty B']
    {V : Matrix B B ℂ} {V' : Matrix B' B' ℂ} {J : Matrix B B' ℂ}
    (hJ : Jᴴ * J = 1) (hVJ : V * J = J * V') :
    let K : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B × B)) ℂ :=
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Jᵀ ⊗ₖ Jᴴ)
    ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) •
        (K * choiState (krausOp (cGate V)) * Kᴴ) =
      choiState (krausOp (cGate V')) := by
  have hB_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB'_ne : (Fintype.card B' : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hJVJ : Jᴴ * V * J = V' := by
    rw [Matrix.mul_assoc, hVJ, ← Matrix.mul_assoc, hJ, Matrix.one_mul]
  let K : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B × B)) ℂ :=
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Jᵀ ⊗ₖ Jᴴ)
  have hmulVec : K *ᵥ opVec (cGate V) = opVec (cGate V') := by
    ext ⟨⟨rA, a⟩, ⟨rB', b'⟩⟩
    have hsum : (K *ᵥ opVec (cGate V)) ((rA, a), (rB', b')) =
        ∑ rB : B, ∑ b : B,
          J rB rB' * star (J b b') * cGate V (a, b) (rA, rB) := by
      simp only [K, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
        Matrix.one_apply, transpose_apply, conjTranspose_apply, opVec, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single rA (fun x _ hx => by simp [Ne.symm hx])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
    rw [hsum]
    fin_cases rA <;> fin_cases a
    · have hentry := congrFun (congrFun hJ b') rB'
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hentry
      have h1 : ∀ rB : B, ∑ b : B, J rB rB' * star (J b b') *
          cGate V (0, b) (0, rB) = star (J rB b') * J rB rB' := by
        intro rB
        have hc : ∀ b : B, cGate V (0, b) (0, rB) = if b = rB then 1 else 0 := fun b => by
          simp [cGate, Matrix.one_apply]
        simp_rw [hc]
        rw [Finset.sum_eq_single rB (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [mul_comm]
      have hres : opVec (cGate V') ((0, 0), (rB', b')) = if b' = rB' then 1 else 0 := by
        simp [opVec, cGate, Matrix.one_apply]
      simp_rw [Fin.zero_eta, h1]
      rw [hentry, hres]
    · simp [opVec, cGate]
    · simp [opVec, cGate]
    · have hentry := congrFun (congrFun hJVJ b') rB'
      simp only [Matrix.mul_apply, conjTranspose_apply] at hentry
      have hc : ∀ rB b : B, cGate V (1, b) (1, rB) = V b rB := fun rB b => by
        simp [cGate]
      have hres : opVec (cGate V') ((1, 1), (rB', b')) = V' b' rB' := by
        simp [opVec, cGate]
      simp_rw [Fin.mk_one, hc]
      rw [hres, ← hentry]
      refine Finset.sum_congr rfl fun rB _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
  have hKpure : K * pureMat (opVec (cGate V)) * Kᴴ = pureMat (opVec (cGate V')) := by
    rw [← hmulVec]
    ext p q
    simp only [pureMat, Matrix.mul_apply, vecMulVec_apply, conjTranspose_apply, mulVec, dotProduct,
      Pi.star_apply, star_sum, star_mul']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  dsimp only
  rw [choiState_krausOp, choiState_krausOp, Matrix.mul_smul, Matrix.smul_mul, hKpure]
  ext p q
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
    Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

/-- Trace bound on the compressed Choi matrix of any trace-preserving noise operation `σ`:
`(K * σ * Kᴴ).trace.re ≤ |B'| / |B|`. -/
private theorem compress_refMarg_trace_le {B B' : Type*} [Fintype B] [Fintype B']
    [DecidableEq B] [DecidableEq B'] [Nonempty B] [Nonempty B']
    {J : Matrix B B' ℂ} (hJ : Jᴴ * J = 1)
    {σ : Matrix ((Fin 2 × Fin 2) × (B × B)) ((Fin 2 × Fin 2) × (B × B)) ℂ}
    (hσ_pos : σ.PosSemidef)
    (hσ_marg : refMarg σ = ((Fintype.card (Fin 2) * Fintype.card B : ℂ)⁻¹) • 1) :
    let K : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B × B)) ℂ :=
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Jᵀ ⊗ₖ Jᴴ)
    (K * σ * Kᴴ).trace.re ≤ (Fintype.card B' : ℝ) / (Fintype.card B : ℝ) := by
  have hB_ne : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let K : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B × B)) ℂ :=
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Jᵀ ⊗ₖ Jᴴ)
  let P : Matrix B B ℂ := J * Jᴴ
  have hJ_ct : (Jᵀ)ᴴ * Jᵀ = Pᵀ := by
    ext x y
    simp only [P, Matrix.mul_apply, conjTranspose_apply, transpose_apply]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have hKK : Kᴴ * K = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Pᵀ ⊗ₖ P) := by
    simp only [K, P, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hJ_ct]
  have hP_herm : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hP_idem : P * P = P := by
    calc P * P = J * (Jᴴ * J) * Jᴴ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hJ, Matrix.mul_one]
  have h1mP_psd : (1 - P).PosSemidef := by
    have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm, Matrix.sub_mul,
        Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hPT_psd : Pᵀ.PosSemidef := by
    rw [← hJ_ct]
    exact Matrix.posSemidef_conjTranspose_mul_self Jᵀ
  let M : Matrix ((Fin 2 × Fin 2) × (B × B)) ((Fin 2 × Fin 2) × (B × B)) ℂ :=
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Pᵀ ⊗ₖ (1 - P))
  have hM_psd : M.PosSemidef :=
    Matrix.PosSemidef.one.kronecker (hPT_psd.kronecker h1mP_psd)
  have hM_nonneg : 0 ≤ (M * σ).trace.re := hM_psd.re_trace_mul_nonneg hσ_pos
  have hsum_mat : Kᴴ * K + M =
      (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Pᵀ ⊗ₖ (1 : Matrix B B ℂ)) := by
    rw [hKK]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [M, Matrix.add_apply, kroneckerMap_apply, Matrix.sub_apply]
    ring
  have hupper_tr :
      (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Pᵀ ⊗ₖ (1 : Matrix B B ℂ))) * σ).trace =
      (((Fintype.card B' : ℝ) / (Fintype.card B : ℝ) : ℝ) : ℂ) := by
    have hP_tr : P.trace = (Fintype.card B' : ℂ) := by
      rw [show P.trace = (J * Jᴴ).trace from rfl, Matrix.trace_mul_comm, hJ, Matrix.trace_one]
    have hstep1 :
        (((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ
          (Pᵀ ⊗ₖ (1 : Matrix B B ℂ))) * σ).trace =
        ∑ rA : Fin 2, ∑ rB : B, ∑ rB' : B,
          Pᵀ rB rB' * refMarg σ (rA, rB') (rA, rB) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.one_apply, refMarg, Matrix.of_apply]
      refine Finset.sum_congr rfl fun rA _ => ?_
      have hcollapse : ∀ (a : Fin 2) (rB b : B),
          (∑ x : Fin 2, ∑ y : Fin 2, ∑ rB' : B, ∑ b' : B,
            (if (rA, a) = (x, y) then (1 : ℂ) else 0) *
              (Pᵀ rB rB' * if b = b' then 1 else 0) *
              σ ((x, y), (rB', b')) ((rA, a), (rB, b))) =
          ∑ rB' : B, Pᵀ rB rB' * σ ((rA, a), (rB', b)) ((rA, a), (rB, b)) := by
        intro a rB b
        rw [Finset.sum_eq_single rA (fun x _ hx => by simp [Ne.symm hx])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single a (fun y _ hy => by simp [Ne.symm hy])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun rB' _ => ?_
        rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Ne.symm hb'])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp
      conv_lhs =>
        arg 2; ext a; arg 2; ext rB; arg 2; ext b
        rw [hcollapse a rB b]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rB _ => ?_
      calc ∑ a : Fin 2, ∑ b : B, ∑ rB' : B,
            Pᵀ rB rB' * σ ((rA, a), (rB', b)) ((rA, a), (rB, b))
          = ∑ a : Fin 2, ∑ rB' : B, ∑ b : B,
              Pᵀ rB rB' * σ ((rA, a), (rB', b)) ((rA, a), (rB, b)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ rB' : B, ∑ a : Fin 2, ∑ b : B,
              Pᵀ rB rB' * σ ((rA, a), (rB', b)) ((rA, a), (rB, b)) := Finset.sum_comm
        _ = ∑ rB' : B, Pᵀ rB rB' * ∑ a : Fin 2, ∑ b : B,
              σ ((rA, a), (rB', b)) ((rA, a), (rB, b)) :=
            Finset.sum_congr rfl fun rB' _ => by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [hstep1, hσ_marg]
    have hinner : ∀ (rA : Fin 2) (rB : B),
        ∑ rB' : B, Pᵀ rB rB' *
          (((Fintype.card (Fin 2) * Fintype.card B : ℂ)⁻¹ • (1 : Matrix (Fin 2 × B) (Fin 2 × B) ℂ))
            (rA, rB') (rA, rB)) =
        P rB rB * ((2 : ℂ) * (Fintype.card B : ℂ))⁻¹ := by
      intro rA rB
      rw [Finset.sum_eq_single rB]
      · simp [Matrix.smul_apply, transpose_apply]
      · intro rB' _ hne
        simp [Matrix.smul_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_mul, Fin.sum_univ_two]
    have hsumP : ∑ rB : B, P rB rB = P.trace := rfl
    rw [hsumP, hP_tr]
    push_cast
    field_simp
    ring
  have htr_add : (K * σ * Kᴴ).trace.re + (M * σ).trace.re =
      (Fintype.card B' : ℝ) / (Fintype.card B : ℝ) := by
    rw [Matrix.trace_mul_cycle, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, hsum_mat,
      hupper_tr, Complex.ofReal_re]
  linarith

end CompressionHelpers

/-! ### Main subspace-compression lower bound -/

section SubspaceCompression

/-- **Invariant-subspace compression lower bound for qubit-controlled unitaries**:
for any finite nonempty `B, B'`, unitaries `V ∈ U(B)` and `V' ∈ U(B')`, and any isometry
`J : Matrix B B' ℂ` (`Jᴴ J = 1`) intertwining `V J = J V'`,
`R(ρ(C-V')) ≤ R_g(C-V)`. -/
theorem stateRob_choiState_cGate_le_opGlobalRob_of_isometry
    {B B' : Type*} [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B']
    [Nonempty B] [Nonempty B']
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ)
    {V' : Matrix B' B' ℂ} (hV' : V' ∈ Matrix.unitaryGroup B' ℂ)
    {J : Matrix B B' ℂ} (hJ : Jᴴ * J = 1) (hVJ : V * J = J * V') :
    stateRob (choiState (krausOp (cGate V'))) ≤ opGlobalRob (krausOp (cGate V)) := by
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hB'_pos : (0 : ℝ) < (Fintype.card B' : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hTP := isTP_krausOp_of_unitary (cGate_mem_unitary hV)
  have hTP' := isTP_krausOp_of_unitary (cGate_mem_unitary hV')
  rw [opGlobalRob_eq_sInf_choi hTP]
  have hne : {t : ℝ | 0 ≤ t ∧ ∃ σ, σ.PosSemidef ∧
      refMarg σ = ((Fintype.card (Fin 2) * Fintype.card B : ℂ)⁻¹) • 1 ∧
      mix (choiState (krausOp (cGate V))) σ t ∈
        VidalTarrach.Sep (Fin 2 × Fin 2) (B × B)}.Nonempty := by
    obtain ⟨F, hF, hS⟩ := exists_sepCPTP_cGate_one hV
    have hFc := (isCPTP_iff_isChoiTP F).1 hF.isCPTP
    exact ⟨1, by norm_num, choiState F, hFc.1, hFc.2,
      (isSepCP_add_smul_iff_mix_mem_sep hTP hF.2 (by norm_num)).1 hS⟩
  -- Since `choiState (krausOp (cGate V'))` is pure, `stateRob = globalStateRob`.
  have hpure_eq : stateRob (choiState (krausOp (cGate V'))) =
      globalStateRob (choiState (krausOp (cGate V'))) := by
    let ψ' : (Fin 2 × Fin 2) × (B' × B') → ℂ :=
      fun p => opVec (cGate V') p / ((Real.sqrt (2 * (Fintype.card B' : ℝ)) : ℝ) : ℂ)
    have hchoi' : choiState (krausOp (cGate V')) = pureMat ψ' := by
      rw [choiState_krausOp]
      ext p q
      simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, ψ', Pi.star_apply, smul_eq_mul,
        Fintype.card_fin, Nat.cast_ofNat, Complex.star_def, map_div₀, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (2 * (Fintype.card B' : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt (2 * (Fintype.card B' : ℝ)) : ℝ) : ℂ) =
          (2 : ℂ) * (Fintype.card B' : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
      have hne' : ((Real.sqrt (2 * (Fintype.card B' : ℝ)) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
      rw [← hsq]; field_simp
    have hnorm' : star ψ' ⬝ᵥ ψ' = 1 := by
      rw [← trace_pureMat, ← hchoi']
      exact trace_choiState_eq_one_of_isTP hTP'
    rw [hchoi', globalStateRob_pure_eq_stateRob hnorm']
  rw [hpure_eq]
  refine le_csInf hne ?_
  rintro t ⟨ht, σ, hσ_pos, hσ_marg, hmix⟩
  let K : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B × B)) ℂ :=
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ⊗ₖ (Jᵀ ⊗ₖ Jᴴ)
  set ρ := choiState (krausOp (cGate V))
  set ρ' := choiState (krausOp (cGate V'))
  let σ' : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B' × B')) ℂ :=
    ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) • (K * σ * Kᴴ)
  have hσ'_pos : σ'.PosSemidef :=
    (hσ_pos.mul_mul_conjTranspose_same K).smul (div_nonneg hB_pos.le hB'_pos.le)
  set τ : ℝ := σ'.trace.re
  have hτ_nn : 0 ≤ τ := (trace_posSemidef_eq_ofReal_re hσ'_pos).1
  have hτ_eq : σ'.trace = (τ : ℂ) := (trace_posSemidef_eq_ofReal_re hσ'_pos).2
  have hτ_le1 : τ ≤ 1 := by
    have hle := compress_refMarg_trace_le hJ hσ_pos hσ_marg
    change (((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) • (K * σ * Kᴴ)).trace.re ≤ 1
    rw [trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    calc ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) * (K * σ * Kᴴ).trace.re
        ≤ ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) *
            ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hB_pos.le hB'_pos.le)
      _ = 1 := by field_simp
  have hKmix :
      K * mix ρ σ t * Kᴴ =
        ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t))) • (ρ' + t • σ') := by
    have hKρ : K * ρ * Kᴴ = ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) • ρ' := by
      have hc := compress_choiState_cGate hJ hVJ
      change ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) • (K * ρ * Kᴴ) = ρ' at hc
      rw [← hc, smul_smul]
      have h1 : ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) *
          ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) = 1 := by field_simp
      rw [h1, one_smul]
    have hKσ : K * σ * Kᴴ = ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) • σ' := by
      simp only [σ', smul_smul]
      have h1 : ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) *
          ((Fintype.card B : ℝ) / (Fintype.card B' : ℝ)) = 1 := by field_simp
      rw [h1, one_smul]
    calc K * mix ρ σ t * Kᴴ
        = (1 / (1 + t)) • (K * ρ * Kᴴ) + (t / (1 + t)) • (K * σ * Kᴴ) := by
          rw [mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 / (1 + t)) • (((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) • ρ') +
          (t / (1 + t)) • (((Fintype.card B' : ℝ) / (Fintype.card B : ℝ)) • σ') := by
          rw [hKρ, hKσ]
      _ = ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t))) • ρ' +
          ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t))) • (t • σ') := by
          rw [smul_smul (1 / (1 + t)), smul_smul (t / (1 + t)),
            smul_smul ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t)))]
          congr 1
          · congr 1; ring
          · congr 1; ring
      _ = ((Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t))) • (ρ' + t • σ') :=
          (smul_add _ _ _).symm
  have ht1 : 0 < 1 + t := by linarith
  have htτ1 : 0 < 1 + t * τ := by nlinarith
  have hc_tr : (K * mix ρ σ t * Kᴴ).trace.re =
      (Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t)) * (1 + t * τ) := by
    rw [hKmix, trace_smul, trace_add, trace_smul, trace_choiState_eq_one_of_isTP hTP', hτ_eq]
    simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re,
      Complex.ofReal_re]
  have hc_pos : 0 < (K * mix ρ σ t * Kᴴ).trace.re := by rw [hc_tr]; positivity
  have hsep_comp := mem_sep_compressRight (Jᵀ ⊗ₖ Jᴴ) hmix hc_pos
  have hnorm_eq :
      ((((K * mix ρ σ t * Kᴴ).trace.re)⁻¹ : ℝ) • (K * mix ρ σ t * Kᴴ)) =
        ((1 + t * τ)⁻¹ : ℝ) • (ρ' + t • σ') := by
    rw [hc_tr, hKmix, smul_smul]
    congr 1
    have h1 : (Fintype.card B' : ℝ) / (Fintype.card B : ℝ) * (1 / (1 + t)) ≠ 0 := by positivity
    field_simp
  rw [hnorm_eq] at hsep_comp
  rcases eq_or_lt_of_le hτ_nn with hτ0 | hτ_pos
  · have hσ'0 : σ' = 0 := eq_zero_of_posSemidef_of_trace_re_eq_zero hσ'_pos hτ0.symm
    have hρ'_eq : ((1 + t * τ)⁻¹ : ℝ) • (ρ' + t • σ') = ρ' := by
      rw [← hτ0, hσ'0, smul_zero, add_zero, mul_zero, add_zero, inv_one, one_smul]
    have hρ'_sep : ρ' ∈ VidalTarrach.Sep (Fin 2 × Fin 2) (B' × B') := hρ'_eq ▸ hsep_comp
    have hρ'_dens : IsDensity ρ' := isDensity_of_mem_sep hρ'_sep
    have hmix0 : mix ρ' ρ' 0 = ρ' := by simp [mix]
    have hle0 : globalStateRob ρ' ≤ 0 :=
      csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_rfl, ρ', hρ'_dens, hmix0.symm ▸ hρ'_sep⟩
    exact hle0.trans ht
  · let σ₀ : Matrix ((Fin 2 × Fin 2) × (B' × B')) ((Fin 2 × Fin 2) × (B' × B')) ℂ :=
      (τ⁻¹ : ℝ) • σ'
    have hσ₀_dens : IsDensity σ₀ := by
      refine ⟨hσ'_pos.smul (inv_nonneg.2 hτ_pos.le), ?_⟩
      rw [trace_smul, hτ_eq, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hτ_pos.ne',
        Complex.ofReal_one]
    have hmix' : mix ρ' σ₀ (t * τ) ∈ VidalTarrach.Sep (Fin 2 × Fin 2) (B' × B') := by
      have heq : mix ρ' σ₀ (t * τ) = ((1 + t * τ)⁻¹ : ℝ) • (ρ' + t • σ') := by
        simp only [mix, σ₀, smul_add, smul_smul]
        congr 1
        · congr 1; rw [one_div]
        · congr 1; field_simp
      rw [heq]; exact hsep_comp
    have hle_tτ : globalStateRob ρ' ≤ t * τ :=
      csInf_le ⟨0, fun _ h => h.1⟩ ⟨mul_nonneg ht hτ_pos.le, σ₀, hσ₀_dens, hmix'⟩
    calc globalStateRob ρ' ≤ t * τ := hle_tτ
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left hτ_le1 ht
      _ = t := mul_one t

/-- Closed-form invariant-subspace lower bound:
`√(1 - (‖tr V'‖ / |B'|)²) ≤ R_g(C-V)`. -/
theorem sqrt_sub_trace_sq_le_opGlobalRob_cGate_of_isometry
    {B B' : Type*} [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B']
    [Nonempty B] [Nonempty B']
    {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ)
    {V' : Matrix B' B' ℂ} (hV' : V' ∈ Matrix.unitaryGroup B' ℂ)
    {J : Matrix B B' ℂ} (hJ : Jᴴ * J = 1) (hVJ : V * J = J * V') :
    Real.sqrt (1 - (‖V'.trace‖ / (Fintype.card B' : ℝ)) ^ 2) ≤
      opGlobalRob (krausOp (cGate V)) := by
  rw [← stateRob_choiState_cGate hV']
  exact stateRob_choiState_cGate_le_opGlobalRob_of_isometry hV hV' hJ hVJ

end SubspaceCompression

/-! ### Spectral-diameter lower bound and infinite separation families -/

section SpectralSeparations

variable {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private theorem norm_eigenvalue_eq_one_of_unitary {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) {u : B → ℂ} {lam : ℂ}
    (hu : star u ⬝ᵥ u = 1) (hVu : V *ᵥ u = lam • u) :
    ‖lam‖ = 1 := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have h1 : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = 1 := by
    have hdot : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = star u ⬝ᵥ ((Vᴴ * V) *ᵥ u) := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', Matrix.mul_apply,
        conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hVV, Matrix.one_mulVec, hu]
  rw [hVu] at h1
  have hst : star (lam • u) = star lam • star u := by ext b; simp
  rw [hst, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one,
    Complex.star_def, Complex.conj_mul'] at h1
  have hre := congrArg Complex.re h1
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [norm_nonneg lam]

/-- **Spectral-diameter lower bound**: for any unitary `V ∈ U(B)` and any two orthonormal
eigenvectors `u, v` of `V` with eigenvalues `lam, μ`,
`‖lam - μ‖ / 2 ≤ R_g(C-V)`. -/
theorem half_norm_sub_eigenvalue_le_opGlobalRob_cGate {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) {u v : B → ℂ} {lam μ : ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (hVu : V *ᵥ u = lam • u) (hVv : V *ᵥ v = μ • v) :
    ‖lam - μ‖ / 2 ≤ opGlobalRob (krausOp (cGate V)) := by
  have hlam : ‖lam‖ = 1 := norm_eigenvalue_eq_one_of_unitary hV hu hVu
  have hμ : ‖μ‖ = 1 := norm_eigenvalue_eq_one_of_unitary hV hv hVv
  have hvu : star v ⬝ᵥ u = 0 := by
    have := congrArg star huv
    have hcomm : star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa [hcomm] using this
  let V' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![lam, μ]
  have hV' : V' ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [V', Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    fin_cases i
    · change star lam * lam = 1
      rw [Complex.star_def, Complex.conj_mul', hlam, Complex.ofReal_one, one_pow]
    · change star μ * μ = 1
      rw [Complex.star_def, Complex.conj_mul', hμ, Complex.ofReal_one, one_pow]
  let J : Matrix B (Fin 2) ℂ := Matrix.of fun b i => if i = 0 then u b else v b
  have hJ : Jᴴ * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [J, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hu
    · simpa [J, Matrix.mul_apply, conjTranspose_apply, dotProduct] using huv
    · simpa [J, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hvu
    · simpa [J, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hv
  have hVJ : V * J = J * V' := by
    ext b i
    fin_cases i
    · have h := congrFun hVu b
      simpa [J, V', Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply, mul_comm] using h
    · have h := congrFun hVv b
      simpa [J, V', Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.diagonal_apply, mul_comm] using h
  have hbound := sqrt_sub_trace_sq_le_opGlobalRob_cGate_of_isometry hV hV' hJ hVJ
  have htr' : V'.trace = lam + μ := by simp [V', Matrix.trace_diagonal, Fin.sum_univ_two]
  have hpar : ‖lam + μ‖ ^ 2 + ‖lam - μ‖ ^ 2 = 4 := by
    have h1 : lam.re ^ 2 + lam.im ^ 2 = 1 := by
      have h := Complex.sq_norm lam; rw [hlam, one_pow, Complex.normSq_apply] at h; linarith
    have h2 : μ.re ^ 2 + μ.im ^ 2 = 1 := by
      have h := Complex.sq_norm μ; rw [hμ, one_pow, Complex.normSq_apply] at h; linarith
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have hval : Real.sqrt (1 - (‖V'.trace‖ / (Fintype.card (Fin 2) : ℝ)) ^ 2) = ‖lam - μ‖ / 2 := by
    rw [htr', Fintype.card_fin, Nat.cast_ofNat]
    have heq : 1 - (‖lam + μ‖ / 2) ^ 2 = (‖lam - μ‖ / 2) ^ 2 := by linarith
    rw [heq, Real.sqrt_sq (by positivity)]
  rwa [hval] at hbound

/-- **Exact `R_g(C-V) = R_s(C-V) = 1` whenever `V` has two opposite eigenvalues `lam` and `-lam`**
(covering every non-scalar reflection `V² = I`, `V ≠ ±I`, and every `diag(1, -1, λ_3, ...)`). -/
theorem cGate_opRob_eq_one_of_opposite_eigenvalues {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) {u v : B → ℂ} {lam : ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (hVu : V *ᵥ u = lam • u) (hVv : V *ᵥ v = (-lam) • v) :
    opGlobalRob (krausOp (cGate V)) = 1 ∧ opSepRob (krausOp (cGate V)) = 1 := by
  have hlam : ‖lam‖ = 1 := norm_eigenvalue_eq_one_of_unitary hV hu hVu
  have h1_le : 1 ≤ opGlobalRob (krausOp (cGate V)) := by
    have hb := half_norm_sub_eigenvalue_le_opGlobalRob_cGate hV hu hv huv hVu hVv
    have hnorm : ‖lam - -lam‖ / 2 = 1 := by
      rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_ofNat, hlam]
      norm_num
    rwa [hnorm] at hb
  have hle1 : opSepRob (krausOp (cGate V)) ≤ 1 := opSepRob_cGate_le_one hV
  have hne : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) B,
      IsSepCPTP F ∧ IsSepCP (krausOp (cGate V) + (t : ℂ) • F)}.Nonempty :=
    ⟨1, by norm_num, exists_sepCPTP_cGate_one hV⟩
  have hgl_le : opGlobalRob (krausOp (cGate V)) ≤ opSepRob (krausOp (cGate V)) :=
    opGlobalRob_le_opSepRob hne
  exact ⟨le_antisymm (hgl_le.trans hle1) h1_le, le_antisymm hle1 (h1_le.trans hgl_le)⟩

/-- **Strict separation in both Harrow–Nielsen inequalities (73)–(74) for every non-traceless
unitary with opposite eigenvalues**:
`R(ρ(C-V)) = √(1 - (‖tr V‖ / |B|)²) < 1 = R_g(C-V) = R_s(C-V)`. -/
theorem cGate_strict_sep_of_opposite_eigenvalues {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) {u v : B → ℂ} {lam : ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0)
    (hVu : V *ᵥ u = lam • u) (hVv : V *ᵥ v = (-lam) • v) (htr : V.trace ≠ 0) :
    stateRob (choiState (krausOp (cGate V))) =
        Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2) ∧
      stateRob (choiState (krausOp (cGate V))) < opGlobalRob (krausOp (cGate V)) ∧
      opGlobalRob (krausOp (cGate V)) = 1 ∧
      opSepRob (krausOp (cGate V)) = 1 := by
  have hst := stateRob_choiState_cGate hV
  have ⟨hgl, hsp⟩ := cGate_opRob_eq_one_of_opposite_eigenvalues hV hu hv huv hVu hVv
  have hlt : stateRob (choiState (krausOp (cGate V))) < 1 := by
    rw [hst]
    have hpos : 0 < (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2 := by
      have h1 : 0 < ‖V.trace‖ := norm_pos_iff.2 htr
      have h2 : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      positivity
    calc Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2)
        < Real.sqrt 1 := by
          by_cases hnn : 0 ≤ 1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2
          · exact Real.sqrt_lt_sqrt hnn (by linarith)
          · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn), Real.sqrt_one]
            norm_num
      _ = 1 := Real.sqrt_one
  exact ⟨hst, by rwa [hgl], hgl, hsp⟩

/-- Concrete diagonal specialization: for any `f : Fin d → ℂ` on the unit circle with two opposite
entries `f i = -(f j)` and nonzero sum `∑ k, f k ≠ 0`,
`R(ρ(C-diag f)) = √(1 - (‖∑ f‖ / d)²) < 1 = R_g(C-diag f) = R_s(C-diag f)`.
This recovers `diag(1, 1, -1)`, `diag(1, -1, -1)`, and `diag(1, i, -1)` at `d = 3`, as well as
every non-traceless diagonal reflection in every dimension `d ≥ 3`. -/
theorem cGate_strict_sep_of_diag_opposite {d : ℕ} [NeZero d] {f : Fin d → ℂ}
    (hf : ∀ k, ‖f k‖ = 1) {i j : Fin d} (hopp : f j = -(f i)) (htr : ∑ k, f k ≠ 0) :
    let V := Matrix.diagonal f
    stateRob (choiState (krausOp (cGate V))) =
        Real.sqrt (1 - (‖∑ k, f k‖ / (d : ℝ)) ^ 2) ∧
      stateRob (choiState (krausOp (cGate V))) < opGlobalRob (krausOp (cGate V)) ∧
      opGlobalRob (krausOp (cGate V)) = 1 ∧
      opSepRob (krausOp (cGate V)) = 1 := by
  have hij : i ≠ j := by
    intro h; subst h
    have h0 : f i = 0 := by
      have h2 : (2 : ℂ) * f i = 0 := by linear_combination hopp
      exact (mul_eq_zero.1 h2).resolve_left (by norm_num)
    have := hf i
    simp [h0] at this
  have hV : Matrix.diagonal f ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; ext k
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', hf k, one_pow,
      Complex.ofReal_one]
  let u : Fin d → ℂ := Pi.single i 1
  let v : Fin d → ℂ := Pi.single j 1
  have hu : star u ⬝ᵥ u = 1 := by simp [u, dotProduct, Pi.single_apply]
  have hv : star v ⬝ᵥ v = 1 := by simp [v, dotProduct, Pi.single_apply]
  have huv : star u ⬝ᵥ v = 0 := by
    simp only [u, v, dotProduct, Pi.star_apply, Pi.single_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]
  have hVu : Matrix.diagonal f *ᵥ u = f i • u := by
    ext k; simp [u, mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
  have hVv : Matrix.diagonal f *ᵥ v = (-(f i)) • v := by
    ext k; simp [v, mulVec_diagonal, Pi.single_apply, ← hopp]; split_ifs with h <;> simp [h]
  have hVtr : (Matrix.diagonal f).trace = ∑ k, f k := Matrix.trace_diagonal f
  have hmain := cGate_strict_sep_of_opposite_eigenvalues hV hu hv huv hVu hVv
    (by rwa [hVtr])
  simpa [hVtr, Fintype.card_fin] using hmain

/-- **Strict separation without opposite eigenvalues: every nontrivial controlled-phase gate in
every dimension `d ≥ 3`** (`V = diag(λ, 1, …, 1)` with `‖λ‖ = 1` and `λ ≠ 1`) satisfies
`R(ρ(C-V)) < ‖1 - λ‖ / 2 ≤ R_g(C-V) ≤ R_s(C-V) ≤ 1`. -/
theorem cGate_strict_sep_of_single_phase {d : ℕ} (hd : 3 ≤ d) {lam : ℂ}
    (hlam : ‖lam‖ = 1) (hne : lam ≠ 1) :
    letI : NeZero d := ⟨by omega⟩
    let f : Fin d → ℂ := fun k => if k.val = 0 then lam else 1
    let V := Matrix.diagonal f
    stateRob (choiState (krausOp (cGate V))) < ‖1 - lam‖ / 2 ∧
      ‖1 - lam‖ / 2 ≤ opGlobalRob (krausOp (cGate V)) ∧
      opGlobalRob (krausOp (cGate V)) ≤ opSepRob (krausOp (cGate V)) ∧
      opSepRob (krausOp (cGate V)) ≤ 1 := by
  have : NeZero d := ⟨by omega⟩
  let f : Fin d → ℂ := fun k => if k.val = 0 then lam else 1
  have hf : ∀ k : Fin d, ‖f k‖ = 1 := fun k => by
    simp only [f]; split_ifs <;> simp [hlam]
  have hV : Matrix.diagonal f ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; ext k
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', hf k, one_pow,
      Complex.ofReal_one]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let u : Fin d → ℂ := Pi.single i1 1
  let v : Fin d → ℂ := Pi.single i0 1
  have h01 : i1 ≠ i0 := by simp [i0, i1]
  have hu : star u ⬝ᵥ u = 1 := by simp [u, dotProduct, Pi.single_apply]
  have hv : star v ⬝ᵥ v = 1 := by simp [v, dotProduct, Pi.single_apply]
  have huv : star u ⬝ᵥ v = 0 := by
    simp only [u, v, dotProduct, Pi.star_apply, Pi.single_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i1
    · subst hk; simp [h01]
    · simp [hk]
  have hVu : Matrix.diagonal f *ᵥ u = (1 : ℂ) • u := by
    ext k
    simp only [u, mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    by_cases hk : k = i1
    · subst hk; simp [f, i1]
    · simp [hk]
  have hVv : Matrix.diagonal f *ᵥ v = lam • v := by
    ext k
    simp only [v, mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = i0
    · subst hk; simp [f, i0]
    · simp [hk]
  have hlower : ‖1 - lam‖ / 2 ≤ opGlobalRob (krausOp (cGate (Matrix.diagonal f))) :=
    half_norm_sub_eigenvalue_le_opGlobalRob_cGate hV hu hv huv hVu hVv
  have hne_sep : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) (Fin d),
      IsSepCPTP F ∧ IsSepCP (krausOp (cGate (Matrix.diagonal f)) + (t : ℂ) • F)}.Nonempty :=
    ⟨1, by norm_num, exists_sepCPTP_cGate_one hV⟩
  have hgl_le : opGlobalRob (krausOp (cGate (Matrix.diagonal f))) ≤
      opSepRob (krausOp (cGate (Matrix.diagonal f))) := opGlobalRob_le_opSepRob hne_sep
  have hsp_le : opSepRob (krausOp (cGate (Matrix.diagonal f))) ≤ 1 := opSepRob_cGate_le_one hV
  have htr : (Matrix.diagonal f).trace = ((d - 1 : ℕ) : ℂ) + lam := by
    rw [Matrix.trace_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest : ∑ k ∈ Finset.univ.erase i0, f k = ((d - 1 : ℕ) : ℂ) := by
      have hconst : ∀ k ∈ Finset.univ.erase i0, f k = 1 := by
        intro k hk
        have hkne : k ≠ i0 := (Finset.mem_erase.1 hk).1
        have hk0 : k.val ≠ 0 := fun h => hkne (Fin.ext h)
        simp only [f, hk0, ↓reduceIte]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    rw [hrest, add_comm]
    simp [f, i0]
  have hst_lt : stateRob (choiState (krausOp (cGate (Matrix.diagonal f)))) < ‖1 - lam‖ / 2 := by
    rw [stateRob_choiState_cGate hV, htr, Fintype.card_fin]
    have hnormSq_lam : lam.re ^ 2 + lam.im ^ 2 = 1 := by
      have hns := Complex.sq_norm lam
      rw [hlam, one_pow, Complex.normSq_apply] at hns
      linarith
    have hre_lt : lam.re < 1 := by
      have hle : lam.re ≤ 1 := by nlinarith [sq_nonneg lam.im]
      rcases eq_or_lt_of_le hle with h1 | hlt
      · exfalso; apply hne
        have him : lam.im = 0 := by nlinarith
        exact Complex.ext h1 him
      · exact hlt
    have h1mlam_sq : ‖1 - lam‖ ^ 2 = 2 * (1 - lam.re) := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
      nlinarith
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have htr_sq : ‖((d - 1 : ℕ) : ℂ) + lam‖ ^ 2 =
        ((d : ℝ) - 1) ^ 2 + 2 * ((d : ℝ) - 1) * lam.re + 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, zero_add,
        hdm1]
      nlinarith
    have hdiff : (‖1 - lam‖ / 2) ^ 2 - (1 - (‖((d - 1 : ℕ) : ℂ) + lam‖ / (d : ℝ)) ^ 2) =
        ((d : ℝ) - 2) ^ 2 * (1 - lam.re) / (2 * (d : ℝ) ^ 2) := by
      rw [div_pow, div_pow, h1mlam_sq, htr_sq]
      have hd_ne : (d : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have hdiff_pos : 0 < ((d : ℝ) - 2) ^ 2 * (1 - lam.re) / (2 * (d : ℝ) ^ 2) := by
      have h1 : 0 < (d : ℝ) - 2 := by linarith
      have h2 : 0 < 1 - lam.re := by linarith
      positivity
    have hlt_sq : 1 - (‖((d - 1 : ℕ) : ℂ) + lam‖ / (d : ℝ)) ^ 2 < (‖1 - lam‖ / 2) ^ 2 := by
      linarith
    have hnorm_pos : 0 < ‖1 - lam‖ / 2 := by
      have : 0 < ‖1 - lam‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
      positivity
    calc Real.sqrt (1 - (‖((d - 1 : ℕ) : ℂ) + lam‖ / (d : ℝ)) ^ 2)
        < Real.sqrt ((‖1 - lam‖ / 2) ^ 2) := by
          by_cases hnn : 0 ≤ 1 - (‖((d - 1 : ℕ) : ℂ) + lam‖ / (d : ℝ)) ^ 2
          · exact Real.sqrt_lt_sqrt hnn hlt_sq
          · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnn)]
            exact Real.sqrt_pos.2 (by positivity)
      _ = ‖1 - lam‖ / 2 := Real.sqrt_sq hnorm_pos.le
  exact ⟨hst_lt, hlower, hgl_le, hsp_le⟩

end SpectralSeparations

/-! ### Sharpness at `d = 2`: exact equality for every two-qubit controlled unitary -/

section TwoQubitSharpness

private theorem exists_sq_eq_complex (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private theorem exists_pow_four_unit {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ δ : ℂ, ‖δ‖ = 1 ∧ δ ^ 4 = z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  refine ⟨Complex.exp (Complex.I * ((Complex.arg z / 4 : ℝ) : ℂ)), ?_, ?_⟩
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  · rw [← Complex.exp_natCast_mul]
    have harg : (4 : ℕ) * (Complex.I * ((Complex.arg z / 4 : ℝ) : ℂ)) =
        (Complex.arg z : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg]
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h

/-- Every `2 × 2` unitary matrix is unitarily diagonalizable: `V = U * diag(λ₁, λ₂) * Uᴴ`. -/
private theorem exists_unitary_diag_two {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℂ) (lam₁ lam₂ : ℂ),
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ‖lam₁‖ = 1 ∧ ‖lam₂‖ = 1 ∧
      V = U * Matrix.diagonal ![lam₁, lam₂] * Uᴴ := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  obtain ⟨w, hw⟩ := exists_sq_eq_complex ((V 0 0 - V 1 1) ^ 2 + 4 * V 0 1 * V 1 0)
  set lam₁ : ℂ := (V 0 0 + V 1 1 + w) / 2
  have hchar : (V 0 0 - lam₁) * (V 1 1 - lam₁) = V 0 1 * V 1 0 := by
    have h2 : (2 * lam₁ - (V 0 0 + V 1 1)) ^ 2 = (V 0 0 - V 1 1) ^ 2 + 4 * V 0 1 * V 1 0 := by
      have : 2 * lam₁ - (V 0 0 + V 1 1) = w := by simp only [lam₁]; ring
      rw [this, hw]
    linear_combination h2 / 4
  have hex_vec : ∃ u : Fin 2 → ℂ, star u ⬝ᵥ u = 1 ∧ V *ᵥ u = lam₁ • u := by
    have hnorm : ∀ u₀ : Fin 2 → ℂ, u₀ ≠ 0 → V *ᵥ u₀ = lam₁ • u₀ →
        ∃ u : Fin 2 → ℂ, star u ⬝ᵥ u = 1 ∧ V *ᵥ u = lam₁ • u := by
      intro u₀ hu₀ hVu₀
      set r : ℝ := (star u₀ ⬝ᵥ u₀).re
      have hr_pos : 0 < r := by
        have hsum : r = ‖u₀ 0‖ ^ 2 + ‖u₀ 1‖ ^ 2 := by
          simp only [r, Matrix.dotProduct_star_self_re, Fin.sum_univ_two]
        have hne : u₀ 0 ≠ 0 ∨ u₀ 1 ≠ 0 := by
          by_contra h; push Not at h
          exact hu₀ (by ext i; fin_cases i <;> [exact h.1; exact h.2])
        rcases hne with h0 | h1
        · have : 0 < ‖u₀ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h0)
          nlinarith [sq_nonneg ‖u₀ 1‖]
        · have : 0 < ‖u₀ 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 h1)
          nlinarith [sq_nonneg ‖u₀ 0‖]
      have hdot_eq : star u₀ ⬝ᵥ u₀ = (r : ℂ) := by
        have him : (star u₀ ⬝ᵥ u₀).im = 0 := by
          simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
        exact Complex.ext rfl (by simpa using him)
      refine ⟨((Real.sqrt r : ℝ) : ℂ)⁻¹ • u₀, ?_, ?_⟩
      · have hst : star (((Real.sqrt r : ℝ) : ℂ)⁻¹ • u₀) =
            ((Real.sqrt r : ℝ) : ℂ)⁻¹ • star u₀ := by ext i; simp
        rw [hst, smul_dotProduct, dotProduct_smul, hdot_eq, smul_eq_mul, smul_eq_mul]
        have hsq : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr_pos.le]
        have hne : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr_pos).ne'
        rw [← hsq]; field_simp
      · rw [Matrix.mulVec_smul, hVu₀, smul_comm]
    by_cases h01 : V 0 1 ≠ 0
    · refine hnorm ![V 0 1, lam₁ - V 0 0] (fun h => h01 (by simpa using congrFun h 0)) ?_
      ext i; fin_cases i
      · simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
      · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; linear_combination -hchar
    · push Not at h01
      by_cases h10 : V 1 0 ≠ 0
      · refine hnorm ![lam₁ - V 1 1, V 1 0] (fun h => h10 (by simpa using congrFun h 1)) ?_
        ext i; fin_cases i
        · simp only [Fin.zero_eta, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; linear_combination -hchar
        · simp only [Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]; ring
      · push Not at h10
        have hprod0 : (V 0 0 - lam₁) * (V 1 1 - lam₁) = 0 := by rw [hchar, h01, zero_mul]
        rcases mul_eq_zero.1 hprod0 with h0 | h1
        · have heq : V 0 0 = lam₁ := sub_eq_zero.1 h0
          refine hnorm ![1, 0] (fun h => by simpa using congrFun h 0) ?_
          ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h01, h10, heq]
        · have heq : V 1 1 = lam₁ := sub_eq_zero.1 h1
          refine hnorm ![0, 1] (fun h => by simpa using congrFun h 1) ?_
          ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h01, h10, heq]
  obtain ⟨u, hu, hVu⟩ := hex_vec
  have hlam₁ : ‖lam₁‖ = 1 := norm_eigenvalue_eq_one_of_unitary hV hu hVu
  let v : Fin 2 → ℂ := ![-star (u 1), star (u 0)]
  have hv : star v ⬝ᵥ v = 1 := by
    rw [← hu]
    simp only [v, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]
    ring
  have huv : star u ⬝ᵥ v = 0 := by
    simp only [v, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hvu : star v ⬝ᵥ u = 0 := by
    simp only [v, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_neg, star_star]
    ring
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then u i else v i
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [U, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hu
    · simpa [U, Matrix.mul_apply, conjTranspose_apply, dotProduct] using huv
    · simpa [U, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hvu
    · simpa [U, Matrix.mul_apply, conjTranspose_apply, dotProduct] using hv
  let D : Matrix (Fin 2) (Fin 2) ℂ := Uᴴ * V * U
  have hD_u : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    calc (Uᴴ * V * U)ᴴ * (Uᴴ * V * U)
        = Uᴴ * Vᴴ * (U * Uᴴ) * V * U := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (Vᴴ * V) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV, Matrix.mul_one, hUU]
  have hD00 : D 0 0 = lam₁ := by
    have hcol : D 0 0 = star u ⬝ᵥ (V *ᵥ u) := by
      simp only [D, U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, dotProduct, mulVec,
        Pi.star_apply, Fin.sum_univ_two, ↓reduceIte]
      ring
    rw [hcol, hVu, dotProduct_smul, hu, smul_eq_mul, mul_one]
  have hD10 : D 1 0 = 0 := by
    have hcol : D 1 0 = star v ⬝ᵥ (V *ᵥ u) := by
      simp only [D, U, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, dotProduct, mulVec,
        Pi.star_apply, Fin.sum_univ_two, ↓reduceIte, one_ne_zero]
      ring
    rw [hcol, hVu, dotProduct_smul, hvu, smul_eq_mul, mul_zero]
  have hDD' : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_u
  have hD01 : D 0 1 = 0 := by
    have h00 := congrArg Complex.re (congrFun (congrFun hDD' 0) 0)
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hD00,
      Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, hlam₁, one_pow] at h00
    have hsq0 : ‖D 0 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖D 0 1‖]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  have hlam₂ : ‖D 1 1‖ = 1 := by
    have h11 := congrArg Complex.re (congrFun (congrFun hDD' 1) 1)
    simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hD10,
      Complex.add_re, Complex.one_re, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add] at h11
    nlinarith [norm_nonneg (D 1 1)]
  have hD_diag : D = Matrix.diagonal ![lam₁, D 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD00, hD01, hD10]
  have hV_eq : V = U * Matrix.diagonal ![lam₁, D 1 1] * Uᴴ := by
    have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [← hD_diag]
    calc V = (U * Uᴴ) * V * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * V * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  exact ⟨U, lam₁, D 1 1, hU, hlam₁, hlam₂, hV_eq⟩

/-- **Exact equality for every two-qubit controlled unitary (`d = 2`)**:
for every `V ∈ U(2)` (even when `tr V ≠ 0`),
`R(ρ(C-V)) = R_g(C-V) = R_s(C-V) = √(1 - (‖tr V‖ / 2)²)`.
Together with `cGate_strict_sep_of_opposite_eigenvalues` and `cGate_strict_sep_of_single_phase`,
this shows that `d = 3` (`ℂ² ⊗ ℂ³`) is the exact minimal target dimension for strict separation
in Harrow–Nielsen's inequalities (73)–(74) among qubit-controlled unitaries. -/
theorem cGate_twoQubit_robustness_eq {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    stateRob (choiState (krausOp (cGate V))) =
        Real.sqrt (1 - (‖V.trace‖ / 2) ^ 2) ∧
      opGlobalRob (krausOp (cGate V)) = Real.sqrt (1 - (‖V.trace‖ / 2) ^ 2) ∧
      opSepRob (krausOp (cGate V)) = Real.sqrt (1 - (‖V.trace‖ / 2) ^ 2) := by
  obtain ⟨UB, lam₁, lam₂, hUB, hlam₁, hlam₂, hV_eq⟩ := exists_unitary_diag_two hV
  have hprod_norm : ‖lam₁ * star lam₂‖ = 1 := by simp [hlam₁, hlam₂]
  obtain ⟨δ, hδ_norm, hδ4⟩ := exists_pow_four_unit hprod_norm
  have hδ_unit : star δ * δ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hδ_norm, Complex.ofReal_one, one_pow]
  have hδ_unit' : δ * star δ = 1 := by rw [mul_comm, hδ_unit]
  set μ : ℂ := lam₁ * star (δ ^ 2)
  have hμ_norm : ‖μ‖ = 1 := by simp [μ, hlam₁, hδ_norm]
  have hμ_unit : star μ * μ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hμ_norm, Complex.ofReal_one, one_pow]
  have hμ1 : μ * (δ * δ) = lam₁ := by
    simp only [μ, sq, star_mul']
    calc lam₁ * (star δ * star δ) * (δ * δ)
        = lam₁ * ((star δ * δ) * (star δ * δ)) := by ring
      _ = lam₁ := by rw [hδ_unit, mul_one, mul_one]
  have hμ2 : μ * (star δ * star δ) = lam₂ := by
    have h4 : star (δ ^ 4) = star lam₁ * lam₂ := by
      rw [hδ4, star_mul', star_star, mul_comm]
    have hlam₁_u : lam₁ * star lam₁ = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hlam₁, Complex.ofReal_one, one_pow]
    calc μ * (star δ * star δ) = lam₁ * star (δ ^ 4) := by
          simp only [μ, show (4 : ℕ) = 2 + 2 by rfl, pow_add, sq, star_mul']; ring
      _ = (lam₁ * star lam₁) * lam₂ := by rw [h4]; ring
      _ = lam₂ := by rw [hlam₁_u, one_mul]
  let c : Fin 4 → ℂ := ![(δ.re : ℂ), 0, 0, -Complex.I * (δ.im : ℂ)]
  let W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ k : Fin 4, c k • (pauli2 k ⊗ₖ pauli2 k)
  have hW_entry : ∀ p q : Fin 2 × Fin 2,
      W p q = if p = q then (if p.1 = p.2 then star δ else δ) else 0 := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have hplus : (δ.re : ℂ) + Complex.I * (δ.im : ℂ) = δ := by
      rw [mul_comm]; exact Complex.re_add_im δ
    have hminus : (δ.re : ℂ) + -(Complex.I * (δ.im : ℂ)) = (starRingEnd ℂ) δ := by
      have h := congrArg star hplus
      simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        neg_mul] at h
      exact h
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [W, c, pauli2, Fin.sum_univ_four, hplus, hminus]
  have hW_u : W ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p q
    simp only [Matrix.mul_apply, conjTranspose_apply, hW_entry, Matrix.one_apply]
    rw [Finset.sum_eq_single p]
    · by_cases hpq : p = q
      · subst hpq
        by_cases h12 : p.1 = p.2
        · simp only [↓reduceIte, h12, star_star]; exact hδ_unit'
        · simp only [↓reduceIte, h12]; exact hδ_unit
      · simp [hpq]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  let LA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, μ]
  let LB : Matrix (Fin 2) (Fin 2) ℂ := UB * Matrix.diagonal ![δ, star δ]
  let RA : Matrix (Fin 2) (Fin 2) ℂ := 1
  let RB : Matrix (Fin 2) (Fin 2) ℂ := UBᴴ
  have hLA : LA ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [LA, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · simp
    · change star μ * μ = 1; exact hμ_unit
  have hdiagδ : Matrix.diagonal ![δ, star δ] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · change star δ * δ = 1; exact hδ_unit
    · change star (star δ) * star δ = 1; rw [star_star]; exact hδ_unit'
  have hLB : LB ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hUB hdiagδ
  have hRA : RA ∈ Matrix.unitaryGroup (Fin 2) ℂ := one_mem _
  have hRB : RB ∈ Matrix.unitaryGroup (Fin 2) ℂ := conjTranspose_mem_unitaryGroup hUB
  have hcGate_diag :
      cGate (Matrix.diagonal ![lam₁, lam₂]) =
        (LA ⊗ₖ Matrix.diagonal ![δ, star δ]) * W := by
    have h1 : δ * (starRingEnd ℂ) δ = 1 := hδ_unit'
    have h2 : (starRingEnd ℂ) δ * δ = 1 := hδ_unit
    have h3 : μ * δ * δ = lam₁ := by rw [mul_assoc, hμ1]
    have h4 : μ * (starRingEnd ℂ) δ * (starRingEnd ℂ) δ = lam₂ := by
      rw [mul_assoc, ← Complex.star_def, hμ2]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, hW_entry,
      LA, Matrix.diagonal_apply, cGate, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply]
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Fin.sum_univ_two, h1, h2, h3, h4]
  have hcGate_eq : cGate V = (LA ⊗ₖ LB) * W * (RA ⊗ₖ RB) := by
    have h1 : cGate V = ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ UB) *
        cGate (Matrix.diagonal ![lam₁, lam₂]) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ UBᴴ) := by
      have hUU' : UB * UBᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUB
      simp only [cGate, hV_eq, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, hUU']
    rw [h1, hcGate_diag]
    simp only [LB, RA, RB, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have hmain := pauliDiag2_localUnitary_robustness_eq hLA hLB hRA hRB hW_u
  have hst : stateRob (choiState (krausOp (cGate V))) = Real.sqrt (1 - (‖V.trace‖ / 2) ^ 2) := by
    simpa [Fintype.card_fin] using stateRob_choiState_cGate hV
  have hval : (∑ k : Fin 4, ‖c k‖) ^ 2 - 1 = Real.sqrt (1 - (‖V.trace‖ / 2) ^ 2) := by
    have h1 : stateRob (choiState (krausOp (cGate V))) = (∑ k : Fin 4, ‖c k‖) ^ 2 - 1 := by
      rw [hcGate_eq]; exact hmain.1
    exact h1.symm.trans hst
  rw [← hcGate_eq, hval] at hmain
  exact hmain

end TwoQubitSharpness

end HarrowNielsen
