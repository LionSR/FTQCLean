/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenOps
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Harrow–Nielsen Theorem 5, local-unitary invariance, `SUM_d`, and Pauli-diagonal gates

This file extends `FTQCLean.Quantum.HarrowNielsenOps` to prove the main exact gate-robustness
theorems of A. W. Harrow and M. A. Nielsen, *Robustness of quantum gates in the presence of noise*
(arXiv:quant-ph/0301108, Phys. Rev. A 68, 012308 (2003), §V.B):

1. **Local-unitary invariance** of `stateRob (choiState E)`, `globalStateRob (choiState E)`,
   `opGlobalRob E`, and `opSepRob E` under pre- and post-composition by arbitrary local unitaries
   `L_A ⊗ L_B` and `R_A ⊗ R_B` (`HarrowNielsen.opGlobalRob_sandOp_localUnitary`,
   `HarrowNielsen.opSepRob_sandOp_localUnitary`,
   `HarrowNielsen.stateRob_choiState_sandOp_localUnitary`, and the unitary-gate corollary
   `HarrowNielsen.localUnitary_equiv_robustness`).

2. **Harrow–Nielsen Theorem 5** (`HarrowNielsen.robustness_eq_of_unitary_schmidt`):
   whenever a bipartite unitary `U` on `A × B` admits an operator-Schmidt decomposition
   `U = ∑ k, s_k (U_{A,k} ⊗ U_{B,k})` with `s_k ≥ 0` and mutually trace-orthogonal unitary factors
   `U_{A,k} ∈ U(A)`, `U_{B,k} ∈ U(B)`, all three robustness measures coincide and equal the
   Vidal–Tarrach bound:
   `R(ρ(U)) = R_g(U) = R_s(U) = (∑ k, s_k)² - 1`.

3. **Qudit `SUM_d` gate for every dimension `d ≥ 1`** (`HarrowNielsen.quditSUM_robustness_eq`):
   using a discrete chirp / Gauss-sum unitary operator-Schmidt decomposition that works uniformly
   for both even and odd `d ≥ 1`, `quditSUM d` (`|a, b⟩ ↦ |a, b + a mod d⟩`) satisfies
   `R(ρ(SUM_d)) = R_g(SUM_d) = R_s(SUM_d) = d - 1` (in particular `CNOT` at `d = 2` gives `1`
   and qutrit `SUM_3` at `d = 3` gives `2`).

4. **Pauli-diagonal two-qubit gates and `SWAP`** (`HarrowNielsen.pauliDiag2_robustness_eq`,
   `HarrowNielsen.pauliDiag2_localUnitary_robustness_eq`, `HarrowNielsen.swap2_robustness_eq`):
   every unitary of the form `U = ∑_{μ : Fin 4} c_μ (σ_μ ⊗ σ_μ)` (and every gate locally
   unitarily equivalent to one, which by the Cartan decomposition covers all two-qubit unitaries
   in canonical form, including `CNOT`, `CZ`, `SWAP`, `√SWAP`, `iSWAP`) satisfies
   `R(ρ(U)) = R_g(U) = R_s(U) = (∑_μ ‖c_μ‖)² - 1`, and in particular `SWAP` has
   `R(ρ(SWAP)) = R_g(SWAP) = R_s(SWAP) = 3`.
-/

open Matrix Finset VidalTarrach
open GateRobustness (IsDensity)
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

/-! ### Auxiliary lemmas on unitary Kronecker products and `refMarg` -/

section Helpers

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem kronecker_mem_unitaryGroup {UA : Matrix A A ℂ} {UB : Matrix B B ℂ}
    (hA : UA ∈ Matrix.unitaryGroup A ℂ) (hB : UB ∈ Matrix.unitaryGroup B ℂ) :
    UA ⊗ₖ UB ∈ Matrix.unitaryGroup (A × B) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hAA : UAᴴ * UA = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have hBB : UBᴴ * UB = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hAA, hBB,
    Matrix.one_kronecker_one]

theorem transpose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᵀ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hct : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; rfl
  rw [hct, ← Matrix.transpose_mul, hUU, Matrix.transpose_one]

theorem conjTranspose_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

omit [DecidableEq A] [DecidableEq B] in
theorem refMarg_add (σ τ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) :
    refMarg (σ + τ) = refMarg σ + refMarg τ := by
  ext r r'
  simp only [refMarg, Matrix.of_apply, Matrix.add_apply, Finset.sum_add_distrib]

omit [DecidableEq A] [DecidableEq B] in
theorem refMarg_real_smul (c : ℝ)
    (σ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) :
    refMarg (c • σ) = c • refMarg σ := by
  ext r r'
  simp only [refMarg, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]

omit [DecidableEq A] [DecidableEq B] in
theorem refMarg_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) :
    refMarg (∑ i ∈ s, f i) = ∑ i ∈ s, refMarg (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext r r'; simp [refMarg]
  | insert a s ha ih => rw [Finset.sum_insert ha, refMarg_add, ih, Finset.sum_insert ha]

theorem star_opVec1_dot_opVec1 {X : Type*} [Fintype X] (M N : Matrix X X ℂ) :
    star (opVec1 M) ⬝ᵥ opVec1 N = (Mᴴ * N).trace := by
  simp only [opVec1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, conjTranspose_apply, Complex.star_def]

end Helpers

/-! ### Local-unitary invariance of state and operational gate robustness -/

section LocalUnitaryInvariance

/-- Conjugating a bipartite state `ρ` by a local unitary `WA ⊗ WB`. -/
def conjLoc {X Y : Type*} [Fintype X] [Fintype Y]
    (WA : Matrix X X ℂ) (WB : Matrix Y Y ℂ)
    (ρ : Matrix (X × Y) (X × Y) ℂ) : Matrix (X × Y) (X × Y) ℂ :=
  (WA ⊗ₖ WB) * ρ * (WA ⊗ₖ WB)ᴴ

section StateInvariance

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
theorem conjLoc_add (WA : Matrix X X ℂ) (WB : Matrix Y Y ℂ)
    (ρ σ : Matrix (X × Y) (X × Y) ℂ) :
    conjLoc WA WB (ρ + σ) = conjLoc WA WB ρ + conjLoc WA WB σ := by
  simp [conjLoc, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq X] [DecidableEq Y] in
theorem conjLoc_real_smul (WA : Matrix X X ℂ) (WB : Matrix Y Y ℂ)
    (c : ℝ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    conjLoc WA WB (c • ρ) = c • conjLoc WA WB ρ := by
  simp [conjLoc, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq X] [DecidableEq Y] in
theorem conjLoc_mix (WA : Matrix X X ℂ) (WB : Matrix Y Y ℂ)
    (ρ σ : Matrix (X × Y) (X × Y) ℂ) (t : ℝ) :
    conjLoc WA WB (mix ρ σ t) = mix (conjLoc WA WB ρ) (conjLoc WA WB σ) t := by
  rw [mix, conjLoc_add, conjLoc_real_smul, conjLoc_real_smul, mix]

theorem conjLoc_conjTranspose_cancel {WA : Matrix X X ℂ} {WB : Matrix Y Y ℂ}
    (hA : WA ∈ Matrix.unitaryGroup X ℂ) (hB : WB ∈ Matrix.unitaryGroup Y ℂ)
    (ρ : Matrix (X × Y) (X × Y) ℂ) :
    conjLoc WAᴴ WBᴴ (conjLoc WA WB ρ) = ρ := by
  have hW := kronecker_mem_unitaryGroup hA hB
  have hWW : (WA ⊗ₖ WB)ᴴ * (WA ⊗ₖ WB) = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  simp only [conjLoc, ← Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose]
  calc (WA ⊗ₖ WB)ᴴ * ((WA ⊗ₖ WB) * ρ * (WA ⊗ₖ WB)ᴴ) * (WA ⊗ₖ WB)
      = ((WA ⊗ₖ WB)ᴴ * (WA ⊗ₖ WB)) * ρ * ((WA ⊗ₖ WB)ᴴ * (WA ⊗ₖ WB)) := by
          simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]

theorem isDensity_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {W α : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) (hα : IsDensity α) :
    IsDensity (W * α * Wᴴ) := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  refine ⟨hα.1.mul_mul_conjTranspose_same W, ?_⟩
  rw [Matrix.trace_mul_cycle, hWW, Matrix.one_mul, hα.2]

theorem isDensity_conjLoc {WA : Matrix X X ℂ} {WB : Matrix Y Y ℂ}
    (hA : WA ∈ Matrix.unitaryGroup X ℂ) (hB : WB ∈ Matrix.unitaryGroup Y ℂ)
    {ρ : Matrix (X × Y) (X × Y) ℂ} (hρ : IsDensity ρ) :
    IsDensity (conjLoc WA WB ρ) :=
  isDensity_conj_unitary (kronecker_mem_unitaryGroup hA hB) hρ

theorem mem_sep_conjLoc {WA : Matrix X X ℂ} {WB : Matrix Y Y ℂ}
    (hA : WA ∈ Matrix.unitaryGroup X ℂ) (hB : WB ∈ Matrix.unitaryGroup Y ℂ)
    {ρ : Matrix (X × Y) (X × Y) ℂ} (hρ : ρ ∈ VidalTarrach.Sep X Y) :
    conjLoc WA WB ρ ∈ VidalTarrach.Sep X Y := by
  refine convexHull_min (t := {M | conjLoc WA WB M ∈ VidalTarrach.Sep X Y}) ?_ ?_ hρ
  · rintro _ ⟨α, β, hα, hβ, rfl⟩
    change conjLoc WA WB (α ⊗ₖ β) ∈ VidalTarrach.Sep X Y
    have heq : conjLoc WA WB (α ⊗ₖ β) = (WA * α * WAᴴ) ⊗ₖ (WB * β * WBᴴ) := by
      simp only [conjLoc, Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
    rw [heq]
    exact subset_convexHull ℝ _ ⟨WA * α * WAᴴ, WB * β * WBᴴ,
      isDensity_conj_unitary hA hα, isDensity_conj_unitary hB hβ, rfl⟩
  · intro x hx y hy a b ha hb hab
    change conjLoc WA WB (a • x + b • y) ∈ VidalTarrach.Sep X Y
    rw [conjLoc_add, conjLoc_real_smul, conjLoc_real_smul]
    exact (convex_convexHull ℝ _) hx hy ha hb hab

/-- Local-unitary invariance of state robustness `R(ρ)`. -/
theorem stateRob_conjLoc {WA : Matrix X X ℂ} {WB : Matrix Y Y ℂ}
    (hA : WA ∈ Matrix.unitaryGroup X ℂ) (hB : WB ∈ Matrix.unitaryGroup Y ℂ)
    (ρ : Matrix (X × Y) (X × Y) ℂ) :
    stateRob (conjLoc WA WB ρ) = stateRob ρ := by
  have hA' := conjTranspose_mem_unitaryGroup hA
  have hB' := conjTranspose_mem_unitaryGroup hB
  unfold stateRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, σ, hσ, hmix⟩
    refine ⟨ht, conjLoc WAᴴ WBᴴ σ, mem_sep_conjLoc hA' hB' hσ, ?_⟩
    have h1 := mem_sep_conjLoc hA' hB' hmix
    rw [conjLoc_mix, conjLoc_conjTranspose_cancel hA hB] at h1
    exact h1
  · rintro ⟨ht, σ, hσ, hmix⟩
    refine ⟨ht, conjLoc WA WB σ, mem_sep_conjLoc hA hB hσ, ?_⟩
    rw [← conjLoc_mix]
    exact mem_sep_conjLoc hA hB hmix

/-- Local-unitary invariance of global state robustness `R_g(ρ)`. -/
theorem globalStateRob_conjLoc {WA : Matrix X X ℂ} {WB : Matrix Y Y ℂ}
    (hA : WA ∈ Matrix.unitaryGroup X ℂ) (hB : WB ∈ Matrix.unitaryGroup Y ℂ)
    (ρ : Matrix (X × Y) (X × Y) ℂ) :
    globalStateRob (conjLoc WA WB ρ) = globalStateRob ρ := by
  have hA' := conjTranspose_mem_unitaryGroup hA
  have hB' := conjTranspose_mem_unitaryGroup hB
  unfold globalStateRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, σ, hσ, hmix⟩
    refine ⟨ht, conjLoc WAᴴ WBᴴ σ, isDensity_conjLoc hA' hB' hσ, ?_⟩
    have h1 := mem_sep_conjLoc hA' hB' hmix
    rw [conjLoc_mix, conjLoc_conjTranspose_cancel hA hB] at h1
    exact h1
  · rintro ⟨ht, σ, hσ, hmix⟩
    refine ⟨ht, conjLoc WA WB σ, isDensity_conjLoc hA hB hσ, ?_⟩
    rw [← conjLoc_mix]
    exact mem_sep_conjLoc hA hB hmix

end StateInvariance

section OpInvariance

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Pre- and post-composing a bipartite operation `E` with `X ↦ L * E (R * X * Rᴴ) * Lᴴ`. -/
def sandOp (L R : Matrix (A × B) (A × B) ℂ) (E : OpMap A B) : OpMap A B where
  toFun X := L * E (R * X * Rᴴ) * Lᴴ
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul, map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul]

omit [DecidableEq A] [DecidableEq B] in
@[simp] theorem sandOp_apply (L R : Matrix (A × B) (A × B) ℂ) (E : OpMap A B)
    (X : Matrix (A × B) (A × B) ℂ) :
    sandOp L R E X = L * E (R * X * Rᴴ) * Lᴴ := rfl

omit [DecidableEq A] [DecidableEq B] in
theorem sandOp_krausOp (L R U : Matrix (A × B) (A × B) ℂ) :
    sandOp L R (krausOp U) = krausOp (L * U * R) := by
  ext X ab ab'
  simp only [sandOp_apply, krausOp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem sandOp_add (L R : Matrix (A × B) (A × B) ℂ) (E F : OpMap A B) :
    sandOp L R (E + F) = sandOp L R E + sandOp L R F := by
  ext X ab ab'
  simp only [sandOp_apply, LinearMap.add_apply, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem sandOp_smul (L R : Matrix (A × B) (A × B) ℂ) (c : ℂ) (E : OpMap A B) :
    sandOp L R (c • E) = c • sandOp L R E := by
  ext X ab ab'
  simp only [sandOp_apply, LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul]

theorem sandOp_conjTranspose_cancel {L R : Matrix (A × B) (A × B) ℂ}
    (hL : L ∈ Matrix.unitaryGroup (A × B) ℂ) (hR : R ∈ Matrix.unitaryGroup (A × B) ℂ)
    (E : OpMap A B) :
    sandOp Lᴴ Rᴴ (sandOp L R E) = E := by
  have hLL : Lᴴ * L = 1 := Matrix.mem_unitaryGroup_iff'.mp hL
  have hRR : R * Rᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hR
  ext X ab ab'
  have hX : R * (Rᴴ * X * R) * Rᴴ = X := by
    calc R * (Rᴴ * X * R) * Rᴴ = (R * Rᴴ) * X * (R * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hRR, Matrix.one_mul, Matrix.mul_one]
  have hY : Lᴴ * (L * E X * Lᴴ) * L = E X := by
    calc Lᴴ * (L * E X * Lᴴ) * L = (Lᴴ * L) * E X * (Lᴴ * L) := by simp only [Matrix.mul_assoc]
      _ = E X := by rw [hLL, Matrix.one_mul, Matrix.mul_one]
  simp only [sandOp_apply, Matrix.conjTranspose_conjTranspose, hX, hY]

omit [DecidableEq A] [DecidableEq B] in
theorem isCP_sandOp (L R : Matrix (A × B) (A × B) ℂ) {E : OpMap A B} (hE : IsCP E) :
    IsCP (sandOp L R E) := by
  rcases hE with ⟨m, K, hK⟩
  refine ⟨m, fun r => L * K r * R, fun X => ?_⟩
  simp only [sandOp_apply, hK, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem isSepCP_sandOp_kronecker (LA RA : Matrix A A ℂ) (LB RB : Matrix B B ℂ)
    {E : OpMap A B} (hE : IsSepCP E) :
    IsSepCP (sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) E) := by
  rcases hE with ⟨m, KA, KB, hK⟩
  refine ⟨m, fun r => LA * KA r * RA, fun r => LB * KB r * RB, fun X => ?_⟩
  simp only [sandOp_apply, hK, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hprod : (LA * KA r * RA) ⊗ₖ (LB * KB r * RB) =
      (LA ⊗ₖ LB) * (KA r ⊗ₖ KB r) * (RA ⊗ₖ RB) := by
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  rw [hprod]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem isTP_sandOp {L R : Matrix (A × B) (A × B) ℂ}
    (hL : L ∈ Matrix.unitaryGroup (A × B) ℂ) (hR : R ∈ Matrix.unitaryGroup (A × B) ℂ)
    {E : OpMap A B} (hE : IsTP E) :
    IsTP (sandOp L R E) := by
  have hLL : Lᴴ * L = 1 := Matrix.mem_unitaryGroup_iff'.mp hL
  have hRR : Rᴴ * R = 1 := Matrix.mem_unitaryGroup_iff'.mp hR
  intro X
  rw [sandOp_apply, Matrix.trace_mul_cycle, hLL, Matrix.one_mul,
    hE, Matrix.trace_mul_cycle, hRR, Matrix.one_mul]

/-- Local-unitary invariance of operational global gate robustness `opGlobalRob`. -/
theorem opGlobalRob_sandOp_localUnitary {LA RA : Matrix A A ℂ} {LB RB : Matrix B B ℂ}
    (hLA : LA ∈ Matrix.unitaryGroup A ℂ) (hLB : LB ∈ Matrix.unitaryGroup B ℂ)
    (hRA : RA ∈ Matrix.unitaryGroup A ℂ) (hRB : RB ∈ Matrix.unitaryGroup B ℂ)
    (E : OpMap A B) :
    opGlobalRob (sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) E) = opGlobalRob E := by
  have hL := kronecker_mem_unitaryGroup hLA hLB
  have hR := kronecker_mem_unitaryGroup hRA hRB
  have hL' := conjTranspose_mem_unitaryGroup hL
  have hR' := conjTranspose_mem_unitaryGroup hR
  unfold opGlobalRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, F, hF, hSep⟩
    refine ⟨ht, sandOp (LA ⊗ₖ LB)ᴴ (RA ⊗ₖ RB)ᴴ F,
      ⟨isCP_sandOp _ _ hF.1, isTP_sandOp hL' hR' hF.2⟩, ?_⟩
    have h1 := isSepCP_sandOp_kronecker LAᴴ RAᴴ LBᴴ RBᴴ hSep
    rw [← Matrix.conjTranspose_kronecker, ← Matrix.conjTranspose_kronecker, sandOp_add,
      sandOp_smul, sandOp_conjTranspose_cancel hL hR] at h1
    exact h1
  · rintro ⟨ht, F, hF, hSep⟩
    refine ⟨ht, sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) F,
      ⟨isCP_sandOp _ _ hF.1, isTP_sandOp hL hR hF.2⟩, ?_⟩
    rw [← sandOp_smul, ← sandOp_add]
    exact isSepCP_sandOp_kronecker LA RA LB RB hSep

/-- Local-unitary invariance of operational separable gate robustness `opSepRob`. -/
theorem opSepRob_sandOp_localUnitary {LA RA : Matrix A A ℂ} {LB RB : Matrix B B ℂ}
    (hLA : LA ∈ Matrix.unitaryGroup A ℂ) (hLB : LB ∈ Matrix.unitaryGroup B ℂ)
    (hRA : RA ∈ Matrix.unitaryGroup A ℂ) (hRB : RB ∈ Matrix.unitaryGroup B ℂ)
    (E : OpMap A B) :
    opSepRob (sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) E) = opSepRob E := by
  have hL := kronecker_mem_unitaryGroup hLA hLB
  have hR := kronecker_mem_unitaryGroup hRA hRB
  have hL' := conjTranspose_mem_unitaryGroup hL
  have hR' := conjTranspose_mem_unitaryGroup hR
  unfold opSepRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, F, hF, hSep⟩
    refine ⟨ht, sandOp (LA ⊗ₖ LB)ᴴ (RA ⊗ₖ RB)ᴴ F, ?_, ?_⟩
    · refine ⟨?_, isTP_sandOp hL' hR' hF.2⟩
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker]
      exact isSepCP_sandOp_kronecker LAᴴ RAᴴ LBᴴ RBᴴ hF.1
    · have h1 := isSepCP_sandOp_kronecker LAᴴ RAᴴ LBᴴ RBᴴ hSep
      rw [← Matrix.conjTranspose_kronecker, ← Matrix.conjTranspose_kronecker, sandOp_add,
        sandOp_smul, sandOp_conjTranspose_cancel hL hR] at h1
      exact h1
  · rintro ⟨ht, F, hF, hSep⟩
    refine ⟨ht, sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) F,
      ⟨isSepCP_sandOp_kronecker LA RA LB RB hF.1, isTP_sandOp hL hR hF.2⟩, ?_⟩
    rw [← sandOp_smul, ← sandOp_add]
    exact isSepCP_sandOp_kronecker LA RA LB RB hSep

/-- Effect of local pre/post-composition on the Choi matrix:
`ρ((L_A ⊗ L_B) ∘ E ∘ (R_A ⊗ R_B)) = ((R_Aᵀ ⊗ L_A) ⊗ (R_Bᵀ ⊗ L_B)) ρ(E) (...)ᴴ`. -/
theorem choiState_sandOp_kronecker (LA RA : Matrix A A ℂ) (LB RB : Matrix B B ℂ)
    (E : OpMap A B) :
    choiState (sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) E) =
      conjLoc (RAᵀ ⊗ₖ LA) (RBᵀ ⊗ₖ LB) (choiState E) := by
  ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩ ⟨⟨rA', a'⟩, ⟨rB', b'⟩⟩
  have hsingle : (RA ⊗ₖ RB) * Matrix.single (rA, rB) (rA', rB') (1 : ℂ) * (RA ⊗ₖ RB)ᴴ =
      ∑ x : A × B, ∑ x' : A × B,
        (RA x.1 rA * RB x.2 rB * star (RA x'.1 rA') * star (RB x'.2 rB')) •
          Matrix.single x x' (1 : ℂ) := by
    rw [matrix_eq_sum_single ((RA ⊗ₖ RB) * Matrix.single (rA, rB) (rA', rB') (1 : ℂ) * (RA ⊗ₖ RB)ᴴ)]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.single_apply, kroneckerMap_apply, conjTranspose_apply,
      mul_ite, mul_one, mul_zero]
    have h1 : ∀ y : A × B,
        (∑ z : A × B, if (rA, rB) = z ∧ (rA', rB') = y then RA x.1 z.1 * RB x.2 z.2 else 0) *
          star (RA x'.1 y.1 * RB x'.2 y.2) =
        if (rA', rB') = y then
          (RA x.1 rA * RB x.2 rB) * star (RA x'.1 y.1 * RB x'.2 y.2)
        else 0 := by
      intro y
      by_cases hy : (rA', rB') = y
      · subst hy
        simp only [and_true, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      · simp [hy]
    simp_rw [h1]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_mul']
    ring
  simp only [choiState, sandOp_apply, Matrix.of_apply, hsingle, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, conjLoc, Matrix.mul_apply, kroneckerMap_apply,
    transpose_apply, conjTranspose_apply, smul_eq_mul]
  let eIdx :
      ((A × B) × (A × B)) × ((A × B) × (A × B)) ≃
        ((A × A) × (B × B)) × ((A × A) × (B × B)) :=
    { toFun := fun ⟨⟨y', y⟩, ⟨x, x'⟩⟩ =>
        ⟨⟨(x.1, y.1), (x.2, y.2)⟩, ⟨(x'.1, y'.1), (x'.2, y'.2)⟩⟩
      invFun := fun ⟨⟨pA, pB⟩, ⟨qA, qB⟩⟩ =>
        ⟨⟨(qA.2, qB.2), (pA.2, pB.2)⟩, ⟨(pA.1, pB.1), (qA.1, qB.1)⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ => rfl }
  have hlhs :
      (Fintype.card A * Fintype.card B : ℂ)⁻¹ *
        ∑ y' : A × B,
          (∑ y : A × B,
            LA a y.1 * LB b y.2 *
              ∑ x : A × B, ∑ x' : A × B,
                RA x.1 rA * RB x.2 rB * star (RA x'.1 rA') * star (RB x'.2 rB') *
                  E (Matrix.single x x' 1) y y') *
            star (LA a' y'.1 * LB b' y'.2) =
      ∑ idx : ((A × B) × (A × B)) × ((A × B) × (A × B)),
        (Fintype.card A * Fintype.card B : ℂ)⁻¹ *
          (RA idx.2.1.1 rA * LA a idx.1.2.1 * (RB idx.2.1.2 rB * LB b idx.1.2.2)) *
          E (Matrix.single idx.2.1 idx.2.2 1) idx.1.2 idx.1.1 *
          star (RA idx.2.2.1 rA' * LA a' idx.1.1.1 *
            (RB idx.2.2.2 rB' * LB b' idx.1.1.2)) := by
    conv_rhs =>
      rw [Fintype.sum_prod_type]
      arg 2; ext yy; rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    simp only [star_mul']
    ring
  have hrhs :
      ∑ q' : (A × A) × (B × B),
        (∑ p' : (A × A) × (B × B),
          RA p'.1.1 rA * LA a p'.1.2 * (RB p'.2.1 rB * LB b p'.2.2) *
            ((Fintype.card A * Fintype.card B : ℂ)⁻¹ *
              E (Matrix.single (p'.1.1, p'.2.1) (q'.1.1, q'.2.1) 1)
                (p'.1.2, p'.2.2) (q'.1.2, q'.2.2))) *
          star (RA q'.1.1 rA' * LA a' q'.1.2 * (RB q'.2.1 rB' * LB b' q'.2.2)) =
      ∑ idx : ((A × A) × (B × B)) × ((A × A) × (B × B)),
        (Fintype.card A * Fintype.card B : ℂ)⁻¹ *
          (RA idx.1.1.1 rA * LA a idx.1.1.2 * (RB idx.1.2.1 rB * LB b idx.1.2.2)) *
          E (Matrix.single (idx.1.1.1, idx.1.2.1) (idx.2.1.1, idx.2.2.1) 1)
            (idx.1.1.2, idx.1.2.2) (idx.2.1.2, idx.2.2.2) *
          star (RA idx.2.1.1 rA' * LA a' idx.2.1.2 * (RB idx.2.2.1 rB' * LB b' idx.2.2.2)) := by
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p' _ => by ring
  rw [hlhs, hrhs]
  exact Fintype.sum_equiv eIdx _ _ fun ⟨⟨y', y⟩, ⟨x, x'⟩⟩ => rfl

/-- Local-unitary invariance of Choi-state robustness `R(ρ(E))`. -/
theorem stateRob_choiState_sandOp_localUnitary {LA RA : Matrix A A ℂ} {LB RB : Matrix B B ℂ}
    (hLA : LA ∈ Matrix.unitaryGroup A ℂ) (hLB : LB ∈ Matrix.unitaryGroup B ℂ)
    (hRA : RA ∈ Matrix.unitaryGroup A ℂ) (hRB : RB ∈ Matrix.unitaryGroup B ℂ)
    (E : OpMap A B) :
    stateRob (choiState (sandOp (LA ⊗ₖ LB) (RA ⊗ₖ RB) E)) = stateRob (choiState E) := by
  rw [choiState_sandOp_kronecker]
  exact stateRob_conjLoc
    (kronecker_mem_unitaryGroup (transpose_mem_unitaryGroup hRA) hLA)
    (kronecker_mem_unitaryGroup (transpose_mem_unitaryGroup hRB) hLB)
    (choiState E)

/-- Local-unitary equivalence of unitary gates preserves all three robustnesses `R`, `R_g`, `R_s`.
-/
theorem localUnitary_equiv_robustness {LA RA : Matrix A A ℂ} {LB RB : Matrix B B ℂ}
    (hLA : LA ∈ Matrix.unitaryGroup A ℂ) (hLB : LB ∈ Matrix.unitaryGroup B ℂ)
    (hRA : RA ∈ Matrix.unitaryGroup A ℂ) (hRB : RB ∈ Matrix.unitaryGroup B ℂ)
    (U : Matrix (A × B) (A × B) ℂ) :
    stateRob (choiState (krausOp ((LA ⊗ₖ LB) * U * (RA ⊗ₖ RB)))) =
        stateRob (choiState (krausOp U)) ∧
      opGlobalRob (krausOp ((LA ⊗ₖ LB) * U * (RA ⊗ₖ RB))) = opGlobalRob (krausOp U) ∧
      opSepRob (krausOp ((LA ⊗ₖ LB) * U * (RA ⊗ₖ RB))) = opSepRob (krausOp U) := by
  rw [← sandOp_krausOp]
  exact ⟨stateRob_choiState_sandOp_localUnitary hLA hLB hRA hRB (krausOp U),
    opGlobalRob_sandOp_localUnitary hLA hLB hRA hRB (krausOp U),
    opSepRob_sandOp_localUnitary hLA hLB hRA hRB (krausOp U)⟩

end OpInvariance

end LocalUnitaryInvariance

/-! ### Harrow–Nielsen Theorem 5 -/

section Theorem5

variable {A B κ : Type*} [Fintype A] [Fintype B] [Fintype κ]
  [DecidableEq A] [DecidableEq B] [DecidableEq κ] [Nonempty A] [Nonempty B]

private theorem sum_sq_eq_one_of_unitary_schmidt {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ)
    {s : κ → ℝ} {UA : κ → Matrix A A ℂ} {UB : κ → Matrix B B ℂ}
    (hUA_orth : ∀ j k, ((UA j)ᴴ * UA k).trace = if j = k then (Fintype.card A : ℂ) else 0)
    (hUB_orth : ∀ j k, ((UB j)ᴴ * UB k).trace = if j = k then (Fintype.card B : ℂ) else 0)
    (hdecomp : U = ∑ k : κ, (s k : ℂ) • (UA k ⊗ₖ UB k)) :
    ∑ k : κ, s k ^ 2 = 1 := by
  have hD_pos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    have hA : 0 < Fintype.card A := Fintype.card_pos
    have hB : 0 < Fintype.card B := Fintype.card_pos
    positivity
  have hUU_mat : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU : (Uᴴ * U).trace = ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) : ℂ) := by
    rw [hUU_mat, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]; simp
  have htr : (Uᴴ * U).trace =
      ((∑ k : κ, s k ^ 2 : ℝ) : ℂ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) : ℂ) := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul, trace_sum]
    have hrow : ∀ j : κ,
        (((s j : ℂ) • (UA j ⊗ₖ UB j))ᴴ * ∑ k : κ, (s k : ℂ) • (UA k ⊗ₖ UB k)).trace =
        ((s j ^ 2 : ℝ) : ℂ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) : ℂ) := by
      intro j
      rw [Matrix.mul_sum, trace_sum]
      have hterm : ∀ k : κ,
          (((s j : ℂ) • (UA j ⊗ₖ UB j))ᴴ * ((s k : ℂ) • (UA k ⊗ₖ UB k))).trace =
          if j = k then
            ((s j ^ 2 : ℝ) : ℂ) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ) : ℂ)
          else 0 := by
        intro k
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Matrix.smul_mul,
          Matrix.mul_smul, ← Matrix.mul_kronecker_mul, trace_smul, trace_smul,
          Matrix.trace_kronecker, hUA_orth j k, hUB_orth j k]
        simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, Complex.ofReal_natCast, Complex.ofReal_pow]
          ring
        · simp [hjk]
      simp_rw [hterm]
      simp
    simp_rw [hrow, ← Finset.sum_mul, Complex.ofReal_sum]
  have hre := congrArg Complex.re (htr.symm.trans hUU)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hmul : (∑ k : κ, s k ^ 2) * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) =
      1 * ((Fintype.card A : ℝ) * (Fintype.card B : ℝ)) := by linarith
  exact mul_right_cancel₀ hD_pos.ne' hmul

/-- **Harrow–Nielsen Theorem 5** (arXiv:quant-ph/0301108, §V.B, Theorem 5):
if a bipartite unitary `U` on `A × B` admits an operator-Schmidt decomposition
`U = ∑ k, s_k (U_{A,k} ⊗ U_{B,k})` with `s_k ≥ 0` and mutually trace-orthogonal unitary factors
`U_{A,k} ∈ U(A)` and `U_{B,k} ∈ U(B)`, then its Choi-state robustness `R(ρ(U))`, operational
global gate robustness `R_g(U)`, and operational separable gate robustness `R_s(U)` all coincide
and equal `(∑ k, s_k)² - 1`. -/
theorem robustness_eq_of_unitary_schmidt {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ)
    {s : κ → ℝ} (hs : ∀ k, 0 ≤ s k)
    {UA : κ → Matrix A A ℂ} (hUA_u : ∀ k, UA k ∈ Matrix.unitaryGroup A ℂ)
    (hUA_orth : ∀ j k, ((UA j)ᴴ * UA k).trace = if j = k then (Fintype.card A : ℂ) else 0)
    {UB : κ → Matrix B B ℂ} (hUB_u : ∀ k, UB k ∈ Matrix.unitaryGroup B ℂ)
    (hUB_orth : ∀ j k, ((UB j)ᴴ * UB k).trace = if j = k then (Fintype.card B : ℂ) else 0)
    (hdecomp : U = ∑ k : κ, (s k : ℂ) • (UA k ⊗ₖ UB k)) :
    stateRob (choiState (krausOp U)) = (∑ k : κ, s k) ^ 2 - 1 ∧
      opGlobalRob (krausOp U) = (∑ k : κ, s k) ^ 2 - 1 ∧
      opSepRob (krausOp U) = (∑ k : κ, s k) ^ 2 - 1 := by
  have hs2 : ∑ k : κ, s k ^ 2 = 1 :=
    sum_sq_eq_one_of_unitary_schmidt hU hUA_orth hUB_orth hdecomp
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsqA : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) = (Fintype.card A : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hA_pos.le]; simp
  have hsqB : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) = (Fintype.card B : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hB_pos.le]; simp
  have hsA_ne : ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hA_pos).ne'
  have hsB_ne : ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hB_pos).ne'
  let e : κ → A × A → ℂ := fun k =>
    ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ • opVec1 (UA k)
  let f : κ → B × B → ℂ := fun k =>
    ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ • opVec1 (UB k)
  have he : ∀ j k, star (e j) ⬝ᵥ e k = if j = k then 1 else 0 := by
    intro j k
    have hst : star (e j) =
        ((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ)⁻¹ • star (opVec1 (UA j)) := by
      ext p; simp [e]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, hUA_orth j k,
      smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← hsqA]; field_simp
    · simp [hjk]
  have hf : ∀ j k, star (f j) ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have hst : star (f j) =
        ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)⁻¹ • star (opVec1 (UB j)) := by
      ext p; simp [f]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, hUB_orth j k,
      smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte, ← hsqB]; field_simp
    · simp [hjk]
  let ψ : (A × A) × (B × B) → ℂ := ∑ k : κ, (s k : ℂ) • tvec (e k) (f k)
  have hchoi_eq : choiState (krausOp U) = pureMat ψ := by
    rw [choiState_krausOp]
    have hopVec : opVec U =
        (((Real.sqrt (Fintype.card A : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (Fintype.card B : ℝ) : ℝ) : ℂ)) • ψ := by
      ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
      simp only [opVec, hdecomp, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
        Pi.smul_apply, Finset.sum_apply, tvec, e, f, opVec1, smul_eq_mul, ψ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    rw [hopVec]
    ext p q
    simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    calc (Fintype.card A * Fintype.card B : ℂ)⁻¹ *
          ((↑(Real.sqrt ↑(Fintype.card A)) * ↑(Real.sqrt ↑(Fintype.card B))) * ψ p *
            (↑(Real.sqrt ↑(Fintype.card A)) * ↑(Real.sqrt ↑(Fintype.card B)) *
              (starRingEnd ℂ) (ψ q)))
        = (Fintype.card A * Fintype.card B : ℂ)⁻¹ *
          ((↑(Real.sqrt ↑(Fintype.card A)) * ↑(Real.sqrt ↑(Fintype.card A))) *
            (↑(Real.sqrt ↑(Fintype.card B)) * ↑(Real.sqrt ↑(Fintype.card B)))) *
          (ψ p * (starRingEnd ℂ) (ψ q)) := by ring
      _ = ψ p * (starRingEnd ℂ) (ψ q) := by
          rw [hsqA, hsqB, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
            (Nat.cast_ne_zero.2 Fintype.card_ne_zero)), one_mul]
  set t : ℝ := (∑ k : κ, s k) ^ 2 - 1
  have hst : stateRob (choiState (krausOp U)) = t := by
    rw [hchoi_eq]; exact stateRob_pure_eq hs hs2 he hf
  have hgl_st : globalStateRob (choiState (krausOp U)) = t := by
    rw [hchoi_eq]; exact globalStateRob_pure_eq hs hs2 he hf
  have hTP := isTP_krausOp_of_unitary hU
  have hprod_marg : ∀ j k : κ,
      refMarg (pureMat (tvec (e j) (f k))) =
        ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 := by
    intro j k
    have hprod_choi : pureMat (tvec (e j) (f k)) = choiState (krausOp (UA j ⊗ₖ UB k)) := by
      rw [choiState_krausOp_kronecker, pureMat_tvec]
      ext p q
      simp only [kroneckerMap_apply, Matrix.smul_apply, pureMat, vecMulVec_apply, e, f,
        Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.star_def, map_mul, map_inv₀,
        Complex.conj_ofReal]
      rw [← hsqA, ← hsqB]; field_simp
    rw [hprod_choi]
    exact (isTP_iff_refMarg_eq _).1
      (isTP_krausOp_of_unitary (kronecker_mem_unitaryGroup (hUA_u j) (hUB_u k)))
  have hexpl := explicit_mix_mem_sep_pure hs hs2 he hf
  let σ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ :=
    if t = 0 then pureMat ψ
    else (1 / t) • ∑ j : κ, ∑ k ∈ Finset.univ.erase j, (s j * s k) • pureMat (tvec (e j) (f k))
  have ht0 : 0 ≤ t := hexpl.1
  have hσ_sep : σ ∈ VidalTarrach.Sep (A × A) (B × B) := hexpl.2.1
  have hmix_sep : mix (choiState (krausOp U)) σ t ∈ VidalTarrach.Sep (A × A) (B × B) := by
    rw [hchoi_eq]; exact hexpl.2.2
  have hσ_marg : refMarg σ = ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 := by
    by_cases ht_zero : t = 0
    · simp only [σ, ht_zero, ↓reduceIte, ← hchoi_eq]
      exact (isTP_iff_refMarg_eq _).1 hTP
    · simp only [σ, ht_zero, ↓reduceIte, refMarg_real_smul, refMarg_sum, hprod_marg]
      have hoff_sum : ∑ j : κ, ∑ k ∈ Finset.univ.erase j, s j * s k = t := by
        have hfull : ∑ j : κ, ∑ k : κ, s j * s k = (∑ k : κ, s k) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        have hsplit : ∑ j : κ, ∑ k : κ, s j * s k =
            ∑ j : κ, s j ^ 2 + ∑ j : κ, ∑ k ∈ Finset.univ.erase j, s j * s k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        linarith
      have hsum_smul :
          ∑ j : κ, ∑ k ∈ Finset.univ.erase j,
              (s j * s k) • (((Fintype.card A * Fintype.card B : ℂ)⁻¹) •
                (1 : Matrix (A × B) (A × B) ℂ)) =
            t • (((Fintype.card A * Fintype.card B : ℂ)⁻¹) •
              (1 : Matrix (A × B) (A × B) ℂ)) := by
        rw [← hoff_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_smul]
      rw [hsum_smul, smul_smul, one_div_mul_cancel ht_zero, one_smul]
  have hF_mem : ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (krausOp U + (t : ℂ) • F) := by
    refine ⟨opOfChoi σ, ?_, ?_⟩
    · rw [isSepCPTP_iff_mem_sep_and_refMarg, choiState_opOfChoi]
      exact ⟨hσ_sep, hσ_marg⟩
    · have hFTP : IsTP (opOfChoi σ) :=
        (isTP_iff_refMarg_eq _).2 (by rw [choiState_opOfChoi]; exact hσ_marg)
      rw [isSepCP_add_smul_iff_mix_mem_sep hTP hFTP ht0, choiState_opOfChoi]
      exact hmix_sep
  have hne_sep : {r : ℝ | 0 ≤ r ∧ ∃ F : OpMap A B,
      IsSepCPTP F ∧ IsSepCP (krausOp U + (r : ℂ) • F)}.Nonempty := ⟨t, ht0, hF_mem⟩
  have hne_glob : {r : ℝ | 0 ≤ r ∧ ∃ F : OpMap A B,
      IsCPTP F ∧ IsSepCP (krausOp U + (r : ℂ) • F)}.Nonempty := by
    obtain ⟨F, hF, hS⟩ := hF_mem
    exact ⟨t, ht0, F, hF.isCPTP, hS⟩
  have hsep_le : opSepRob (krausOp U) ≤ t :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, hF_mem⟩
  have hgl_le_sep : opGlobalRob (krausOp U) ≤ opSepRob (krausOp U) :=
    opGlobalRob_le_opSepRob hne_sep
  have ht_le_gl : t ≤ opGlobalRob (krausOp U) := by
    rw [← hgl_st]
    exact globalStateRob_le_opGlobalRob hTP hne_glob
  exact ⟨hst, le_antisymm (hgl_le_sep.trans hsep_le) ht_le_gl,
    le_antisymm hsep_le (ht_le_gl.trans hgl_le_sep)⟩

end Theorem5

/-! ### Qudit `SUM_d` gate for every dimension `d ≥ 1` -/

section QuditSUM

/-- The `d`-dimensional controlled-addition (`SUM_d`) gate `|a, b⟩ ↦ |a, b + a mod d⟩` on
`ZMod d × ZMod d`. At `d = 2` this is `CNOT`; at `d = 3` this is the qutrit `SUM` gate. -/
def quditSUM (d : ℕ) [NeZero d] : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + q.1 then 1 else 0

theorem quditSUM_mem_unitary (d : ℕ) [NeZero d] :
    quditSUM d ∈ Matrix.unitaryGroup (ZMod d × ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext p q
  simp only [quditSUM, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (p.1, p.2 + p.1)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ↓reduceIte, true_and, star_one, one_mul, ite_eq_right_iff, one_ne_zero,
        imp_false, not_and]
      intro h1 h2
      apply hpq
      ext
      · exact h1
      · have h2' : p.2 + p.1 = q.2 + p.1 := by rwa [← h1] at h2
        exact add_right_cancel h2'
  · intro r _ hr
    have hnot : ¬ (r.1 = p.1 ∧ r.2 = p.2 + p.1) := by
      rintro ⟨h1, h2⟩
      exact hr (Prod.ext h1 h2)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ _) h

private noncomputable def ωInt (d : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (d : ℂ))

private theorem ωInt_add (d : ℕ) (m n : ℤ) : ωInt d (m + n) = ωInt d m * ωInt d n := by
  simp only [ωInt, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem ωInt_zero (d : ℕ) : ωInt d 0 = 1 := by simp [ωInt]

private theorem ωInt_add_nat_mul (d : ℕ) [NeZero d] (m : ℤ) (q : ℕ) :
    ωInt d (m + (q : ℤ) * (d : ℤ)) = ωInt d m := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [ωInt_add]
  suffices h1 : ωInt d ((q : ℤ) * (d : ℤ)) = 1 by rw [h1, mul_one]
  simp only [ωInt]
  have harg : 2 * ↑Real.pi * Complex.I * ↑((q : ℤ) * (d : ℤ)) / (d : ℂ) =
      (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [harg]
  exact Complex.exp_nat_mul_two_pi_mul_I q

private theorem star_ωInt (d : ℕ) (m : ℤ) : star (ωInt d m) = ωInt d (-m) := by
  simp only [ωInt, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

private noncomputable def ωZ (d : ℕ) (x : ZMod d) : ℂ := ωInt d (x.val : ℤ)

private theorem ωZ_zero (d : ℕ) [NeZero d] : ωZ d 0 = 1 := by
  simp [ωZ, ωInt_zero]

private theorem ωZ_add (d : ℕ) [NeZero d] (x y : ZMod d) :
    ωZ d (x + y) = ωZ d x * ωZ d y := by
  simp only [ωZ, ZMod.val_add]
  have hdiv : (((x.val + y.val) % d : ℕ) : ℤ) + (((x.val + y.val) / d : ℕ) : ℤ) * (d : ℤ) =
      (x.val : ℤ) + (y.val : ℤ) := by
    have hnat : (x.val + y.val) % d + (x.val + y.val) / d * d = x.val + y.val := by
      rw [mul_comm]; exact Nat.mod_add_div (x.val + y.val) d
    exact_mod_cast hnat
  rw [← ωInt_add_nat_mul d (((x.val + y.val) % d : ℕ) : ℤ) ((x.val + y.val) / d), hdiv, ωInt_add]

private theorem ωZ_mul_eq_ωInt (d : ℕ) [NeZero d] (x y : ZMod d) :
    ωZ d (x * y) = ωInt d ((x.val : ℤ) * (y.val : ℤ)) := by
  simp only [ωZ, ZMod.val_mul]
  have hdiv : (((x.val * y.val) % d : ℕ) : ℤ) + (((x.val * y.val) / d : ℕ) : ℤ) * (d : ℤ) =
      (x.val : ℤ) * (y.val : ℤ) := by
    have hnat : (x.val * y.val) % d + (x.val * y.val) / d * d = x.val * y.val := by
      rw [mul_comm _ d]; exact Nat.mod_add_div (x.val * y.val) d
    exact_mod_cast hnat
  rw [← ωInt_add_nat_mul d (((x.val * y.val) % d : ℕ) : ℤ) ((x.val * y.val) / d), hdiv]

private theorem star_ωZ (d : ℕ) [NeZero d] (x : ZMod d) : star (ωZ d x) = ωZ d (-x) := by
  have h1 : ωZ d x * ωZ d (-x) = 1 := by rw [← ωZ_add, add_neg_cancel, ωZ_zero]
  have h2 : star (ωZ d x) * ωZ d x = 1 := by
    simp only [ωZ, star_ωInt, ← ωInt_add, neg_add_cancel, ωInt_zero]
  calc star (ωZ d x) = star (ωZ d x) * (ωZ d x * ωZ d (-x)) := by rw [h1, mul_one]
    _ = (star (ωZ d x) * ωZ d x) * ωZ d (-x) := by ring
    _ = ωZ d (-x) := by rw [h2, one_mul]

private theorem sum_ωZ_mul (d : ℕ) [NeZero d] (x : ZMod d) :
    ∑ k : ZMod d, ωZ d (x * k) = if x = 0 then (d : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [ωZ_zero, ZMod.card]
  · simp only [hx, ↓reduceIte]
    have hshift : ∑ k : ZMod d, ωZ d (x * k) = ωZ d x * ∑ k : ZMod d, ωZ d (x * k) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod d)) _ _ fun k => ?_
      change ωZ d (x * k) = ωZ d x * ωZ d (x * (k - 1))
      rw [← ωZ_add]
      congr 1; ring
    have hne1 : ωZ d x ≠ 1 := by
      intro h1
      rw [ωZ, ωInt, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      have hrat : (x.val : ℂ) = (n : ℂ) * (d : ℂ) := by
        have h' : (2 * ↑Real.pi * Complex.I) * ((x.val : ℂ) / (d : ℂ)) =
            (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by
          calc (2 * ↑Real.pi * Complex.I) * ((x.val : ℂ) / (d : ℂ))
              = 2 * ↑Real.pi * Complex.I * ↑x.val / ↑d := by ring
            _ = (n : ℂ) * (2 * ↑Real.pi * Complex.I) := hn
            _ = (2 * ↑Real.pi * Complex.I) * (n : ℂ) := by ring
        have hdiv := mul_left_cancel₀ h2pi h'
        exact (div_eq_iff hd_ne).1 hdiv
      have hint : (x.val : ℤ) = n * (d : ℤ) := by exact_mod_cast hrat
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).1 h0))
      have hx_lt : x.val < d := x.val_lt
      have hdn : n ≤ 0 ∨ 1 ≤ n := by omega
      rcases hdn with hle | hge
      · have : n * (d : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
        omega
      · have : (d : ℤ) ≤ n * (d : ℤ) := by nlinarith
        omega
    have hmul : (ωZ d x - 1) * ∑ k : ZMod d, ωZ d (x * k) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hne1)

/-- Discrete quadratic chirp `exp(π i a (a + d) / d)`: `d`-periodic for every `d ≥ 1` (both even
and odd) and satisfies the shift cocycle `chirp(b + r) * star(chirp(b)) = ω(b r) * chirp(r)`. -/
private noncomputable def chirpInt (d : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (a : ℂ) * ((a : ℂ) + (d : ℂ)) / (d : ℂ))

private theorem chirpInt_zero (d : ℕ) : chirpInt d 0 = 1 := by simp [chirpInt]

private theorem star_chirpInt_mul_self (d : ℕ) (a : ℤ) :
    star (chirpInt d a) * chirpInt d a = 1 := by
  simp only [chirpInt, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have hzero :
      (starRingEnd ℂ) (↑Real.pi * Complex.I * ↑a * (↑a + ↑d) / ↑d) +
        ↑Real.pi * Complex.I * ↑a * (↑a + ↑d) / ↑d = 0 := by
    simp only [map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, map_natCast]
    ring
  rw [hzero, Complex.exp_zero]

private theorem chirpInt_add_d (d : ℕ) [NeZero d] (a : ℤ) :
    chirpInt d (a + (d : ℤ)) = chirpInt d a := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  simp only [chirpInt]
  have harg :
      ↑Real.pi * Complex.I * ↑(a + (d : ℤ)) * (↑(a + (d : ℤ)) + ↑d) / ↑d =
      ↑Real.pi * Complex.I * ↑a * (↑a + ↑d) / ↑d +
        ((a + (d : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; field_simp; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem chirpInt_add_nat_mul (d : ℕ) [NeZero d] (a : ℤ) (q : ℕ) :
    chirpInt d (a + (q : ℤ) * (d : ℤ)) = chirpInt d a := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : a + ((q + 1 : ℕ) : ℤ) * (d : ℤ) = (a + (q : ℤ) * (d : ℤ)) + (d : ℤ) := by
      push_cast; ring
    rw [hstep, chirpInt_add_d, ih]

private theorem chirpInt_shift (d : ℕ) (b r : ℤ) :
    chirpInt d (b + r) * star (chirpInt d b) = ωInt d (b * r) * chirpInt d r := by
  simp only [chirpInt, ωInt, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_div₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_add, Int.cast_mul]
  ring

private noncomputable def chirpZ (d : ℕ) (x : ZMod d) : ℂ := chirpInt d (x.val : ℤ)

private theorem chirpZ_zero (d : ℕ) [NeZero d] : chirpZ d 0 = 1 := by
  simp [chirpZ, chirpInt_zero]

private theorem star_chirpZ_mul_self (d : ℕ) (x : ZMod d) :
    star (chirpZ d x) * chirpZ d x = 1 := star_chirpInt_mul_self d _

private theorem chirpZ_shift (d : ℕ) [NeZero d] (b r : ZMod d) :
    chirpZ d (b + r) * star (chirpZ d b) = ωZ d (b * r) * chirpZ d r := by
  have hmod : chirpZ d (b + r) = chirpInt d ((b.val : ℤ) + (r.val : ℤ)) := by
    simp only [chirpZ, ZMod.val_add]
    have hdiv : (((b.val + r.val) % d : ℕ) : ℤ) + (((b.val + r.val) / d : ℕ) : ℤ) * (d : ℤ) =
        (b.val : ℤ) + (r.val : ℤ) := by
      have hnat : (b.val + r.val) % d + (b.val + r.val) / d * d = b.val + r.val := by
        rw [mul_comm]; exact Nat.mod_add_div (b.val + r.val) d
      exact_mod_cast hnat
    rw [← chirpInt_add_nat_mul d (((b.val + r.val) % d : ℕ) : ℤ) ((b.val + r.val) / d), hdiv]
  rw [hmod, chirpZ, chirpInt_shift, ωZ_mul_eq_ωInt, chirpZ]

/-- Diagonal unitary factor `U_{A,k}` in the operator-Schmidt decomposition of `quditSUM d`. -/
private noncomputable def sumUA (d : ℕ) (k : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun a => star (chirpZ d a) * star (ωZ d (a * k))

/-- Circulant-chirp unitary factor `U_{B,k}` in the operator-Schmidt decomposition of `quditSUM d`.
-/
private noncomputable def sumUB (d : ℕ) (k : ZMod d) : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun b c =>
    ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (b - c) * ωZ d ((b - c) * k)

private theorem sumUA_mem_unitary (d : ℕ) [NeZero d] (k : ZMod d) :
    sumUA d k ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  simp only [sumUA, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext a
  simp only [Pi.star_apply, star_mul', star_star]
  have hc := star_chirpZ_mul_self d a
  have hω : star (ωZ d (a * k)) * ωZ d (a * k) = 1 := by
    rw [star_ωZ, ← ωZ_add, neg_add_cancel, ωZ_zero]
  calc chirpZ d a * ωZ d (a * k) * (star (chirpZ d a) * star (ωZ d (a * k)))
      = (star (chirpZ d a) * chirpZ d a) * (star (ωZ d (a * k)) * ωZ d (a * k)) := by ring
    _ = 1 := by rw [hc, hω, mul_one]

private theorem sumUA_trace_orth (d : ℕ) [NeZero d] (j k : ZMod d) :
    ((sumUA d j)ᴴ * sumUA d k).trace = if j = k then (Fintype.card (ZMod d) : ℂ) else 0 := by
  simp only [sumUA, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, ZMod.card]
  have hterm : ∀ a : ZMod d,
      star (star (chirpZ d a) * star (ωZ d (a * j))) *
        (star (chirpZ d a) * star (ωZ d (a * k))) =
      ωZ d ((j - k) * a) := by
    intro a
    simp only [star_mul', star_star]
    have hc := star_chirpZ_mul_self d a
    have hω : ωZ d (a * j) * star (ωZ d (a * k)) = ωZ d ((j - k) * a) := by
      rw [star_ωZ, ← ωZ_add]
      congr 1; ring
    calc chirpZ d a * ωZ d (a * j) * (star (chirpZ d a) * star (ωZ d (a * k)))
        = (star (chirpZ d a) * chirpZ d a) * (ωZ d (a * j) * star (ωZ d (a * k))) := by ring
      _ = ωZ d ((j - k) * a) := by rw [hc, one_mul, hω]
  simp_rw [Pi.star_apply, hterm, sum_ωZ_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hsub : j - k ≠ 0 := sub_ne_zero.2 hjk
    simp [hjk, hsub]

private theorem sumUB_mem_unitary (d : ℕ) [NeZero d] (k : ZMod d) :
    sumUB d k ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hsqd : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; simp
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext b c
  simp only [sumUB, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  have hreindex :
      ∑ x : ZMod d,
        star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (x - b) * ωZ d ((x - b) * k)) *
          (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (x - c) * ωZ d ((x - c) * k)) =
      (d : ℂ)⁻¹ * chirpZ d (b - c) * ωZ d ((b - c) * k) *
        ∑ y : ZMod d, ωZ d ((b - c) * y) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun x => ?_
    set y : ZMod d := x - b
    have hxc : x - c = y + (b - c) := by simp only [y]; ring
    have hinv : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ =
        (d : ℂ)⁻¹ := by
      rw [← mul_inv, hsqd]
    have hshift : chirpZ d (y + (b - c)) * star (chirpZ d y) =
        ωZ d (y * (b - c)) * chirpZ d (b - c) := chirpZ_shift d y (b - c)
    have hω : star (ωZ d (y * k)) * ωZ d ((y + (b - c)) * k) = ωZ d ((b - c) * k) := by
      rw [star_ωZ, ← ωZ_add]
      congr 1; ring
    simp only [Equiv.subRight_apply, hxc, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    calc ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (chirpZ d y) *
            (starRingEnd ℂ) (ωZ d (y * k)) *
          (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (y + (b - c)) *
            ωZ d ((y + (b - c)) * k))
        = (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
          (chirpZ d (y + (b - c)) * star (chirpZ d y)) *
          (star (ωZ d (y * k)) * ωZ d ((y + (b - c)) * k)) := by
            simp only [Complex.star_def]; ring
      _ = (d : ℂ)⁻¹ * (ωZ d (y * (b - c)) * chirpZ d (b - c)) * ωZ d ((b - c) * k) := by
            rw [hinv, hshift, hω]
      _ = (d : ℂ)⁻¹ * chirpZ d (b - c) * ωZ d ((b - c) * k) * ωZ d ((b - c) * y) := by
            rw [mul_comm y (b - c)]; ring
  rw [hreindex, sum_ωZ_mul]
  by_cases hbc : b = c
  · subst hbc
    simp only [sub_self, ↓reduceIte, chirpZ_zero, zero_mul, ωZ_zero, mul_one, inv_mul_cancel₀ hd_ne]
  · have hsub : b - c ≠ 0 := sub_ne_zero.2 hbc
    simp [hbc, hsub]

private theorem sumUB_trace_orth (d : ℕ) [NeZero d] (j k : ZMod d) :
    ((sumUB d j)ᴴ * sumUB d k).trace = if j = k then (Fintype.card (ZMod d) : ℂ) else 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hsqd : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; simp
  simp only [sumUB, Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply, ZMod.card]
  have hinner : ∀ b : ZMod d,
      ∑ x : ZMod d,
        star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (x - b) * ωZ d ((x - b) * j)) *
          (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (x - b) * ωZ d ((x - b) * k)) =
      if j = k then 1 else 0 := by
    intro b
    have hre :
        ∑ x : ZMod d,
          star (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (x - b) * ωZ d ((x - b) * j)) *
            (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (x - b) * ωZ d ((x - b) * k)) =
        (d : ℂ)⁻¹ * ∑ y : ZMod d, ωZ d ((k - j) * y) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun x => ?_
      set y : ZMod d := x - b
      have hinv : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ =
          (d : ℂ)⁻¹ := by rw [← mul_inv, hsqd]
      have hc := star_chirpZ_mul_self d y
      have hω : star (ωZ d (y * j)) * ωZ d (y * k) = ωZ d ((k - j) * y) := by
        rw [star_ωZ, ← ωZ_add]; congr 1; ring
      simp only [Equiv.subRight_apply, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
      calc ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ) (chirpZ d y) *
              (starRingEnd ℂ) (ωZ d (y * j)) *
            (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d y * ωZ d (y * k))
          = (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
            (star (chirpZ d y) * chirpZ d y) *
            (star (ωZ d (y * j)) * ωZ d (y * k)) := by simp only [Complex.star_def]; ring
        _ = (d : ℂ)⁻¹ * ωZ d ((k - j) * y) := by rw [hinv, hc, mul_one, hω]
    rw [hre, sum_ωZ_mul]
    by_cases hjk : j = k
    · subst hjk; simp [inv_mul_cancel₀ hd_ne]
    · have hsub : k - j ≠ 0 := sub_ne_zero.2 (Ne.symm hjk)
      simp [hjk, hsub]
  simp_rw [hinner]
  by_cases hjk : j = k
  · subst hjk; simp [ZMod.card]
  · simp [hjk]

private theorem quditSUM_schmidt_eq (d : ℕ) [NeZero d] :
    quditSUM d =
      ∑ k : ZMod d, (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) • (sumUA d k ⊗ₖ sumUB d k) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hsqd : ((Real.sqrt (d : ℝ) : ℝ) : ℂ) * ((Real.sqrt (d : ℝ) : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]; simp
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [quditSUM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
    sumUA, sumUB, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_inv]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [true_and, ↓reduceIte]
    have hfactor :
        ∑ k : ZMod d,
          ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
            (star (chirpZ d a₁) * star (ωZ d (a₁ * k)) *
              (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (b₁ - b₂) *
                ωZ d ((b₁ - b₂) * k))) =
        (d : ℂ)⁻¹ * (star (chirpZ d a₁) * chirpZ d (b₁ - b₂)) *
          ∑ k : ZMod d, ωZ d ((b₁ - b₂ - a₁) * k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinv : ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ =
          (d : ℂ)⁻¹ := by rw [← mul_inv, hsqd]
      have hω : star (ωZ d (a₁ * k)) * ωZ d ((b₁ - b₂) * k) =
          ωZ d ((b₁ - b₂ - a₁) * k) := by
        rw [star_ωZ, ← ωZ_add]; congr 1; ring
      calc ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ *
            (star (chirpZ d a₁) * star (ωZ d (a₁ * k)) *
              (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * chirpZ d (b₁ - b₂) *
                ωZ d ((b₁ - b₂) * k)))
          = (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) *
            (star (chirpZ d a₁) * chirpZ d (b₁ - b₂)) *
            (star (ωZ d (a₁ * k)) * ωZ d ((b₁ - b₂) * k)) := by ring
        _ = (d : ℂ)⁻¹ * (star (chirpZ d a₁) * chirpZ d (b₁ - b₂)) *
            ωZ d ((b₁ - b₂ - a₁) * k) := by rw [hinv, hω]
    rw [hfactor, sum_ωZ_mul]
    by_cases hb : b₁ = b₂ + a₁
    · subst hb
      simp only [↓reduceIte, add_sub_cancel_left, sub_self, star_chirpZ_mul_self, mul_one,
        inv_mul_cancel₀ hd_ne]
    · have hne : b₁ - b₂ - a₁ ≠ 0 := by
        intro h0
        apply hb
        linear_combination h0
      simp [hb, hne]
  · simp [ha]

/-- **Exact robustness of the `d`-dimensional `SUM_d` gate for every `d ≥ 1`**:
`R(ρ(SUM_d)) = R_g(SUM_d) = R_s(SUM_d) = d - 1`. In particular `CNOT` (`d = 2`) has robustness
`1` and qutrit `SUM_3` (`d = 3`) has robustness `2`. -/
theorem quditSUM_robustness_eq (d : ℕ) [NeZero d] :
    stateRob (choiState (krausOp (quditSUM d))) = (d : ℝ) - 1 ∧
      opGlobalRob (krausOp (quditSUM d)) = (d : ℝ) - 1 ∧
      opSepRob (krausOp (quditSUM d)) = (d : ℝ) - 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hmain := robustness_eq_of_unitary_schmidt (quditSUM_mem_unitary d)
    (s := fun _ : ZMod d => (Real.sqrt (d : ℝ))⁻¹)
    (fun _ => by positivity)
    (sumUA_mem_unitary d) (sumUA_trace_orth d)
    (sumUB_mem_unitary d) (sumUB_trace_orth d)
    (quditSUM_schmidt_eq d)
  have hval : (∑ _k : ZMod d, (Real.sqrt (d : ℝ))⁻¹) ^ 2 - 1 = (d : ℝ) - 1 := by
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
    rw [mul_pow, inv_pow, hsq]
    field_simp
  rw [hval] at hmain
  exact hmain

end QuditSUM

/-! ### Pauli-diagonal two-qubit gates and `SWAP` -/

section PauliDiagonalTwoQubit

/-- The four single-qubit Pauli matrices `I, X, Y, Z`. -/
def pauli2 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

theorem pauli2_mem_unitary (μ : Fin 4) : pauli2 μ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli2, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

theorem pauli2_trace_orth (μ ν : Fin 4) :
    ((pauli2 μ)ᴴ * pauli2 ν).trace = if μ = ν then (Fintype.card (Fin 2) : ℂ) else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pauli2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply] <;> ring

/-- **Exact robustness of every Pauli-diagonal two-qubit unitary**
`U = ∑_{μ : Fin 4} c_μ (σ_μ ⊗ σ_μ)` (covering `CNOT`, `CZ`, `SWAP`, `√SWAP`, `iSWAP`, and all
Cartan canonical gates `exp(i(α X⊗X + β Y⊗Y + γ Z⊗Z))`):
`R(ρ(U)) = R_g(U) = R_s(U) = (∑ μ, ‖c μ‖)² - 1`. -/
theorem pauliDiag2_robustness_eq {c : Fin 4 → ℂ}
    (hU : (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)) ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    let U := ∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)
    stateRob (choiState (krausOp U)) = (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 ∧
      opGlobalRob (krausOp U) = (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 ∧
      opSepRob (krausOp U) = (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 := by
  let ph : Fin 4 → ℂ := fun μ => if c μ = 0 then 1 else c μ / (‖c μ‖ : ℂ)
  have hph_unit : ∀ μ, star (ph μ) * ph μ = 1 := by
    intro μ
    by_cases h0 : c μ = 0
    · simp [ph, h0]
    · have hne : (‖c μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h0).ne'
      simp only [ph, h0, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal,
        div_mul_div_comm, Complex.conj_mul']
      field_simp
  have hph_mul : ∀ μ, (‖c μ‖ : ℂ) * ph μ = c μ := by
    intro μ
    by_cases h0 : c μ = 0
    · simp [ph, h0]
    · have hne : (‖c μ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h0).ne'
      simp only [ph, h0, ↓reduceIte]
      field_simp
  let UA : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun μ => ph μ • pauli2 μ
  have hUA_u : ∀ μ, UA μ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro μ
    have hP : (pauli2 μ)ᴴ * pauli2 μ = 1 := Matrix.mem_unitaryGroup_iff'.mp (pauli2_mem_unitary μ)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_comm (ph μ), hph_unit μ, one_smul, hP]
  have hUA_orth : ∀ μ ν, ((UA μ)ᴴ * UA ν).trace =
      if μ = ν then (Fintype.card (Fin 2) : ℂ) else 0 := by
    intro μ ν
    simp only [UA, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
      pauli2_trace_orth μ ν, smul_eq_mul]
    by_cases h : μ = ν
    · subst h
      simp only [↓reduceIte]
      calc ph μ * (star (ph μ) * (Fintype.card (Fin 2) : ℂ))
          = (star (ph μ) * ph μ) * (Fintype.card (Fin 2) : ℂ) := by ring
        _ = (Fintype.card (Fin 2) : ℂ) := by rw [hph_unit μ, one_mul]
    · simp [h]
  have hdecomp : ∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ) =
      ∑ μ : Fin 4, (‖c μ‖ : ℂ) • (UA μ ⊗ₖ pauli2 μ) := by
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [UA, Matrix.smul_kronecker, smul_smul, hph_mul μ]
  exact robustness_eq_of_unitary_schmidt hU (fun μ => norm_nonneg _)
    hUA_u hUA_orth pauli2_mem_unitary pauli2_trace_orth hdecomp

/-- Exact robustness for any two-qubit gate locally unitarily equivalent to a Pauli-diagonal
unitary `∑_μ c_μ (σ_μ ⊗ σ_μ)`. -/
theorem pauliDiag2_localUnitary_robustness_eq {c : Fin 4 → ℂ}
    {LA LB RA RB : Matrix (Fin 2) (Fin 2) ℂ}
    (hLA : LA ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hLB : LB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hRA : RA ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hRB : RB ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)) ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    let U := (LA ⊗ₖ LB) * (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ)) * (RA ⊗ₖ RB)
    stateRob (choiState (krausOp U)) = (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 ∧
      opGlobalRob (krausOp U) = (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 ∧
      opSepRob (krausOp U) = (∑ μ : Fin 4, ‖c μ‖) ^ 2 - 1 := by
  have heq := localUnitary_equiv_robustness hLA hLB hRA hRB
    (∑ μ : Fin 4, c μ • (pauli2 μ ⊗ₖ pauli2 μ))
  have hmain := pauliDiag2_robustness_eq hU
  exact ⟨heq.1.trans hmain.1, heq.2.1.trans hmain.2.1, heq.2.2.trans hmain.2.2⟩

/-- The two-qubit `SWAP` gate `|a, b⟩ ↦ |b, a⟩`. -/
def swap2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem swap2_eq_pauliDiag :
    swap2 = ∑ μ : Fin 4, (((1 / 2 : ℝ) : ℂ)) • (pauli2 μ ⊗ₖ pauli2 μ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [swap2, pauli2, Fin.sum_univ_four] <;> ring

theorem swap2_mem_unitary : swap2 ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [swap2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, conjTranspose_apply]

/-- **Exact robustness of the two-qubit `SWAP` gate**:
`R(ρ(SWAP)) = R_g(SWAP) = R_s(SWAP) = 3`. -/
theorem swap2_robustness_eq :
    stateRob (choiState (krausOp swap2)) = 3 ∧
      opGlobalRob (krausOp swap2) = 3 ∧
      opSepRob (krausOp swap2) = 3 := by
  have hU : (∑ μ : Fin 4, (((1 / 2 : ℝ) : ℂ)) • (pauli2 μ ⊗ₖ pauli2 μ)) ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [← swap2_eq_pauliDiag]
    exact swap2_mem_unitary
  have hmain := pauliDiag2_robustness_eq hU
  rw [← swap2_eq_pauliDiag] at hmain
  have hval : (∑ _μ : Fin 4, ‖((1 / 2 : ℝ) : ℂ)‖) ^ 2 - 1 = 3 := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Fin.sum_univ_four]
    norm_num
  rw [hval] at hmain
  exact hmain

end PauliDiagonalTwoQubit

end HarrowNielsen
