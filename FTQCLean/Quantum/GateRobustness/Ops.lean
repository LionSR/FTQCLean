/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.GateRobustness.VidalTarrach

/-!
# Harrow–Nielsen Theorems 1–3, operational gate robustness, and qubit-controlled unitaries

Harrow and Nielsen, *Robustness of quantum gates in the presence of noise*
(arXiv:quant-ph/0301108, Phys. Rev. A 68, 012308 (2003)), define the global robustness `R_g(E)`
and separable robustness `R_s(E)` directly on bipartite quantum operations `E, F` on `A × B`:
`R_g(E)` minimizes `t ≥ 0` such that `E + t F` is separable over all trace-preserving CP
operations `F`, and `R_s(E)` minimizes over all separable trace-preserving CP operations `F`.

This file proves:

1. **Harrow–Nielsen Theorems 1, 2, 3 and eq. (51)** for arbitrary finite nonempty systems `A, B`:
   * `HarrowNielsen.isCP_iff_choiState_posSemidef` (Theorem 1 / Choi's theorem):
     `E` has a Kraus representation iff its Choi state `ρ(E)` is positive semidefinite.
   * `HarrowNielsen.isCPTP_iff_isChoiTP` (Theorem 2):
     `E` is CPTP iff `ρ(E) ⪰ 0` and `tr_{AB} ρ(E) = I_{R_A R_B} / (|A| |B|)`.
   * `HarrowNielsen.isSepCPTP_iff_mem_sep_and_refMarg` (Theorem 3):
     `E` is separable CPTP iff `ρ(E)` is separable across `R_A A : B R_B` and
     `tr_{AB} ρ(E) = I_{R_A R_B} / (|A| |B|)`.
   * `HarrowNielsen.isSepCP_add_smul_iff_mix_mem_sep` (eq. (51)):
     for CPTP `E, F` and `t ≥ 0`, `E + t F` is separable iff `(ρ(E) + t ρ(F)) / (1 + t)` is
     separable across `R_A A : B R_B`.
   * `HarrowNielsen.stateRob_le_opSepRob` and `HarrowNielsen.stateRob_le_opGlobalRob_unitary`
     (eqs. (73) and (74) directly on operational `R_s` and `R_g`).

2. **Operational strict separation for `GateRobustness.gateU`**:
   `HarrowNielsen.opStateRob_exact_lt_opGlobalRob_eq_opSepRob` proves
   `R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)` directly for the operational definitions `opGlobalRob`
   and `opSepRob`, removing the need to take HN's Theorems 1–3 as definitions.

3. **General qubit-controlled unitary family** `cGate V = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on
   `ℂ² ⊗ ℂ^d` for any unitary `V : Matrix B B ℂ`:
   * `HarrowNielsen.stateRob_choiState_cGate`:
     `R(ρ(cGate V)) = √(1 - (‖tr V‖ / |B|)²)`;
   * `HarrowNielsen.opSepRob_cGate_le_one`: `R_s(cGate V) ≤ 1` via an explicit four-phase
     product Kraus decomposition;
   * `HarrowNielsen.cGate_robustness_eq_one_of_trace_zero`: whenever `tr V = 0`,
     `R(ρ(cGate V)) = R_g(cGate V) = R_s(cGate V) = 1`.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

/-! ### Bipartite quantum operations and Choi states -/

/-- A complex-linear superoperator on a bipartite system `A × B`. -/
abbrev OpMap (A B : Type*) := Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ

/-- Single-Kraus conjugation `X ↦ K * X * Kᴴ` as a complex-linear map. -/
def krausOp {A B : Type*} [Fintype A] [Fintype B] (K : Matrix (A × B) (A × B) ℂ) : OpMap A B where
  toFun X := K * X * Kᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp] theorem krausOp_apply {A B : Type*} [Fintype A] [Fintype B]
    (K X : Matrix (A × B) (A × B) ℂ) :
    krausOp K X = K * X * Kᴴ := rfl

/-- Complete positivity in Kraus form: `E X = ∑ r, K r * X * (K r)ᴴ`. -/
def IsCP {A B : Type*} [Fintype A] [Fintype B] (E : OpMap A B) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Matrix (A × B) (A × B) ℂ), ∀ X, E X = ∑ r, K r * X * (K r)ᴴ

/-- Separable complete positivity (Harrow–Nielsen, §II): `E` admits product Kraus operators
`K_A r ⊗ K_B r`. -/
def IsSepCP {A B : Type*} [Fintype A] [Fintype B] (E : OpMap A B) : Prop :=
  ∃ (m : ℕ) (KA : Fin m → Matrix A A ℂ) (KB : Fin m → Matrix B B ℂ),
    ∀ X, E X = ∑ r, (KA r ⊗ₖ KB r) * X * (KA r ⊗ₖ KB r)ᴴ

/-- Trace preservation: `tr (E X) = tr X` for all `X`. -/
def IsTP {A B : Type*} [Fintype A] [Fintype B] (E : OpMap A B) : Prop :=
  ∀ X, (E X).trace = X.trace

/-- Trace-preserving completely positive operation (quantum channel). -/
def IsCPTP {A B : Type*} [Fintype A] [Fintype B] (E : OpMap A B) : Prop :=
  IsCP E ∧ IsTP E

/-- Separable trace-preserving quantum operation. -/
def IsSepCPTP {A B : Type*} [Fintype A] [Fintype B] (E : OpMap A B) : Prop :=
  IsSepCP E ∧ IsTP E

theorem IsSepCP.isCP {A B : Type*} [Fintype A] [Fintype B] {E : OpMap A B} (h : IsSepCP E) :
    IsCP E := by
  rcases h with ⟨m, KA, KB, hE⟩
  exact ⟨m, fun r => KA r ⊗ₖ KB r, hE⟩

theorem IsSepCPTP.isCPTP {A B : Type*} [Fintype A] [Fintype B] {E : OpMap A B} (h : IsSepCPTP E) :
    IsCPTP E :=
  ⟨h.1.isCP, h.2⟩

theorem isCP_krausOp {A B : Type*} [Fintype A] [Fintype B] (K : Matrix (A × B) (A × B) ℂ) :
    IsCP (krausOp K) :=
  ⟨1, fun _ => K, fun X => by simp⟩

theorem isTP_krausOp_of_unitary {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    IsTP (krausOp U) := by
  intro X
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [krausOp_apply, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

theorem isCPTP_krausOp_of_unitary {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    IsCPTP (krausOp U) :=
  ⟨isCP_krausOp U, isTP_krausOp_of_unitary hU⟩

section Choi

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The Choi matrix `ρ(E) = (I_{R_A} ⊗ E_{AB} ⊗ I_{R_B})(|α⟩⟨α| ⊗ |β⟩⟨β|)` (Harrow–Nielsen,
eq. (5)) indexed on `(R_A × A) × (R_B × B)` with `((rA, a), (rB, b))`. -/
noncomputable def choiState (E : OpMap A B) :
    Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ :=
  Matrix.of fun p q =>
    ((Fintype.card A * Fintype.card B : ℂ)⁻¹) *
      E (Matrix.single (p.1.1, p.2.1) (q.1.1, q.2.1) 1) (p.1.2, p.2.2) (q.1.2, q.2.2)

/-- Inverse of `choiState`: the linear map on `Matrix (A × B) (A × B) ℂ` reconstructed from a
matrix `σ` on `(R_A × A) × (R_B × B)`. -/
def opOfChoi (σ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) : OpMap A B where
  toFun X := Matrix.of fun ab ab' =>
    (Fintype.card A * Fintype.card B : ℂ) *
      ∑ r : A × B, ∑ r' : A × B,
        σ ((r.1, ab.1), (r.2, ab.2)) ((r'.1, ab'.1), (r'.2, ab'.2)) * X r r'
  map_add' X Y := by
    ext ab ab'
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    ext ab ab'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

/-- Reference marginal `tr_{AB} σ` on `R_A × R_B`. -/
def refMarg (σ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun r r' => ∑ a : A, ∑ b : B, σ ((r.1, a), (r.2, b)) ((r'.1, a), (r'.2, b))

omit [DecidableEq A] [DecidableEq B] in
theorem trace_refMarg (σ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) :
    (refMarg σ).trace = σ.trace := by
  simp only [refMarg, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem choiState_add (E F : OpMap A B) :
    choiState (E + F) = choiState E + choiState F := by
  ext p q
  simp [choiState, mul_add]

theorem choiState_smul (c : ℂ) (E : OpMap A B) :
    choiState (c • E) = c • choiState E := by
  ext p q
  simp only [choiState, Matrix.of_apply, Matrix.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem choiState_real_smul (c : ℝ) (E : OpMap A B) :
    choiState ((c : ℂ) • E) = c • choiState E := by
  rw [choiState_smul]
  ext p q
  simp [Complex.real_smul]

theorem choiState_sum {ι : Type*} (s : Finset ι) (f : ι → OpMap A B) :
    choiState (∑ i ∈ s, f i) = ∑ i ∈ s, choiState (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext p q; simp [choiState]
  | insert a s ha ih => rw [Finset.sum_insert ha, choiState_add, ih, Finset.sum_insert ha]

theorem matrix_eq_sum_single {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    X = ∑ i : n, ∑ j : n, X i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have h1 : ∀ i : n, (∑ j : n, if i = a ∧ j = b then X i j else 0) =
      if i = a then X i b else 0 := by
    intro i
    by_cases hia : i = a
    · subst hia
      simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp [hia]
  simp_rw [h1]
  simp

theorem opOfChoi_choiState [Nonempty A] [Nonempty B] (E : OpMap A B) :
    opOfChoi (choiState E) = E := by
  have hd : (Fintype.card A * Fintype.card B : ℂ) ≠ 0 := by
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact mul_ne_zero hA hB
  ext X ab ab'
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, opOfChoi, choiState, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  calc (Fintype.card A * Fintype.card B : ℂ) *
        ((Fintype.card A * Fintype.card B : ℂ)⁻¹ *
          E (Matrix.single (r.1, r.2) (r'.1, r'.2) 1) (ab.1, ab.2) (ab'.1, ab'.2) * X r r')
      = ((Fintype.card A * Fintype.card B : ℂ) * (Fintype.card A * Fintype.card B : ℂ)⁻¹) *
        (X r r' * E (Matrix.single r r' 1) ab ab') := by ring
    _ = X r r' * E (Matrix.single r r' 1) ab ab' := by rw [mul_inv_cancel₀ hd, one_mul]

theorem choiState_opOfChoi [Nonempty A] [Nonempty B]
    (σ : Matrix ((A × A) × (B × B)) ((A × A) × (B × B)) ℂ) :
    choiState (opOfChoi σ) = σ := by
  have hd : (Fintype.card A * Fintype.card B : ℂ) ≠ 0 := by
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact mul_ne_zero hA hB
  ext p q
  simp only [choiState, opOfChoi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.single_apply, mul_ite, mul_one, mul_zero]
  have hsum : ∑ r : A × B, ∑ r' : A × B,
      (if (p.1.1, p.2.1) = r ∧ (q.1.1, q.2.1) = r' then
        σ ((r.1, p.1.2), (r.2, p.2.2)) ((r'.1, q.1.2), (r'.2, q.2.2)) else 0) =
      σ p q := by
    have h1 : ∀ r : A × B,
        (∑ r' : A × B, if (p.1.1, p.2.1) = r ∧ (q.1.1, q.2.1) = r' then
          σ ((r.1, p.1.2), (r.2, p.2.2)) ((r'.1, q.1.2), (r'.2, q.2.2)) else 0) =
        if (p.1.1, p.2.1) = r then
          σ ((r.1, p.1.2), (r.2, p.2.2)) q else 0 := by
      intro r
      by_cases hr : (p.1.1, p.2.1) = r
      · subst hr
        simp only [true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
      · simp [hr]
    simp_rw [h1]
    simp
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]

theorem choiState_injective [Nonempty A] [Nonempty B] :
    Function.Injective (choiState (A := A) (B := B)) := by
  intro E F h
  rw [← opOfChoi_choiState E, ← opOfChoi_choiState F, h]

/-- Vectorization `vec K ((rA, a), (rB, b)) = K (a, b) (rA, rB)` of an operator on `A × B`. -/
def opVec (K : Matrix (A × B) (A × B) ℂ) : (A × A) × (B × B) → ℂ :=
  fun p => K (p.1.2, p.2.2) (p.1.1, p.2.1)

/-- Vectorization `vec1 M (r, x) = M x r` of a single-system operator. -/
def opVec1 {X : Type*} (M : Matrix X X ℂ) : X × X → ℂ := fun p => M p.2 p.1

theorem choiState_krausOp (K : Matrix (A × B) (A × B) ℂ) :
    choiState (krausOp K) =
      ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • pureProj (opVec K) := by
  ext p q
  simp only [choiState, krausOp_apply, Matrix.of_apply, Matrix.smul_apply, pureProj,
    vecMulVec_apply, opVec, Pi.star_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.single_apply, conjTranspose_apply, mul_ite, mul_one,
    mul_zero]
  have h1 : ∀ r : A × B,
      (∑ x : A × B,
        (if (p.1.1, p.2.1) = x ∧ (q.1.1, q.2.1) = r then K (p.1.2, p.2.2) x else 0)) *
        star (K (q.1.2, q.2.2) r) =
      if (q.1.1, q.2.1) = r then
        K (p.1.2, p.2.2) (p.1.1, p.2.1) * star (K (q.1.2, q.2.2) r)
      else 0 := by
    intro r
    by_cases hr : (q.1.1, q.2.1) = r
    · subst hr
      simp only [and_true, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
    · simp [hr]
  simp_rw [h1]
  simp

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem opVec_kronecker (KA : Matrix A A ℂ) (KB : Matrix B B ℂ) :
    opVec (KA ⊗ₖ KB) = kronVec (opVec1 KA) (opVec1 KB) := by
  ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
  rfl

theorem choiState_krausOp_kronecker (KA : Matrix A A ℂ) (KB : Matrix B B ℂ) :
    choiState (krausOp (KA ⊗ₖ KB)) =
      ((Fintype.card A * Fintype.card B : ℂ)⁻¹) •
        (pureProj (opVec1 KA) ⊗ₖ pureProj (opVec1 KB)) := by
  rw [choiState_krausOp, opVec_kronecker, pureProj_kronVec]

/-! ### Harrow–Nielsen Theorems 1, 2, 3 and eq. (51) -/

/-- **Harrow–Nielsen Theorem 1 (Choi's theorem)**: a linear map `E` on `Matrix (A × B) (A × B) ℂ`
is completely positive (has a Kraus representation) iff its Choi matrix `choiState E` is positive
semidefinite. -/
theorem isCP_iff_choiState_posSemidef [Nonempty A] [Nonempty B] (E : OpMap A B) :
    IsCP E ↔ (choiState E).PosSemidef := by
  have hd_pos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    have hA : 0 < Fintype.card A := Fintype.card_pos
    have hB : 0 < Fintype.card B := Fintype.card_pos
    positivity
  constructor
  · rintro ⟨m, K, hE⟩
    have hE_eq : E = ∑ r : Fin m, krausOp (K r) := by
      ext X ab ab'
      simp [hE X, Matrix.sum_apply]
    have hchoi : choiState E =
        ((Fintype.card A * Fintype.card B : ℝ)⁻¹ : ℝ) •
          ∑ r : Fin m, pureProj (opVec (K r)) := by
      rw [hE_eq, choiState_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [choiState_krausOp]
      ext p q
      simp [Complex.real_smul]
    rw [hchoi]
    exact (Matrix.posSemidef_sum _ fun r _ => pureProj_posSemidef (opVec (K r))).smul
      (inv_nonneg.2 hd_pos.le)
  · intro hpos
    obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hpos
    set c : ℝ := Real.sqrt ((Fintype.card A : ℝ) * (Fintype.card B : ℝ))
    let K : Fin m → Matrix (A × B) (A × B) ℂ := fun r =>
      Matrix.of fun ab ab' => (c : ℂ) * v r ((ab'.1, ab.1), (ab'.2, ab.2))
    refine ⟨m, K, fun X => ?_⟩
    suffices hE_eq : E = ∑ r : Fin m, krausOp (K r) by
      rw [hE_eq]
      simp [LinearMap.sum_apply]
    apply choiState_injective
    rw [choiState_sum, hv]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [choiState_krausOp]
    ext p q
    simp only [Matrix.smul_apply, pureProj, vecMulVec_apply, opVec, K, Matrix.of_apply,
      Pi.star_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hcsq : (c : ℂ) * (c : ℂ) = (Fintype.card A * Fintype.card B : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]
      push_cast; ring
    have hd_ne : (Fintype.card A * Fintype.card B : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    calc v r p * (starRingEnd ℂ) (v r q)
        = ((Fintype.card A * Fintype.card B : ℂ)⁻¹ * (Fintype.card A * Fintype.card B : ℂ)) *
            (v r p * (starRingEnd ℂ) (v r q)) := by rw [inv_mul_cancel₀ hd_ne, one_mul]
      _ = (Fintype.card A * Fintype.card B : ℂ)⁻¹ *
            ((c : ℂ) * v r p * ((c : ℂ) * (starRingEnd ℂ) (v r q))) := by
          rw [← hcsq]; ring

private theorem trace_single_one {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with hx
    · exact absurd (hx.1.trans hx.2.symm) h
    · rfl

/-- Trace preservation is equivalent to `refMarg (choiState E) = (|A| |B|)⁻¹ • 1`. -/
theorem isTP_iff_refMarg_eq [Nonempty A] [Nonempty B] (E : OpMap A B) :
    IsTP E ↔ refMarg (choiState E) = ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 := by
  have hd_ne : (Fintype.card A * Fintype.card B : ℂ) ≠ 0 := by
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact mul_ne_zero hA hB
  have hmarg : ∀ r r' : A × B,
      refMarg (choiState E) r r' =
        ((Fintype.card A * Fintype.card B : ℂ)⁻¹) * (E (Matrix.single r r' 1)).trace := by
    intro r r'
    simp only [refMarg, choiState, Matrix.of_apply, Matrix.trace, Matrix.diag,
      Fintype.sum_prod_type, Finset.mul_sum]
  constructor
  · intro hTP
    ext r r'
    rw [hmarg, hTP, trace_single_one]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  · intro hM X
    rw [matrix_eq_sum_single X, map_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [map_smul, trace_smul, trace_smul]
    congr 1
    have hrr := congrFun (congrFun hM r) r'
    rw [hmarg] at hrr
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hrr
    have htr : (E (Matrix.single r r' 1)).trace = if r = r' then 1 else 0 := by
      have hmul := congrArg (fun z : ℂ => (Fintype.card A * Fintype.card B : ℂ) * z) hrr
      simp only [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul] at hmul
      exact hmul
    rw [htr, trace_single_one]

/-- **Harrow–Nielsen Theorem 2**: a linear map `E` is CPTP iff `choiState E` is positive
semidefinite and its reference marginal is `(|A| |B|)⁻¹ • 1`. -/
theorem isCPTP_iff_isChoiTP [Nonempty A] [Nonempty B] (E : OpMap A B) :
    IsCPTP E ↔
      (choiState E).PosSemidef ∧
        refMarg (choiState E) = ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 :=
  and_congr (isCP_iff_choiState_posSemidef E) (isTP_iff_refMarg_eq E)

theorem trace_choiState_eq_one_of_isTP [Nonempty A] [Nonempty B] {E : OpMap A B} (hE : IsTP E) :
    (choiState E).trace = 1 := by
  have hd_ne : (Fintype.card A * Fintype.card B : ℂ) ≠ 0 := by
    have hA : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have hB : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    exact mul_ne_zero hA hB
  rw [← trace_refMarg, (isTP_iff_refMarg_eq E).1 hE, trace_smul, Matrix.trace_one, smul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, inv_mul_cancel₀ hd_ne]

/-- Characterization of separable CP operations with positive real Choi trace `c > 0`:
`IsSepCP E` iff `(c⁻¹ : ℝ) • choiState E ∈ VidalTarrach.Sep (A × A) (B × B)`. -/
theorem isSepCP_iff_scale_mem_sep [Nonempty A] [Nonempty B] {E : OpMap A B} {c : ℝ} (hc : 0 < c)
    (htr : (choiState E).trace = (c : ℂ)) :
    IsSepCP E ↔ (c⁻¹ : ℝ) • choiState E ∈ VidalTarrach.Sep (A × A) (B × B) := by
  have hd_pos : (0 : ℝ) < (Fintype.card A : ℝ) * (Fintype.card B : ℝ) := by
    have hA : 0 < Fintype.card A := Fintype.card_pos
    have hB : 0 < Fintype.card B := Fintype.card_pos
    positivity
  set D : ℝ := (Fintype.card A : ℝ) * (Fintype.card B : ℝ)
  constructor
  · rintro ⟨m, KA, KB, hE⟩
    have hE_eq : E = ∑ r : Fin m, krausOp (KA r ⊗ₖ KB r) := by
      ext X ab ab'
      simp [hE X, Matrix.sum_apply]
    have hchoi : choiState E =
        ∑ r : Fin m, (D⁻¹ : ℝ) • (pureProj (opVec1 (KA r)) ⊗ₖ pureProj (opVec1 (KB r))) := by
      rw [hE_eq, choiState_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [choiState_krausOp_kronecker]
      ext p q
      simp [D, Complex.real_smul]
    -- Weights `w r = (‖opVec1 (KA r)‖² * ‖opVec1 (KB r)‖²) / (D * c)`.
    let nA : Fin m → ℝ := fun r => (star (opVec1 (KA r)) ⬝ᵥ opVec1 (KA r)).re
    let nB : Fin m → ℝ := fun r => (star (opVec1 (KB r)) ⬝ᵥ opVec1 (KB r)).re
    have hnA0 : ∀ r, 0 ≤ nA r := fun r => star_dot_self_nonneg _
    have hnB0 : ∀ r, 0 ≤ nB r := fun r => star_dot_self_nonneg _
    have hnA_eq : ∀ r, star (opVec1 (KA r)) ⬝ᵥ opVec1 (KA r) = (nA r : ℂ) := fun r => by
      have him : (star (opVec1 (KA r)) ⬝ᵥ opVec1 (KA r)).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
      exact Complex.ext rfl (by simp [him])
    have hnB_eq : ∀ r, star (opVec1 (KB r)) ⬝ᵥ opVec1 (KB r) = (nB r : ℂ) := fun r => by
      have him : (star (opVec1 (KB r)) ⬝ᵥ opVec1 (KB r)).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
      exact Complex.ext rfl (by simp [him])
    let w : Fin m → ℝ := fun r => (nA r * nB r) / (D * c)
    let Spos : Finset (Fin m) := Finset.univ.filter fun r => 0 < nA r * nB r
    have hsum_w : ∑ r ∈ Spos, w r = 1 := by
      have htr_eq : ∑ r : Fin m, D⁻¹ * (nA r * nB r) = c := by
        have h1 := congrArg Complex.re htr
        rw [hchoi, trace_sum, Complex.re_sum, Complex.ofReal_re] at h1
        rw [← h1]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [trace_smul, Matrix.trace_kronecker, trace_pureProj, trace_pureProj, hnA_eq r, hnB_eq r,
          ← Complex.ofReal_mul, Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hsub : ∑ r ∈ Spos, w r = ∑ r : Fin m, w r := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
        have hle : nA r * nB r ≤ 0 := not_lt.1 (by simpa [Spos] using hr)
        have h0 : nA r * nB r = 0 := le_antisymm hle (mul_nonneg (hnA0 r) (hnB0 r))
        simp [w, h0]
      rw [hsub]
      calc ∑ r : Fin m, (nA r * nB r) / (D * c)
          = (∑ r : Fin m, D⁻¹ * (nA r * nB r)) / c := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun r _ => by field_simp
        _ = c / c := by rw [htr_eq]
        _ = 1 := div_self hc.ne'
    have hdecomp : (c⁻¹ : ℝ) • choiState E =
        ∑ r ∈ Spos, w r •
          ((((nA r)⁻¹ : ℝ) • pureProj (opVec1 (KA r))) ⊗ₖ
            (((nB r)⁻¹ : ℝ) • pureProj (opVec1 (KB r)))) := by
      rw [hchoi, Finset.smul_sum]
      have hzero : ∀ r : Fin m, r ∉ Spos →
          (c⁻¹ : ℝ) • ((D⁻¹ : ℝ) • (pureProj (opVec1 (KA r)) ⊗ₖ pureProj (opVec1 (KB r)))) = 0 := by
        intro r hr
        have hle : nA r * nB r ≤ 0 := not_lt.1 (by simpa [Spos] using hr)
        have h0 : nA r * nB r = 0 := le_antisymm hle (mul_nonneg (hnA0 r) (hnB0 r))
        rcases mul_eq_zero.1 h0 with hA0 | hB0
        · have hv0 : opVec1 (KA r) = 0 := by
            ext x
            simp only [nA] at hA0
            rw [Matrix.dotProduct_star_self_re] at hA0
            have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1
              hA0 x (Finset.mem_univ x)
            exact norm_eq_zero.1 (sq_eq_zero_iff.1 hx)
          simp [hv0, pureProj]
        · have hv0 : opVec1 (KB r) = 0 := by
            ext y
            simp only [nB] at hB0
            rw [Matrix.dotProduct_star_self_re] at hB0
            have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1
              hB0 y (Finset.mem_univ y)
            exact norm_eq_zero.1 (sq_eq_zero_iff.1 hy)
          simp [hv0, pureProj]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) (fun r _ hr => hzero r hr)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hpos_prod : 0 < nA r * nB r := (Finset.mem_filter.1 hr).2
      have hA_ne : nA r ≠ 0 := fun h => by simp [h] at hpos_prod
      have hB_ne : nB r ≠ 0 := fun h => by simp [h] at hpos_prod
      ext p q
      simp only [Matrix.smul_apply, kroneckerMap_apply, Complex.real_smul, w]
      push_cast
      have hcoef : c⁻¹ * D⁻¹ = (nA r * nB r) / (D * c) * ((nA r)⁻¹ * (nB r)⁻¹) := by
        field_simp
      have hcoefC : ((c⁻¹ * D⁻¹ : ℝ) : ℂ) =
          (((nA r * nB r) / (D * c) * ((nA r)⁻¹ * (nB r)⁻¹) : ℝ) : ℂ) :=
        congrArg Complex.ofReal hcoef
      push_cast at hcoefC
      calc (c : ℂ)⁻¹ * ((D : ℂ)⁻¹ * (pureProj (opVec1 (KA r)) p.1 q.1 *
              pureProj (opVec1 (KB r)) p.2 q.2))
          = ((c : ℂ)⁻¹ * (D : ℂ)⁻¹) *
            (pureProj (opVec1 (KA r)) p.1 q.1 * pureProj (opVec1 (KB r)) p.2 q.2) := by ring
        _ = _ := by rw [hcoefC]; ring
    rw [hdecomp]
    refine (convex_convexHull ℝ _).sum_mem
      (fun r _ => div_nonneg (mul_nonneg (hnA0 r) (hnB0 r)) (mul_nonneg hd_pos.le hc.le))
      hsum_w fun r hr => ?_
    have hpos_prod : 0 < nA r * nB r := (Finset.mem_filter.1 hr).2
    have hA_pos : 0 < nA r := lt_of_le_of_ne (hnA0 r) (fun h => by simp [← h] at hpos_prod)
    have hB_pos : 0 < nB r := lt_of_le_of_ne (hnB0 r) (fun h => by simp [← h] at hpos_prod)
    refine subset_convexHull ℝ _ ⟨((nA r)⁻¹ : ℝ) • pureProj (opVec1 (KA r)),
      ((nB r)⁻¹ : ℝ) • pureProj (opVec1 (KB r)), ?_, ?_, rfl⟩
    · refine ⟨(pureProj_posSemidef _).smul (inv_nonneg.2 hA_pos.le), ?_⟩
      rw [trace_smul, trace_pureProj, hnA_eq r, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hA_pos.ne', Complex.ofReal_one]
    · refine ⟨(pureProj_posSemidef _).smul (inv_nonneg.2 hB_pos.le), ?_⟩
      rw [trace_smul, trace_pureProj, hnB_eq r, Complex.real_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hB_pos.ne', Complex.ofReal_one]
  · intro hmem
    rw [VidalTarrach.Sep, _root_.convexHull_eq] at hmem
    obtain ⟨ι, s, w, z, hw, _, hz, hcomb⟩ := hmem
    have hchoi_eq : choiState E = ∑ i ∈ s, (c * w i) • z i := by
      have h1 : choiState E = c • ((c⁻¹ : ℝ) • choiState E) := by
        rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
      rw [h1, ← hcomb, Finset.centerMass_eq_of_sum_1 _ _ (by assumption), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
    -- For each `i ∈ s`, extract `α i ⊗ β i` and decompose both PSD factors into rank-1 sums.
    have hfac : ∀ i : s,
        ∃ (mA mB : ℕ) (uA : Fin mA → A × A → ℂ) (uB : Fin mB → B × B → ℂ),
          z i.val = (∑ p : Fin mA, pureProj (uA p)) ⊗ₖ (∑ q : Fin mB, pureProj (uB q)) := by
      intro i
      obtain ⟨α, β, hα, hβ, hzeq⟩ := hz i.val i.property
      obtain ⟨mA, uA, hαeq⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hα.1
      obtain ⟨mB, uB, hβeq⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hβ.1
      exact ⟨mA, mB, uA, uB, by rw [hzeq, hαeq, hβeq]; rfl⟩
    choose mA mB uA uB hz_eq using hfac
    let Idx := Σ i : s, Fin (mA i) × Fin (mB i)
    let eFin : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
    let KA0 : Idx → Matrix A A ℂ := fun idx =>
      let sc : ℝ := Real.sqrt (D * (c * w idx.1.val))
      Matrix.of fun a rA => (sc : ℂ) * uA idx.1 idx.2.1 (rA, a)
    let KB0 : Idx → Matrix B B ℂ := fun idx =>
      Matrix.of fun b rB => uB idx.1 idx.2.2 (rB, b)
    let KA : Fin (Fintype.card Idx) → Matrix A A ℂ := fun k => KA0 (eFin.symm k)
    let KB : Fin (Fintype.card Idx) → Matrix B B ℂ := fun k => KB0 (eFin.symm k)
    refine ⟨Fintype.card Idx, KA, KB, fun X => ?_⟩
    suffices hE_eq : E = ∑ k : Fin (Fintype.card Idx), krausOp (KA k ⊗ₖ KB k) by
      rw [hE_eq]; simp [LinearMap.sum_apply]
    apply choiState_injective
    rw [choiState_sum, hchoi_eq]
    rw [Fintype.sum_equiv eFin.symm _
      (fun idx : Idx => choiState (krausOp (KA (eFin idx) ⊗ₖ KB (eFin idx))))
      (fun k => by simp)]
    rw [Fintype.sum_sigma]
    have hs_sum : ∑ i ∈ s, (c * w i) • z i = ∑ i : s, (c * w i.val) • z i.val :=
      (Finset.sum_coe_sort s (fun i => (c * w i) • z i)).symm
    rw [hs_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz_eq i, Fintype.sum_prod_type]
    have hcw0 : 0 ≤ D * (c * w i.val) :=
      mul_nonneg hd_pos.le (mul_nonneg hc.le (hw i.val i.property))
    ext p q
    simp only [Matrix.smul_apply, kroneckerMap_apply, Matrix.sum_apply, Complex.real_smul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [choiState_krausOp_kronecker]
    have hKA : opVec1 (KA (eFin ⟨i, (a, b)⟩)) =
        ((Real.sqrt (D * (c * w i.val)) : ℝ) : ℂ) • uA i a := by
      have h0 : KA (eFin ⟨i, (a, b)⟩) = KA0 ⟨i, (a, b)⟩ := by simp [KA]
      rw [h0]; ext ⟨rA, x⟩; rfl
    have hKB : opVec1 (KB (eFin ⟨i, (a, b)⟩)) = uB i b := by
      have h0 : KB (eFin ⟨i, (a, b)⟩) = KB0 ⟨i, (a, b)⟩ := by simp [KB]
      rw [h0]; ext ⟨rB, y⟩; rfl
    rw [hKA, hKB]
    simp only [Matrix.smul_apply, kroneckerMap_apply, pureProj, vecMulVec_apply, Pi.smul_apply,
      Pi.star_apply, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (D * (c * w i.val)) : ℝ) : ℂ) *
        ((Real.sqrt (D * (c * w i.val)) : ℝ) : ℂ) = ((D * (c * w i.val) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcw0]
    have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hD_eq : (Fintype.card A * Fintype.card B : ℂ) = (D : ℂ) := by simp [D]
    rw [hD_eq]
    calc ((c * w i.val : ℝ) : ℂ) *
          (uA i a p.1 * (starRingEnd ℂ) (uA i a q.1) *
            (uB i b p.2 * (starRingEnd ℂ) (uB i b q.2)))
        = (D : ℂ)⁻¹ * ((D * (c * w i.val) : ℝ) : ℂ) *
          (uA i a p.1 * (starRingEnd ℂ) (uA i a q.1) *
            (uB i b p.2 * (starRingEnd ℂ) (uB i b q.2))) := by
          push_cast; field_simp
      _ = _ := by rw [← hsq]; ring

/-- **Harrow–Nielsen Theorem 3**: a linear map `E` on `A × B` is separable and trace-preserving
iff `choiState E` is separable across `R_A A : B R_B` and has reference marginal `(|A| |B|)⁻¹ • 1`.
-/
theorem isSepCPTP_iff_mem_sep_and_refMarg [Nonempty A] [Nonempty B] (E : OpMap A B) :
    IsSepCPTP E ↔
      choiState E ∈ VidalTarrach.Sep (A × A) (B × B) ∧
        refMarg (choiState E) = ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 := by
  constructor
  · rintro ⟨hSep, hTP⟩
    have htr : (choiState E).trace = ((1 : ℝ) : ℂ) := by
      simpa using trace_choiState_eq_one_of_isTP hTP
    have hmem := (isSepCP_iff_scale_mem_sep (c := 1) (by norm_num) htr).1 hSep
    simp only [inv_one, one_smul] at hmem
    exact ⟨hmem, (isTP_iff_refMarg_eq E).1 hTP⟩
  · rintro ⟨hmem, hmarg⟩
    have hTP : IsTP E := (isTP_iff_refMarg_eq E).2 hmarg
    have htr : (choiState E).trace = ((1 : ℝ) : ℂ) := by
      simpa using trace_choiState_eq_one_of_isTP hTP
    have hSep : IsSepCP E :=
      (isSepCP_iff_scale_mem_sep (c := 1) (by norm_num) htr).2 (by simpa using hmem)
    exact ⟨hSep, hTP⟩

/-- **Harrow–Nielsen eq. (51)**: for trace-preserving operations `E, F` and `t ≥ 0`,
`E + t F` is separable CP iff the normalized mixture `(ρ(E) + t ρ(F)) / (1 + t)` is separable
across `R_A A : B R_B`. -/
theorem isSepCP_add_smul_iff_mix_mem_sep [Nonempty A] [Nonempty B] {E F : OpMap A B}
    (hE : IsTP E) (hF : IsTP F) {t : ℝ} (ht : 0 ≤ t) :
    IsSepCP (E + (t : ℂ) • F) ↔
      mix (choiState E) (choiState F) t ∈ VidalTarrach.Sep (A × A) (B × B) := by
  have ht1 : 0 < 1 + t := by linarith
  have htr : (choiState (E + (t : ℂ) • F)).trace = ((1 + t : ℝ) : ℂ) := by
    rw [choiState_add, choiState_real_smul, trace_add, trace_smul,
      trace_choiState_eq_one_of_isTP hE, trace_choiState_eq_one_of_isTP hF,
      Complex.real_smul, mul_one, Complex.ofReal_add, Complex.ofReal_one]
  rw [isSepCP_iff_scale_mem_sep ht1 htr]
  have hmix : ((1 + t)⁻¹ : ℝ) • choiState (E + (t : ℂ) • F) =
      mix (choiState E) (choiState F) t := by
    rw [choiState_add, choiState_real_smul, smul_add, smul_smul, mix, one_div,
      div_eq_inv_mul]
  rw [hmix]

/-! ### Operational gate robustness and inequalities (73)–(74) -/

/-- **Operational global gate robustness `R_g(E)`** (Harrow–Nielsen, §V.B): least `t ≥ 0` such that
`E + t F` is separable for some CPTP operation `F`. -/
noncomputable def opGlobalRob (E : OpMap A B) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}

/-- **Operational separable gate robustness `R_s(E)`** (Harrow–Nielsen, §V.B): least `t ≥ 0` such
that `E + t F` is separable for some separable CPTP operation `F`. -/
noncomputable def opSepRob (E : OpMap A B) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}

/-- Characterization of `opGlobalRob E` in terms of Choi states (by HN Theorem 2 and eq. (51)). -/
theorem opGlobalRob_eq_sInf_choi [Nonempty A] [Nonempty B] {E : OpMap A B} (hE : IsTP E) :
    opGlobalRob E =
      sInf {t : ℝ | 0 ≤ t ∧ ∃ σ, σ.PosSemidef ∧
        refMarg σ = ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 ∧
        mix (choiState E) σ t ∈ VidalTarrach.Sep (A × A) (B × B)} := by
  unfold opGlobalRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, F, hF, hSep⟩
    have hFc := (isCPTP_iff_isChoiTP F).1 hF
    exact ⟨ht, choiState F, hFc.1, hFc.2,
      (isSepCP_add_smul_iff_mix_mem_sep hE hF.2 ht).1 hSep⟩
  · rintro ⟨ht, σ, hpos, hmarg, hmix⟩
    refine ⟨ht, opOfChoi σ, ?_, ?_⟩
    · rw [isCPTP_iff_isChoiTP, choiState_opOfChoi]
      exact ⟨hpos, hmarg⟩
    · have hTP : IsTP (opOfChoi σ) :=
        (isTP_iff_refMarg_eq _).2 (by rw [choiState_opOfChoi]; exact hmarg)
      rw [isSepCP_add_smul_iff_mix_mem_sep hE hTP ht, choiState_opOfChoi]
      exact hmix

/-- Characterization of `opSepRob E` in terms of Choi states (by HN Theorem 3 and eq. (51)). -/
theorem opSepRob_eq_sInf_choi [Nonempty A] [Nonempty B] {E : OpMap A B} (hE : IsTP E) :
    opSepRob E =
      sInf {t : ℝ | 0 ≤ t ∧ ∃ σ ∈ VidalTarrach.Sep (A × A) (B × B),
        refMarg σ = ((Fintype.card A * Fintype.card B : ℂ)⁻¹) • 1 ∧
        mix (choiState E) σ t ∈ VidalTarrach.Sep (A × A) (B × B)} := by
  unfold opSepRob
  congr 1
  ext t
  constructor
  · rintro ⟨ht, F, hF, hSep⟩
    have hFc := (isSepCPTP_iff_mem_sep_and_refMarg F).1 hF
    exact ⟨ht, choiState F, hFc.1, hFc.2,
      (isSepCP_add_smul_iff_mix_mem_sep hE hF.2 ht).1 hSep⟩
  · rintro ⟨ht, σ, hmem, hmarg, hmix⟩
    refine ⟨ht, opOfChoi σ, ?_, ?_⟩
    · rw [isSepCPTP_iff_mem_sep_and_refMarg, choiState_opOfChoi]
      exact ⟨hmem, hmarg⟩
    · have hTP : IsTP (opOfChoi σ) :=
        (isTP_iff_refMarg_eq _).2 (by rw [choiState_opOfChoi]; exact hmarg)
      rw [isSepCP_add_smul_iff_mix_mem_sep hE hTP ht, choiState_opOfChoi]
      exact hmix

omit [DecidableEq A] [DecidableEq B] in
theorem opGlobalRob_le_opSepRob {E : OpMap A B}
    (hne : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty) :
    opGlobalRob E ≤ opSepRob E :=
  csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne fun _ ⟨ht, F, hF, hS⟩ => ⟨ht, F, hF.isCPTP, hS⟩

/-- **Harrow–Nielsen eq. (73)** directly on operational `R_s(E)`: `R(ρ(E)) ≤ R_s(E)`. -/
theorem stateRob_le_opSepRob [Nonempty A] [Nonempty B] {E : OpMap A B} (hE : IsTP E)
    (hne : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty) :
    stateRob (choiState E) ≤ opSepRob E := by
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
  rintro t ⟨ht, F, hF, hS⟩
  exact ⟨ht, choiState F, ((isSepCPTP_iff_mem_sep_and_refMarg F).1 hF).1,
    (isSepCP_add_smul_iff_mix_mem_sep hE hF.2 ht).1 hS⟩

/-- **Harrow–Nielsen eq. (74)** directly on operational `R_g(E)`: `R_g(ρ(E)) ≤ R_g(E)` for every
trace-preserving `E`, and in particular `R(ρ(U)) ≤ R_g(U)` for every unitary `U` (by
`VidalTarrach.globalStateRob_pure_eq_stateRob`). -/
theorem globalStateRob_le_opGlobalRob [Nonempty A] [Nonempty B] {E : OpMap A B} (hE : IsTP E)
    (hne : {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty) :
    globalStateRob (choiState E) ≤ opGlobalRob E := by
  refine csInf_le_csInf ⟨0, fun _ h => h.1⟩ hne ?_
  rintro t ⟨ht, F, hF, hS⟩
  exact ⟨ht, choiState F,
    ⟨(isCP_iff_choiState_posSemidef F).1 hF.1, trace_choiState_eq_one_of_isTP hF.2⟩,
    (isSepCP_add_smul_iff_mix_mem_sep hE hF.2 ht).1 hS⟩

end Choi

/-! ### Operational Harrow–Nielsen strict separation for `GateRobustness.gateU` -/

section OperationalGateU

theorem choiState_gateU_eq :
    choiState (krausOp GateRobustness.gateU) = GateRobustness.rhoU := by
  rw [choiState_krausOp]
  ext p q
  simp only [Matrix.smul_apply, pureProj, vecMulVec_apply, opVec, GateRobustness.rhoU,
    GateRobustness.choiVec, Pi.star_apply, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat,
    Complex.star_def, map_div₀, Complex.conj_ofReal]
  have h6 : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) = 6 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h6ne : ((Real.sqrt 6 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)).ne'
  have h23 : ((2 : ℂ) * 3)⁻¹ = (((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ))⁻¹ := by
    rw [h6]; norm_num
  rw [h23]
  field_simp

theorem sep_fin2_fin3_eq :
    VidalTarrach.Sep GateRobustness.XA GateRobustness.YB = GateRobustness.Sep := by
  rfl

theorem opGlobalRob_gateU_eq :
    opGlobalRob (krausOp GateRobustness.gateU) = GateRobustness.globalRob GateRobustness.rhoU := by
  rw [opGlobalRob_eq_sInf_choi (isTP_krausOp_of_unitary GateRobustness.gateU_mem_unitary),
    choiState_gateU_eq]
  unfold GateRobustness.globalRob
  congr 1
  ext t
  have hcard : ((Fintype.card (Fin 2) * Fintype.card (Fin 3) : ℂ)⁻¹) = (1 / 6 : ℂ) := by
    norm_num
  simp only [GateRobustness.IsChoiTP, hcard]
  constructor
  · rintro ⟨ht, σ, hpos, hmarg, hmix⟩
    exact ⟨ht, σ, ⟨hpos, hmarg⟩, hmix⟩
  · rintro ⟨ht, σ, ⟨hpos, hmarg⟩, hmix⟩
    exact ⟨ht, σ, hpos, hmarg, hmix⟩

theorem opSepRob_gateU_eq :
    opSepRob (krausOp GateRobustness.gateU) = GateRobustness.sepRob GateRobustness.rhoU := by
  rw [opSepRob_eq_sInf_choi (isTP_krausOp_of_unitary GateRobustness.gateU_mem_unitary),
    choiState_gateU_eq]
  unfold GateRobustness.sepRob
  congr 1
  ext t
  have hcard : ((Fintype.card (Fin 2) * Fintype.card (Fin 3) : ℂ)⁻¹) = (1 / 6 : ℂ) := by
    norm_num
  simp only [GateRobustness.IsChoiTP, hcard]
  constructor
  · rintro ⟨ht, σ, hsep, hmarg, hmix⟩
    exact ⟨ht, σ, hsep, ⟨(isDensity_of_mem_sep hsep).1, hmarg⟩, hmix⟩
  · rintro ⟨ht, σ, hsep, ⟨_, hmarg⟩, hmix⟩
    exact ⟨ht, σ, hsep, hmarg, hmix⟩

/-- **Operational Harrow–Nielsen strict separation** (quant-ph/0301108, §V.B, eqs. (73)–(74)):
directly for the operational Kraus-channel robustnesses `opGlobalRob` and `opSepRob` on
`U = I - 2|1,2⟩⟨1,2|` (without taking HN Theorems 1–3 as definitions),
`R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)`. -/
theorem opStateRob_exact_lt_opGlobalRob_eq_opSepRob :
    stateRob (choiState (krausOp GateRobustness.gateU)) = 2 * Real.sqrt 2 / 3 ∧
      stateRob (choiState (krausOp GateRobustness.gateU)) <
        opGlobalRob (krausOp GateRobustness.gateU) ∧
      opGlobalRob (krausOp GateRobustness.gateU) = 1 ∧
      opSepRob (krausOp GateRobustness.gateU) = 1 := by
  rw [choiState_gateU_eq, opGlobalRob_gateU_eq, opSepRob_gateU_eq]
  exact GateRobustness.stateRob_exact_lt_globalRob_eq_sepRob

end OperationalGateU

/-! ### General qubit-controlled unitary family `C-V = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` -/

section ControlledUnitary

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Qubit-controlled unitary `C-V = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` on `Fin 2 × B`. -/
def cGate (V : Matrix B B ℂ) : Matrix (Fin 2 × B) (Fin 2 × B) ℂ :=
  Matrix.single 0 0 1 ⊗ₖ (1 : Matrix B B ℂ) + Matrix.single 1 1 1 ⊗ₖ V

theorem cGate_mem_unitary {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    cGate V ∈ Matrix.unitaryGroup (Fin 2 × B) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases a₂
  · simp [cGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply, eq_comm]
  · simp [cGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [cGate, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  · have h := congrFun (congrFun hVV b₁) b₂
    simpa [cGate, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.one_apply] using h

/-- Explicit separable CPTP witness `F` certifying `krausOp (cGate V) + F` is separable CP
via the four-phase product Kraus identity
`C-V · X · (C-V)ᴴ + (P₁ ⊗ I) X (P₁ ⊗ I)ᴴ + (P₀ ⊗ V) X (P₀ ⊗ V)ᴴ =
  (1/4) ∑_{k : Fin 4} ((P₀ + ω_k P₁) ⊗ (I + ω̄_k V)) X (...)ᴴ`. -/
theorem exists_sepCPTP_cGate_one {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    ∃ F : OpMap (Fin 2) B, IsSepCPTP F ∧ IsSepCP (krausOp (cGate V) + ((1 : ℝ) : ℂ) • F) := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  let P0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let P1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 1 1
  let F : OpMap (Fin 2) B := krausOp (P1 ⊗ₖ 1) + krausOp (P0 ⊗ₖ V)
  have hF_sep : IsSepCP F := by
    refine ⟨2, ![P1, P0], ![1, V], fun X => ?_⟩
    simp [F, Fin.sum_univ_two]
  have hF_tp : IsTP F := by
    intro X
    change ((P1 ⊗ₖ (1 : Matrix B B ℂ)) * X * (P1 ⊗ₖ 1)ᴴ +
      (P0 ⊗ₖ V) * X * (P0 ⊗ₖ V)ᴴ).trace = X.trace
    rw [trace_add, Matrix.trace_mul_comm ((P1 ⊗ₖ 1) * X), Matrix.trace_mul_comm ((P0 ⊗ₖ V) * X),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← trace_add, ← Matrix.add_mul]
    have heff : (P1 ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (P1 ⊗ₖ 1) + (P0 ⊗ₖ V)ᴴ * (P0 ⊗ₖ V) = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases a₂
      · have h := congrFun (congrFun hVV b₁) b₂
        simpa [P0, P1, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.one_apply] using h
      · simp [P0, P1, Matrix.mul_apply]
      · simp [P0, P1, Matrix.mul_apply]
      · simp [P0, P1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.one_apply, eq_comm]
    rw [heff, Matrix.one_mul]
  let ω : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
  let KA : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun k => ((1 / 2 : ℝ) : ℂ) • (P0 + ω k • P1)
  let KB : Fin 4 → Matrix B B ℂ := fun k => 1 + star (ω k) • V
  have hsum_sep : IsSepCP (krausOp (cGate V) + ((1 : ℝ) : ℂ) • F) := by
    refine ⟨4, KA, KB, fun X => ?_⟩
    have hsplit : ∀ k : Fin 4,
        KA k ⊗ₖ KB k = ((1 / 2 : ℝ) : ℂ) •
          (cGate V + ω k • (P1 ⊗ₖ 1) + star (ω k) • (P0 ⊗ₖ V)) := by
      intro k
      have hω1 : ω k * star (ω k) = 1 := by fin_cases k <;> simp [ω]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases a₂
      · simp [KA, KB, cGate, P0, P1]
      · simp [KA, KB, cGate, P0, P1]
      · simp [KA, KB, cGate, P0, P1]
      · simp only [KA, KB, cGate, P0, P1, Matrix.kroneckerMap_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, Fin.mk_one,
          zero_ne_one, and_self, ↓reduceIte, mul_one, zero_mul, zero_add, one_mul]
        linear_combination ((1 / 2 : ℝ) : ℂ) * V b₁ b₂ * hω1
    have h4term : ∀ k : Fin 4,
        (KA k ⊗ₖ KB k) * X * (KA k ⊗ₖ KB k)ᴴ =
          ((1 / 4 : ℂ)) •
            ((cGate V + ω k • (P1 ⊗ₖ 1) + star (ω k) • (P0 ⊗ₖ V)) * X *
              ((cGate V)ᴴ + star (ω k) • (P1 ⊗ₖ 1)ᴴ + ω k • (P0 ⊗ₖ V)ᴴ)) := by
      intro k
      rw [hsplit k, conjTranspose_smul, conjTranspose_add, conjTranspose_add, conjTranspose_smul,
        conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul]
      congr 1
      simp only [Complex.star_def, Complex.conj_ofReal]
      norm_num
    simp_rw [h4term]
    rw [← Finset.smul_sum]
    set M0 : Matrix (Fin 2 × B) (Fin 2 × B) ℂ := cGate V
    set M1 : Matrix (Fin 2 × B) (Fin 2 × B) ℂ := P1 ⊗ₖ 1
    set M2 : Matrix (Fin 2 × B) (Fin 2 × B) ℂ := P0 ⊗ₖ V
    have hexp : ∑ k : Fin 4,
        (M0 + ω k • M1 + star (ω k) • M2) * X * (M0ᴴ + star (ω k) • M1ᴴ + ω k • M2ᴴ) =
        (4 : ℂ) • (M0 * X * M0ᴴ + M1 * X * M1ᴴ + M2 * X * M2ᴴ) := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_add,
        Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul, Fin.sum_univ_four, ω,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.star_def, map_one, map_neg, Complex.conj_I, neg_neg]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hexp, smul_smul]
    norm_num
    change M0 * X * M0ᴴ + (M1 * X * M1ᴴ + M2 * X * M2ᴴ) =
      M0 * X * M0ᴴ + M1 * X * M1ᴴ + M2 * X * M2ᴴ
    rw [add_assoc]
  exact ⟨F, ⟨hF_sep, hF_tp⟩, hsum_sep⟩

/-- **Upper bound `R_s(C-V) ≤ 1` for every qubit-controlled unitary `C-V`**. -/
theorem opSepRob_cGate_le_one {V : Matrix B B ℂ} (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    opSepRob (krausOp (cGate V)) ≤ 1 :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨by norm_num, exists_sepCPTP_cGate_one hV⟩

private theorem cGate_choiState_eq_pureMat [Nonempty B] (V : Matrix B B ℂ) :
    choiState (krausOp (cGate V)) =
      pureProj (fun p => opVec (cGate V) p /
        ((Real.sqrt (2 * (Fintype.card B : ℝ)) : ℝ) : ℂ)) := by
  have hd_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have h2d_pos : (0 : ℝ) < 2 * (Fintype.card B : ℝ) := by positivity
  rw [choiState_krausOp]
  ext p q
  simp only [Matrix.smul_apply, pureProj, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat, Complex.star_def, map_div₀, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (2 * (Fintype.card B : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt (2 * (Fintype.card B : ℝ)) : ℝ) : ℂ) =
      ((2 : ℂ) * (Fintype.card B : ℂ)) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2d_pos.le]
    push_cast; ring
  have hne : ((Real.sqrt (2 * (Fintype.card B : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h2d_pos).ne'
  rw [← hsq]
  field_simp

private theorem cGate_schmidt_decomp [Nonempty B] {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    let d : ℝ := (Fintype.card B : ℝ)
    let r : ℝ := ‖V.trace‖ / d
    let ψ : (Fin 2 × Fin 2) × (B × B) → ℂ :=
      fun p => opVec (cGate V) p / ((Real.sqrt (2 * d) : ℝ) : ℂ)
    ∃ (g h : Fin 2 × Fin 2 → ℂ) (e' f' : B × B → ℂ),
      r ≤ 1 ∧
      star g ⬝ᵥ g = 1 ∧ star h ⬝ᵥ h = 1 ∧ star g ⬝ᵥ h = 0 ∧ star h ⬝ᵥ g = 0 ∧
      star e' ⬝ᵥ e' = ((2 * (1 + r) : ℝ) : ℂ) ∧
      star f' ⬝ᵥ f' = ((2 * (1 - r) : ℝ) : ℂ) ∧
      star e' ⬝ᵥ f' = 0 ∧
      ψ = ((1 / 2 : ℝ) : ℂ) • (kronVec g e' + kronVec h f') := by
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  set d : ℝ := (Fintype.card B : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 Fintype.card_pos
  let ψ : (Fin 2 × Fin 2) × (B × B) → ℂ :=
    fun p => opVec (cGate V) p / ((Real.sqrt (2 * d) : ℝ) : ℂ)
  let u0 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 0) then 1 else 0
  let u1 : Fin 2 × Fin 2 → ℂ := fun p => if p = (1, 1) then 1 else 0
  let v0 : B × B → ℂ := fun p => (if p.2 = p.1 then (1 : ℂ) else 0) / ((Real.sqrt d : ℝ) : ℂ)
  let v1 : B × B → ℂ := fun p => V p.2 p.1 / ((Real.sqrt d : ℝ) : ℂ)
  have hu00 : star u0 ⬝ᵥ u0 = 1 := by simp [u0, dotProduct]
  have hu11 : star u1 ⬝ᵥ u1 = 1 := by simp [u1, dotProduct]
  have hu01 : star u0 ⬝ᵥ u1 = 0 := by simp [u0, u1, dotProduct]
  have hu10 : star u1 ⬝ᵥ u0 = 0 := by simp [u0, u1, dotProduct]
  have hsd_sq : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]
  have hv00 : star v0 ⬝ᵥ v0 = 1 := by
    simp only [v0, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal]
    have h1 : ∀ rB : B, ∑ b : B,
        (starRingEnd ℂ) (if b = rB then (1 : ℂ) else 0) / ↑(Real.sqrt d) *
          ((if b = rB then (1 : ℂ) else 0) / ↑(Real.sqrt d)) = (d : ℂ)⁻¹ := fun rB => by
      rw [Finset.sum_eq_single rB (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_one, one_div, ← mul_inv, hsd_sq]
    simp_rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hv11 : star v1 ⬝ᵥ v1 = 1 := by
    simp only [v1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal]
    have hsum : ∑ rB : B, ∑ b : B,
        (starRingEnd ℂ) (V b rB) / ↑(Real.sqrt d) * (V b rB / ↑(Real.sqrt d)) =
        (∑ rB : B, (Vᴴ * V) rB rB) / ((Real.sqrt d : ℂ) * (Real.sqrt d : ℂ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun rB _ => ?_
      rw [Matrix.mul_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by simp [conjTranspose_apply, div_mul_div_comm]
    rw [hsum, hVV, hsd_sq]
    simp only [Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  set c : ℂ := V.trace / (d : ℂ)
  have hv01 : star v0 ⬝ᵥ v1 = c := by
    simp only [v0, v1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.star_def, map_div₀,
      Complex.conj_ofReal, c, Matrix.trace, Matrix.diag]
    have h1 : ∀ rB : B, ∑ b : B,
        (starRingEnd ℂ) (if b = rB then (1 : ℂ) else 0) / ↑(Real.sqrt d) *
          (V b rB / ↑(Real.sqrt d)) =
        V rB rB / (d : ℂ) := by
      intro rB
      have hterm : ∀ b : B,
          (starRingEnd ℂ) (if b = rB then (1 : ℂ) else 0) / ↑(Real.sqrt d) *
            (V b rB / ↑(Real.sqrt d)) =
          if b = rB then V rB rB / (d : ℂ) else 0 := by
        intro b
        by_cases h : b = rB
        · subst h; simp only [↓reduceIte, map_one, div_mul_div_comm, one_mul, hsd_sq]
        · simp [h]
      simp_rw [hterm]; simp
    simp_rw [h1, Finset.sum_div]
  have hv10 : star v1 ⬝ᵥ v0 = star c := by
    rw [← hv01]
    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  have hω_unit : star ω * ω = 1 := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hc0).ne'
      simp only [ω, hc0, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal,
        div_mul_div_comm, Complex.conj_mul']
      field_simp
  have hω_unit' : ω * star ω = 1 := by rw [mul_comm, hω_unit]
  have hω_c : star ω * c = (‖c‖ : ℂ) := by
    by_cases hc0 : c = 0
    · simp [ω, hc0]
    · have hnorm_ne : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hc0).ne'
      simp only [ω, hc0, ↓reduceIte, Complex.star_def, map_div₀, Complex.conj_ofReal,
        div_mul_eq_mul_div, Complex.conj_mul']
      field_simp
  have hω_sc : ω * star c = (‖c‖ : ℂ) := by
    have := congrArg star hω_c
    simpa [mul_comm] using this
  have hc_norm_eq : ‖c‖ = ‖V.trace‖ / d := by
    simp [c, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
  let e' : B × B → ℂ := v0 + star ω • v1
  let f' : B × B → ℂ := v0 - star ω • v1
  have he'_norm : star e' ⬝ᵥ e' = ((2 * (1 + ‖c‖) : ℝ) : ℂ) := by
    have hst : star e' = star v0 + ω • star v1 := by ext p; simp [e']
    rw [hst, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv01, hv10, hv11]
    simp only [smul_eq_mul]; push_cast
    linear_combination hω_c + hω_sc + hω_unit
  have hf'_norm : star f' ⬝ᵥ f' = ((2 * (1 - ‖c‖) : ℝ) : ℂ) := by
    have hst : star f' = star v0 - ω • star v1 := by ext p; simp [f']
    rw [hst, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv01, hv10, hv11]
    simp only [smul_eq_mul]; push_cast
    linear_combination -hω_c - hω_sc + hω_unit
  have hef'_orth : star e' ⬝ᵥ f' = 0 := by
    have hst : star e' = star v0 + ω • star v1 := by ext p; simp [e']
    rw [hst, add_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, hv00, hv01, hv10, hv11]
    simp only [smul_eq_mul]
    linear_combination -hω_c + hω_sc - hω_unit
  have hc_le_one : ‖c‖ ≤ 1 := by
    have hnn := star_dot_self_nonneg f'
    rw [hf'_norm, Complex.ofReal_re] at hnn; linarith
  let g : Fin 2 × Fin 2 → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u0 + ω • u1)
  let h : Fin 2 × Fin 2 → ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (u0 - ω • u1)
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by norm_num)).ne'
  have hgg : star g ⬝ᵥ g = 1 := by
    have hst : star g = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u0 + star ω • star u1) := by
      ext p; simp [g]; ring
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one, hω_unit']
    have h11 : (1 : ℂ) + 1 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hs2_sq]; norm_num
    rw [h11]; field_simp
  have hhh : star h ⬝ᵥ h = 1 := by
    have hst : star h = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u0 - star ω • star u1) := by
      ext p; simp [h]
    rw [hst, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one, sub_neg_eq_add, hω_unit']
    have h11 : (1 : ℂ) + 1 = ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [hs2_sq]; norm_num
    rw [h11]; field_simp
  have hgh : star g ⬝ᵥ h = 0 := by
    have hst : star g = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (star u0 + star ω • star u1) := by
      ext p; simp [g]; ring
    rw [hst, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hu00, hu01, hu10, hu11]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub, mul_one]
    rw [hω_unit']; ring
  have hhg : star h ⬝ᵥ g = 0 := by
    have := congrArg star hgh
    have hcomm : star (star g ⬝ᵥ h) = star h ⬝ᵥ g := by
      simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa [hcomm] using this
  have hψ_raw : ψ = ((1 / 2 : ℝ) : ℂ) • (kronVec g e' + kronVec h f') := by
    have hsq2d : ((Real.sqrt (2 * d) : ℝ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    have h1_alg : ∀ x y : ℂ,
        ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (x + star ω * y) +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (x - star ω * y)) = x / ((Real.sqrt 2 : ℝ) : ℂ) := by
      intro x y; push_cast; field_simp; ring
    have h2_alg : ∀ x y : ℂ,
        ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω * (x + star ω * y) +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-ω) * (x - star ω * y)) = y / ((Real.sqrt 2 : ℝ) : ℂ) := by
      intro x y
      calc ((1 / 2 : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ω * (x + star ω * y) +
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-ω) * (x - star ω * y))
          = (ω * star ω) * (y / ((Real.sqrt 2 : ℝ) : ℂ)) := by push_cast; field_simp; ring
        _ = y / ((Real.sqrt 2 : ℝ) : ℂ) := by rw [hω_unit', one_mul]
    ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
    fin_cases rA <;> fin_cases a
    · simp only [ψ, opVec, cGate, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, kronVec, g, h, e', f',
        u0, u1, v0, v1, Matrix.add_apply, kroneckerMap_apply, Matrix.single_apply,
        Matrix.one_apply, smul_eq_mul, hsq2d, Fin.zero_eta, zero_ne_one, one_ne_zero,
        Prod.mk.injEq, and_self, ↓reduceIte, one_mul, add_zero, mul_zero, zero_mul, sub_zero,
        mul_one]
      rw [div_mul_eq_div_div_swap,
        ← h1_alg ((if b = rB then (1 : ℂ) else 0) / ((Real.sqrt d : ℝ) : ℂ))
          (V b rB / ((Real.sqrt d : ℝ) : ℂ))]
    · simp [ψ, opVec, cGate, kronVec, g, h, u0, u1]
    · simp [ψ, opVec, cGate, kronVec, g, h, u0, u1]
    · simp only [ψ, opVec, cGate, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, kronVec, g, h, e', f',
        u0, u1, v0, v1, Matrix.add_apply, kroneckerMap_apply, Matrix.single_apply,
        Matrix.one_apply, smul_eq_mul, hsq2d, Fin.mk_one, one_ne_zero, zero_ne_one, Prod.mk.injEq,
        and_self, ↓reduceIte, one_mul, zero_mul, zero_add, mul_one, zero_sub]
      rw [div_mul_eq_div_div_swap,
        ← h2_alg ((if b = rB then (1 : ℂ) else 0) / ((Real.sqrt d : ℝ) : ℂ))
          (V b rB / ((Real.sqrt d : ℝ) : ℂ))]
  exact ⟨g, h, e', f', hc_norm_eq ▸ hc_le_one, hgg, hhh, hgh, hhg,
    hc_norm_eq ▸ he'_norm, hc_norm_eq ▸ hf'_norm, hef'_orth, hψ_raw⟩

/-- **Exact Choi-state robustness of every qubit-controlled unitary `C-V`** (referee report §5):
`R(ρ(C-V)) = √(1 - (‖tr V‖ / |B|)²)`. -/
theorem stateRob_choiState_cGate [Nonempty B] {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) :
    stateRob (choiState (krausOp (cGate V))) =
      Real.sqrt (1 - (‖V.trace‖ / (Fintype.card B : ℝ)) ^ 2) := by
  set r : ℝ := ‖V.trace‖ / (Fintype.card B : ℝ)
  have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  set ψ : (Fin 2 × Fin 2) × (B × B) → ℂ :=
    fun p => opVec (cGate V) p / ((Real.sqrt (2 * (Fintype.card B : ℝ)) : ℝ) : ℂ)
  rw [cGate_choiState_eq_pureMat]
  obtain ⟨g, h, e', f', hr_le, hgg, hhh, hgh, hhg, he'_norm, hf'_norm, hef'_orth, hψ_raw⟩ :=
    cGate_schmidt_decomp hV
  change r ≤ 1 at hr_le
  change star e' ⬝ᵥ e' = ((2 * (1 + r) : ℝ) : ℂ) at he'_norm
  change star f' ⬝ᵥ f' = ((2 * (1 - r) : ℝ) : ℂ) at hf'_norm
  change ψ = ((1 / 2 : ℝ) : ℂ) • (kronVec g e' + kronVec h f') at hψ_raw
  rcases eq_or_lt_of_le hr_le with hr1 | hr_lt
  · have hf'0 : f' = 0 := by
      ext p
      have hre := congrArg Complex.re hf'_norm
      rw [Matrix.dotProduct_star_self_re, hr1] at hre
      simp only [sub_self, mul_zero, Complex.ofReal_zero, Complex.zero_re] at hre
      have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1
        hre p (Finset.mem_univ p)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hp)
    let e0 : B × B → ℂ := ((1 / 2 : ℝ) : ℂ) • e'
    have he0_unit : star e0 ⬝ᵥ e0 = 1 := by
      have hst : star e0 = ((1 / 2 : ℝ) : ℂ) • star e' := by ext p; simp [e0]
      rw [hst, smul_dotProduct, dotProduct_smul, he'_norm, hr1]
      simp only [smul_eq_mul]; norm_num
    have hψ1 : ψ = ∑ _k : Fin 1, ((1 : ℝ) : ℂ) • kronVec g e0 := by
      rw [Fin.sum_univ_one, hψ_raw, hf'0]
      ext p; simp [kronVec, e0]; ring
    change stateRob (pureProj ψ) = Real.sqrt (1 - r ^ 2)
    rw [hψ1, stateRob_pure_eq (s := fun _ : Fin 1 => (1 : ℝ)) (fun _ => by norm_num) (by simp)
      (e := fun _ => g) (fun j k => by fin_cases j; fin_cases k; simpa using hgg)
      (f := fun _ => e0) (fun j k => by fin_cases j; fin_cases k; simpa using he0_unit), hr1]
    norm_num
  · have h1p : 0 < 1 + r := by linarith
    have h1m : 0 < 1 - r := sub_pos.2 hr_lt
    let s : Fin 2 → ℝ := ![Real.sqrt ((1 + r) / 2), Real.sqrt ((1 - r) / 2)]
    let eB : Fin 2 → Fin 2 × Fin 2 → ℂ := ![g, h]
    let fB : Fin 2 → B × B → ℂ :=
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
      have hfe'_orth : star f' ⬝ᵥ e' = 0 := by
        have := congrArg star hef'_orth
        have hcomm : star (star e' ⬝ᵥ f') = star f' ⬝ᵥ e' := by
          simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        simpa [hcomm] using this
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
    have hψ2 : ψ = ∑ k : Fin 2, (s k : ℂ) • kronVec (eB k) (fB k) := by
      rw [hψ_raw, Fin.sum_univ_two]
      have hcoef : ∀ t : ℝ, 0 < t →
          ((Real.sqrt (t / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * t) : ℝ) : ℂ)⁻¹ = ((1 / 2 : ℝ) : ℂ) := by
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
      simp only [Pi.smul_apply, Pi.add_apply, kronVec, s, eB, fB, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul]
      calc ((1 / 2 : ℝ) : ℂ) * (g x * e' y + h x * f' y)
          = ((1 / 2 : ℝ) : ℂ) * (g x * e' y) + ((1 / 2 : ℝ) : ℂ) * (h x * f' y) := by ring
        _ = ((Real.sqrt ((1 + r) / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * (1 + r)) : ℝ) : ℂ)⁻¹ *
              (g x * e' y) +
            ((Real.sqrt ((1 - r) / 2) : ℝ) : ℂ) * ((Real.sqrt (2 * (1 - r)) : ℝ) : ℂ)⁻¹ *
              (h x * f' y) := by rw [hcoef (1 + r) h1p, hcoef (1 - r) h1m]
        _ = _ := by ring
    change stateRob (pureProj ψ) = Real.sqrt (1 - r ^ 2)
    rw [hψ2, stateRob_pure_eq hs_nn hs_sq heB_orth hfB_orth]
    simp only [Fin.sum_univ_two, s, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hprod : Real.sqrt ((1 + r) / 2) * Real.sqrt ((1 - r) / 2) =
        Real.sqrt (1 - r ^ 2) / 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show ((1 + r) / 2) * ((1 - r) / 2) = (1 - r ^ 2) / 4 by ring,
        Real.sqrt_div (by nlinarith), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_p : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by positivity)
    have hsq_m : Real.sqrt ((1 - r) / 2) ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by positivity)
    nlinarith [hprod, hsq_p, hsq_m]

/-- **Exact equality `R(ρ(C-V)) = R_g(C-V) = R_s(C-V) = 1` for every traceless controlled
unitary** (covering `CNOT`, `CZ`, controlled qutrit shift `CX₃`, and controlled `Z₃`). -/
theorem cGate_robustness_eq_one_of_trace_zero [Nonempty B] {V : Matrix B B ℂ}
    (hV : V ∈ Matrix.unitaryGroup B ℂ) (htr : V.trace = 0) :
    stateRob (choiState (krausOp (cGate V))) = 1 ∧
      opGlobalRob (krausOp (cGate V)) = 1 ∧
      opSepRob (krausOp (cGate V)) = 1 := by
  have hst : stateRob (choiState (krausOp (cGate V))) = 1 := by
    rw [stateRob_choiState_cGate hV, htr]
    simp
  have hle1 : opSepRob (krausOp (cGate V)) ≤ 1 := opSepRob_cGate_le_one hV
  have hTP := isTP_krausOp_of_unitary (cGate_mem_unitary hV)
  have hne_sep :
      {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) B,
        IsSepCPTP F ∧ IsSepCP (krausOp (cGate V) + (t : ℂ) • F)}.Nonempty :=
    ⟨1, by norm_num, exists_sepCPTP_cGate_one hV⟩
  have hne_glob :
      {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap (Fin 2) B,
        IsCPTP F ∧ IsSepCP (krausOp (cGate V) + (t : ℂ) • F)}.Nonempty := by
    obtain ⟨t, ht, F, hF, hS⟩ := hne_sep
    exact ⟨t, ht, F, hF.isCPTP, hS⟩
  have hglob_le_sep : opGlobalRob (krausOp (cGate V)) ≤ opSepRob (krausOp (cGate V)) :=
    opGlobalRob_le_opSepRob hne_sep
  have hchoi_pure : ∃ ψ : (Fin 2 × Fin 2) × (B × B) → ℂ,
      star ψ ⬝ᵥ ψ = 1 ∧ choiState (krausOp (cGate V)) = pureProj ψ := by
    set d : ℝ := (Fintype.card B : ℝ)
    have h2d_pos : 0 < 2 * d := by positivity
    let ψ : (Fin 2 × Fin 2) × (B × B) → ℂ :=
      fun p => opVec (cGate V) p / ((Real.sqrt (2 * d) : ℝ) : ℂ)
    have hchoi_eq : choiState (krausOp (cGate V)) = pureProj ψ := by
      rw [choiState_krausOp]
      ext p q
      simp only [Matrix.smul_apply, pureProj, vecMulVec_apply, ψ, Pi.star_apply, smul_eq_mul,
        Fintype.card_fin, Nat.cast_ofNat, Complex.star_def, map_div₀, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (2 * d) : ℝ) : ℂ) * ((Real.sqrt (2 * d) : ℝ) : ℂ) =
          ((2 : ℂ) * (Fintype.card B : ℂ)) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h2d_pos.le]; simp [d]
      have hne : ((Real.sqrt (2 * d) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.2 h2d_pos).ne'
      rw [← hsq]; field_simp
    refine ⟨ψ, ?_, hchoi_eq⟩
    rw [← trace_pureProj, ← hchoi_eq]
    exact trace_choiState_eq_one_of_isTP hTP
  obtain ⟨ψ, hψ1, hψeq⟩ := hchoi_pure
  have h1_le_glob : 1 ≤ opGlobalRob (krausOp (cGate V)) := by
    calc 1 = stateRob (choiState (krausOp (cGate V))) := hst.symm
      _ = globalStateRob (choiState (krausOp (cGate V))) := by
          rw [hψeq, globalStateRob_pure_eq_stateRob hψ1]
      _ ≤ opGlobalRob (krausOp (cGate V)) := globalStateRob_le_opGlobalRob hTP hne_glob
  exact ⟨hst, le_antisymm (hglob_le_sep.trans hle1) h1_le_glob,
    le_antisymm hle1 (h1_le_glob.trans hglob_le_sep)⟩

end ControlledUnitary

end HarrowNielsen
