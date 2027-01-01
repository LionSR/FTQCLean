/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.BathCircuit
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.ClusterMemory

/-!
# A local memory for the toric code with a common environment

All locations of the syndrome extraction act on their qubits and on one common environment, a
quantum system of any finite dimension with a memory. So the noise is neither independent nor
Markovian: the environment connects distant qubits and all rounds.

* `bathState`: the state of the data qubits after the circuit and the correction by two copies of
  the machine, without the environment.
* `sum_paths`: the fault paths that contain `S`.
* `bath_memory`: **the translation-invariant memory of `cluster_channel_memory` works for this
  noise**, with the exponent `1/7` and a bound that does not depend on the environment.

## The noise

The operator of a location `l` is an isometry `∑ a, P a ⊗ W l a` on its qubits and the environment.
Its distance to `1 ⊗ V l`, where `V l` is any matrix on the environment, is at most `p` in the
operator norm. The evolution of the environment between the locations is a part of the `W l`.
This is the local noise of P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, in a
form with
discrete steps: the locations interact with the environment one after the other. For concatenated
codes the threshold theorem for such noise is known (B. Terhal and G. Burkard,
arXiv:quant-ph/0402104, for local environments; Aliferis, Gottesman and Preskill; D. Aharonov,
A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, for interactions of distant qubits). Papers on
local decoders for the toric code say without a proof that such noise can be treated
(S. Balasubramanian, M. Davydova and E. Lake, arXiv:2412.19803, after Definition A.11).

## Limits

There is no Hamiltonian with interactions at the same time, no direct interaction of distant qubits,
and no environment of infinite dimension. The input is a pure state of the code, without errors and
without correlation with the environment. The last syndrome measurement and the decoder have no
faults, and the environment does not act on the records.
-/

open Finset Matrix SignedNoise BathFamilies BathAmplitudes
open scoped Kronecker

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Slot memoryOperator)

variable {L T : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-! ### Vectors of system and environment -/

/-- The product of a state of the system and a state of the environment. -/
def withBath {N : Type} (ψ : N → ℂ) (e : E → ℂ) : N × E → ℂ := fun q => ψ q.1 * e q.2

omit [DecidableEq E] in
theorem kronecker_mulVec_withBath {N N' : Type} [Fintype N] (A : Matrix N' N ℂ) (B : Matrix E E ℂ)
    (ψ : N → ℂ) (e : E → ℂ) (x : N') (i : E) :
    ((A ⊗ₖ B) *ᵥ withBath ψ e) (x, i) = (A *ᵥ ψ) x * (B *ᵥ e) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, withBath, sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq E] in
theorem withBath_dotProduct {N : Type} [Fintype N] {ψ : N → ℂ} {e : E → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (he : star e ⬝ᵥ e = 1) :
    star (withBath ψ e) ⬝ᵥ withBath ψ e = 1 := by
  have h : star (withBath ψ e) ⬝ᵥ withBath ψ e = (star ψ ⬝ᵥ ψ) * (star e ⬝ᵥ e) := by
    simp only [dotProduct, Fintype.sum_prod_type, withBath, Pi.star_apply, star_mul', sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h, hψ, he, one_mul]

omit [DecidableEq E] in
/-- The environment as a part of the outcome. -/
theorem nsq_slice {R N : Type} [Fintype R] [Fintype N] (u : R → N × E → ℂ) :
    nsq (fun (q : R × E) x => u q.1 (x, q.2)) = nsq u := by
  simp only [nsq_eq, Fintype.sum_prod_type]
  exact sum_congr rfl fun _ _ => sum_comm

/-! ### The noisy memory -/

variable [NeZero L]

/-- The operator for the records `rs`: the circuit with the environment, and the correction. -/
noncomputable def bathKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (W : Fin T × Slot L → BathCoef E) (rs : Fin (T + 1) → Anc L → F2) :
    Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ :=
  onSystem E (Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) *
    bathMemory (fun t s => W (t, s)) rs

/-- **The state of the data qubits** after the circuit and the correction, if the environment starts
in the state `e`. It is the sum over the records and a basis of the environment. -/
noncomputable def bathState {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (W : Fin T × Slot L → BathCoef E) (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ q : (Fin (T + 1) → Anc L → F2) × E,
    vecMulVec (fun x => (bathKraus M ℓ W q.1 *ᵥ withBath ψ e) (x, q.2))
      (star fun x => (bathKraus M ℓ W q.1 *ᵥ withBath ψ e) (x, q.2))

/-- The operators of the locations without interaction: the identity on the qubits and `V` on the
environment. -/
def freeCoef (V : Matrix E E ℂ) : BathCoef E := fun a => if a = 0 then V else 0

/-- The operators of a fault path: the difference to the free operator at the faulty locations, the
free operator at the others. -/
def pathCoef (W : Fin T × Slot L → BathCoef E) (V : Fin T × Slot L → Matrix E E ℂ)
    (Φ : Finset (Fin T × Slot L)) (l : Fin T × Slot L) : BathCoef E :=
  if l ∈ Φ then W l - freeCoef (V l) else freeCoef (V l)

/-- **The fault paths that contain `Q`** together: the differences at `Q`, and the full operators at
all other locations. -/
theorem sum_paths {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (W : Fin T × Slot L → BathCoef E) (V : Fin T × Slot L → Matrix E E ℂ)
    (Q : Finset (Fin T × Slot L)) (rs : Fin (T + 1) → Anc L → F2) :
    ∑ Φ with Q ⊆ Φ, bathKraus M ℓ (pathCoef W V Φ) rs =
      bathKraus M ℓ (fun l => if l ∈ Q then W l - freeCoef (V l) else W l) rs := by
  obtain ⟨o, h1, h2, h3⟩ := exists_order L T E
  unfold bathKraus
  rw [← Matrix.mul_sum]
  refine congrArg _ ((sum_congr rfl fun Φ _ => h3 (pathCoef W V Φ) rs).trans ?_)
  rw [h3 (fun l => if l ∈ Q then W l - freeCoef (V l) else W l) rs, sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  have h4 := sum_ordProd_superset h1 h2 Q (fun l => W l - freeCoef (V l))
    (fun l => freeCoef (V l)) ω
  simp only [sub_add_cancel] at h4
  rw [← h4]
  ext i j
  simp only [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
  rfl

theorem nsq_bathKraus {B : Type} (M : InvariantMachine 2 B) (ℓ : ℕ)
    (W : Fin T × Slot L → BathCoef E) (x : (Toric.Edge L → F2) × E → ℂ) :
    nsq (fun rs => bathKraus M ℓ W rs *ᵥ x) =
      nsq fun rs => bathMemory (fun t s => W (t, s)) rs *ᵥ x := by
  unfold nsq
  refine sum_congr rfl fun rs _ => ?_
  have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup
    (correction M ℓ T (List.ofFn rs)))).1
  rw [star_eq_conjTranspose] at hU
  have h := preserves_of_complete (E := E) (R := Unit)
    (K := fun _ => Pauli.toMatrix (correction M ℓ T (List.ofFn rs))) (by simpa using hU)
    (bathMemory (fun t s => W (t, s)) rs *ᵥ x)
  rw [nsq_unit] at h
  have h' : bathKraus M ℓ W rs *ᵥ x = onSystem E (Pauli.toMatrix (correction M ℓ T
      (List.ofFn rs))) *ᵥ (bathMemory (fun t s => W (t, s)) rs *ᵥ x) := by
    unfold bathKraus; rw [mulVec_mulVec]
  simp only [h']
  exact h

/-- **Good fault paths restore the state**: the output is `ψ` times a state of the environment. -/
theorem good_path {h2 : 2 ≤ L} {B : Type} {M : InvariantMachine 2 B} {ℓ : ℕ}
    {Φ : Finset (Fin T × Slot L)} (hΦ : ¬ PhysicalFails h2 M ℓ Φ)
    (W : Fin T × Slot L → BathCoef E) (V : Fin T × Slot L → Matrix E E ℂ)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace) (e : E → ℂ)
    (rs : Fin (T + 1) → Anc L → F2) (i : E) :
    ∃ c : ℂ, (fun x => (bathKraus M ℓ (pathCoef W V Φ) rs *ᵥ withBath ψ e) (x, i)) = c • ψ := by
  classical
  obtain ⟨o, h1, h2', h3⟩ := exists_order L T E
  -- every choice of Pauli operators gives a multiple of `ψ`
  have key : ∀ ω : Fin T × Slot L → Label, ∃ c : ℂ,
      (fun x => (((Pauli.toMatrix (correction M ℓ T (List.ofFn rs)) *
        memoryOperator (List.ofFn fun t => roundFaults fun s => ω (t, s)) (List.ofFn rs)) ⊗ₖ
          ordProd o (pathCoef W V Φ) ω) *ᵥ withBath ψ e) (x, i)) = c • ψ := by
    intro ω
    by_cases hω : ∀ l ∉ Φ, ω l = 0
    · have h4 : Restores h2 M ℓ T (List.ofFn fun t => roundFaults fun s => ω (t, s)) := by
        by_contra hno
        exact hΦ ⟨_, at_roundFaults hω, hno⟩
      obtain ⟨c, hc, -⟩ := h4 ψ hψ (List.ofFn rs)
      rw [mulVec_mulVec] at hc
      refine ⟨c * (ordProd o (pathCoef W V Φ) ω *ᵥ e) i, funext fun x => ?_⟩
      rw [kronecker_mulVec_withBath, hc, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    · push Not at hω
      obtain ⟨l, hl, hne⟩ := hω
      have h5 : ordProd o (pathCoef W V Φ) ω = 0 := ordProd_eq_zero (h2' l) (by
        unfold pathCoef freeCoef
        rw [ite_eq_right hl, ite_eq_right hne])
      refine ⟨0, funext fun x => ?_⟩
      rw [kronecker_mulVec_withBath, h5, zero_mulVec, zero_smul]
      simp
  choose c hc using key
  refine ⟨∑ ω, c ω, funext fun x => ?_⟩
  rw [bathKraus, h3 (pathCoef W V Φ) rs, Matrix.mul_sum, sum_mulVec, Finset.sum_apply, sum_smul,
    Finset.sum_apply]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_kronecker_mul, Matrix.one_mul]
  exact congrFun (hc ω) x

open scoped ComplexOrder in
/-- **A translation-invariant memory for the toric code with a common environment.** For every
`L ≥ 5000` there is one machine without positions and without a clock, with at most `2 (log₂ L)²`
bits for every site and latency at most `L`, such that for every number `T` of rounds the following
holds. Every location `l` of the physical syndrome extraction acts by an isometry
`∑ a, P a ⊗ W l a` on its qubits and on one environment `E`, which is the same for all locations and
rounds. If this isometry differs from `1 ⊗ V l`, for some matrix `V l`, by an operator of norm at
most `exp(-A)`, `A ≥ 578`, the data qubits, corrected by two copies of the machine, have trace
distance at most `192 T L² exp(-A L^(1/7) / 8)` to the encoded pure state `ψ`, for every dimension
and every initial state `e` of the environment. -/
theorem bath_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T : ℕ) (A : ℝ), 578 ≤ A → ∀ (E : Type) [Fintype E] [DecidableEq E]
        (W : Fin T × Slot L → BathCoef E) (V : Fin T × Slot L → Matrix E E ℂ),
        (∀ l, IsometricAt l.2 (W l)) →
        (∀ l, BoundedAt l.2 (Real.exp (-A)) (W l - freeCoef (V l))) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
        ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (bathState M ℓ W ψ e) ≤
            192 * (T * (L : ℝ) ^ 2 * Real.exp (-(A * (L : ℝ) ^ ((1 : ℝ) / 7) / 8))) := by
  classical
  set m := Nat.log 128 (L / 5000) with hm
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L < 5000 * 128 ^ (m + 1) := by
    have : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h2,
    by omega, fun T A hA E _ _ W V hW hV ψ hψ hψ1 e he => ?_⟩
  set M := planeSweeper m
  set ℓ := 2000 * 128 ^ m + 30
  have hL2 : 2 ≤ L := by omega
  have hΨ := withBath_dotProduct hψ1 he
  -- the amplitudes of the fault paths
  let y : Finset (Fin T × Slot L) → (Fin (T + 1) → Anc L → F2) × E → (Toric.Edge L → F2) → ℂ :=
    fun Φ q x => (bathKraus M ℓ (pathCoef W V Φ) q.1 *ᵥ withBath ψ e) (x, q.2)
  have hsum : ∀ Q q, ∑ Φ with Q ⊆ Φ, y Φ q = fun x =>
      (bathKraus M ℓ (fun l => if l ∈ Q then W l - freeCoef (V l) else W l) q.1 *ᵥ
        withBath ψ e) (x, q.2) := by
    intro Q q
    funext x
    rw [← sum_paths, sum_mulVec, Finset.sum_apply, Finset.sum_apply]
  have hall : ∀ q, ∑ Φ, y Φ q = fun x => (bathKraus M ℓ W q.1 *ᵥ withBath ψ e) (x, q.2) := by
    intro q
    simpa using hsum ∅ q
  have hy : ∀ Q, nsq (fun q => ∑ Φ with Q ⊆ Φ, y Φ q) ≤ (Real.exp (-A) ^ #Q) ^ 2 := by
    intro Q
    simp only [hsum]
    rw [nsq_slice fun rs => bathKraus M ℓ (fun l => if l ∈ Q then W l - freeCoef (V l) else W l)
      rs *ᵥ withBath ψ e, nsq_bathKraus]
    have hb := (bounded_bathMemory (v := fun t s => if (t, s) ∈ Q then W (t, s) -
      freeCoef (V (t, s)) else W (t, s)) (c := fun t s => if (t, s) ∈ Q then Real.exp (-A) else 1)
      fun t s => by
        by_cases hq : (t, s) ∈ Q
        · simp only [hq, ite_true]; exact hV (t, s)
        · simp only [hq, ite_false]
          have h4 := hW (t, s)
          unfold IsometricAt at h4
          unfold BoundedAt
          split_ifs at h4 ⊢
          exacts [(preserves_of_isometry h4).bounded, (preserves_of_isometry h4).bounded]).2
            (withBath ψ e)
    rw [hΨ, Complex.one_re, mul_one, ← Fintype.prod_prod_type (f := fun q : Fin T × Slot L =>
      if q ∈ Q then Real.exp (-A) else 1), prod_ite_mem, univ_inter, prod_const] at hb
    exact hb
  have htotal : ∑ q, star (∑ Φ, y Φ q) ⬝ᵥ ∑ Φ, y Φ q = 1 := by
    have h4 : nsq (fun q => ∑ Φ, y Φ q) = 1 := by
      simp only [hall]
      rw [nsq_slice fun rs => bathKraus M ℓ W rs *ᵥ withBath ψ e, nsq_bathKraus,
        preserves_bathMemory (fun t s => hW (t, s)), hΨ, Complex.one_re]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_sum]; exact h4
    · rw [Complex.im_sum, Complex.one_im]
      exact sum_eq_zero fun q _ =>
        (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg (∑ Φ, y Φ q))).2.symm
  have hstate : bathState M ℓ W ψ e =
      ∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q)) := by
    simp only [hall]; rfl
  obtain ⟨Bad, ε, hexp, hε, hgood⟩ :=
    exists_expands_fails hL2 h2 T (Real.exp_nonneg _) (exp_neg_le_threshold hA)
  rw [hstate]
  have hmain := traceDistance_le_of_amplitudes hψ1 hy (Real.exp_nonneg _) hexp
    (fun Φ hΦ q => good_path (hgood Φ hΦ) W V hψ e q.1 q.2) htotal
  -- the trivial bound
  have htriv : traceDistance (vecMulVec ψ (star ψ))
      (∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q))) ≤ 1 := by
    have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hψ1]
    have htr' : (∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q))).trace = 1 := by
      rw [trace_sum, ← htotal]
      exact sum_congr rfl fun q _ => by rw [trace_vecMulVec, dotProduct_comm]
    refine (IndependentNoise.traceDistance_le_re_trace (posSemidef_vecMulVec_self_star ψ)
      (posSemidef_sum _ fun q _ => posSemidef_vecMulVec_self_star _)
      (htr.trans htr'.symm)).trans ?_
    rw [htr, Complex.one_re]
  set D := traceDistance (vecMulVec ψ (star ψ))
    (∑ q, vecMulVec (∑ Φ, y Φ q) (star (∑ Φ, y Φ q)))
  have h5 := channel_bound_le (T := T) h3 hA (x := 2 / 3 * D) (by linarith) (by linarith)
  linarith

end LocalDecoder.Sweep.Circuit
