/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.RandomSignFailure

/-!
# Random signs: no memory for `α < 1`, for the whole circuit

`random_sign_no_memory` is about one data period applied to a code state. Here are two additions.

* `random_sign_no_memory_fidelity`: the same two code states `ψ` and `φ = Z̄ ψ`. For every positive,
  trace-preserving `R`, one of the two fidelities `⟨ψ| R(N ψ) |ψ⟩`, `⟨φ| R(N φ) |φ⟩` is at most
  `(1 + η L) / 2`. Equivalently, the test "is the output the input?" fails with probability at
  least `(1 - η L) / 2` for one of the two inputs.
* `random_sign_no_memory_circuit`: **the converse for `randomSignState` itself**, for every machine
  `M`, every `ℓ` and every number `T + 1 ≥ 1` of rounds. The couplings are `dataCoupling`:
  `failCoupling` on the pairs of the data period and `0` elsewhere. They are in the class of
  `random_sign_power_law_memory`. With these couplings the syndrome extraction is ideal, so the
  first round leaves a code state unchanged up to its data period, and everything after that period
  is one sign-independent channel `restMap` (`randomSignState_dataCoupling`). The two outputs of
  the circuit have trace distance at most `η L`, and one of them has trace distance at least
  `(1 - η L) / 2` to its input.

With `random_sign_power_law_memory`, the exponent `α = D / 2 = 1` is therefore sharp **for this
circuit and this noise class** (random signs that are new in every period). Other fault-tolerance
schemes are not covered. The critical case `α = 1` also fails, for the capped couplings and every
`lam > 0`, by a refereed paper proof (`docs/research/baths/critical_random_sign.md`); it is not in
Lean. The convergence `η L → 0` (`tendsto_eta_zero`) is slow
near `α = 1` and for small `lam`: with `lam = 1/2`, `η L ≤ 1/2` needs `L ≥ 17` at `α = 1/2` but
`L ≈ 8 · 10⁹` at `α = 0.9` (`docs/audits/audit_vacuity_2026-12-25.md`, round 5).
-/

open Finset Matrix SignExpansions NonMarkovianModel
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot prepK readK matchK dataOperator recordEquiv)

variable {L : ℕ}

/-! ### The fidelity form -/

section Fidelity

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The projector onto two orthonormal vectors is at most `1`. -/
theorem vecMulVec_add_vecMulVec_le_one {ψ φ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hφ : star φ ⬝ᵥ φ = 1) (h : star ψ ⬝ᵥ φ = 0) :
    vecMulVec ψ (star ψ) + vecMulVec φ (star φ) ≤ 1 := by
  have h' : star φ ⬝ᵥ ψ = 0 := by
    rw [← star_star (star φ ⬝ᵥ ψ), star_dotProduct, star_star, h, star_zero]
  set P := vecMulVec ψ (star ψ) + vecMulVec φ (star φ)
  have hP : P * P = P := by
    simp only [P, add_mul, mul_add, vecMulVec_mul_vecMulVec, hψ, hφ, h, h', one_smul, zero_smul,
      vecMulVec_zero]
    abel
  have hH : Pᴴ = P := (isHermitian_vecMulVec ψ).add (isHermitian_vecMulVec φ)
  have h1 : (1 - P)ᴴ * (1 - P) = 1 - P := by
    rw [conjTranspose_sub, conjTranspose_one, hH, sub_mul, mul_sub, mul_sub, hP, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  rw [Matrix.le_iff, ← h1]
  exact posSemidef_conjTranspose_mul_self _

/-- **Two orthonormal states cannot both be recovered.** If `σ` and `τ` are states with trace
distance at most `δ`, then `⟨ψ|σ|ψ⟩ + ⟨φ|τ|φ⟩ ≤ 1 + δ`. -/
theorem fidelity_add_le {ψ φ : n → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1)
    (h : star ψ ⬝ᵥ φ = 0) {σ τ : Matrix n n ℂ} (hσ : σ.PosSemidef) (hτ : τ.PosSemidef)
    (ht : σ.trace = τ.trace) (hτ1 : τ.trace = 1) :
    (vecMulVec ψ (star ψ) * σ).trace.re + (vecMulVec φ (star φ) * τ).trace.re ≤
      1 + traceDistance σ τ := by
  have hle := vecMulVec_add_vecMulVec_le_one hψ hφ h
  have hφ0 : 0 ≤ vecMulVec φ (star φ) := nonneg_iff_posSemidef.2 (posSemidef_vecMulVec_self_star φ)
  have h1 := re_trace_mul_sub_le_traceDistance hσ.isHermitian hτ.isHermitian ht
    (nonneg_iff_posSemidef.2 (posSemidef_vecMulVec_self_star ψ))
    ((le_add_of_nonneg_right hφ0).trans hle)
  have h2 := hτ.re_trace_mul_le_of_le_one hle
  rw [add_mul, trace_add, Complex.add_re, hτ1, Complex.one_re] at h2
  linarith

end Fidelity

theorem posSemidef_periodAverage (g : Slot L → Slot L → ℝ) (χ : (Toric.Edge L → F2) → ℂ) :
    (periodAverage g χ).PosSemidef := by
  refine PosSemidef.smul (posSemidef_sum _ fun ε _ => posSemidef_vecMulVec_self_star _) ?_
  rw [show ((2 : ℂ) ^ Fintype.card (Slot L × Slot L))⁻¹ =
    (((2 : ℝ) ^ Fintype.card (Slot L × Slot L))⁻¹ : ℝ) by push_cast; rfl]
  exact_mod_cast (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ Fintype.card (Slot L × Slot L))⁻¹)

theorem trace_periodAverage (g : Slot L → Slot L → ℝ) {χ : (Toric.Edge L → F2) → ℂ}
    (hχ : star χ ⬝ᵥ χ = 1) : (periodAverage g χ).trace = 1 := by
  rw [← hχ, trace, dotProduct]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply, periodAverage_apply]
  simp [mul_comm]

/-- **The fidelity form of `random_sign_no_memory`.** For the two orthogonal code states `ψ` and
`φ` and every positive, trace-preserving `R`, one of the fidelities `⟨ψ| R(N ψ) |ψ⟩` and
`⟨φ| R(N φ) |φ⟩` is at most `(1 + η L) / 2`, where `N` is one data period averaged over the signs.
It implies the trace-distance form, since `TD(ψψ†, σ) ≥ 1 - ⟨ψ|σ|ψ⟩`. -/
theorem random_sign_no_memory_fidelity [NeZero L] {lam α : ℝ} (hlam : 0 < lam) (hL : 2 ≤ L) :
    ∃ ψ φ : (Toric.Edge L → F2) → ℂ,
      ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧ φ ∈ (toricCode L hL).toStabCode.codeSpace ∧
      star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0 ∧
      ∀ R : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ →ₗ[ℂ]
          Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ,
        (∀ ρ, ρ.PosSemidef → (R ρ).PosSemidef) → (∀ ρ, (R ρ).trace = ρ.trace) →
        (vecMulVec ψ (star ψ) * R (periodAverage (failCoupling lam α) ψ)).trace.re ≤
            (1 + eta lam α L) / 2 ∨
          (vecMulVec φ (star φ) * R (periodAverage (failCoupling lam α) φ)).trace.re ≤
            (1 + eta lam α L) / 2 := by
  obtain ⟨z, ψ, hz, hψ, hφ, hψ1, hφ1, horth⟩ := exists_logical_phase hL
  set φ := Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ
  refine ⟨ψ, φ, hψ, hφ, hψ1, hφ1, horth, fun R hpos htr => ?_⟩
  set g := failCoupling (L := L) lam α
  have hd := traceDistance_failCoupling_le (α := α) hlam hψ1 hz
  have hc := (traceDistance_map_le R hpos htr (isHermitian_periodAverage g ψ)
    (isHermitian_periodAverage g φ)).2
  have h := fidelity_add_le hψ1 hφ1 horth (hpos _ (posSemidef_periodAverage g ψ))
    (hpos _ (posSemidef_periodAverage g φ))
    (by rw [htr, htr, trace_periodAverage g hψ1, trace_periodAverage g hφ1])
    (by rw [htr, trace_periodAverage g hφ1])
  by_contra hno
  rw [not_or, not_le, not_le] at hno
  linarith [hno.1, hno.2]

/-! ### The couplings of the data period -/

section Circuit

variable [NeZero L]

/-- **`failCoupling` on the pairs of the data period, `0` elsewhere.** -/
noncomputable def dataCoupling (lam α : ℝ) (s s' : Slot L) : ℝ :=
  if stepOf s = 6 ∧ stepOf s' = 6 then failCoupling lam α s s' else 0

theorem abs_dataCoupling_le {lam α : ℝ} (hlam : 0 < lam) (s s' : Slot L) :
    |dataCoupling lam α s s'| ≤ lam * (1 + (siteDist s s' : ℝ)) ^ (-α) := by
  unfold dataCoupling
  split_ifs
  · exact abs_failCoupling_le hlam s s'
  · rw [abs_zero]; positivity

omit [NeZero L] in
theorem stepOf_of_mem {k : ℕ} {p : Slot L × Slot L} (hp : p ∈ stepPairs L k) :
    stepOf p.1 = k ∧ stepOf p.2 = k :=
  ⟨(mem_filter.1 (mem_product.1 hp).1).2, (mem_filter.1 (mem_product.1 hp).2).2⟩

/-- In the periods `k < 6` the evolution is the identity. -/
theorem signEvolution_dataCoupling {lam α : ℝ} {k : ℕ} (hk : k < 6) (O : PairErrors L)
    (ε : Slot L × Slot L → Bool) :
    signEvolution wirePauli O.label (dataCoupling lam α) k ε = 1 := by
  rw [signEvolution, timeOrderedExp_const _ zero_le_one, stepExp]
  have h : ∑ p ∈ stepPairs L k, (F2.boolSign ℂ (ε p) * (dataCoupling lam α p.1 p.2 : ℂ)) •
      onSystem Unit (pairPauli wirePauli O.label p) = 0 :=
    sum_eq_zero fun p hp => by
      have h6 : ¬ (stepOf p.1 = 6 ∧ stepOf p.2 = 6) := fun h => by
        have := (stepOf_of_mem hp).1; omega
      simp [dataCoupling, h6]
  rw [h, smul_zero, NormedSpace.exp_zero]

theorem periodAverage_dataCoupling (lam α : ℝ) (χ : (Toric.Edge L → F2) → ℂ) :
    periodAverage (dataCoupling lam α) χ = periodAverage (failCoupling lam α) χ := by
  have h : ∀ ε, signEvolution slotData (zErrors (L := L)).label (dataCoupling lam α) 6 ε =
      signEvolution slotData (zErrors (L := L)).label (failCoupling lam α) 6 ε := fun ε => by
    rw [signEvolution, signEvolution]
    congr 2; funext _
    refine sum_congr rfl fun p hp => ?_
    simp only [dataCoupling, stepOf_of_mem hp, and_self, ite_true]
  simp only [periodAverage, h]


/-! ### The circuit is a channel -/

omit [NeZero L] in
theorem onSystem_conjTranspose_mul {E n m : Type} [Fintype E] [DecidableEq E] [Fintype n]
    (A : Matrix n m ℂ) : (onSystem E A)ᴴ * onSystem E A = onSystem E (Aᴴ * A) := by
  simp only [onSystem, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul]

omit [NeZero L] in
theorem sum_onSystem {E n m R : Type} [DecidableEq E] [Fintype R]
    (A : R → Matrix n m ℂ) : ∑ r, onSystem E (A r) = onSystem E (∑ r, A r) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [onSystem, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

/-- The ideal extraction before the readout. -/
noncomputable def extractK (L : ℕ) : Matrix (Bits L) (Toric.Edge L → F2) ℂ :=
  matchK L .west * (matchK L .south * (matchK L .north * (matchK L .east * prepK L)))

omit [NeZero L] in
theorem dataOperator_symm (r : Anc L → F2) :
    dataOperator ((recordEquiv L).symm r) = readK r * extractK L := by
  have hr : Toric.Extraction.record ((recordEquiv L).symm r) = r :=
    (recordEquiv L).apply_symm_apply _
  rw [Toric.Extraction.dataOperator_factor, hr, extractK]
  simp only [Matrix.mul_assoc]

omit [NeZero L] in
theorem complete_extract :
    ∑ r : Anc L → F2, (readK r * extractK L)ᴴ * (readK r * extractK L) = 1 := by
  simpa only [dataOperator_symm] using complete_dataOperator (L := L)

omit [NeZero L] in
/-- A round whose periods `k < 6` are the identity: the ideal extraction, then the data period. -/
theorem periodRound_of_one {E : Type} [Fintype E] [DecidableEq E]
    {U : ℕ → Matrix (Bits L × E) (Bits L × E) ℂ} (hU : ∀ k < 6, U k = 1)
    (D : Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ) (r : Anc L → F2) :
    periodRound U D r = D * onSystem E (readK r * extractK L) := by
  simp only [periodRound, hU 0 (by norm_num), hU 1 (by norm_num), hU 2 (by norm_num),
    hU 3 (by norm_num), hU 4 (by norm_num), hU 5 (by norm_num), Matrix.one_mul, extractK,
    onSystem, ← mul_kronecker_mul]

omit [NeZero L] in
/-- **The circuit with ideal extraction and unitary data periods is a complete instrument.** -/
theorem complete_periodMemory {E : Type} [Fintype E] [DecidableEq E] :
    ∀ {T : ℕ} {U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ}
      {D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ},
      (∀ t, ∀ k < 6, U t k = 1) → (∀ t, (D t)ᴴ * D t = 1) →
      ∑ rs : Fin (T + 1) → Anc L → F2, (periodMemory U D rs)ᴴ * periodMemory U D rs = 1
  | 0, U, D, _, _ => by
    rw [Fin.sum_univ_fun_cons]
    simp only [Fintype.sum_unique, periodMemory, Fin.cons_zero, onSystem_conjTranspose_mul]
    rw [sum_onSystem, complete_dataOperator]
    exact one_kronecker_one
  | T + 1, U, D, hU, hD => by
    have ih := complete_periodMemory (T := T) (U := fun t => U t.succ) (D := fun t => D t.succ)
      (fun t => hU t.succ) (fun t => hD t.succ)
    rw [Fin.sum_univ_fun_cons]
    have h1 : ∀ (r : Anc L → F2) (rs : Fin (T + 1) → Anc L → F2),
        periodMemory U D (Fin.cons r rs : Fin (T + 2) → Anc L → F2) =
          periodMemory (fun t => U t.succ) (fun t => D t.succ) rs *
            (D 0 * onSystem E (readK r * extractK L)) := by
      intro r rs
      rw [← periodRound_of_one (hU 0)]
      rfl
    simp only [h1]
    calc _ = ∑ r : Anc L → F2, onSystem E ((readK r * extractK L)ᴴ * (readK r * extractK L)) := by
          refine sum_congr rfl fun r _ => ?_
          set Y := D 0 * onSystem E (readK r * extractK L)
          calc _ = ∑ rs : Fin (T + 1) → Anc L → F2, Yᴴ * ((periodMemory (fun t => U t.succ)
                (fun t => D t.succ) rs)ᴴ * periodMemory (fun t => U t.succ)
                  (fun t => D t.succ) rs) * Y :=
                sum_congr rfl fun rs _ => by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
            _ = Yᴴ * Y := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_one]
            _ = _ := by
                rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (D 0)ᴴ, hD,
                  Matrix.one_mul, onSystem_conjTranspose_mul]
      _ = 1 := by rw [sum_onSystem, complete_extract]; exact one_kronecker_one

omit [NeZero L] in
theorem signEvolution_zErrors_unitary (g : Slot L → Slot L → ℝ) (ε : Slot L × Slot L → Bool) :
    (signEvolution slotData (zErrors (L := L)).label g 6 ε)ᴴ *
      signEvolution slotData (zErrors (L := L)).label g 6 ε = 1 := by
  rw [signEvolution_zErrors, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext q
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-! ### The rounds after the first -/

/-- The operators of the rounds after the first, on the data qubits, for the signs `ε` of these
rounds and their records `rs`; the record of the first round is `0`. -/
noncomputable def restKraus {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (g : Slot L → Slot L → ℝ) (ε : Fin T × (Slot L × Slot L) → Bool)
    (rs : Fin (T + 1) → Anc L → F2) : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  (onSystem Unit (Pauli.toMatrix
      (correction M ℓ (T + 1) (List.ofFn (Fin.cons 0 rs : Fin (T + 2) → Anc L → F2)))) *
    periodMemory (fun t k => signEvolution wirePauli (zErrors (L := L)).label g k fun p => ε (t, p))
      (fun t => signEvolution slotData (zErrors (L := L)).label g 6 fun p => ε (t, p)) rs).submatrix
    (fun x => (x, ())) (fun x => (x, ()))

/-- **The rest of the circuit**, averaged over its signs: `X ↦ 2^(-N) Σ K X K†`. -/
noncomputable def restMap {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ)
    (g : Slot L → Slot L → ℝ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ →ₗ[ℂ]
      Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ((2 : ℂ) ^ Fintype.card (Fin T × (Slot L × Slot L)))⁻¹ • ∑ ε, ∑ rs,
    LinearMap.mulLeft ℂ (restKraus M ℓ T g ε rs) ∘ₗ LinearMap.mulRight ℂ (restKraus M ℓ T g ε rs)ᴴ

theorem restMap_apply {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (g : Slot L → Slot L → ℝ)
    (X : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) :
    restMap M ℓ T g X = ((2 : ℂ) ^ Fintype.card (Fin T × (Slot L × Slot L)))⁻¹ •
      ∑ ε, ∑ rs, restKraus M ℓ T g ε rs * X * (restKraus M ℓ T g ε rs)ᴴ := by
  simp [restMap, LinearMap.sum_apply, Matrix.mul_assoc]

theorem complete_restKraus {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (lam α : ℝ)
    (ε : Fin T × (Slot L × Slot L) → Bool) :
    ∑ rs, (restKraus M ℓ T (dataCoupling lam α) ε rs)ᴴ * restKraus M ℓ T (dataCoupling lam α) ε rs
      = 1 := by
  set e : (Toric.Edge L → F2) → (Toric.Edge L → F2) × Unit := fun x => (x, ())
  have he : Function.Bijective e := (Equiv.prodPUnit _).symm.bijective
  have hC : ∀ P : Pauli (Toric.Edge L), (Pauli.toMatrix P)ᴴ * Pauli.toMatrix P = 1 := fun P => by
    have h := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup P)).1
    rwa [star_eq_conjTranspose] at h
  have hK := complete_periodMemory (E := Unit) (T := T)
    (U := fun t k => signEvolution wirePauli (zErrors (L := L)).label (dataCoupling lam α) k
      fun p => ε (t, p))
    (D := fun t => signEvolution slotData (zErrors (L := L)).label (dataCoupling lam α) 6
      fun p => ε (t, p))
    (fun t k hk => signEvolution_dataCoupling hk _ _) fun t => signEvolution_zErrors_unitary _ _
  set K := fun rs : Fin (T + 1) → Anc L → F2 => onSystem Unit (Pauli.toMatrix
      (correction M ℓ (T + 1) (List.ofFn (Fin.cons 0 rs : Fin (T + 2) → Anc L → F2)))) *
    periodMemory (fun t k => signEvolution wirePauli (zErrors (L := L)).label (dataCoupling lam α)
      k fun p => ε (t, p)) (fun t => signEvolution slotData (zErrors (L := L)).label
        (dataCoupling lam α) 6 fun p => ε (t, p)) rs
  have hbig : ∑ rs, (K rs)ᴴ * K rs = 1 := by
    rw [← hK]
    refine sum_congr rfl fun rs _ => ?_
    simp only [K]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (onSystem Unit _)ᴴ,
      onSystem_conjTranspose_mul, hC, show onSystem Unit (1 : Matrix (Toric.Edge L → F2)
        (Toric.Edge L → F2) ℂ) = 1 from one_kronecker_one, Matrix.one_mul]
  have hR : ∀ rs, restKraus M ℓ T (dataCoupling lam α) ε rs = (K rs).submatrix e e := fun rs => rfl
  simp only [hR]
  calc _ = ∑ rs, ((K rs)ᴴ * K rs).submatrix e e :=
        sum_congr rfl fun rs _ => by
          rw [conjTranspose_submatrix]; exact (submatrix_mul (K rs)ᴴ (K rs) e e e he).symm
    _ = (∑ rs, (K rs)ᴴ * K rs).submatrix e e := by ext; simp [Matrix.sum_apply]
    _ = 1 := by rw [hbig, submatrix_one e he.1]

theorem two_pow_inv_nonneg (N : ℕ) : (0 : ℂ) ≤ ((2 : ℂ) ^ N)⁻¹ := by
  rw [show ((2 : ℂ) ^ N)⁻¹ = (((2 : ℝ) ^ N)⁻¹ : ℝ) by push_cast; rfl]
  exact_mod_cast (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)

theorem restMap_posSemidef {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (lam α : ℝ)
    (X : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) (hX : X.PosSemidef) :
    (restMap M ℓ T (dataCoupling lam α) X).PosSemidef := by
  rw [restMap_apply]
  exact PosSemidef.smul (posSemidef_sum _ fun ε _ => posSemidef_sum _ fun rs _ =>
    hX.mul_mul_conjTranspose_same _) (two_pow_inv_nonneg _)

theorem restMap_trace {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (lam α : ℝ)
    (X : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ) :
    (restMap M ℓ T (dataCoupling lam α) X).trace = X.trace := by
  rw [restMap_apply, trace_smul, trace_sum]
  have h : ∀ ε, (∑ rs, restKraus M ℓ T (dataCoupling lam α) ε rs * X *
      (restKraus M ℓ T (dataCoupling lam α) ε rs)ᴴ).trace = X.trace := fun ε => by
    rw [trace_sum]
    calc _ = ∑ rs, (((restKraus M ℓ T (dataCoupling lam α) ε rs)ᴴ *
          restKraus M ℓ T (dataCoupling lam α) ε rs) * X).trace :=
          sum_congr rfl fun rs _ => by rw [trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_assoc]
      _ = _ := by rw [← trace_sum, ← Matrix.sum_mul, complete_restKraus, Matrix.one_mul]
  simp only [h, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
    smul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]


/-! ### The first round -/

omit [NeZero L] in
theorem sum_signs_succ {X P : Type} [AddCommMonoid X] [Fintype P] [DecidableEq P] (T : ℕ)
    (F : (Fin (T + 1) × P → Bool) → X) :
    ∑ ε, F ε = ∑ ε₀ : P → Bool, ∑ ε : Fin T × P → Bool,
      F fun q => (Fin.cons ε₀ (fun t p => ε (t, p)) : Fin (T + 1) → P → Bool) q.1 q.2 := by
  rw [← (Equiv.curry (Fin (T + 1)) P Bool).symm.sum_comp F, Fin.sum_univ_fun_cons]
  refine sum_congr rfl fun ε₀ _ => ?_
  rw [← (Equiv.curry (Fin T) P Bool).sum_comp]
  rfl

/-- The data qubits after the data period of the first round, for its signs `ε₀`. -/
noncomputable def firstVec (g : Slot L → Slot L → ℝ) (ψ : (Toric.Edge L → F2) → ℂ)
    (ε₀ : Slot L × Slot L → Bool) : (Toric.Edge L → F2) → ℂ :=
  fun x => (signEvolution slotData (zErrors (L := L)).label g 6 ε₀ *ᵥ
    withBath ψ fun _ : Unit => 1) (x, ())

/-- **The first round on a code state**: the extraction is ideal, so only the record `0` occurs,
and then the data period acts. -/
theorem periodKraus_first {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (lam α : ℝ) (hL : 2 ≤ L)
    {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace)
    (ε₀ : Slot L × Slot L → Bool) (ε : Fin T × (Slot L × Slot L) → Bool) (r : Anc L → F2)
    (rs : Fin (T + 1) → Anc L → F2) (x : Toric.Edge L → F2) (u : Unit) :
    (periodKraus M ℓ (fun t k => signEvolution wirePauli (zErrors (L := L)).label
        (dataCoupling lam α) k fun p =>
          (Fin.cons ε₀ (fun t p => ε (t, p)) : Fin (T + 1) → _ → Bool) t p)
      (fun t => signEvolution slotData (zErrors (L := L)).label (dataCoupling lam α) 6 fun p =>
          (Fin.cons ε₀ (fun t p => ε (t, p)) : Fin (T + 1) → _ → Bool) t p)
      (Fin.cons r rs) *ᵥ withBath ψ fun _ : Unit => 1) (x, u) =
      if r = 0 then (restKraus M ℓ T (dataCoupling lam α) ε rs *ᵥ
        firstVec (dataCoupling lam α) ψ ε₀) x else 0 := by
  have hψ0 := hψ
  rw [← (Toric.checks_generate hL).syndromeSpace_zero] at hψ0
  have hdata : (readK r * extractK L) *ᵥ ψ = if r = 0 then ψ else 0 := by
    have hr : Toric.Extraction.record ((recordEquiv L).symm r) = r :=
      (recordEquiv L).apply_symm_apply _
    rw [← dataOperator_symm, Toric.Extraction.dataOperator_on_syndromeSpace hL _ 0 hψ0, hr]
  have hS : onSystem Unit (readK r * extractK L) *ᵥ (withBath ψ fun _ : Unit => 1) =
      withBath ((readK r * extractK L) *ᵥ ψ) fun _ : Unit => 1 := by
    funext ⟨y, v⟩
    rw [kronecker_mulVec_withBath, one_mulVec]
    rfl
  rw [periodKraus, show ∀ U D, periodMemory U D (Fin.cons r rs : Fin (T + 2) → Anc L → F2) =
      periodMemory (fun t => U t.succ) (fun t => D t.succ) rs * periodRound (U 0) (D 0) r from
    fun _ _ => rfl, periodRound_of_one fun k hk => signEvolution_dataCoupling hk _ _,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS, hdata]
  split_ifs with hr
  · subst hr
    cases u
    simp only [restKraus, mulVec, dotProduct, submatrix_apply, Fintype.sum_prod_type,
      Fintype.sum_unique, firstVec, Fin.cons_zero, Fin.cons_succ, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
  · have h0 : (withBath (0 : (Toric.Edge L → F2) → ℂ) fun _ : Unit => 1) = 0 := by
      funext q; simp [withBath]
    rw [h0, mulVec_zero, mulVec_zero, mulVec_zero, Pi.zero_apply]


/-- **The circuit is the rest of the circuit applied after one data period.** For the couplings
`dataCoupling`, a code state `ψ` and `T + 1` rounds, the output of `randomSignState` is
`restMap` applied to `periodAverage ψ`. -/
theorem randomSignState_dataCoupling {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ) (lam α : ℝ)
    (hL : 2 ≤ L) {ψ : (Toric.Edge L → F2) → ℂ} (hψ : ψ ∈ (toricCode L hL).toStabCode.codeSpace) :
    randomSignState M ℓ (T + 1) zErrors (dataCoupling lam α) ψ =
      restMap M ℓ T (dataCoupling lam α) (periodAverage (dataCoupling lam α) ψ) := by
  have hstate : ∀ (ε₀ : Slot L × Slot L → Bool) (ε : Fin T × (Slot L × Slot L) → Bool),
      periodState M ℓ (fun t k => signEvolution wirePauli (zErrors (L := L)).label
          (dataCoupling lam α) k fun p =>
          (Fin.cons ε₀ (fun t p => ε (t, p)) : Fin (T + 1) → _ → Bool) t p)
        (fun t => signEvolution slotData (zErrors (L := L)).label (dataCoupling lam α) 6 fun p =>
          (Fin.cons ε₀ (fun t p => ε (t, p)) : Fin (T + 1) → _ → Bool) t p) ψ (fun _ : Unit => 1) =
      ∑ rs, restKraus M ℓ T (dataCoupling lam α) ε rs *
        vecMulVec (firstVec (dataCoupling lam α) ψ ε₀) (star (firstVec (dataCoupling lam α) ψ ε₀)) *
        (restKraus M ℓ T (dataCoupling lam α) ε rs)ᴴ := by
    intro ε₀ ε
    rw [periodState, Fintype.sum_prod_type, Fin.sum_univ_fun_cons]
    simp only [Fintype.sum_unique, periodKraus_first M ℓ T lam α hL hψ ε₀ ε]
    rw [sum_eq_single (0 : Anc L → F2) (fun r _ hr => sum_eq_zero fun rs _ => by simp [hr]; rfl)
      (by simp)]
    refine sum_congr rfl fun rs _ => ?_
    simp only [ite_true]
    rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]
  rw [randomSignState, sum_signs_succ]
  simp only [hstate]
  rw [restMap_apply, periodAverage]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sum, smul_smul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun ε _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun rs _ => sum_congr rfl fun ε₀ _ => ?_
  congr 1
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [add_mul, one_mul, pow_add, mul_inv]

/-- **Random signs: no memory for `α < 1`, for the whole circuit.** Let `lam > 0`, `α` real and
`L ≥ 2`. The couplings `dataCoupling lam α` (`failCoupling` on the pairs of the data period, `0`
elsewhere) are in the class of `random_sign_power_law_memory`, with the terms `Z_s Z_{s'}`. There
are two orthogonal code states `ψ` and `φ` such that, for every machine `M`, every `ℓ` and every
number `T + 1 ≥ 1` of rounds, the outputs of `randomSignState` (the circuit, the records and the
correction, averaged over the signs) have trace distance at most `eta lam α L`, and one of them has
trace distance at least `(1 - eta lam α L) / 2` to its input. For `α < 1`, `eta lam α L → 0`
(`tendsto_eta_zero`), so no memory of the form of `random_sign_power_law_memory` holds. -/
theorem random_sign_no_memory_circuit {lam α : ℝ} (hlam : 0 < lam) (hL : 2 ≤ L) :
    (∀ s s' : Slot L, |dataCoupling lam α s s'| ≤ lam * (1 + (siteDist s s' : ℝ)) ^ (-α)) ∧
    ∃ ψ φ : (Toric.Edge L → F2) → ℂ,
      ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧ φ ∈ (toricCode L hL).toStabCode.codeSpace ∧
      star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0 ∧
      ∀ {B : Type} (M : InvariantMachine 2 B) (ℓ T : ℕ),
        traceDistance (randomSignState M ℓ (T + 1) zErrors (dataCoupling lam α) ψ)
          (randomSignState M ℓ (T + 1) zErrors (dataCoupling lam α) φ) ≤ eta lam α L ∧
        ((1 - eta lam α L) / 2 ≤ traceDistance (vecMulVec ψ (star ψ))
            (randomSignState M ℓ (T + 1) zErrors (dataCoupling lam α) ψ) ∨
          (1 - eta lam α L) / 2 ≤ traceDistance (vecMulVec φ (star φ))
            (randomSignState M ℓ (T + 1) zErrors (dataCoupling lam α) φ)) := by
  obtain ⟨z, ψ, hz, hψ, hφ, hψ1, hφ1, horth⟩ := exists_logical_phase hL
  set φ := Pauli.toMatrix (Pauli.ofZ z) *ᵥ ψ
  refine ⟨abs_dataCoupling_le hlam, ψ, φ, hψ, hφ, hψ1, hφ1, horth, fun M ℓ T => ?_⟩
  set g := failCoupling (L := L) lam α
  set R := restMap M ℓ T (dataCoupling (L := L) lam α)
  have hpos := restMap_posSemidef (L := L) M ℓ T lam α
  have htr := restMap_trace (L := L) M ℓ T lam α
  rw [randomSignState_dataCoupling M ℓ T lam α hL hψ,
    randomSignState_dataCoupling M ℓ T lam α hL hφ,
    periodAverage_dataCoupling, periodAverage_dataCoupling]
  have hd := traceDistance_failCoupling_le (α := α) hlam hψ1 hz
  obtain ⟨hRψ, hc⟩ := traceDistance_map_le R hpos htr (isHermitian_periodAverage g ψ)
    (isHermitian_periodAverage g φ)
  have hRφ := (traceDistance_map_le R hpos htr (isHermitian_periodAverage g φ)
    (isHermitian_periodAverage g ψ)).1
  refine ⟨hc.trans hd, ?_⟩
  have h1 := traceDistance_triangle (isHermitian_vecMulVec ψ) (isHermitian_vecMulVec φ) hRψ
  have h2 := traceDistance_triangle hRψ (isHermitian_vecMulVec φ) hRφ
  rw [traceDistance_of_orthogonal hψ1 hφ1 horth] at h1
  rw [traceDistance_comm (R (periodAverage g φ))] at h2
  by_contra hno
  rw [not_or, not_le, not_le] at hno
  linarith [hno.1, hno.2, hc.trans hd]

end Circuit

/-! ### The dichotomy at `2α = D` -/

/-- **Random signs: the dichotomy at `2α = D = 2`, the failure side.** For the toric code with
pair couplings `ε s s' g s s' O s s'`, fresh independent uniform signs `ε = ±1` in every period and
`|g s s'| ≤ lam (1 + d(s, s'))^(-α)`:

* `α > 1`: memory. `random_sign_power_law_memory` gives, for `lam` small enough, one machine `M`
  and `ℓ` for every side `L ≥ 5000` such that for **every** noise of the class and every code state
  the output of `T` rounds is within `2 (T + 1) L² exp(-A L^(1/7) / 63)` of the input.
* `α < 1`: no memory (this theorem). For every `lam > 0` there is no bound `ε_L → 0` such that, for
  all large sides `L`, some machine `M` and some `ℓ` keep **every** noise of the class within `ε_L`
  of every code state, even for a single round. The noise that defeats them is
  `dataCoupling lam α` with the terms `Z_s Z_{s'}` (`random_sign_no_memory_circuit`), and
  `η L → 0` (`tendsto_eta_zero`).
* `α = 1`: no memory either, for the capped couplings and every `lam > 0`, by a refereed paper
  proof (`docs/research/baths/critical_random_sign.md`, `referee_critical_random_sign.md`); it is
  not in Lean.

The side is written `n + 2`, so that `n + 2 ≥ 2`. -/
theorem random_sign_no_uniform_memory {lam α : ℝ} (hlam : 0 < lam) (hα : α < 1) (ε : ℕ → ℝ)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    ¬ ∀ᶠ n in Filter.atTop, ∃ (B : Type) (M : InvariantMachine 2 B) (ℓ : ℕ),
      ∀ (O : PairErrors (n + 2)) (g : Slot (n + 2) → Slot (n + 2) → ℝ),
        (∀ s s', |g s s'| ≤ lam * (1 + (siteDist s s' : ℝ)) ^ (-α)) →
        ∀ ψ ∈ (toricCode (n + 2) (Nat.le_add_left 2 n)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (randomSignState M ℓ 1 O g ψ) ≤ ε (n + 2) := by
  intro h
  have hη := (tendsto_eta_zero hlam hα).comp (Filter.tendsto_add_atTop_nat 2)
  have hε' := hε.comp (Filter.tendsto_add_atTop_nat 2)
  have h3 : (0 : ℝ) < 1 / 3 := by norm_num
  obtain ⟨n, hn, hηn, hεn⟩ :=
    (h.and ((hη.eventually (gt_mem_nhds h3)).and (hε'.eventually (gt_mem_nhds h3)))).exists
  obtain ⟨B, M, ℓ, hmem⟩ := hn
  obtain ⟨hclass, ψ, φ, hψ, hφ, hψ1, hφ1, -, hall⟩ :=
    random_sign_no_memory_circuit (L := n + 2) hlam (Nat.le_add_left 2 n) (α := α)
  have h1 := hmem zErrors _ hclass ψ hψ hψ1
  have h2 := hmem zErrors _ hclass φ hφ hφ1
  simp only [Function.comp_apply] at hηn hεn
  rcases (hall M ℓ 0).2 with h4 | h4 <;> linarith

end LocalDecoder.Sweep.Circuit
