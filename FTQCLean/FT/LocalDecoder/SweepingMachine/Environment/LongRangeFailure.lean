/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.OrderedAncillas
import QICLean.Analysis.TraceNorm.PureStateTraceDistance

/-!
# No memory for slowly decaying interactions

`power_law_memory` is a local memory for the toric code with noise whose pair terms have norm at
most `lam (1 + d)^(-α)`, for every `α > 2` and small `lam`. Here is the converse for this class of
noise.

* `power_law_no_memory`: **for every `α ≤ 2` and every `lam > 0`, however small, and all large `L`,
  there is noise in this class that no recovery can correct.** The noise acts in the first period of
  the first round only, and the environment is one qubit. The data qubits and all records have the
  same joint state for two orthogonal code states. So for any map from records and data to a state
  of the data, also one that knows the noise, one of the two code states has trace distance at least
  `1 / 2` to the result.
* `power_law_no_machine`: the special case of the machines of `power_law_memory`.

## Proof

The face ancillas are prepared in `|0⟩`. The noise couples `X_e`, for the data qubits `e` of a
logical operator `X̄`, to `Z_u` for all face ancillas `u`. As `Z_u = 1` for all of them, the fields
of distant ancillas add up (`OrderedAncillas.lean`). The sum of `(1 + d)^(-α)` over the ancillas
grows without a bound with `L` if `α ≤ 2`, so the field can be exactly the one that applies `X̄`. A
qubit of the environment in the state `(|0⟩ + |1⟩) / √2` decides if this happens. So both `ψ` and
`X̄ψ` become the equal mixture of `ψ` and `X̄ψ`.

## What this says and what it does not say

* The noise is the worst case in the class. The couplings are chosen for the code, and their signs
  are all the same. The theorem does not say that a natural interaction, for example
  `lam ∑ d^(-α) Z_i Z_j`, destroys the memory.
* All terms of this noise are products of two Pauli operators at different qubits and an operator of
  the environment. If parts on one qubit were allowed, the statement would be trivial, because many
  weak terms on one qubit are one strong term.
* What matters is the sum of the strengths at a location, not the exponent: `pair_memory` allows
  every `α` if this sum is small.
* It is a statement for large `L`. For `α = 2` the necessary size grows exponentially with
  `1 / lam`.

## Comparison

D. Aharonov, A. Kitaev and J. Preskill, arXiv:quant-ph/0510231, prove that an exponent larger than
the dimension is sufficient for a threshold. They do not discuss smaller exponents, and they do not
pose this as a problem. A. Fowler and J. Martinis, arXiv:1401.2466, remark for stochastic errors of
pairs of qubits with probability `p / r²` that the surface code has no threshold, with a heuristic
argument and numerical data. So the result is expected. We found no earlier proof; our search was
short.
-/

open Finset Matrix PeriodAmplitudes PeriodHamiltonian PeriodEvents NonMarkovianModel
open scoped Kronecker Matrix.Norms.L2Operator

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot matchK prepK readK dataOperator recordEquiv)

variable {L T : ℕ}

/-! ### The state of records and data -/

/-- **The state of the data qubits with the records `rs`**, before any correction. It is not
normalized: its trace is the probability of the records. -/
noncomputable def recordState {E : Type} [Fintype E] [DecidableEq E]
    (U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (rs : Fin (T + 1) → Anc L → F2) (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  ∑ i, vecMulVec (fun x => (periodMemory U D rs *ᵥ withBath ψ e) (x, i))
    (star fun x => (periodMemory U D rs *ᵥ withBath ψ e) (x, i))

/-- The state `(|0⟩ + |1⟩) / √2` of the environment. -/
noncomputable def plusState : Bool → ℂ := fun _ => ((√2)⁻¹ : ℝ)

theorem plusState_unit : star plusState ⬝ᵥ plusState = 1 := by
  have h : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [dotProduct, Fintype.sum_bool, Pi.star_apply, plusState, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add, h]
  norm_num

theorem controlledFlip_empty {D : Type} [Fintype D] [DecidableEq D] :
    controlledFlip (∅ : Finset D) = 1 := by
  rw [← stepExp_flipSet, sum_empty, stepExp, smul_zero, NormedSpace.exp_zero]

/-- A round without noise. -/
noncomputable def idealRound (r : Anc L → F2) :
    Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
  readK r * (matchK L .west * (matchK L .south * (matchK L .north * (matchK L .east * prepK L))))

theorem periodRound_eq {U : ℕ → Matrix (Bits L × Bool) (Bits L × Bool) ℂ}
    {D : Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ}
    {S : Finset (Toric.Edge L)} (hU : ∀ k ≠ 0, U k = 1) (hD : D = 1)
    (h0 : U 0 * onSystem Bool (prepK L) = onSystem Bool (prepK L) * controlledFlip S)
    (r : Anc L → F2) : periodRound U D r = onSystem Bool (idealRound r) * controlledFlip S := by
  unfold periodRound idealRound
  rw [hU 1 (by norm_num), hU 2 (by norm_num), hU 3 (by norm_num), hU 4 (by norm_num),
    hU 5 (by norm_num), hD, h0]
  simp only [Matrix.one_mul, onSystem, ← Matrix.mul_assoc, ← mul_kronecker_mul]

/-- Rounds without noise act on the data qubits only. -/
theorem exists_periodMemory_eq {U : ℕ → Matrix (Bits L × Bool) (Bits L × Bool) ℂ}
    {D : Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ}
    (hU : ∀ k ≠ 0, U k = 1) (hD : D = 1)
    (h0 : U 0 * onSystem Bool (prepK L) = onSystem Bool (prepK L)) :
    ∀ {T : ℕ} (rs : Fin (T + 1) → Anc L → F2),
      ∃ A, periodMemory (T := T) (fun _ => U) (fun _ => D) rs = onSystem Bool A
  | 0, _ => ⟨_, rfl⟩
  | T + 1, rs => by
      obtain ⟨A, hA⟩ := exists_periodMemory_eq hU hD h0 fun t => rs t.succ
      refine ⟨A * idealRound (rs 0), ?_⟩
      rw [periodMemory, hA, periodRound_eq (S := ∅) hU hD (by
        rw [controlledFlip_empty, Matrix.mul_one, h0]), controlledFlip_empty, Matrix.mul_one,
        ← mul_kronecker_mul, Matrix.one_mul]

/-- A circuit `A` after a flip that is controlled by the environment: the state of the data has two
terms, no flip and flip. -/
theorem sum_controlledFlip {D N : Type} [Fintype D] [DecidableEq D] (S : Finset D)
    (A : Matrix (N → F2) (D → F2) ℂ) (ψ : (D → F2) → ℂ) :
    ∑ i, vecMulVec (fun x => ((onSystem Bool A * controlledFlip S) *ᵥ withBath ψ plusState) (x, i))
      (star fun x => ((onSystem Bool A * controlledFlip S) *ᵥ withBath ψ plusState) (x, i)) =
      (2 : ℂ)⁻¹ • (vecMulVec (A *ᵥ ψ) (star (A *ᵥ ψ)) +
        vecMulVec (A *ᵥ flipSet S *ᵥ ψ) (star (A *ᵥ flipSet S *ᵥ ψ))) := by
  have hs : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hc : (-Complex.I) ^ #S * star ((-Complex.I) ^ #S) = 1 := by
    rw [star_pow, ← mul_pow]; simp
  have h1 : ∀ x i, ((onSystem Bool A * controlledFlip S) *ᵥ withBath ψ plusState) (x, i) =
      (A *ᵥ ψ) x * (coproj *ᵥ plusState) i +
        (-Complex.I) ^ #S * (A *ᵥ flipSet S *ᵥ ψ) x * (proj *ᵥ plusState) i := by
    intro x i
    rw [controlledFlip, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, add_mulVec, Pi.add_apply,
      kronecker_mulVec_withBath, kronecker_mulVec_withBath, Matrix.mul_smul, smul_mulVec,
      ← mulVec_mulVec]
    rfl
  ext x y
  simp only [Fintype.sum_bool, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, h1,
    Matrix.smul_apply, smul_eq_mul, mulVec_diagonal, coproj, proj, plusState]
  simp only [ite_true, Bool.false_eq_true, ite_false, zero_mul, one_mul, mul_zero, zero_add,
    add_zero, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [Complex.star_def] at hc
  linear_combination ((A *ᵥ ψ) x * (starRingEnd ℂ) ((A *ᵥ ψ) y)) * hs +
    ((A *ᵥ flipSet S *ᵥ ψ) x * (starRingEnd ℂ) ((A *ᵥ flipSet S *ᵥ ψ) y) *
      (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ)) * hc +
    ((A *ᵥ flipSet S *ᵥ ψ) x * (starRingEnd ℂ) ((A *ᵥ flipSet S *ᵥ ψ) y)) * hs

/-- The two terms of the state: no flip and flip. -/
theorem recordState_eq {U : Fin T → ℕ → Matrix (Bits L × Bool) (Bits L × Bool) ℂ}
    {D : Fin T → Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ}
    {rs : Fin (T + 1) → Anc L → F2} {S : Finset (Toric.Edge L)}
    {A : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ}
    (h : periodMemory U D rs = onSystem Bool A * controlledFlip S)
    (ψ : (Toric.Edge L → F2) → ℂ) :
    recordState U D rs ψ plusState = (2 : ℂ)⁻¹ • (vecMulVec (A *ᵥ ψ) (star (A *ᵥ ψ)) +
      vecMulVec (A *ᵥ flipSet S *ᵥ ψ) (star (A *ᵥ flipSet S *ᵥ ψ))) := by
  rw [recordState, h]
  exact sum_controlledFlip S A ψ

/-- **The records and the data do not distinguish `ψ` and `X̄ψ`.** -/
theorem recordState_flip {U : Fin T → ℕ → Matrix (Bits L × Bool) (Bits L × Bool) ℂ}
    {D : Fin T → Matrix ((Toric.Edge L → F2) × Bool) ((Toric.Edge L → F2) × Bool) ℂ}
    {rs : Fin (T + 1) → Anc L → F2} {S : Finset (Toric.Edge L)}
    {A : Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ}
    (h : periodMemory U D rs = onSystem Bool A * controlledFlip S)
    (ψ : (Toric.Edge L → F2) → ℂ) :
    recordState U D rs (flipSet S *ᵥ ψ) plusState = recordState U D rs ψ plusState := by
  rw [recordState_eq h, recordState_eq h, mulVec_mulVec ψ (flipSet S) (flipSet S),
    flipSet_mul_self, one_mulVec, add_comm]

/-! ### Two orthogonal code states -/

open scoped ComplexOrder in
/-- There are a set `S` of data qubits and a code state `ψ` such that `X` at all qubits in `S` gives
a code state orthogonal to `ψ`. -/
theorem exists_logical_flip (hL : 2 ≤ L) : ∃ (S : Finset (Toric.Edge L))
    (ψ : (Toric.Edge L → F2) → ℂ), ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧
      flipSet S *ᵥ ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧ star ψ ⬝ᵥ ψ = 1 ∧
      star (flipSet S *ᵥ ψ) ⬝ᵥ (flipSet S *ᵥ ψ) = 1 ∧ star ψ ⬝ᵥ (flipSet S *ᵥ ψ) = 0 := by
  classical
  let o : Toric.Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let x := Toric.dualLoops o (1, 0)
  let z := Toric.loops o (1, 0)
  let S : Finset (Toric.Edge L) := univ.filter fun e => x e = 1
  have hS : ∑ e ∈ S, Pi.single e (1 : F2) = x := by
    funext e
    rw [Finset.sum_apply, sum_filter]
    simp only [Pi.single_apply, ← ite_and]
    rcases F2.eq_zero_or_eq_one (x e) with h | h
    · rw [h]
      refine sum_eq_zero fun a _ => ite_eq_right ?_
      rintro ⟨h1, rfl⟩
      exact absurd (h.symm.trans h1) (by decide)
    · rw [sum_eq_single_of_mem e (mem_univ _) fun a _ ha => ite_eq_right fun h' => ha h'.2.symm]
      simp [h]
  have hcode : ∀ {P : Pauli (Toric.Edge L)}, Pauli.syndrome (Toric.checks hL) P = 0 →
      ∀ {φ}, φ ∈ (toricCode L hL).toStabCode.codeSpace →
        Pauli.toMatrix P *ᵥ φ ∈ (toricCode L hL).toStabCode.codeSpace := by
    intro P hP φ hφ
    rw [← (Toric.checks_generate hL).syndromeSpace_zero] at hφ ⊢
    simpa [hP] using Pauli.toMatrix_mulVec_mem_syndromeSpace P hφ
  have hX : Pauli.syndrome (Toric.checks hL) (Pauli.ofX x) = 0 := by
    rw [Toric.syndrome_checks]
    funext a
    rcases a with a | a
    · simp
    · simp [x, Toric.plaquetteBoundary, Toric.dualLoops, Toric.boundary_loops]
  have hZ : Pauli.syndrome (Toric.checks hL) (Pauli.ofZ z) = 0 := by
    rw [Toric.syndrome_checks]
    funext a
    rcases a with a | a
    · simp [z, Toric.boundary_loops]
    · simp [Toric.plaquetteBoundary, Toric.dualChain, Toric.boundary]
  -- an eigenvector of the logical `Z`
  let M : Unit → Pauli (Toric.Edge L) := fun _ => Pauli.ofZ z
  obtain ⟨φ, hφ, hφ0, s, hs⟩ : ∃ φ ∈ (toricCode L hL).toStabCode.codeSpace, φ ≠ 0 ∧
      ∃ s, φ ∈ Pauli.syndromeSpace M s := by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (toricCode L hL).toStabCode.codeSpace_ne_bot
    set Zm := Pauli.toMatrix (Pauli.ofZ z)
    have hZZ : Zm *ᵥ Zm *ᵥ v = v := by
      rw [mulVec_mulVec, ← map_mul, ← GenPauli.ofZ_add, F2.vec_add_self, GenPauli.ofZ_zero,
        map_one, one_mulVec]
    by_cases h : v + Zm *ᵥ v = 0
    · refine ⟨v, hv, hv0, 1, fun _ => ?_⟩
      change Zm *ᵥ v = _
      rw [eq_neg_of_add_eq_zero_right h]
      simp [show (1 : F2).val = 1 from rfl]
    · refine ⟨v + Zm *ᵥ v, Submodule.add_mem _ hv (hcode hZ hv), h, 0, fun _ => ?_⟩
      change Zm *ᵥ (v + Zm *ᵥ v) = _
      rw [mulVec_add, hZZ, add_comm]
      simp
  -- normalization
  obtain ⟨c, hc⟩ : ∃ c : ℂ, star (c • φ) ⬝ᵥ (c • φ) = 1 := by
    have h1 : 0 < star φ ⬝ᵥ φ := dotProduct_star_self_pos_iff.2 hφ0
    obtain ⟨h2, h3⟩ := Complex.pos_iff.1 h1
    refine ⟨((√(star φ ⬝ᵥ φ).re)⁻¹ : ℝ), ?_⟩
    have h4 : star φ ⬝ᵥ φ = ((star φ ⬝ᵥ φ).re : ℂ) := Complex.ext rfl (by simpa using h3.symm)
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, h4, Complex.star_def,
      Complex.conj_ofReal, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← mul_inv, Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
    rfl
  have hflip : flipSet S = Pauli.toMatrix (Pauli.ofX x) := by rw [flipSet, hS]
  have hψs := Submodule.smul_mem _ c hs
  refine ⟨S, c • φ, Submodule.smul_mem _ c hφ, ?_, hc, ?_, ?_⟩
  · rw [hflip]
    exact hcode hX (Submodule.smul_mem _ c hφ)
  · have hU := (Unitary.mem_iff.1 (Pauli.toMatrix_mem_unitaryGroup (Pauli.ofX x))).1
    rw [star_eq_conjTranspose, ← hflip] at hU
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec, hc]
  · rw [hflip]
    refine Pauli.star_dotProduct_eq_zero_of_mem_syndromeSpace (M := M) (s := s)
      (s' := s + Pauli.syndrome M (Pauli.ofX x)) (fun _ => ?_) ?_ hψs
      (Pauli.toMatrix_mulVec_mem_syndromeSpace _ hψs)
    · rw [Pauli.isHermitian_iff_phase]; simp [M]
    · intro h
      have h1 : Pauli.syndrome M (Pauli.ofX x) () = 0 := by
        have := congrFun h ()
        simpa using this
      have h2 : x ⬝ᵥ z = 1 := by
        rw [Toric.dualLoops_dotProduct_loops]; simp
      rw [Pauli.syndrome_apply] at h1
      have h3 : z ⬝ᵥ x = 0 := by simpa [M, Symp.form_apply] using h1
      rw [dotProduct_comm, h2] at h3
      exact absurd h3 (by decide)

/-! ### The strength of the field -/

/-- **The sum over the face ancillas has no bound**, for every exponent `α ≤ 2`. -/
theorem exists_field_ge {α lam : ℝ} (hα : α ≤ 2) (hlam : 0 < lam) : ∃ L₀ : ℕ, ∀ L [NeZero L],
    L₀ ≤ L → ∀ e : Toric.Edge L, Real.pi / 2 ≤
      ∑ u, lam * (1 + (siteDist (dataSlot e) (faceSlot u) : ℝ)) ^ (-α) := by
  classical
  obtain ⟨N, hN⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (2 * Real.pi / lam)).exists
  refine ⟨N + 1, fun L _ hL e => ?_⟩
  set x := (edgeAt.symm e).1
  let φ : (Σ _ : ℕ, ℕ) → Toric.Site L := fun p =>
    faceAt ![x 0 + ((p.1 + 1 : ℕ) : ZMod L), x 1 + (p.2 : ZMod L)]
  let I : Finset (Σ _ : ℕ, ℕ) := (range N).sigma fun r => range (r + 1)
  have hI : ∀ p ∈ I, p.1 < N ∧ p.2 ≤ p.1 := fun p hp => by
    simp only [I, mem_sigma, mem_range] at hp; omega
  have hinj : ∀ p ∈ I, ∀ p' ∈ I, φ p = φ p' → p = p' := by
    intro p hp p' hp' h
    have h1 := faceAt.injective h
    have h2 := add_left_cancel (show x 0 + ((p.1 + 1 : ℕ) : ZMod L) =
      x 0 + ((p'.1 + 1 : ℕ) : ZMod L)
      from congrFun h1 0)
    have h3 := add_left_cancel (show x 1 + (p.2 : ZMod L) = x 1 + (p'.2 : ZMod L)
      from congrFun h1 1)
    have := hI p hp
    have := hI p' hp'
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h2 h3
    exact Sigma.ext (by omega) (heq_of_eq h3)
  have hdist : ∀ p ∈ I, siteDist (dataSlot e) (faceSlot (φ p)) ≤ p.1 + 1 := by
    intro p hp
    have h1 := hI p hp
    have h2 : siteAt (.inl (.inr (φ p)) : Toric.Extraction.Wire L) =
        ![x 0 + ((p.1 + 1 : ℕ) : ZMod L), x 1 + (p.2 : ZMod L)] := faceAt.symm_apply_apply _
    refine max_le (ringDist_le ⟨((p.1 + 1 : ℕ) : ℤ), by rw [Nat.abs_cast], ?_⟩)
      (ringDist_le ⟨(p.2 : ℤ), by rw [Nat.abs_cast]; exact_mod_cast by omega, ?_⟩)
    · exact (congrFun h2 0).trans (by rw [Int.cast_natCast]; rfl)
    · exact (congrFun h2 1).trans (by rw [Int.cast_natCast]; rfl)
  have hterm : ∀ p ∈ I, lam * (((p.1 : ℝ) + 2) ^ 2)⁻¹ ≤
      lam * (1 + (siteDist (dataSlot e) (faceSlot (φ p)) : ℝ)) ^ (-α) := by
    intro p hp
    have h1 : (siteDist (dataSlot e) (faceSlot (φ p)) : ℝ) ≤ p.1 + 1 := by
      exact_mod_cast hdist p hp
    have h0 : (0 : ℝ) ≤ siteDist (dataSlot e) (faceSlot (φ p)) := Nat.cast_nonneg _
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    calc (((p.1 : ℝ) + 2) ^ 2)⁻¹
        ≤ ((1 + (siteDist (dataSlot e) (faceSlot (φ p)) : ℝ)) ^ 2)⁻¹ := by
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = (1 + (siteDist (dataSlot e) (faceSlot (φ p)) : ℝ)) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (by linarith)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  calc Real.pi / 2 = lam / 4 * (2 * Real.pi / lam) := by field_simp; ring
    _ ≤ lam / 4 * ∑ r ∈ range N, 1 / ((r : ℝ) + 1) := by gcongr
    _ ≤ ∑ r ∈ range N, ∑ _j ∈ range (r + 1), lam * (((r : ℝ) + 2) ^ 2)⁻¹ := by
        rw [mul_sum]
        refine sum_le_sum fun r _ => ?_
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        rw [div_mul_div_comm, mul_one, ← div_eq_mul_inv, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith [mul_nonneg hlam.le hr, mul_nonneg (mul_nonneg hlam.le hr) hr]
    _ = ∑ p ∈ I, lam * (((p.1 : ℝ) + 2) ^ 2)⁻¹ :=
        (sum_sigma (range N) (fun r => range (r + 1)) fun p : (Σ _ : ℕ, ℕ) =>
          lam * (((p.1 : ℝ) + 2) ^ 2)⁻¹).symm
    _ ≤ ∑ p ∈ I, lam * (1 + (siteDist (dataSlot e) (faceSlot (φ p)) : ℝ)) ^ (-α) :=
        sum_le_sum hterm
    _ = ∑ u ∈ I.image φ, lam * (1 + (siteDist (dataSlot e) (faceSlot u) : ℝ)) ^ (-α) :=
        (sum_image (f := fun u =>
          lam * (1 + (siteDist (dataSlot e) (faceSlot u) : ℝ)) ^ (-α)) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => by positivity

/-! ### No recovery -/

/-- The triangle inequality of the trace distance, for Hermitian matrices of any trace. -/
theorem traceDistance_triangle {n : Type} [Fintype n] [DecidableEq n] {ρ σ χ : Matrix n n ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (hχ : χ.IsHermitian) :
    traceDistance ρ σ ≤ traceDistance ρ χ + traceDistance χ σ := by
  let e := (Fintype.equivFin n).symm
  rw [← traceDistance_submatrix_equiv e hρ hσ, ← traceDistance_submatrix_equiv e hρ hχ,
    ← traceDistance_submatrix_equiv e hχ hσ, traceDistance_eq_traceNorm, traceDistance_eq_traceNorm,
    traceDistance_eq_traceNorm, ← sub_add_sub_cancel _ (χ.submatrix e e)]
  linarith [traceNorm_add_le (ρ.submatrix e e - χ.submatrix e e)
    (χ.submatrix e e - σ.submatrix e e)]

theorem traceDistance_of_orthogonal {n : Type} [Fintype n] [DecidableEq n] {ψ φ : n → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) (h : star ψ ⬝ᵥ φ = 0) :
    traceDistance (vecMulVec ψ (star ψ)) (vecMulVec φ (star φ)) = 1 := by
  have hin : ∀ a b : n → ℂ, inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ n) (WithLp.toLp 2 b) =
      star a ⬝ᵥ b := fun a b => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hn : ∀ a : n → ℂ, star a ⬝ᵥ a = 1 → ‖(WithLp.toLp 2 a : EuclideanSpace ℂ n)‖ = 1 := by
    intro a ha
    rw [@norm_eq_sqrt_re_inner ℂ, hin, ha]
    simp
  refine (traceDistance_vecMulVec_eq (hn ψ hψ) (hn φ hφ)).trans ?_
  rw [hin, h]
  simp

theorem isHermitian_vecMulVec {n : Type} (v : n → ℂ) : (vecMulVec v (star v)).IsHermitian := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

theorem isHermitian_recordState {E : Type} [Fintype E] [DecidableEq E]
    (U : Fin T → ℕ → Matrix (Bits L × E) (Bits L × E) ℂ)
    (D : Fin T → Matrix ((Toric.Edge L → F2) × E) ((Toric.Edge L → F2) × E) ℂ)
    (rs : Fin (T + 1) → Anc L → F2) (ψ : (Toric.Edge L → F2) → ℂ) (e : E → ℂ) :
    (recordState U D rs ψ e).IsHermitian := by
  unfold recordState IsHermitian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun i _ => isHermitian_vecMulVec _

/-- The noise of the first round is `H`, and that of all later rounds is `Q`. -/
def firstRound {E : Type} [Fintype E] [DecidableEq E] {g : Slot L → Slot L → ℝ}
    (H Q : PairHamiltonian L E g) (T : ℕ) : Fin (T + 1) → PairHamiltonian L E g :=
  Fin.cons H fun _ => Q

/-- **Slowly decaying interactions destroy every memory.** Let `α ≤ 2` and `lam > 0`. For all large
`L` there are noise Hamiltonians `H` for the first round and `Q` for all later rounds, with an
environment of one qubit, whose pair terms have norm at most `lam (1 + d(s, s'))^(-α)`, and two
orthogonal code states `ψ` and `φ`, such that for every number `T + 1` of rounds:

* for all records, the data qubits have the same state for the inputs `ψ` and `φ`;
* for every recovery `R`, one of the two inputs has trace distance at least `1 / 2` to the result.
  Here `R` is any function of the records and the state of the data that gives Hermitian matrices
  for Hermitian matrices, as all quantum operations do. It may depend on the noise.

In fact `Q` has no interaction, and `H` acts only in the period after the preparations
(`mediumHamiltonian`). The couplings are chosen for this purpose, see the introduction of this file.
For `α > 2` and small `lam` the memory of `power_law_memory` corrects all noise of this class. -/
theorem power_law_no_memory {α lam : ℝ} (hα : α ≤ 2) (hlam : 0 < lam) : ∃ L₀ : ℕ,
    ∀ L [NeZero L] (hL : 2 ≤ L), L₀ ≤ L →
      ∃ (H Q : PairHamiltonian L Bool fun s s' => lam * (1 + (siteDist s s' : ℝ)) ^ (-α))
        (ψ φ : (Toric.Edge L → F2) → ℂ),
        ψ ∈ (toricCode L hL).toStabCode.codeSpace ∧ φ ∈ (toricCode L hL).toStabCode.codeSpace ∧
        star ψ ⬝ᵥ ψ = 1 ∧ star φ ⬝ᵥ φ = 1 ∧ star ψ ⬝ᵥ φ = 0 ∧
        ∀ T : ℕ,
          (∀ rs, recordState (fun t => (firstRound H Q T t).U) (fun t => (firstRound H Q T t).D) rs
              φ plusState =
            recordState (fun t => (firstRound H Q T t).U) (fun t => (firstRound H Q T t).D) rs
              ψ plusState) ∧
          ∀ R : (Fin (T + 1 + 1) → Anc L → F2) →
              Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ →
              Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ,
            (∀ rs σ, σ.IsHermitian → (R rs σ).IsHermitian) →
            1 / 2 ≤ traceDistance (vecMulVec ψ (star ψ))
              (∑ rs, R rs (recordState (fun t => (firstRound H Q T t).U)
                (fun t => (firstRound H Q T t).D) rs ψ plusState)) ∨
            1 / 2 ≤ traceDistance (vecMulVec φ (star φ))
              (∑ rs, R rs (recordState (fun t => (firstRound H Q T t).U)
                (fun t => (firstRound H Q T t).D) rs φ plusState)) := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_field_ge hα hlam
  refine ⟨L₀, fun L _ hL hLL => ?_⟩
  obtain ⟨S, ψ, hψ, hφ, hψ1, hφ1, horth⟩ := exists_logical_flip hL
  set g : Slot L → Slot L → ℝ := fun s s' => lam * (1 + (siteDist s s' : ℝ)) ^ (-α) with hg
  have hg0 : ∀ s s', 0 ≤ g s s' := fun s s' => by positivity
  set W : Toric.Edge L → ℝ := fun e => ∑ u, g (dataSlot e) (faceSlot u) with hW
  have hWe : ∀ e, Real.pi / 2 ≤ W e := hL₀ L hLL
  have hW0 : ∀ e, 0 < W e := fun e => (by positivity : (0 : ℝ) < Real.pi / 2).trans_le (hWe e)
  let θ : Toric.Edge L → Toric.Site L → ℝ := fun e u =>
    if e ∈ S then Real.pi / 2 / W e * g (dataSlot e) (faceSlot u) else 0
  have hθ0 : ∀ e u, 0 ≤ θ e u := fun e u => by
    have := hW0 e
    have := hg0 (dataSlot e) (faceSlot u)
    simp only [θ]; split_ifs <;> positivity
  have hθg : ∀ e u, θ e u ≤ g (dataSlot e) (faceSlot u) := fun e u => by
    simp only [θ]
    split_ifs
    · exact mul_le_of_le_one_left (hg0 _ _) ((div_le_one (hW0 e)).2 (hWe e))
    · exact hg0 _ _
  have hθS : ∀ e, ∑ u, θ e u = if e ∈ S then Real.pi / 2 else 0 := fun e => by
    simp only [θ]
    split_ifs
    · rw [← mul_sum]; exact div_mul_cancel₀ _ (hW0 e).ne'
    · exact sum_const_zero
  let H := mediumHamiltonian hg0 θ hθ0 hθg
  let Q := mediumHamiltonian hg0 (fun _ _ => 0) (fun _ _ => le_rfl) fun _ _ => hg0 _ _
  have hQ0 : Q.U 0 * onSystem Bool (prepK L) = onSystem Bool (prepK L) := by
    have h := mediumHamiltonian_U_zero_mul hg0 (θ := fun _ _ => 0) (fun _ _ => le_rfl)
      (fun _ _ => hg0 _ _) ∅ (fun e => by simp)
    rwa [controlledFlip_empty, Matrix.mul_one] at h
  refine ⟨H, Q, ψ, flipSet S *ᵥ ψ, hψ, hφ, hψ1, hφ1, horth, fun T => ?_⟩
  have hkey : ∀ rs, recordState (fun t => (firstRound H Q T t).U)
      (fun t => (firstRound H Q T t).D) rs (flipSet S *ᵥ ψ) plusState =
        recordState (fun t => (firstRound H Q T t).U) (fun t => (firstRound H Q T t).D) rs
          ψ plusState := by
    intro rs
    obtain ⟨A, hA⟩ := exists_periodMemory_eq (U := Q.U) (D := Q.D)
      (fun k hk => mediumHamiltonian_U_of_ne hg0 _ _ hk) (mediumHamiltonian_D hg0 _ _) hQ0
      fun t : Fin (T + 1) => rs t.succ
    refine recordState_flip (A := A * idealRound (rs 0)) ?_ ψ
    rw [periodMemory]
    change periodMemory (fun _ => Q.U) (fun _ => Q.D) _ * periodRound H.U H.D _ = _
    rw [hA, periodRound_eq (S := S) (fun k hk => mediumHamiltonian_U_of_ne hg0 _ _ hk)
      (mediumHamiltonian_D hg0 _ _) (mediumHamiltonian_U_zero_mul hg0 hθ0 hθg S hθS),
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  refine ⟨hkey, fun R hR => ?_⟩
  simp only [hkey]
  set ρ := ∑ rs, R rs (recordState (fun t => (firstRound H Q T t).U)
    (fun t => (firstRound H Q T t).D) rs ψ plusState)
  have hρ : ρ.IsHermitian := by
    change (∑ rs, _)ᴴ = ∑ rs, _
    rw [conjTranspose_sum]
    exact sum_congr rfl fun rs _ => hR rs _ (isHermitian_recordState _ _ _ _ _)
  have h1 := traceDistance_triangle (isHermitian_vecMulVec ψ)
    (isHermitian_vecMulVec (flipSet S *ᵥ ψ)) hρ
  rw [traceDistance_of_orthogonal hψ1 hφ1 horth, traceDistance_comm ρ] at h1
  by_contra hno
  rw [not_or, not_le, not_le] at hno
  linarith [hno.1, hno.2]

/-- **The machines of `power_law_memory` fail** for this noise, for every machine, latency and
number of rounds: one of two orthogonal code states has trace distance at least `1 / 2` to the state
after the correction. -/
theorem power_law_no_machine {α lam : ℝ} (hα : α ≤ 2) (hlam : 0 < lam) : ∃ L₀ : ℕ,
    ∀ L [NeZero L] (hL : 2 ≤ L), L₀ ≤ L →
      ∃ (H Q : PairHamiltonian L Bool fun s s' => lam * (1 + (siteDist s s' : ℝ)) ^ (-α)),
        ∀ (T : ℕ) (B : Type) (M : InvariantMachine 2 B) (ℓ : ℕ),
          ∃ ψ ∈ (toricCode L hL).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 ∧
            1 / 2 ≤ traceDistance (vecMulVec ψ (star ψ))
              (periodState M ℓ (fun t => (firstRound H Q T t).U) (fun t => (firstRound H Q T t).D)
                ψ plusState) := by
  obtain ⟨L₀, h⟩ := power_law_no_memory hα hlam
  refine ⟨L₀, fun L _ hL hLL => ?_⟩
  obtain ⟨H, Q, ψ, φ, hψ, hφ, hψ1, hφ1, -, hT⟩ := h L hL hLL
  refine ⟨H, Q, fun T B M ℓ => ?_⟩
  set U := fun t => (firstRound H Q T t).U
  set D := fun t => (firstRound H Q T t).D
  let C : (Fin (T + 1 + 1) → Anc L → F2) → Matrix (Toric.Edge L → F2) (Toric.Edge L → F2) ℂ :=
    fun rs => Pauli.toMatrix (correction M ℓ (T + 1) (List.ofFn rs))
  have hstate : ∀ χ, periodState M ℓ U D χ plusState =
      ∑ rs, C rs * recordState U D rs χ plusState * (C rs)ᴴ := by
    intro χ
    rw [periodState, Fintype.sum_prod_type]
    refine sum_congr rfl fun rs _ => ?_
    rw [recordState, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have h1 : (fun x => (periodKraus M ℓ U D rs *ᵥ withBath χ plusState) (x, i)) =
        C rs *ᵥ fun x => (periodMemory U D rs *ᵥ withBath χ plusState) (x, i) := by
      funext x
      rw [periodKraus, ← mulVec_mulVec]
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      rfl
    rw [h1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]
  obtain h1 | h1 := (hT T).2 (fun rs σ => C rs * σ * (C rs)ᴴ) fun rs σ hσ =>
    isHermitian_mul_mul_conjTranspose _ hσ
  · exact ⟨ψ, hψ, hψ1, by rw [hstate]; exact h1⟩
  · exact ⟨φ, hφ, hφ1, by rw [hstate]; exact h1⟩

end LocalDecoder.Sweep.Circuit
