/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Injection.AcceptedLaw
import FTQCLean.Quantum.Channel.Diamond.DiamondBounds

/-!
# The decoded logical qubit after corner injection

The experiments of `CornerState.lean` and `AcceptedLaw.lean` measure the logical `Z` in one circuit
and the logical `X` in another. This file bounds the trace distance between the injected state and
a state of the decoded logical qubit, in two ways.

* **The state after random logical flips.** The decoder of the basis `Z` fails if the logical `Z`
  is flipped, and that of the basis `X` if the logical `X` is flipped. Let `π` be any joint law of
  the two flips whose marginals are the two failure probabilities (`IsFlipLaw`). For the input
  `α |0⟩ + β |1⟩` the state `flippedQubit π` has exactly the decoded expectations of the logical `Z`
  and `X`, and its trace distance from the input is at most the sum of the two failure
  probabilities (`injected_flippedQubit`, and `postselected_flippedQubit` with postselection).
* **Every state with the two expectations.** Let the input be `|H⟩ = cos (π/8) |0⟩ + sin (π/8) |1⟩`,
  and let `τ` be any state of a qubit with the decoded expectations of the logical `Z` and `X`. Let
  `q` be the mean of the two failure probabilities. The fidelity of `τ` with `|H⟩` is `1 - q`; the
  distance is at most `√q`, and `|⟨Y⟩| ≤ 2 √q`; after the twirl by the Hadamard gate, which fixes
  `|H⟩`, the distance is at most `q` (`injected_magic_state`, `postselected_magic_state`).

## What is not proved

The logical `Y` is not measured in the circuits. The first statement takes as its model of the
decoded qubit that the two flips have a joint law, and the second one uses only that the decoded
qubit is a state with the two expectations. With postselection each of the two experiments has its
own rule, which looks at the checks of its own basis.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise
open scoped ComplexOrder

/-! ### The trace distance of two qubit states -/

namespace Matrix

/-- The trace distance depends only on the difference. -/
theorem traceDistance_congr_sub {n : Type*} [Fintype n] [DecidableEq n] {ρ σ ρ' σ' : Matrix n n ℂ}
    (h : ρ - σ = ρ' - σ') : traceDistance ρ σ = traceDistance ρ' σ' := by
  rw [traceDistance, traceDistance, h]

/-- **The trace distance of two qubit states** is at most `κ` if the difference has the diagonal
entry `a` and the off-diagonal entry `z` with `a ^ 2 + |z| ^ 2 ≤ κ ^ 2`. -/
theorem traceDistance_fin_two_le {ρ σ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) (ht : ρ.trace = σ.trace) {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ((ρ - σ) 0 0).re ^ 2 + Complex.normSq ((ρ - σ) 0 1) ≤ κ ^ 2) :
    traceDistance ρ σ ≤ κ := by
  have hM := hρ.sub hσ
  set M := ρ - σ with hMdef
  have h10 : M 1 0 = star (M 0 1) := (hM.apply 1 0).symm
  have h00 : M 0 0 = ((M 0 0).re : ℂ) := (Complex.conj_eq_iff_real.1 (hM.apply 0 0)).elim
    fun r hr => by rw [hr, Complex.ofReal_re]
  have h11 : M 1 1 = -M 0 0 := by
    have h1 : M.trace = 0 := by rw [hMdef, trace_sub, ht, sub_self]
    rw [trace_fin_two] at h1
    linear_combination h1
  have hsq : M * M = (((M 0 0).re ^ 2 + Complex.normSq (M 0 1) : ℝ) : ℂ) • 1 := by
    have hz : M 0 1 * star (M 0 1) = (Complex.normSq (M 0 1) : ℂ) := Complex.mul_conj _
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
    have h10' : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
    refine Matrix.ext (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩) <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_pow, ← h00] <;>
      simp only [h01, h10', Matrix.one_apply_eq, h10, h11]
    · linear_combination hz
    · ring
    · ring
    · linear_combination hz
  rcases hκ.eq_or_lt with rfl | hκ0
  · -- the two states are equal
    have h1 := Complex.normSq_nonneg (M 0 1)
    have h2 : (M 0 0).re = 0 := by nlinarith [sq_nonneg (M 0 0).re]
    have h3 : M 0 1 = 0 := Complex.normSq_eq_zero.1 (by nlinarith [sq_nonneg (M 0 0).re])
    have h5 : M 0 0 = 0 := by rw [h00, h2, Complex.ofReal_zero]
    have h4 : M = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h10, h11, h3, h5]
    rw [traceDistance_congr_sub (ρ' := 0) (σ' := 0) (by rw [← hMdef, h4, sub_zero])]
    exact (traceDistance_le_re_trace PosSemidef.zero PosSemidef.zero rfl).trans (by simp)
  · -- `κ ± M` are positive
    have hpos : ∀ N : Matrix (Fin 2) (Fin 2) ℂ, N.IsHermitian → N * N = M * M →
        (((1 / 2 : ℝ) : ℂ) • ((κ : ℂ) • 1 + N)).PosSemidef := by
      intro N hN hNM
      set k := (M 0 0).re ^ 2 + Complex.normSq (M 0 1)
      have h1 : ((1 / 2 : ℝ) : ℂ) • ((κ : ℂ) • 1 + N) =
          ((1 / (4 * κ) : ℝ) : ℂ) • ((((κ : ℂ) • 1 + N)ᴴ * ((κ : ℂ) • 1 + N)) +
            ((κ ^ 2 - k : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        have h2 : ((κ : ℂ) • 1 + N)ᴴ = (κ : ℂ) • 1 + N := by
          rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, hN.eq, RCLike.star_def,
            Complex.conj_ofReal]
        have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ0.ne'
        rw [h2, add_mul, mul_add, mul_add, hNM, hsq]
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_mul_assoc, mul_smul_comm, one_mul,
          mul_one,
          smul_eq_mul]
        push_cast
        field_simp
        ring
      rw [h1]
      refine PosSemidef.smul (PosSemidef.add (posSemidef_conjTranspose_mul_self _)
        (PosSemidef.smul PosSemidef.one ?_)) ?_
      · exact_mod_cast sub_nonneg.2 h
      · exact_mod_cast (by positivity : 0 ≤ 1 / (4 * κ))
    have htrM : M.trace = 0 := by rw [hMdef, trace_sub, ht, sub_self]
    have hA := hpos M hM rfl
    have hB := hpos (-M) hM.neg (neg_mul_neg M M)
    have h1 := traceDistance_le_re_trace hA hB (by
      simp only [trace_smul, trace_add, trace_neg, htrM, neg_zero])
    rw [traceDistance_congr_sub (ρ' := ((1 / 2 : ℝ) : ℂ) • ((κ : ℂ) • 1 + M))
      (σ' := ((1 / 2 : ℝ) : ℂ) • ((κ : ℂ) • 1 + -M))]
    · refine h1.trans (le_of_eq ?_)
      rw [trace_smul, trace_add, trace_smul, htrM, trace_one, Fintype.card_fin, add_zero,
        smul_eq_mul, smul_eq_mul]
      norm_cast
      ring
    · rw [← hMdef]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
        smul_eq_mul]
      push_cast
      ring

end Matrix

namespace FowlerCircuit

variable {m T : ℕ}

/-! ### Random logical flips -/

theorem trace_qubitX_mul (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    (FinTwo.pauliX * τ).trace = τ 1 0 + τ 0 1 := by
  simp only [FinTwo.pauliX_eq, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem trace_qubitY_mul (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    (FinTwo.pauliY * τ).trace = Complex.I * (τ 0 1 - τ 1 0) := by
  simp only [FinTwo.pauliY_eq, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem trace_qubitZ_mul (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    (FinTwo.pauliZ * τ).trace = τ 0 0 - τ 1 1 := by
  simp only [FinTwo.pauliZ_eq, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The logical operator that flips the value of `Z` if `s.1` and the value of `X` if `s.2`. -/
def flipOp (s : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if s.1 then FinTwo.pauliX else 1) * if s.2 then FinTwo.pauliZ else 1

/-- The state of the logical qubit after random flips with the joint law `π`. -/
noncomputable def flippedQubit (π : Bool × Bool → ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ s, ((π s : ℝ) : ℂ) • (flipOp s * ρ * (flipOp s)ᴴ)

/-- **A joint law of the two logical flips**: the logical `Z` is flipped with probability `qZ` and
the logical `X` with probability `qX`. -/
structure IsFlipLaw (π : Bool × Bool → ℝ) (qZ qX : ℝ) : Prop where
  /-- It is a probability distribution. -/
  isProbDist : IsProbDist π
  /-- The probability that `Z` is flipped. -/
  flipZ : π (true, false) + π (true, true) = qZ
  /-- The probability that `X` is flipped. -/
  flipX : π (false, true) + π (true, true) = qX

theorem IsFlipLaw.sum_eq {π : Bool × Bool → ℝ} {qZ qX : ℝ} (h : IsFlipLaw π qZ qX) :
    π (false, false) + π (false, true) + π (true, false) + π (true, true) = 1 := by
  have h1 := h.isProbDist.sum_eq_one
  rw [Fintype.sum_prod_type] at h1
  simp only [Fintype.sum_bool] at h1
  linarith

/-- Independent flips have a joint law with the given marginals. -/
theorem exists_isFlipLaw {qZ qX : ℝ} (h0 : 0 ≤ qZ) (h1 : qZ ≤ 1) (h2 : 0 ≤ qX) (h3 : qX ≤ 1) :
    ∃ π, IsFlipLaw π qZ qX := by
  refine ⟨fun s => (if s.1 then qZ else 1 - qZ) * if s.2 then qX else 1 - qX, ⟨⟨fun s => ?_, ?_⟩,
    ?_, ?_⟩⟩
  · refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    ring
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    ring
  · simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

theorem flipOp_unitary (s : Bool × Bool) : (flipOp s)ᴴ * flipOp s = 1 := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipOp, FinTwo.pauliX_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem trace_flipOp_conj (s : Bool × Bool) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (flipOp s * ρ * (flipOp s)ᴴ).trace = ρ.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, flipOp_unitary, Matrix.one_mul]

/-- The expectation of `Z` after a flip. -/
theorem trace_qubitZ_flipOp (s : Bool × Bool) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (FinTwo.pauliZ * (flipOp s * ρ * (flipOp s)ᴴ)).trace =
      (if s.1 then -1 else 1) * (FinTwo.pauliZ * ρ).trace := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;>
    simp only [flipOp, FinTwo.pauliX_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
      conjTranspose_apply, Fin.sum_univ_two,
      trace_fin_two, ite_true, Bool.false_eq_true, ite_false, Matrix.one_apply, zero_ne_one,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_add, star_mul', star_neg, star_one, star_zero] <;>
    ring

/-- The expectation of `X` after a flip. -/
theorem trace_qubitX_flipOp (s : Bool × Bool) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (FinTwo.pauliX * (flipOp s * ρ * (flipOp s)ᴴ)).trace =
      (if s.2 then -1 else 1) * (FinTwo.pauliX * ρ).trace := by
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;>
    simp only [flipOp, FinTwo.pauliX_eq, FinTwo.pauliZ_eq, Matrix.mul_apply,
      conjTranspose_apply, Fin.sum_univ_two,
      trace_fin_two, ite_true, Bool.false_eq_true, ite_false, Matrix.one_apply, zero_ne_one,
      one_ne_zero, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, star_add, star_mul', star_neg, star_one, star_zero] <;>
    ring

variable {π : Bool × Bool → ℝ} {qZ qX : ℝ}

/-- **The expectations after random flips.** -/
theorem IsFlipLaw.trace_mul (h : IsFlipLaw π qZ qX) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (FinTwo.pauliZ * flippedQubit π ρ).trace = ((1 - 2 * qZ : ℝ) : ℂ) * (FinTwo.pauliZ * ρ).trace ∧
      (FinTwo.pauliX * flippedQubit π ρ).trace =
        ((1 - 2 * qX : ℝ) : ℂ) * (FinTwo.pauliX * ρ).trace := by
  have h1 : (π (false, false) : ℂ) + π (false, true) + π (true, false) + π (true, true) = 1 := by
    exact_mod_cast h.sum_eq
  constructor
  · rw [flippedQubit, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, trace_qubitZ_flipOp, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← h.flipZ]
    push_cast
    linear_combination (FinTwo.pauliZ * ρ).trace * h1
  · rw [flippedQubit, Matrix.mul_sum, trace_sum]
    simp only [Matrix.mul_smul, trace_smul, trace_qubitX_flipOp, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    rw [← h.flipX]
    push_cast
    linear_combination (FinTwo.pauliX * ρ).trace * h1

/-- **Random flips change a state by at most the probability of a flip** in trace distance. -/
theorem IsFlipLaw.traceDistance_le (h : IsFlipLaw π qZ qX) {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) : traceDistance (flippedQubit π ρ) ρ ≤ qZ + qX := by
  have hπ := h.isProbDist.nonneg
  have hsum := h.sum_eq
  set g : Bool × Bool := (false, false) with hg
  have hsplit : flippedQubit π ρ = ((π g : ℝ) : ℂ) • ρ +
      ∑ s ∈ univ.erase g, ((π s : ℝ) : ℂ) • (flipOp s * ρ * (flipOp s)ᴴ) := by
    rw [flippedQubit, ← add_sum_erase _ _ (mem_univ g)]
    simp [flipOp, hg]
  have hA : (∑ s ∈ univ.erase g, ((π s : ℝ) : ℂ) • (flipOp s * ρ * (flipOp s)ᴴ)).PosSemidef :=
    posSemidef_sum _ fun s _ => (hρ.mul_mul_conjTranspose_same _).smul (by exact_mod_cast hπ s)
  have hle : π g ≤ 1 := by linarith [hπ (false, true), hπ (true, false), hπ (true, true)]
  have hB : (((1 - π g : ℝ) : ℂ) • ρ).PosSemidef :=
    hρ.smul (by exact_mod_cast sub_nonneg.2 hle)
  have htA : (∑ s ∈ univ.erase g, ((π s : ℝ) : ℂ) • (flipOp s * ρ * (flipOp s)ᴴ)).trace =
      ((1 - π g : ℝ) : ℂ) := by
    rw [trace_sum]
    simp only [trace_smul, trace_flipOp_conj, hρ1, smul_eq_mul, mul_one]
    rw [← Complex.ofReal_sum, sum_erase_eq_sub (mem_univ g), h.isProbDist.sum_eq_one]
  have h1 := traceDistance_le_re_trace hA hB (by rw [htA, trace_smul, hρ1, smul_eq_mul, mul_one])
  rw [htA, Complex.ofReal_re] at h1
  rw [traceDistance_congr_sub (ρ' := ∑ s ∈ univ.erase g, ((π s : ℝ) : ℂ) •
    (flipOp s * ρ * (flipOp s)ᴴ)) (σ' := ((1 - π g : ℝ) : ℂ) • ρ)]
  · linarith [hπ (true, true), h.flipZ, h.flipX]
  · rw [hsplit, Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    abel

/-! ### States with two given expectations -/

/-- The projector on `|H⟩ = cos (π/8) |0⟩ + sin (π/8) |1⟩`. -/
noncomputable def magicProjector : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec ![((Real.cos (Real.pi / 8) : ℝ) : ℂ), ((Real.sin (Real.pi / 8) : ℝ) : ℂ)]
    ![((Real.cos (Real.pi / 8) : ℝ) : ℂ), ((Real.sin (Real.pi / 8) : ℝ) : ℂ)]

/-- The Hadamard gate. It fixes `|H⟩`. -/
noncomputable def qubitH : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((√2 / 2 : ℝ) : ℂ), ((√2 / 2 : ℝ) : ℂ); ((√2 / 2 : ℝ) : ℂ), -((√2 / 2 : ℝ) : ℂ)]

/-- The twirl by the Hadamard gate: the gate is applied with probability `1/2`. -/
noncomputable def hadamardTwirl (τ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (τ + qubitH * τ * qubitH)

theorem magicProjector_eq : magicProjector =
    !![(((1 + √2 / 2) / 2 : ℝ) : ℂ), ((√2 / 4 : ℝ) : ℂ);
      ((√2 / 4 : ℝ) : ℂ), (((1 - √2 / 2) / 2 : ℝ) : ℂ)] := by
  have h := trace_magic_projector
  have h00 := h !![1, 0; 0, 0]
  have h01 := h !![0, 0; 1, 0]
  have h10 := h !![0, 1; 0, 0]
  have h11 := h !![0, 0; 0, 1]
  change (magicProjector * _).trace = _ at h00 h01 h10 h11
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, mul_one,
    one_mul, add_zero, zero_add] at h00 h01 h10 h11
  ext i j
  fin_cases i <;> fin_cases j
  · refine h00.trans ?_
    simp
  · refine h01.trans ?_
    simp
    ring
  · refine h10.trans ?_
    simp
    ring
  · refine h11.trans ?_
    simp
    ring

/-- **A qubit state from its expectations of `X` and `Z`.** Let `τ` be a state of a qubit with
`(⟨X⟩ + ⟨Z⟩) / √2 = 1 - 2 q`. Then the fidelity of `τ` with `|H⟩` is `1 - q`, the trace distance of
`τ` from `|H⟩` is at most `√q`, `|⟨Y⟩| ≤ 2 √q`, and the trace distance of the twirled state from
`|H⟩` is at most `q`. -/
theorem magic_state_of_expectations {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef)
    (hτ1 : τ.trace = 1) {q : ℝ}
    (hq : ((FinTwo.pauliX * τ).trace.re + (FinTwo.pauliZ * τ).trace.re) * (√2 / 2) = 1 - 2 * q) :
    (magicProjector * τ).trace.re = 1 - q ∧ traceDistance τ magicProjector ≤ √q ∧
      |(FinTwo.pauliY * τ).trace.re| ≤ 2 * √q ∧ traceDistance (hadamardTwirl τ) magicProjector
        ≤ q := by
  set t : ℝ := √2 / 2 with ht
  have ht2 : t ^ 2 = 1 / 2 := by
    rw [ht, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hH := hτ.isHermitian
  -- the entries
  obtain ⟨a, ha⟩ : ∃ a : ℝ, τ 0 0 = a :=
    (Complex.conj_eq_iff_real.1 (hH.apply 0 0))
  obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, τ 0 1 = ⟨u, v⟩ := ⟨_, _, rfl⟩
  have h10 : τ 1 0 = ⟨u, -v⟩ := by
    rw [← hH.apply 1 0, huv]
    rfl
  have h11 : τ 1 1 = ((1 - a : ℝ) : ℂ) := by
    rw [trace_fin_two, ha] at hτ1
    push_cast
    linear_combination hτ1
  have hdet : u ^ 2 + v ^ 2 ≤ a * (1 - a) := by
    have h1 := (Complex.nonneg_iff.1 hτ.det_nonneg).1
    rw [det_fin_two, ha, h11, huv, h10] at h1
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at h1
    linarith
  have hX : (FinTwo.pauliX * τ).trace.re = 2 * u := by
    rw [trace_qubitX_mul, huv, h10, Complex.add_re]
    ring
  have hZ : (FinTwo.pauliZ * τ).trace.re = 2 * a - 1 := by
    rw [trace_qubitZ_mul, ha, h11, ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  have hY : (FinTwo.pauliY * τ).trace.re = -2 * v := by
    rw [trace_qubitY_mul, huv, h10, Complex.I_mul_re, Complex.sub_im]
    ring
  rw [hX, hZ] at hq
  have hle : (1 - 2 * q) ^ 2 ≤ (2 * u) ^ 2 + (2 * a - 1) ^ 2 := by
    rw [← hq, mul_pow, ht2]
    nlinarith [sq_nonneg (2 * u - (2 * a - 1))]
  have hq0 : 0 ≤ q := by nlinarith
  have hP := magicProjector_eq
  have p00 : magicProjector 0 0 = (((1 + √2 / 2) / 2 : ℝ) : ℂ) := by rw [hP]; rfl
  have p01 : magicProjector 0 1 = ((√2 / 4 : ℝ) : ℂ) := by rw [hP]; rfl
  have hPH : magicProjector.IsHermitian := by
    rw [hP]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hP1 : magicProjector.trace = 1 := by
    rw [hP, trace_fin_two]
    simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := trace_magic_projector τ
    rw [← FinTwo.pauliX_eq, ← FinTwo.pauliZ_eq] at h1
    change (magicProjector * τ).trace =
      (_ + ((FinTwo.pauliX * τ).trace + (FinTwo.pauliZ * τ).trace) * _) / 2 at h1
    rw [h1, hτ1]
    have h2 : (1 + ((FinTwo.pauliX * τ).trace + (FinTwo.pauliZ * τ).trace) *
        ((√2 / 2 : ℝ) : ℂ)).re =
        2 * (1 - q) := by
      rw [Complex.add_re, Complex.re_mul_ofReal, Complex.add_re, Complex.one_re, hX, hZ, ← ht, hq]
      ring
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, h2]
    ring
  · refine traceDistance_fin_two_le hH hPH (hτ1.trans hP1.symm) (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt hq0, Matrix.sub_apply, Matrix.sub_apply, p00, p01, ha, huv,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [show √2 = 2 * t by rw [ht]; ring]
    nlinarith
  · rw [hY]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hq0]
    nlinarith
  · have htc : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← ht, ← pow_two, ht2]
      norm_num
    have huv' : τ 0 1 = u + v * Complex.I := by rw [huv]; exact Complex.mk_eq_add_mul_I u v
    have h10' : τ 1 0 = u - v * Complex.I := by
      rw [h10, Complex.mk_eq_add_mul_I]
      push_cast
      ring
    have e00 : hadamardTwirl τ 0 0 = ((1 / 2 + (2 * u + 2 * a - 1) / 4 : ℝ) : ℂ) := by
      simp only [hadamardTwirl, qubitH, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ha, h11, huv', h10']
      push_cast at htc ⊢
      linear_combination (1 + 2 * (u : ℂ)) / 2 * htc
    have e01 : hadamardTwirl τ 0 1 = (((2 * u + 2 * a - 1) / 4 : ℝ) : ℂ) := by
      simp only [hadamardTwirl, qubitH, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ha, h11, huv', h10']
      push_cast at htc ⊢
      linear_combination (2 * (a : ℂ) - 1 - 2 * v * Complex.I) / 2 * htc
    have e11 : hadamardTwirl τ 1 1 = ((1 / 2 - (2 * u + 2 * a - 1) / 4 : ℝ) : ℂ) := by
      simp only [hadamardTwirl, qubitH, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, ha, h11, huv', h10']
      push_cast at htc ⊢
      linear_combination (1 - 2 * (u : ℂ)) / 2 * htc
    have hHH : qubitH.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [qubitH]
    have hTH : (hadamardTwirl τ).IsHermitian := by
      have h1 := isHermitian_conjTranspose_mul_mul qubitH hH
      rw [hHH.eq] at h1
      unfold hadamardTwirl
      rw [Matrix.IsHermitian, conjTranspose_smul, (hH.add h1).eq, RCLike.star_def,
        Complex.conj_ofReal]
    have hT1 : (hadamardTwirl τ).trace = magicProjector.trace := by
      rw [hP1, trace_fin_two, e00, e11, ← Complex.ofReal_add]
      norm_num
    refine traceDistance_fin_two_le hTH hPH hT1 hq0 ?_
    have h1 : 2 * u + 2 * a - 1 = 2 * (1 - 2 * q) * t := by
      linear_combination 2 * t * hq - 2 * (2 * u + (2 * a - 1)) * ht2
    rw [Matrix.sub_apply, Matrix.sub_apply, p00, p01, e00, e01, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [show √2 = 2 * t by rw [ht]; ring, h1]
    nlinarith

/-! ### The decoded qubit -/

variable {α β : ℂ}

/-- The state `α |0⟩ + β |1⟩` that is injected. -/
def inputQubit (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec ![α, β] (star ![α, β])

theorem trace_inputQubit : (inputQubit α β).trace = star α * α + star β * β := by
  rw [trace_fin_two]
  simp [inputQubit, vecMulVec_apply]
  ring

theorem trace_qubitZ_inputQubit :
    (FinTwo.pauliZ * inputQubit α β).trace = star α * α - star β * β := by
  rw [trace_qubitZ_mul]
  simp [inputQubit, vecMulVec_apply]
  ring

theorem trace_qubitX_inputQubit :
    (FinTwo.pauliX * inputQubit α β).trace = star α * β + star β * α := by
  rw [trace_qubitX_mul]
  simp [inputQubit, vecMulVec_apply]
  ring

/-- **The decoded qubit after corner injection** (circuit-level noise). The state
`α |0⟩ + β |1⟩` on the corner qubit is injected into the surface code of distance `d = m + 1 ≥ 3`.
Let `π` be a joint law of the logical flips whose marginals are the failure probabilities of the two
decoders. Then the input state after these flips has the decoded expectations of the logical `Z` and
`X`, and its trace distance from the input state is at most
`2 (430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d)`. -/
theorem injected_flippedQubit {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    (h : star α * α + star β * β = 1) {π : Bool × Bool → ℝ}
    (hπ : IsFlipLaw π (injectionFail p decZ) (injectionFail p decX)) :
    (FinTwo.pauliZ * flippedQubit π (inputQubit α β)).trace.re = injectedExpectation p decZ
        (vecMulVec (cornerKet m T α β) (star (cornerKet m T α β))) ∧
      (FinTwo.pauliX * flippedQubit π (inputQubit α β)).trace.re = injectedExpectation p decX
        (vecMulVec (cornerKet m T α β) (star (cornerKet m T α β))) ∧
      traceDistance (flippedQubit π (inputQubit α β)) (inputQubit α β) ≤
        2 * injectionError m T p := by
  obtain ⟨h1, h2⟩ := hπ.trace_mul (inputQubit α β)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Complex.re_ofReal_mul, trace_qubitZ_inputQubit, injectedExpectation_eq hp (by linarith)
      hdecZ (isInjectionInput_cornerKet h), cornerKet_Z]
  · rw [h2, Complex.re_ofReal_mul, trace_qubitX_inputQubit, injectedExpectation_eq hp (by linarith)
      hdecX (isInjectionInput_cornerKet h), cornerKet_X]
  · refine (hπ.traceDistance_le (posSemidef_vecMulVec_self_star _)
      (trace_inputQubit.trans h)).trans ?_
    have h3 := injectionFail_le (T := T) hp hp0 hm hdecZ
    have h4 := injectionFail_le (T := T) hp hp0 hm hdecX
    unfold injectionError
    linarith

/-- **The decoded qubit with postselection** (circuit-level noise). As `injected_flippedQubit`, for
the runs without a detection event near the corner in the first two rounds, `d = m + 1 ≥ 4` and
`r ≥ 3`. The marginals of `π` are the two probabilities of a logical flip given acceptance. The
trace distance from the input state is at most
`2 (6.8 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d) / (1 - 231 r (r + 1) p)`. -/
theorem postselected_flippedQubit {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m) {r : ℕ}
    (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    (h : star α * α + star β * β = 1) {π : Bool × Bool → ℝ}
    (hπ : IsFlipLaw π (acceptedFailRate p r decZ) (acceptedFailRate p r decX)) :
    (FinTwo.pauliZ * flippedQubit π (inputQubit α β)).trace.re = postselectedExpectation p r decZ
        (vecMulVec (cornerKet m T α β) (star (cornerKet m T α β))) ∧
      (FinTwo.pauliX * flippedQubit π (inputQubit α β)).trace.re = postselectedExpectation p r decX
        (vecMulVec (cornerKet m T α β) (star (cornerKet m T α β))) ∧
      traceDistance (flippedQubit π (inputQubit α β)) (inputQubit α β) ≤
        2 * (postselectedError m T p / (1 - 231 * (r * (r + 1)) * p)) := by
  obtain ⟨h1, h2⟩ := hπ.trace_mul (inputQubit α β)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, Complex.re_ofReal_mul, trace_qubitZ_inputQubit, postselectedExpectation_eq hp
      (by linarith) (by omega) hrp hdecZ (isInjectionInput_cornerKet h), cornerKet_Z]
  · rw [h2, Complex.re_ofReal_mul, trace_qubitX_inputQubit, postselectedExpectation_eq hp
      (by linarith) (by omega) hrp hdecX (isInjectionInput_cornerKet h), cornerKet_X]
  · refine (hπ.traceDistance_le (posSemidef_vecMulVec_self_star _)
      (trace_inputQubit.trans h)).trans ?_
    have h3 := acceptedFailRate_le (T := T) hp hp0 hm hr hrp hdecZ
    have h4 := acceptedFailRate_le (T := T) hp hp0 hm hr hrp hdecX
    linarith

/-- The magic state is normalized, and its expectations of `Z` and `X` are `1 / √2`. -/
theorem magic_amplitudes :
    star ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * (Real.cos (Real.pi / 8) : ℝ) +
        star ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * (Real.sin (Real.pi / 8) : ℝ) = 1 ∧
      (star ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * (Real.cos (Real.pi / 8) : ℝ) -
        star ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * (Real.sin (Real.pi / 8) : ℝ)).re = √2 / 2 ∧
      (star ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * (Real.sin (Real.pi / 8) : ℝ) +
        star ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * (Real.cos (Real.pi / 8) : ℝ)).re = √2 / 2 := by
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
  simp only [RCLike.star_def, Complex.conj_ofReal]
  refine ⟨by exact_mod_cast (by rw [← hcs]; ring), ?_, ?_⟩
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
      ← Real.cos_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul']
    ring
  · rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
      ← Real.sin_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.sin_two_mul]
    ring

/-- **Injection of a magic state: every state with the decoded expectations** (circuit-level noise).
The state `|H⟩ = cos (π/8) |0⟩ + sin (π/8) |1⟩` is injected into the surface code of distance
`d = m + 1 ≥ 3`. Let `τ` be any state of a qubit with the decoded expectations of the logical `X`
and `Z`, and `δ = 430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d`. The fidelity of `τ` with `|H⟩` is at
least `1 - δ`, the trace distance from `|H⟩` is at most `√δ`, `|⟨Y⟩| ≤ 2 √δ`, and after the twirl by
the Hadamard gate the trace distance is at most `δ`. -/
theorem injected_magic_state {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ))
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hX : (FinTwo.pauliX * τ).trace.re = injectedExpectation p decX (vecMulVec ψ (star ψ)))
    (hZ : (FinTwo.pauliZ * τ).trace.re = injectedExpectation p decZ (vecMulVec ψ (star ψ))) :
    1 - injectionError m T p ≤ (magicProjector * τ).trace.re ∧
      traceDistance τ magicProjector ≤ √(injectionError m T p) ∧
      |(FinTwo.pauliY * τ).trace.re| ≤ 2 * √(injectionError m T p) ∧
      traceDistance (hadamardTwirl τ) magicProjector ≤ injectionError m T p := by
  obtain ⟨hn, e1, e2⟩ := magic_amplitudes
  rw [hψ, injectedExpectation_eq hp (by linarith) hdecX (isInjectionInput_cornerKet hn),
    cornerKet_X, e2] at hX
  rw [hψ, injectedExpectation_eq hp (by linarith) hdecZ (isInjectionInput_cornerKet hn),
    cornerKet_Z, e1] at hZ
  have hs : (√2 / 2) * (√2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := magic_state_of_expectations hτ hτ1
    (q := (injectionFail p decX + injectionFail p decZ) / 2) (by
      rw [hX, hZ]
      linear_combination (2 - 2 * injectionFail p decX - 2 * injectionFail p decZ) * hs)
  have h5 : (injectionFail p decX + injectionFail p decZ) / 2 ≤ injectionError m T p := by
    have h6 := injectionFail_le (T := T) hp hp0 hm hdecZ
    have h7 := injectionFail_le (T := T) hp hp0 hm hdecX
    unfold injectionError
    linarith
  have h8 := Real.sqrt_le_sqrt h5
  exact ⟨by linarith, h2.trans h8, h3.trans (by linarith), h4.trans h5⟩

/-- **Injection of a magic state with postselection** (circuit-level noise). As
`injected_magic_state`, for the runs without a detection event near the corner in the first two
rounds, `d = m + 1 ≥ 4`, `r ≥ 3`, and with
`δ = (6.8 p + 2.1 · 10⁹ p² + 6 (T + 2) d ρ ^ d) / (1 - 231 r (r + 1) p)`. -/
theorem postselected_magic_state {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 3 ≤ m) {r : ℕ}
    (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ))
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hX : (FinTwo.pauliX * τ).trace.re = postselectedExpectation p r decX (vecMulVec ψ (star ψ)))
    (hZ : (FinTwo.pauliZ * τ).trace.re = postselectedExpectation p r decZ (vecMulVec ψ (star ψ)))
      {δ : ℝ}
    (hδ : δ = postselectedError m T p / (1 - 231 * (r * (r + 1)) * p)) :
    1 - δ ≤ (magicProjector * τ).trace.re ∧ traceDistance τ magicProjector ≤ √δ ∧
      |(FinTwo.pauliY * τ).trace.re| ≤ 2 * √δ ∧ traceDistance (hadamardTwirl τ) magicProjector
        ≤ δ := by
  obtain ⟨hn, e1, e2⟩ := magic_amplitudes
  rw [hψ, postselectedExpectation_eq hp (by linarith) (by omega) hrp hdecX
    (isInjectionInput_cornerKet hn), cornerKet_X, e2] at hX
  rw [hψ, postselectedExpectation_eq hp (by linarith) (by omega) hrp hdecZ
    (isInjectionInput_cornerKet hn), cornerKet_Z, e1] at hZ
  have hs : (√2 / 2) * (√2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  obtain ⟨h1, h2, h3, h4⟩ := magic_state_of_expectations hτ hτ1
    (q := (acceptedFailRate p r decX + acceptedFailRate p r decZ) / 2) (by
      rw [hX, hZ]
      linear_combination (2 - 2 * acceptedFailRate p r decX - 2 * acceptedFailRate p r decZ) * hs)
  have h5 : (acceptedFailRate p r decX + acceptedFailRate p r decZ) / 2 ≤ δ := by
    have h6 := acceptedFailRate_le (T := T) hp hp0 hm hr hrp hdecZ
    have h7 := acceptedFailRate_le (T := T) hp hp0 hm hr hrp hdecX
    linarith
  have h8 := Real.sqrt_le_sqrt h5
  exact ⟨by linarith, h2.trans h8, h3.trans (by linarith), h4.trans h5⟩

end FowlerCircuit
