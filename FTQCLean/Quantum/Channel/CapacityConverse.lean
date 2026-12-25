/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity
import FTQCLean.Quantum.Channel.DiamondBounds
import QICLean.Entropy.Conditional.ConditionalContinuity
import QICLean.Channel.Entanglement.MaxEntangledOverlap

/-!
# The coherent-information bound for a single code

The converse half of a quantum capacity theorem bounds the dimension of a good code by the
coherent information of the channel output. Feed half of the maximally entangled state `Φ_M`
of a reference `R` and an `M`-dimensional system into the encoder, let `ω` be the joint state of
`R` and the `n` channel outputs `B`, and let `σ` be the state after decoding. Then
(`CapacityCode.log_le`)

  `log M ≤ -S(R | B)_ω + 2 √(1 - F) log M + 3`,

where `F` is the entanglement fidelity of the code and `S(R | B) = S(BR) - S(B)` is the
conditional entropy (`refCondEntropy`, conditioned on the first factor of a matrix on
`B × R`; `-S(R | B)` is the coherent information). The three steps:

* **Data processing** (`refCondEntropy_le_blockExt`). A channel on `B` cannot decrease
  `S(R | B)`: dilate it to an isometry into an environment and the output, which does not change
  the entropies (`traceEntropy_isometry_conj`), and apply strong subadditivity.
* **The ideal state.** `S(R | R')_Φ = -log M` (`refCondEntropy_maxEntState`): `Φ_M` is pure and
  its reduced state is maximally mixed.
* **Continuity.** The decoded state is within trace distance `√(1 - F)` of `Φ_M`
  (Fuchs–van de Graaf for a pure target, QICLean's
  `Matrix.rectangularTraceNorm_sub_omegaProj_le_two_sqrt`), and the conditional entropy is
  continuous in the trace distance with a modulus `2 T log M + η(T) - η(1 + T)`
  (Alicki–Fannes–Winter, QICLean's `conditional_continuity`); the correction term is at most
  `3` (`negMulLog_sub_negMulLog_one_add_le`).

The entropies are QICLean's trace form `traceEntropy`, in natural units.

Sources: H. Barnum, M. A. Nielsen, B. Schumacher, *Information transmission through a noisy
quantum channel*, Phys. Rev. A 57 (1998) 4153; H. Barnum, E. Knill, M. A. Nielsen, *On quantum
fidelities and channel capacities*, IEEE Trans. Inf. Theory 46 (2000) 1317; R. Alicki,
M. Fannes, *Continuity of quantum conditional information*, J. Phys. A 37 (2004) L55;
A. Winter, *Tight uniform continuity bounds for quantum entropies*, Commun. Math. Phys. 347
(2016) 291; M. M. Wilde, *Quantum Information Theory*, 2nd ed., Section 24.3 (the converse of
the quantum capacity theorem); D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (2026 draft), Section 9.3 and Chapter 19.

## Main definitions

* `refCondEntropy X`: `S(R | B) = S(BR) - S(B)` for a matrix on `B × R`.
* `stinespringEnvFirst D`: the Stinespring isometry of a Kraus family, environment first.

## Main statements

* `traceEntropy_isometry_conj`: `S(V X Vᴴ) = S(X)` for an isometry `V`.
* `refCondEntropy_le_blockExt`: data processing for the conditional entropy.
* `traceEntropy_maxEntState`, `ptrR_maxEntState`, `refCondEntropy_maxEntState`.
* `maxEntState_fin_eq_omegaProj`: the two maximally entangled states agree.
* `CapacityCode.log_le`: the coherent-information bound for one code.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Entropies -/

section Entropy

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The entropy is invariant under isometries**: `S(V X Vᴴ) = S(X)` for `Vᴴ V = 1` and `X`
positive semidefinite. -/
theorem traceEntropy_isometry_conj {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {X : Matrix n n ℂ}
    (hX : X.PosSemidef) : traceEntropy (V * X * Vᴴ) = traceEntropy X := by
  set C := CFC.sqrt X
  have hC : C * Cᴴ = X := by
    have hs : Cᴴ = C := (show C.IsHermitian from (CFC.sqrt_nonneg X).isSelfAdjoint).eq
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  have h1 : V * X * Vᴴ = (V * C) * (V * C)ᴴ := by
    rw [← hC, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have h2 : (V * C)ᴴ * (V * C) = Cᴴ * C := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]
  rw [h1, ConditionalMovement.QuantumSSA.traceEntropy_gram, h2,
    ← ConditionalMovement.QuantumSSA.traceEntropy_gram, hC]

/-- The conditional entropy `S(R | B) = S(BR) - S(B)` of a matrix on a system `B` and a
reference `R`, conditioned on the system (the first factor). -/
noncomputable def refCondEntropy (X : Matrix (m × n) (m × n) ℂ) : ℝ :=
  traceEntropy X - traceEntropy (ptrR X)

end Entropy

/-! ### Data processing -/

section DataProcessing

variable {β γ R : Type} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype R]
  [DecidableEq R]

omit [DecidableEq β] [Fintype γ] [DecidableEq γ] in
/-- The entries of `(A ⊗ 1) X (A ⊗ 1)ᴴ`. -/
theorem kron_one_conj_apply {m : Type} (A : Matrix m β ℂ) (X : Matrix (β × R) (β × R) ℂ)
    (u u' : m) (r r' : R) :
    ((A ⊗ₖ (1 : Matrix R R ℂ)) * X * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (u, r) (u', r') =
      ∑ b, ∑ b', A u b * X (b, r) (b', r') * star (A u' b') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq β] [Fintype γ] [DecidableEq γ] in
/-- `tr_R ((A ⊗ 1) X (A ⊗ 1)ᴴ) = A (tr_R X) Aᴴ`. -/
theorem ptrR_kron_one_conj {m : Type} (A : Matrix m β ℂ) (X : Matrix (β × R) (β × R) ℂ) :
    ptrR ((A ⊗ₖ (1 : Matrix R R ℂ)) * X * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) = A * ptrR X * Aᴴ := by
  ext u u'
  change ∑ z, ((A ⊗ₖ (1 : Matrix R R ℂ)) * X * (A ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (u, z) (u', z) = _
  simp only [kron_one_conj_apply]
  simp only [ptrR, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]

/-- The Stinespring isometry `|b⟩ ↦ ∑_j |j⟩ ⊗ D_j |b⟩` of a Kraus family, with the environment
as the first factor. -/
def stinespringEnvFirst (D : KrausFamily β γ) : Matrix (D.Index × γ) β ℂ :=
  Matrix.of fun jc b ↦ D.op jc.1 jc.2 b

omit [Fintype β] [DecidableEq γ] [Fintype R] [DecidableEq R] in
theorem stinespringEnvFirst_isometry {D : KrausFamily β γ} (hD : D.IsTP) :
    (stinespringEnvFirst D)ᴴ * stinespringEnvFirst D = 1 := by
  have h : ∑ j, (D.op j)ᴴ * D.op j = 1 := hD
  rw [← h]
  ext b b'
  simp [stinespringEnvFirst, Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply,
    Fintype.sum_prod_type]

/-- **Data processing for the conditional entropy.** A channel `D` applied to the system cannot
decrease the conditional entropy of the reference given the system:
`S(R | B) ≤ S(R | D(B))`. The proof dilates `D` to an isometry into an environment `E` and the
output `B'`, which does not change `S(R | B)`, and uses strong subadditivity,
`S(R | E B') ≤ S(R | B')`. -/
theorem refCondEntropy_le_blockExt [Nonempty β] [Nonempty R] {D : KrausFamily β γ} (hD : D.IsTP)
    {X : Matrix (β × R) (β × R) ℂ} (hX : X.PosSemidef) :
    refCondEntropy X ≤ refCondEntropy (blockExt D.map R X) := by
  classical
  have : Nonempty D.Index := hD.nonempty_index
  set W := stinespringEnvFirst D
  have hW : Wᴴ * W = 1 := stinespringEnvFirst_isometry hD
  set W' : Matrix ((D.Index × γ) × R) (β × R) ℂ := W ⊗ₖ (1 : Matrix R R ℂ)
  have hW' : W'ᴴ * W' = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hW, Matrix.one_mul,
      one_kronecker_one]
  set Y := W' * X * W'ᴴ
  have hY : Y.PosSemidef := hX.mul_mul_conjTranspose_same W'
  have hssa := ConditionalMovement.QuantumSSA.strong_subadditivity hY
  have hYent : traceEntropy Y = traceEntropy X := traceEntropy_isometry_conj hW' hX
  have hR : ptrR Y = W * ptrR X * Wᴴ := ptrR_kron_one_conj W X
  have hL : ptrL (ConditionalMovement.QuantumSSA.assocMatrix Y) = blockExt D.map R X := by
    ext ⟨c, r⟩ ⟨c', r'⟩
    change ∑ j, Y ((j, c), r) ((j, c'), r') = _
    simp only [Y, W', kron_one_conj_apply]
    simp only [IndependentNoise.blockExt_apply, KrausFamily.map_apply,
      Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, W, stinespringEnvFirst, of_apply,
      blk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hYent, hR, hL,
    traceEntropy_isometry_conj hW (ConditionalMovement.QuantumSSA.ptrR_posSemidef hX)] at hssa
  unfold refCondEntropy
  linarith

end DataProcessing

/-! ### The maximally entangled state -/

section MaxEnt

variable {k : Type} [Fintype k] [DecidableEq k]

/-- The entropy of a multiple of the identity: `S(c 1) = |k| η(c)`. -/
theorem traceEntropy_smul_one (c : ℝ) :
    traceEntropy (c • (1 : Matrix k k ℂ)) = Fintype.card k * Real.negMulLog c := by
  rw [← Algebra.algebraMap_eq_smul_one, ConditionalMovement.QuantumSSA.traceEntropy,
    cfc_algebraMap, Algebra.algebraMap_eq_smul_one, Matrix.trace_smul, Matrix.trace_one]
  simp [mul_comm]

/-- The maximally entangled state is pure: `S(Φ) = 0`. -/
theorem traceEntropy_maxEntState [Nonempty k] : traceEntropy (maxEntState k) = 0 := by
  rw [maxEntState, ConditionalMovement.QuantumSSA.traceEntropy_gram, maxEntCol_isometry,
    ← one_smul ℝ (1 : Matrix Unit Unit ℂ), traceEntropy_smul_one]
  simp

/-- The reduced state of the maximally entangled state is maximally mixed. -/
theorem ptrR_maxEntState [Nonempty k] :
    ptrR (maxEntState k) = ((Fintype.card k : ℝ))⁻¹ • (1 : Matrix k k ℂ) := by
  ext x y
  simp only [ConditionalMovement.QuantumSSA.ptrR, maxEntState_apply, Matrix.smul_apply,
    Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · simp only [h, ite_false, smul_zero]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h rfl

/-- `S(R | R') = -log M` for the maximally entangled state of dimension `M`. -/
theorem refCondEntropy_maxEntState [Nonempty k] :
    refCondEntropy (maxEntState k) = -Real.log (Fintype.card k) := by
  rw [refCondEntropy, traceEntropy_maxEntState, ptrR_maxEntState, traceEntropy_smul_one]
  have hM : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.negMulLog, Real.log_inv]
  field_simp
  ring

/-- The maximally entangled state of `Fin M` is QICLean's `|Ω_M⟩⟨Ω_M|`. -/
theorem maxEntState_fin_eq_omegaProj (M : ℕ) [NeZero M] :
    maxEntState (Fin M) = omegaProj M := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [maxEntState_apply, omegaProj_apply, omegaVec_apply, omegaVec_apply, Fintype.card_fin]
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hs : ((√(M : ℝ) : ℝ) : ℂ) * ((√(M : ℝ) : ℝ) : ℂ) = (M : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM.le, Complex.ofReal_natCast]
  by_cases h1 : i = j <;> by_cases h2 : i' = j' <;>
    simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, zero_mul, mul_zero,
      star_zero]
  rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, one_mul, hs,
    one_div]

/-- A channel tensored with the identity preserves the trace. -/
theorem trace_blockExt_of_isTP {l R : Type} [Fintype l] [Fintype R]
    {K : KrausFamily k l} (hK : K.IsTP) (Y : Matrix (k × R) (k × R) ℂ) :
    (blockExt K.map R Y).trace = Y.trace := by
  rw [IndependentNoise.trace_blockExt, IndependentNoise.trace_eq_sum_blk Y]
  exact Finset.sum_congr rfl fun r _ ↦ KrausFamily.trace_map hK _

/-- The maximally entangled state is positive semidefinite. -/
theorem maxEntState_posSemidef (k : Type) [Fintype k] [DecidableEq k] :
    (maxEntState k).PosSemidef := by
  rw [maxEntState]
  exact posSemidef_self_mul_conjTranspose _

/-- The maximally entangled state has trace one. -/
theorem trace_maxEntState_fin (M : ℕ) [NeZero M] : (maxEntState (Fin M)).trace = 1 := by
  rw [maxEntState_fin_eq_omegaProj]
  exact trace_omegaProj (Nat.pos_of_ne_zero (NeZero.ne M))

end MaxEnt

/-! ### Continuity -/

section Continuity

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `S(R | B)` is QICLean's conditional entropy of the swapped matrix. -/
theorem refCondEntropy_eq_conditionalEntropy {X : Matrix (m × n) (m × n) ℂ}
    (hX : X.IsHermitian) :
    refCondEntropy X =
      ConditionalMovement.QuantumSSA.conditionalEntropy (reindexHom (Equiv.prodComm m n) X) := by
  rw [refCondEntropy, ConditionalMovement.QuantumSSA.conditionalEntropy,
    ConditionalMovement.QuantumSSA.entropy_reindexHom _ hX]
  rfl

/-- The correction term of the Alicki–Fannes–Winter bound is at most `3` for `0 ≤ T ≤ 1`. -/
theorem negMulLog_sub_negMulLog_one_add_le {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    Real.negMulLog T - Real.negMulLog (1 + T) ≤ 3 := by
  have hA : Real.negMulLog T ≤ 1 := by
    rcases h0.eq_or_lt with h | h
    · rw [← h, Real.negMulLog_zero]
      norm_num
    · have hl : 1 - T⁻¹ ≤ Real.log T := Real.one_sub_inv_le_log_of_pos h
      rw [Real.negMulLog]
      have : -T * Real.log T ≤ -T * (1 - T⁻¹) := by nlinarith
      have h2 : -T * (1 - T⁻¹) = 1 - T := by field_simp; ring
      linarith
  have hB : -Real.negMulLog (1 + T) ≤ 2 := by
    have hl : Real.log (1 + T) ≤ 1 + T - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hl0 : 0 ≤ Real.log (1 + T) := Real.log_nonneg (by linarith)
    rw [Real.negMulLog]
    nlinarith
  linarith

/-- **Continuity of `S(R | B)` near the maximally entangled state, with the trace distance**:
for a state `σ` with overlap `F` with `Φ_M` there is `0 ≤ T ≤ √(1 - F)`, `T ≤ 1`, with
`S(R | B)_σ ≤ -log M + 2 T log M + η(T) - η(1 + T)`. -/
theorem refCondEntropy_le_of_overlap {M : ℕ} [NeZero M]
    {σ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    ∃ T : ℝ, 0 ≤ T ∧ T ≤ √(1 - maxEntangledOverlap M σ) ∧ T ≤ 1 ∧
      refCondEntropy σ ≤ -Real.log M + 2 * T * Real.log M + Real.negMulLog T -
        Real.negMulLog (1 + T) := by
  set Φ := maxEntState (Fin M) with hΦdef
  have hΦ : Φ.PosSemidef := maxEntState_posSemidef _
  have htrΦ : Φ.trace = 1 := trace_maxEntState_fin M
  set F := maxEntangledOverlap M σ
  have hF0 : 0 ≤ F := maxEntangledOverlap_nonneg_of_posSemidef hσ
  have hcont := ConditionalMovement.QuantumSSA.conditional_continuity
    (ConditionalMovement.QuantumSSA.reindexHom_posSemidef (Equiv.prodComm (Fin M) (Fin M)) hσ)
    (ConditionalMovement.QuantumSSA.reindexHom_posSemidef (Equiv.prodComm (Fin M) (Fin M)) hΦ)
    (by rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hσ1, Complex.one_re])
    (by rw [ConditionalMovement.QuantumSSA.reindexHom_trace, htrΦ, Complex.one_re])
  rw [← refCondEntropy_eq_conditionalEntropy hσ.isHermitian,
    ← refCondEntropy_eq_conditionalEntropy hΦ.isHermitian,
    show refCondEntropy Φ = -Real.log M by rw [hΦdef, refCondEntropy_maxEntState, Fintype.card_fin],
    Fintype.card_fin] at hcont
  set T := ConditionalMovement.QuantumSSA.traceDistance
    (reindexHom (Equiv.prodComm (Fin M) (Fin M)) σ)
    (reindexHom (Equiv.prodComm (Fin M) (Fin M)) Φ) with hTdef
  have hT : T ≤ √(1 - F) := by
    have h1 : T = rectangularTraceNorm (σ - Φ) / 2 := by
      rw [hTdef, ConditionalMovement.QuantumSSA.traceDistance, ← map_sub,
        ← rectangularTraceNorm_eq_re_trace_abs]
      change rectangularTraceNorm (reindex _ _ (σ - Φ)) / 2 = _
      rw [rectangularTraceNorm_reindex]
    have h2 := rectangularTraceNorm_sub_omegaProj_le_two_sqrt
      (Nat.pos_of_ne_zero (NeZero.ne M)) hσ hσ1
    rw [← maxEntState_fin_eq_omegaProj, ← hΦdef] at h2
    linarith
  have hT0 : 0 ≤ T := ConditionalMovement.QuantumSSA.traceDistance_nonneg _ _
  have hT1 : T ≤ 1 := hT.trans (Real.sqrt_le_one.2 (by linarith))
  refine ⟨T, hT0, hT, hT1, ?_⟩
  have habs := (abs_le.1 hcont).2
  linarith

/-- **A state close to `Φ_M` has coherent information close to `log M`**:
`log M ≤ -S(R | B)_σ + 2 √(1 - F) log M + 3` with `F = ⟨Φ_M| σ |Φ_M⟩`. -/
theorem log_le_of_overlap {M : ℕ} [NeZero M] {σ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    Real.log M ≤ -refCondEntropy σ + 2 * √(1 - maxEntangledOverlap M σ) * Real.log M + 3 := by
  obtain ⟨T, hT0, hT, hT1, h⟩ := refCondEntropy_le_of_overlap hσ hσ1
  have hlogM : 0 ≤ Real.log M :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M))
  have hη := negMulLog_sub_negMulLog_one_add_le hT0 hT1
  have h2T : 2 * T * Real.log M ≤ 2 * √(1 - maxEntangledOverlap M σ) * Real.log M := by gcongr
  linarith

end Continuity

/-! ### The converse bound for one code -/

section CodeBound

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The coherent-information bound for one code** (Barnum–Nielsen–Schumacher;
Barnum–Knill–Nielsen 2000). Let `C` be a code of dimension `M` for `n` uses of the channel `N`,
with entanglement fidelity `F`, and let `ω` be the output of `N^{⊗n}` when the encoder is fed
half of the maximally entangled state `Φ_M`. Then

  `log M ≤ -S(R | B)_ω + 2 √(1 - F) log M + 3`,

where `-S(R | B)_ω` is the coherent information of `ω`. The proof: the decoder cannot decrease
`S(R | B)` (data processing, `refCondEntropy_le_blockExt`); the decoded state `σ` is within trace
distance `√(1 - F)` of `Φ_M` and the
conditional entropy is continuous (`log_le_of_overlap`). -/
theorem CapacityCode.log_le [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) {n M : ℕ}
    [NeZero M] (C : CapacityCode N n M) :
    Real.log M ≤ -refCondEntropy (blockExt (N.tensorPow n).map (Fin M)
        (blockExt C.enc.map (Fin M) (maxEntState (Fin M)))) +
      2 * √(1 - C.fidelity) * Real.log M + 3 := by
  have : Nonempty β := hN.nonempty_target
  set Φ := maxEntState (Fin M) with hΦdef
  set τ := blockExt C.enc.map (Fin M) Φ with hτdef
  set ω := blockExt (N.tensorPow n).map (Fin M) τ with hωdef
  set σ := blockExt C.dec.map (Fin M) ω with hσdef
  have hΦ : Φ.PosSemidef := maxEntState_posSemidef _
  have hτ : τ.PosSemidef := IndependentNoise.posSemidef_blockExt _ hΦ
  have hω : ω.PosSemidef := IndependentNoise.posSemidef_blockExt _ hτ
  have hσ : σ.PosSemidef := IndependentNoise.posSemidef_blockExt _ hω
  have hσch : σ = blockExt C.channel (Fin M) Φ := by
    rw [CapacityCode.channel, IndependentNoise.blockExt_comp, IndependentNoise.blockExt_comp]
  have htrΦ : Φ.trace = 1 := trace_maxEntState_fin M
  have htrσ : σ.trace = 1 := by
    rw [hσdef, trace_blockExt_of_isTP C.isTP_dec, hωdef,
      trace_blockExt_of_isTP (KrausFamily.isTP_tensorPow hN n), hτdef,
      trace_blockExt_of_isTP C.isTP_enc, htrΦ]
  -- data processing
  have hdp : refCondEntropy ω ≤ refCondEntropy σ := refCondEntropy_le_blockExt C.isTP_dec hω
  -- the fidelity is the overlap with the maximally entangled state
  have hF : maxEntangledOverlap M σ = C.fidelity := by
    rw [maxEntangledOverlap_def, ← maxEntState_fin_eq_omegaProj, ← hΦdef, Matrix.trace_mul_comm,
      hσch, hΦdef, trace_blockExt_maxEntState_mul, CapacityCode.fidelity, entFidelity,
      Fintype.card_fin]
    rw [show ((M : ℂ))⁻¹ ^ 2 = (((M : ℝ) ^ 2)⁻¹ : ℝ) by push_cast; ring, Complex.re_ofReal_mul,
      inv_mul_eq_div]
  have h := log_le_of_overlap hσ htrσ
  rw [hF] at h
  linarith

end CodeBound

end Capacity
