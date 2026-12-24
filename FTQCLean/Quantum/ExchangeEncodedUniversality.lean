/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.ExchangeAndRouting
import FTQCLean.Clifford.HierarchyLevels

/-!
# Every encoded two-qubit gate from exchange pulses on two DFS blocks

Complement to Gottesman's Section 18.1 (Chapter 18 of the 2026 draft, titled only) and to
`FTQCLean.Quantum.ExchangeAndRouting`. Two logical qubits are encoded in two four-qubit
decoherence-free blocks by `ExchangeUniversality.dfs8Encoder`. The available pulses
(`ExchangeUniversality.twoBlockPulses`) are

* the two-body exchanges `e^{-iθ SWAP_{12}}`, `e^{-iθ SWAP_{23}}` inside either block, and
* the block-exchange evolution `e^{-iθ P_{block}}`, `P_{block} = SWAP_{15} SWAP_{26} SWAP_{37}
  SWAP_{48}`, which acts on the encoded pair as `cos θ - i sin θ SWAP_L`.

All of them commute with collective noise. The main result:

* **Every encoded two-qubit unitary is exactly a product of these pulses**
  (`ExchangeUniversality.exists_twoBlockPulses_eq`): for every `U ∈ U(4)` there is a product `W`
  of pulses with `W V₂ = V₂ U`, with no phase left over. In particular the pulses generate the
  encoded `SU(4)`.

The steps:

* the logical action of the pulses: in-block pulses act as `M ⊗ 1` or `1 ⊗ M`
  (`ExchangeUniversality.exchangeGate_liftPerm_mul_dfs8Encoder`), so by the five-pulse
  decomposition every `u ⊗ 1` and `1 ⊗ u` with `u ∈ SU(2)` is realized
  (`ExchangeUniversality.realizes_blockGate`);
* **the logical `ZZ` rotation** (`ExchangeUniversality.zzRotation`):
  `B(θ) Z₁ B(θ) Z₁ = e^{-iθ} e^{-iθ Z⊗Z}` with `B(θ) = cos θ - i sin θ SWAP_L`, a diagonal
  matrix with entries `e^{-2iθ}` and `1`;
* at `θ = π/4`, with local phase gates, this is the controlled-`Z`, up to the phase `i`
  (`ExchangeUniversality.toPair_cz_eq`); with Hadamards, both `CNOT`s, and with
  `Universality.twoQubit_mem_cnotSingleSubgroup` every unitary up to a global phase
  (`ExchangeUniversality.phaseRealizes_toPair`);
* the global phases themselves are realized: `-e^{-2iθ}` is the product of two `ZZ`
  rotations conjugated by a local `X` (`ExchangeUniversality.realizes_smul_one`).

## What is not proved

The entangling resource is the four-body block-exchange evolution `e^{-iθ P_{block}}`. The
exact two-body exchange sequences of DiVincenzo et al. (found numerically) are not formalized.
A single exchange between the blocks does not suffice with in-block gates alone: for the cross
exchange `X = SWAP_{(4,5)}` one has `Π X Π = Π / 2` on the code space, and on `C ⊕ X C` the
exchange acts as a fixed reflection tensored with the identity, so with gates acting inside the
blocks away from the coupled qubits it generates no entanglement. Sequences that also act on
the coupled qubits were searched numerically, and only non-entangling solutions were found. This
analysis is not formalized.

## References

* D. P. DiVincenzo, D. Bacon, J. Kempe, G. Burkard, K. B. Whaley, *Universal quantum
  computation with the exchange interaction*, Nature 408, 339 (2000).
* D. Bacon, J. Kempe, D. A. Lidar, K. B. Whaley, *Universal fault-tolerant quantum computation
  on decoherence-free subspaces*, Phys. Rev. Lett. 85, 1758 (2000).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 18.1 (draft of
  2026).
-/

open Matrix
open scoped Kronecker

namespace ExchangeUniversality

open NoiselessSubsystem Universality

/-! ### Realized logical gates -/

section Realized

/-- The pulses on two four-qubit blocks: the exchanges `e^{-iθ SWAP_{12}}` and
`e^{-iθ SWAP_{23}}` inside either block, and the block-exchange evolution `e^{-iθ P_{block}}`. -/
def twoBlockPulses : Set (Matrix (TwoBlocks → ZMod 2) (TwoBlocks → ZMod 2) ℂ) :=
  {W | ∃ θ : ℝ, (∃ b : Bool, W = exchangeGate (liftPerm b (Equiv.swap 0 1)) θ ∨
      W = exchangeGate (liftPerm b (Equiv.swap 1 2)) θ) ∨ W = exchangeGate blockSwap θ}

/-- The logical gate `M` of the two encoded qubits is realized by a product of pulses. -/
def Realizes (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) : Prop :=
  ∃ W ∈ Submonoid.closure twoBlockPulses, W * dfs8Encoder = dfs8Encoder * M

theorem realizes_one : Realizes 1 :=
  ⟨1, one_mem _, by rw [Matrix.one_mul, Matrix.mul_one]⟩

theorem Realizes.mul {M N : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ} (hM : Realizes M)
    (hN : Realizes N) : Realizes (M * N) := by
  obtain ⟨W, hW, h⟩ := hM
  obtain ⟨W', hW', h'⟩ := hN
  exact ⟨W * W', (Submonoid.closure twoBlockPulses).mul_mem hW hW', mul_intertwine h h'⟩

/-- The gate `M` on the first (`false`) or the second (`true`) encoded qubit. -/
def blockGate : Bool → Matrix (ZMod 2) (ZMod 2) ℂ →
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ
  | false, M => M ⊗ₖ 1
  | true, M => 1 ⊗ₖ M

theorem blockGate_mul (b : Bool) (M N : Matrix (ZMod 2) (ZMod 2) ℂ) :
    blockGate b (M * N) = blockGate b M * blockGate b N := by
  cases b <;> simp [blockGate, ← Matrix.mul_kronecker_mul]

theorem blockGate_one (b : Bool) : blockGate b 1 = 1 := by
  cases b <;> simp [blockGate]

theorem blockGate_smul (b : Bool) (c : ℂ) (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    blockGate b (c • M) = c • blockGate b M := by
  cases b <;> simp [blockGate, Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem blockGate_sub (b : Bool) (M N : Matrix (ZMod 2) (ZMod 2) ℂ) :
    blockGate b (M - N) = blockGate b M - blockGate b N := by
  cases b <;> ext <;> simp [blockGate, sub_mul, mul_sub]

theorem permOp_liftPerm_mul_dfs8Encoder (b : Bool) {σ : Equiv.Perm (Fin 4)}
    {M : Matrix (ZMod 2) (ZMod 2) ℂ} (h : permOp σ * dfs4Encoder = dfs4Encoder * M) :
    permOp (liftPerm b σ) * dfs8Encoder = dfs8Encoder * blockGate b M := by
  cases b
  exacts [permOp_liftPerm_false_mul_dfs8Encoder h, permOp_liftPerm_true_mul_dfs8Encoder h]

/-- The logical image `cos θ - i sin θ M` of an exchange pulse whose exchange acts as `M`. -/
noncomputable def pulseL {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (θ : ℝ) :
    Matrix n n ℂ :=
  (Real.cos θ : ℂ) • 1 - (Complex.I * Real.sin θ) • M

theorem exchangeGate_mul_dfs4Encoder {σ : Equiv.Perm (Fin 4)} {M : Matrix (ZMod 2) (ZMod 2) ℂ}
    (h : permOp σ * dfs4Encoder = dfs4Encoder * M) (θ : ℝ) :
    exchangeGate σ θ * dfs4Encoder = dfs4Encoder * pulseL M θ := by
  rw [exchangeGate, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, h, pulseL,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

/-- **An exchange inside block `b` acts on the encoded pair as `pulseL M θ` on qubit `b`.** -/
theorem exchangeGate_liftPerm_mul_dfs8Encoder (b : Bool) {σ : Equiv.Perm (Fin 4)}
    {M : Matrix (ZMod 2) (ZMod 2) ℂ} (h : permOp σ * dfs4Encoder = dfs4Encoder * M) (θ : ℝ) :
    exchangeGate (liftPerm b σ) θ * dfs8Encoder = dfs8Encoder * blockGate b (pulseL M θ) := by
  rw [exchangeGate, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    permOp_liftPerm_mul_dfs8Encoder b h, pulseL, blockGate_sub, blockGate_smul, blockGate_smul,
    blockGate_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]

/-- **Every encoded single-qubit gate `u ∈ SU(2)` on either block is realized** by five exchange
pulses inside that block. -/
theorem realizes_blockGate (b : Bool) (U : Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    Realizes (blockGate b U) := by
  obtain ⟨α, β, γ, h⟩ := exists_five_exchange_pulses U
  have e1 := exchangeGate_mul_dfs4Encoder permOp_swap01_mul_dfs4Encoder
  have e2 := exchangeGate_mul_dfs4Encoder permOp_swap12_mul_dfs4Encoder
  have hV := mul_intertwine (mul_intertwine (mul_intertwine (mul_intertwine (e1 α)
    (e2 magicAngle)) (e1 β)) (e2 (-magicAngle))) (e1 γ)
  rw [h] at hV
  have hU := congrArg (dfs4Encoderᴴ * ·) hV
  simp only [← Matrix.mul_assoc, dfs4Encoder_isometry, Matrix.one_mul] at hU
  have f1 := exchangeGate_liftPerm_mul_dfs8Encoder b permOp_swap01_mul_dfs4Encoder
  have f2 := exchangeGate_liftPerm_mul_dfs8Encoder b permOp_swap12_mul_dfs4Encoder
  have m1 : ∀ θ, exchangeGate (liftPerm b (Equiv.swap 0 1)) θ ∈
      Submonoid.closure twoBlockPulses := fun θ ↦
    Submonoid.subset_closure ⟨θ, Or.inl ⟨b, Or.inl rfl⟩⟩
  have m2 : ∀ θ, exchangeGate (liftPerm b (Equiv.swap 1 2)) θ ∈
      Submonoid.closure twoBlockPulses := fun θ ↦
    Submonoid.subset_closure ⟨θ, Or.inl ⟨b, Or.inr rfl⟩⟩
  refine ⟨_, mul_mem (mul_mem (mul_mem (mul_mem (m1 α) (m2 magicAngle)) (m1 β))
    (m2 (-magicAngle))) (m1 γ), ?_⟩
  rw [mul_intertwine (mul_intertwine (mul_intertwine (mul_intertwine (f1 α) (f2 magicAngle))
    (f1 β)) (f2 (-magicAngle))) (f1 γ), hU]
  simp only [blockGate_mul, Matrix.mul_assoc]

/-- The block-exchange evolution realizes `B(θ) = cos θ - i sin θ SWAP_L`. -/
theorem realizes_blockSwap (θ : ℝ) : Realizes (pulseL logicalSwap θ) :=
  ⟨_, Submonoid.subset_closure ⟨θ, Or.inr rfl⟩, exchangeGate_blockSwap_mul_dfs8Encoder θ⟩

end Realized

/-! ### The logical `ZZ` rotation -/

section ZZ

theorem blockGate_false_logicalZ :
    blockGate false logicalZ = diagonal fun p : ZMod 2 × ZMod 2 ↦ if p.1 = 0 then 1 else -1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    simp [blockGate, logicalZ]

/-- **The logical `ZZ` rotation from the block exchange**: with `B(θ) = cos θ - i sin θ SWAP_L`
and the logical `Z` on the first qubit, `B(θ) Z₁ B(θ) Z₁ = e^{-iθ} e^{-iθ Z⊗Z}`, the diagonal
matrix with entry `e^{-2iθ} = (cos θ - i sin θ)²` on `|00⟩, |11⟩` and `1` on `|01⟩, |10⟩`. -/
theorem zzRotation (θ : ℝ) :
    pulseL logicalSwap θ * blockGate false logicalZ * pulseL logicalSwap θ *
        blockGate false logicalZ =
      diagonal fun p : ZMod 2 × ZMod 2 ↦
        if p.1 = p.2 then ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) ^ 2 else 1 := by
  have hcs := Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hI := Complex.I_sq
  rw [blockGate_false_logicalZ]
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    simp only [add_zero, and_false, and_self, and_true, Complex.ofReal_cos, Complex.ofReal_sin,
      diagonal_apply_eq, diagonal_apply_ne, Finset.sum_const_zero, Fintype.sum_prod_type, ite_mul,
      logicalSwap, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.sum_zmod_two, mul_ite, mul_neg, mul_one, mul_zero, ne_eq, neg_add_rev, neg_mul,
      neg_neg, neg_sub, neg_zero, not_false_eq_true, of_apply, one_ne_zero, Pi.smul_apply,
      Prod.mk.injEq, Prod.swap_prod_mk, pulseL, ↓reduceIte, smul_eq_mul, smul_of, sub_self,
      sub_zero, zero_add, zero_mul, zero_ne_one, zero_sub] <;>
    first
    | linear_combination
    | linear_combination hcs
    | linear_combination -hcs
    | linear_combination hcs - Complex.sin (θ : ℂ) ^ 2 * hI

end ZZ

/-! ### Realized up to a global phase -/

section Phase

/-- `M` is realized up to a global phase. -/
def PhaseRealizes (M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ Realizes (c • M)

theorem Realizes.phaseRealizes {M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ}
    (h : Realizes M) : PhaseRealizes M :=
  ⟨1, by simp, by rwa [one_smul]⟩

theorem PhaseRealizes.mul {M N : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ}
    (hM : PhaseRealizes M) (hN : PhaseRealizes N) : PhaseRealizes (M * N) := by
  obtain ⟨c, hc, h⟩ := hM
  obtain ⟨d, hd, h'⟩ := hN
  refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
  have := h.mul h'
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this

theorem PhaseRealizes.of_smul {M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ} {d : ℂ}
    (hd : ‖d‖ = 1) (h : PhaseRealizes (d • M)) : PhaseRealizes M := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c * d, by rw [norm_mul, hc, hd, one_mul], by rwa [smul_smul] at h⟩

theorem det_bit (A : Matrix (ZMod 2) (ZMod 2) ℂ) : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

theorem norm_det_of_mem_unitaryGroup {n : Type} [Fintype n] [DecidableEq n] {u : Matrix n n ℂ}
    (hu : u ∈ Matrix.unitaryGroup n ℂ) : ‖u.det‖ = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp hu)
  rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
    Complex.star_def, Complex.conj_mul'] at h
  exact_mod_cast (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)

theorem smul_mem_unitaryGroup {n : Type} [Fintype n] [DecidableEq n] {u : Matrix n n ℂ}
    (hu : u ∈ Matrix.unitaryGroup n ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    c • u ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hu ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul, Complex.star_def,
    Complex.conj_mul', hc]
  simp

/-- A one-qubit unitary has determinant `1` after multiplication by a phase. -/
theorem exists_smul_mem_specialUnitaryGroup {u : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (ZMod 2) ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • u ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq u.det (show 0 < 2 by norm_num)
  have hμn : ‖μ‖ = 1 := by
    have h : ‖μ‖ ^ 2 = 1 := by rw [← norm_pow, hμ, norm_det_of_mem_unitaryGroup hu]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp h
  have hμ0 : μ ≠ 0 := fun h ↦ by simp [h] at hμn
  have hn : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμn, inv_one]
  refine ⟨μ⁻¹, hn, Matrix.mem_specialUnitaryGroup_iff.2 ⟨smul_mem_unitaryGroup hu hn, ?_⟩⟩
  rw [Matrix.det_smul, ZMod.card, ← hμ, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow]

/-- **Every encoded single-qubit unitary is realized up to a phase.** -/
theorem phaseRealizes_blockGate (b : Bool) {u : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (ZMod 2) ℂ) : PhaseRealizes (blockGate b u) := by
  obtain ⟨c, hn, hv⟩ := exists_smul_mem_specialUnitaryGroup hu
  refine ⟨c, hn, ?_⟩
  rw [← blockGate_smul]
  exact realizes_blockGate b ⟨_, hv⟩

end Phase

/-! ### From the register `Fin 2 → F2` to pairs of bits -/

section Transport

/-- Two-qubit configurations as pairs of bits. -/
def pairEquiv : (Fin 2 → ZMod 2) ≃ ZMod 2 × ZMod 2 := piFinTwoEquiv fun _ ↦ ZMod 2

/-- A two-qubit matrix on the register `Fin 2 → F2`, indexed by pairs of bits. -/
def toPair (M : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ) :
    Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ :=
  M.submatrix pairEquiv.symm pairEquiv.symm

theorem toPair_mul (A B : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ) :
    toPair (A * B) = toPair A * toPair B :=
  (Matrix.submatrix_mul_equiv A B _ _ _).symm

theorem toPair_one : toPair 1 = 1 :=
  Matrix.submatrix_one_equiv _

theorem toPair_onSite_zero (K : Matrix (ZMod 2) (ZMod 2) ℂ) :
    toPair (Qubit.onSite 0 K) = blockGate false K := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [toPair, pairEquiv, Qubit.onSite, Matrix.piKron_apply, Fin.prod_univ_two, blockGate,
    Matrix.one_apply]

theorem toPair_onSite_one (K : Matrix (ZMod 2) (ZMod 2) ℂ) :
    toPair (Qubit.onSite 1 K) = blockGate true K := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [toPair, pairEquiv, Qubit.onSite, Matrix.piKron_apply, Fin.prod_univ_two, blockGate,
    Matrix.one_apply]

theorem toPair_cz : toPair (Clifford.cz (0 : Fin 2) 1) =
    diagonal fun p : ZMod 2 × ZMod 2 ↦ if p.1 = 1 ∧ p.2 = 1 then -1 else 1 := by
  rw [toPair, Clifford.cz, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext ⟨a, b⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    simp [pairEquiv, show ZMod.val (1 : ZMod 2) = 1 from rfl]

end Transport

/-! ### The controlled-`Z` and the `CNOT`s -/

section CNOT

/-- The phase gate `diag(i, 1)`. -/
noncomputable def phaseI : Matrix (ZMod 2) (ZMod 2) ℂ :=
  diagonal fun i ↦ if i = 0 then Complex.I else 1

theorem phaseI_mem_unitaryGroup : phaseI ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, phaseI,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases Matrix.zmod_two_cases i with rfl | rfl <;> simp

theorem logicalZ_mem_unitaryGroup : logicalZ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, logicalZ,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases Matrix.zmod_two_cases i with rfl | rfl <;> simp

/-- **The controlled-`Z` from two block exchanges**: `CZ = -i (S ⊗ S) B(π/4) Z₁ B(π/4) Z₁` with
the phase gate `S = diag(i, 1)`. -/
theorem toPair_cz_eq : toPair (Clifford.cz (0 : Fin 2) 1) =
    (-Complex.I) • (blockGate false phaseI * blockGate true phaseI *
      (pulseL logicalSwap (Real.pi / 4) * blockGate false logicalZ *
        pulseL logicalSwap (Real.pi / 4) * blockGate false logicalZ)) := by
  have hc : ((Real.cos (Real.pi / 4) : ℂ) - Complex.I * Real.sin (Real.pi / 4)) ^ 2 =
      -Complex.I := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    push_cast
    linear_combination (1 / 4 - Complex.I / 2 + Complex.I ^ 2 / 4) * h2 +
      (1 / 2) * Complex.I_sq
  have hD : blockGate false phaseI * blockGate true phaseI =
      diagonal fun p : ZMod 2 × ZMod 2 ↦
        (if p.1 = 0 then Complex.I else 1) * (if p.2 = 0 then Complex.I else 1) := by
    simp only [blockGate, phaseI, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext ⟨a, b⟩
    simp
  rw [zzRotation, hc, hD, Matrix.diagonal_mul_diagonal, toPair_cz, ← Matrix.diagonal_smul]
  congr 1
  funext ⟨a, b⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    simp

theorem phaseRealizes_cz : PhaseRealizes (toPair (Clifford.cz (0 : Fin 2) 1)) := by
  rw [toPair_cz_eq]
  refine PhaseRealizes.of_smul (d := Complex.I) (by simp) ?_
  rw [smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
    one_smul]
  refine ((phaseRealizes_blockGate false phaseI_mem_unitaryGroup).mul
    (phaseRealizes_blockGate true phaseI_mem_unitaryGroup)).mul ?_
  refine (((realizes_blockSwap _).phaseRealizes.mul ?_).mul
    (realizes_blockSwap _).phaseRealizes).mul ?_ <;>
  exact phaseRealizes_blockGate false logicalZ_mem_unitaryGroup

theorem phaseRealizes_hadamard (j : Fin 2) : PhaseRealizes (toPair (Clifford.hadamard j)) := by
  have h : Qubit.hadamard = Complex.I • su2H := by
    rw [su2H, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  refine PhaseRealizes.of_smul (d := -Complex.I) (by simp) ?_
  refine ⟨1, by simp, ?_⟩
  rw [one_smul]
  fin_cases j
  · change Realizes (-Complex.I • toPair (Qubit.onSite 0 Qubit.hadamard))
    rw [toPair_onSite_zero, h, blockGate_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul]
    exact realizes_blockGate false ⟨_, su2H_mem_specialUnitaryGroup⟩
  · change Realizes (-Complex.I • toPair (Qubit.onSite 1 Qubit.hadamard))
    rw [toPair_onSite_one, h, blockGate_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg,
      one_smul]
    exact realizes_blockGate true ⟨_, su2H_mem_specialUnitaryGroup⟩

theorem cz_comm : Clifford.cz (0 : Fin 2) 1 = Clifford.cz 1 0 := by
  simp only [Clifford.cz, mul_comm]

theorem cnot_eq_hadamard_cz {a b : Fin 2} (h : a ≠ b) :
    Clifford.cnot a b = Clifford.hadamard b * Clifford.cz a b * Clifford.hadamard b := by
  rw [Clifford.cz_eq a b h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Clifford.hadamard_mul_self,
    Matrix.one_mul, Matrix.mul_assoc, Clifford.hadamard_mul_self, Matrix.mul_one]

theorem phaseRealizes_cnot {a b : Fin 2} (h : a ≠ b) :
    PhaseRealizes (toPair (Clifford.cnot a b)) := by
  have hcz : PhaseRealizes (toPair (Clifford.cz a b)) := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl h
    · exact phaseRealizes_cz
    · change PhaseRealizes (toPair (Clifford.cz (1 : Fin 2) 0))
      rw [← cz_comm]
      exact phaseRealizes_cz
    · exact absurd rfl h
  rw [cnot_eq_hadamard_cz h, toPair_mul, toPair_mul]
  exact ((phaseRealizes_hadamard b).mul hcz).mul (phaseRealizes_hadamard b)

theorem cnot_conjTranspose {a b : Fin 2} (h : a ≠ b) :
    (Clifford.cnot a b)ᴴ = Clifford.cnot a b := by
  have hcz : (Clifford.cz a b)ᴴ = Clifford.cz a b := by
    rw [Clifford.cz, Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp
  rw [cnot_eq_hadamard_cz h, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Clifford.hadamard_conjTranspose, hcz, Matrix.mul_assoc]

end CNOT

/-! ### Every two-qubit unitary up to a phase -/

section UpToPhase

theorem phaseRealizes_onSite (j : Fin 2) {u : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hu : u ∈ Matrix.unitaryGroup (ZMod 2) ℂ) : PhaseRealizes (toPair (Qubit.onSite j u)) := by
  fin_cases j
  · exact (toPair_onSite_zero u).symm ▸ phaseRealizes_blockGate false hu
  · exact (toPair_onSite_one u).symm ▸ phaseRealizes_blockGate true hu

/-- **Every two-qubit unitary is realized up to a global phase**, through the exact
`CNOT + U(2)` decomposition `Universality.twoQubit_mem_cnotSingleSubgroup`. -/
theorem phaseRealizes_toPair (U : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) :
    PhaseRealizes (toPair U) := by
  have hU := twoQubit_mem_cnotSingleSubgroup U
  rw [cnotSingleSubgroup] at hU
  refine Subgroup.closure_induction''
    (p := fun (x : Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ) _ ↦
      PhaseRealizes (toPair (x : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ))) ?_ ?_ ?_ ?_ hU
  · rintro x (⟨j, u, rfl⟩ | hx)
    · exact phaseRealizes_onSite j u.property
    · rcases hx with rfl | rfl
      · exact phaseRealizes_cnot (by decide)
      · exact phaseRealizes_cnot (by decide)
  · rintro x (⟨j, u, rfl⟩ | hx)
    · rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
      change PhaseRealizes (toPair (Qubit.onSite j u.val)ᴴ)
      rw [Qubit.onSite_conjTranspose]
      exact phaseRealizes_onSite j (u⁻¹).property
    · rcases hx with rfl | rfl
      · rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
        change PhaseRealizes (toPair (Clifford.cnot (0 : Fin 2) 1)ᴴ)
        rw [cnot_conjTranspose (by decide)]
        exact phaseRealizes_cnot (by decide)
      · rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
        change PhaseRealizes (toPair (Clifford.cnot (1 : Fin 2) 0)ᴴ)
        rw [cnot_conjTranspose (by decide)]
        exact phaseRealizes_cnot (by decide)
  · rw [Matrix.UnitaryGroup.one_val, toPair_one]
    exact realizes_one.phaseRealizes
  · intro x y _ _ hx hy
    rw [Matrix.UnitaryGroup.mul_val, toPair_mul]
    exact hx.mul hy

end UpToPhase

/-! ### The global phases, and exact realization -/

section Exact

theorem logicalX_mem_unitaryGroup : logicalX ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rcases Matrix.zmod_two_cases i with rfl | rfl <;>
    rcases Matrix.zmod_two_cases j with rfl | rfl <;>
    simp [logicalX, Matrix.mul_apply, sum_zmod_two]

/-- `i M ∈ SU(2)` for a unitary `M` of determinant `-1`. -/
theorem I_smul_mem_specialUnitaryGroup {M : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (ZMod 2) ℂ) (hdet : M.det = -1) :
    Complex.I • M ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨smul_mem_unitaryGroup hM (by simp), ?_⟩
  rw [Matrix.det_smul, ZMod.card, hdet, Complex.I_sq]
  norm_num

theorem det_logicalZ : logicalZ.det = -1 := by
  rw [det_bit]
  simp [logicalZ]

theorem det_logicalX : logicalX.det = -1 := by
  rw [det_bit]
  simp [logicalX]

/-- Conjugating the `ZZ` rotation by the logical `X` on the first qubit exchanges its two
eigenvalues. -/
theorem logicalX_conj_diagonal (k : ZMod 2 × ZMod 2 → ℂ) :
    blockGate false logicalX * diagonal k * blockGate false logicalX =
      diagonal fun p ↦ k (p.1 + 1, p.2) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    simp [blockGate, logicalX, Matrix.mul_apply, Fintype.sum_prod_type, sum_zmod_two,
      Matrix.one_apply] <;> rfl

/-- **Every global phase is realized**: `-e^{-2iθ}` is the product of the `ZZ` rotation and its
conjugate by the logical `X`, both made of block exchanges and in-block `SU(2)` gates. -/
theorem realizes_smul_one {w : ℂ} (hw : ‖w‖ = 1) :
    Realizes (w • (1 : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ)) := by
  set θ : ℝ := -Complex.arg (-w) / 2
  have hcis : (Real.cos θ : ℂ) - Complex.I * Real.sin θ = Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  have hsq : ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) ^ 2 = -w := by
    rw [hcis, ← Complex.exp_natCast_mul]
    have := Complex.norm_mul_exp_arg_mul_I (-w)
    rw [norm_neg, hw, Complex.ofReal_one, one_mul] at this
    rw [← this]
    congr 1
    simp only [θ]
    push_cast
    ring
  set k : ZMod 2 × ZMod 2 → ℂ := fun p ↦
    if p.1 = p.2 then ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) ^ 2 else 1
  have hZ := realizes_blockGate false ⟨_, I_smul_mem_specialUnitaryGroup
    logicalZ_mem_unitaryGroup det_logicalZ⟩
  have hX := realizes_blockGate false ⟨_, I_smul_mem_specialUnitaryGroup
    logicalX_mem_unitaryGroup det_logicalX⟩
  simp only [blockGate_smul] at hZ hX
  have hB := realizes_blockSwap θ
  have hK : Realizes (-(diagonal k)) := by
    have h := ((hB.mul hZ).mul hB).mul hZ
    have e : pulseL logicalSwap θ * Complex.I • blockGate false logicalZ * pulseL logicalSwap θ *
        Complex.I • blockGate false logicalZ = -(diagonal k) := by
      rw [← zzRotation]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
    rwa [e] at h
  have hXK : Realizes (diagonal fun p ↦ k (p.1 + 1, p.2)) := by
    have h := (hX.mul hK).mul hX
    have e : Complex.I • blockGate false logicalX * -diagonal k *
        Complex.I • blockGate false logicalX = diagonal fun p ↦ k (p.1 + 1, p.2) := by
      rw [← logicalX_conj_diagonal]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_neg, Matrix.neg_mul,
        Complex.I_mul_I, neg_one_smul, neg_neg, smul_neg]
    rwa [e] at h
  have hsq' := hsq
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at hsq'
  have h := hK.mul hXK
  convert h using 1
  rw [Matrix.neg_mul, Matrix.diagonal_mul_diagonal]
  ext ⟨a, b⟩ ⟨c, d⟩
  rcases Matrix.zmod_two_cases a with rfl | rfl <;>
    rcases Matrix.zmod_two_cases b with rfl | rfl <;>
    rcases Matrix.zmod_two_cases c with rfl | rfl <;>
    rcases Matrix.zmod_two_cases d with rfl | rfl <;>
    simp [k, hsq', show (1 : ZMod 2) + 1 = 0 from rfl]

theorem PhaseRealizes.realizes {M : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ}
    (h : PhaseRealizes M) : Realizes M := by
  obtain ⟨c, hc, h⟩ := h
  have hc0 : c ≠ 0 := fun h0 ↦ by simp [h0] at hc
  have := (realizes_smul_one (w := c⁻¹) (by rw [norm_inv, hc, inv_one])).mul h
  rwa [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this

/-- **Encoded universality on two DFS blocks** (DiVincenzo–Bacon–Kempe–Burkard–Whaley; Gottesman,
Section 18.1): every unitary `U ∈ U(4)` of the two encoded qubits is exactly a product `W` of
exchange pulses inside the blocks and block-exchange pulses, `W V₂ = V₂ U`. Every pulse commutes
with collective noise. -/
theorem exists_twoBlockPulses_eq (U : Matrix.unitaryGroup (ZMod 2 × ZMod 2) ℂ) :
    ∃ W ∈ Submonoid.closure twoBlockPulses,
      W * dfs8Encoder = dfs8Encoder * (U : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ) := by
  set U' : Matrix (Fin 2 → ZMod 2) (Fin 2 → ZMod 2) ℂ :=
    (U : Matrix (ZMod 2 × ZMod 2) (ZMod 2 × ZMod 2) ℂ).submatrix pairEquiv pairEquiv
  have hU' : U' ∈ Matrix.unitaryGroup (Fin 2 → ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp U.property, Matrix.submatrix_one_equiv]
  have h := (phaseRealizes_toPair ⟨U', hU'⟩).realizes
  have he : toPair U' = U := by
    simp [toPair, U', Matrix.submatrix_submatrix]
  rw [he] at h
  exact h

/-- The encoded `CNOT` as an explicit instance. -/
example : ∃ W ∈ Submonoid.closure twoBlockPulses,
    W * dfs8Encoder = dfs8Encoder * toPair (Clifford.cnot (0 : Fin 2) 1) :=
  (phaseRealizes_cnot (by decide)).realizes

end Exact

end ExchangeUniversality
