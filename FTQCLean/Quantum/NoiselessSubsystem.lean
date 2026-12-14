/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.DecoherenceFree
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Noiseless subsystems: the structure theorem, collective noise, and encoded computation

A `†`-closed algebra `𝒜` of error operators on a finite-dimensional space decomposes the space as
`⊕_J ℂ^{n_J} ⊗ ℂ^{m_J}` with `𝒜 = ⊕_J M_{n_J} ⊗ 1_{m_J}` (Wedderburn's theorem for
finite-dimensional C*-algebras); the commutant of `𝒜` is `⊕_J 1_{n_J} ⊗ M_{m_J}`, and the
factors `ℂ^{m_J}` are *noiseless subsystems*: information stored there is untouched by every
noise process with Kraus operators in `𝒜` (Knill–Laflamme–Viola; Gottesman, Section 18.1).
Decoherence-free subspaces are the case `n_J = 1`.

**What is proved here, precisely.** Full Wedderburn decomposition is *not* proved. We prove:

* *the structure theorem for a given block decomposition*: if the errors are `⊕_J A_J ⊗ 1` in
  some orthonormal basis `W`, then the operators commuting with all errors are exactly
  `W (⊕_J 1 ⊗ B_J) Wᴴ` (`commute_conj_errorOp_iff`, `commute_errorOp_iff`), the bicommutant is
  the error algebra again (`commute_noiselessOp_iff`), and every channel with Kraus operators in
  the error algebra keeps each block and leaves the reduced state on every noiseless factor
  `ℂ^{m_J}` unchanged (`traceSys_blockNoise`);
* *the structure theorem in the abelian case* (`n_J = 1` for all `J`): for a commuting
  `†`-closed set of errors, the joint eigenspaces span the space (`iSup_jointEigenspace_eq_top`,
  through Mathlib's simultaneous diagonalization of commuting self-adjoint operators), are
  mutually orthogonal (`jointEigenspace_orthogonal`), and each is a decoherence-free subspace
  (`jointEigenspace_isDecoherenceFree`).

The examples are verified concretely, the combinatorial identities (orthogonality of explicit
integer frames, the action of `SWAP`s on singlet pairs) by kernel `decide`:

* **three qubits under collective noise** (`U^{⊗3}` for all `U`): the orthonormal basis `frame3`
  of `(ℂ²)^{⊗3}` made of the four Dicke states (spin `3/2`) and the four states `|j, l⟩`
  (spin `1/2`, multiplicity `l ∈ {0, 1}`) realizes `8 = 4·1 + 2·2` (`frame3_isometry`,
  `frame3_unitary`); in it every `U^{⊗3}` is block diagonal (`frame3_conj_piKronecker`) and acts on
  the spin-`1/2` sector as `(det U · U) ⊗ 1` (`piKronecker_mul_noiselessEncoder3`), so the
  two-dimensional multiplicity factor is a noiseless qubit (`collectiveNoise3_noiseless`);
* **encoded computation in the four-qubit DFS** (`DecoherenceFree.singletSpace`, spanned by
  `|s⟩_{12}|s⟩_{34}` and `|s⟩_{13}|s⟩_{24}`): with the orthonormal codewords
  `|0_L⟩ = |s⟩_{12}|s⟩_{34}/2`, `|1_L⟩ = (2|s⟩_{13}|s⟩_{24} - |s⟩_{12}|s⟩_{34})/(2√3)`
  (`dfs4Encoder`, range `singletSpace`), the exchange operators commute with collective noise
  (`piKron_mul_permOp`), preserve the DFS (`permOp_mulVec_mem_singletSpace`), and act as
  logical operators: `SWAP_{12} = -Z_L` (`permOp_swap01_mul_dfs4Encoder`),
  `SWAP_{23} = Z_L/2 + (√3/2) X_L` (`permOp_swap12_mul_dfs4Encoder`), hence
  `(2 SWAP_{23} + SWAP_{12})/√3 = X_L` (`exchange_logicalX`) and the exchange evolution
  `cos θ - i sin θ SWAP_{12}` is the logical rotation `exp(iθ Z_L)`
  (`exchangeGate_swap01_mul_dfs4Encoder`). Collective errors act as `det(U)²`
  (`piKronecker_mul_dfs4Encoder`). The exchange operator is the Heisenberg coupling:
  `SWAP = (1 + X⊗X + Y⊗Y + Z⊗Z)/2` (`permOp_swap_eq_heisenberg`).

Qubits are numbered from `0` in Lean (`Fin 4`) and from `1` in the prose: `SWAP_{12}` is
`permOp (Equiv.swap 0 1)`.

## Main definitions

* `NoiselessSubsystem.errorOp`, `NoiselessSubsystem.noiselessOp`: `⊕_J A_J ⊗ 1`, `⊕_J 1 ⊗ B_J`.
* `NoiselessSubsystem.blockNoise`, `NoiselessSubsystem.blockEmbed`: channels in the error algebra
  and states of one block.
* `NoiselessSubsystem.jointEigenspace`: the joint eigenspaces of a set of errors.
* `NoiselessSubsystem.frame3`, `NoiselessSubsystem.noiselessEncoder3`,
  `NoiselessSubsystem.collectiveNoise3`: the three-qubit example.
* `NoiselessSubsystem.permOp`, `NoiselessSubsystem.exchangeGate`, `NoiselessSubsystem.dfs4Encoder`,
  `NoiselessSubsystem.logicalZ`, `NoiselessSubsystem.logicalX`: the four-qubit example.

## Main statements

* `NoiselessSubsystem.commute_errorOp_iff`, `NoiselessSubsystem.commute_conj_errorOp_iff`,
  `NoiselessSubsystem.commute_noiselessOp_iff`: commutant and bicommutant.
* `NoiselessSubsystem.traceSys_blockNoise`: the noiseless factors of a block decomposition.
* `NoiselessSubsystem.iSup_jointEigenspace_eq_top`, `NoiselessSubsystem.jointEigenspace_orthogonal`,
  `NoiselessSubsystem.jointEigenspace_isDecoherenceFree`: the abelian case.
* `NoiselessSubsystem.frame3_conj_piKronecker`,
  `NoiselessSubsystem.piKronecker_mul_noiselessEncoder3`,
  `NoiselessSubsystem.collectiveNoise3_noiseless`: the three-qubit noiseless qubit.
* `NoiselessSubsystem.permOp_swap01_mul_dfs4Encoder`, `NoiselessSubsystem.exchange_logicalX`,
  `NoiselessSubsystem.exchangeGate_swap01_mul_dfs4Encoder`,
  `NoiselessSubsystem.permOp_mulVec_mem_singletSpace`: encoded computation by exchange.

## References

* E. Knill, R. Laflamme, L. Viola, *Theory of quantum error correction for general noise*,
  Phys. Rev. Lett. 84, 2525 (2000).
* P. Zanardi, *Stabilizing quantum information*, Phys. Rev. A 63, 012301 (2001).
* D. Bacon, J. Kempe, D. A. Lidar, K. B. Whaley, *Universal fault-tolerant quantum computation
  on decoherence-free subspaces*, Phys. Rev. Lett. 85, 1758 (2000).
* D. P. DiVincenzo, D. Bacon, J. Kempe, G. Burkard, K. B. Whaley, *Universal quantum
  computation with the exchange interaction*, Nature 408, 339 (2000).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 18,
  Section 18.1 (draft of 2026).
-/

open Matrix
open scoped Kronecker Function

namespace NoiselessSubsystem

/-! ### Products with block-diagonal matrices -/

section Block

variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ι → Type} [∀ J, Fintype (c J)]

theorem blockDiagonal'_mul_apply (M : ∀ J, Matrix (c J) (c J) ℂ)
    (X : Matrix (Σ J, c J) (Σ J, c J) ℂ) (J : ι) (p : c J) (J' : ι) (q : c J') :
    (blockDiagonal' M * X) ⟨J, p⟩ ⟨J', q⟩ = ∑ r, M J p r * X ⟨J, r⟩ ⟨J', q⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single J]
  · simp only [blockDiagonal'_apply_eq]
  · intro J'' _ h
    exact Finset.sum_eq_zero fun r _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm h), zero_mul]
  · simp

theorem mul_blockDiagonal'_apply (M : ∀ J, Matrix (c J) (c J) ℂ)
    (X : Matrix (Σ J, c J) (Σ J, c J) ℂ) (J : ι) (p : c J) (J' : ι) (q : c J') :
    (X * blockDiagonal' M) ⟨J, p⟩ ⟨J', q⟩ = ∑ r, X ⟨J, p⟩ ⟨J', r⟩ * M J' r q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single J']
  · simp only [blockDiagonal'_apply_eq]
  · intro J'' _ h
    exact Finset.sum_eq_zero fun r _ ↦ by rw [blockDiagonal'_apply_ne _ _ _ h, mul_zero]
  · simp

end Block

/-! ### The commutant of `⊕_J M_{n_J} ⊗ 1_{m_J}` -/

section Commutant

variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → Type} [∀ J, Fintype (a J)]
  [∀ J, Fintype (b J)] [∀ J, DecidableEq (a J)] [∀ J, DecidableEq (b J)]

variable (b) in
/-- The operator `⊕_J (A_J ⊗ 1_{m_J})` of the error algebra in block form. -/
def errorOp (A : ∀ J, Matrix (a J) (a J) ℂ) : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ :=
  blockDiagonal' fun J ↦ A J ⊗ₖ (1 : Matrix (b J) (b J) ℂ)

variable (a) in
/-- The operator `⊕_J (1_{n_J} ⊗ B_J)` acting on the noiseless factors. -/
def noiselessOp (B : ∀ J, Matrix (b J) (b J) ℂ) : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ :=
  blockDiagonal' fun J ↦ (1 : Matrix (a J) (a J) ℂ) ⊗ₖ B J

/-- The operators on `ℂ^a ⊗ ℂ^b` commuting with every `1 ⊗ B` are exactly the `A ⊗ 1`: the
mirror image of `DecoherenceFree.commute_kronecker_one_iff`. -/
theorem commute_one_kronecker_iff {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (X : Matrix (α × β) (α × β) ℂ) :
    (∀ B : Matrix β β ℂ, Commute ((1 : Matrix α α ℂ) ⊗ₖ B) X) ↔
      ∃ A : Matrix α α ℂ, X = A ⊗ₖ (1 : Matrix β β ℂ) := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty β with hβ | ⟨⟨k₀⟩⟩
    · exact ⟨0, by ext ⟨_, k⟩; exact isEmptyElim k⟩
    refine ⟨Matrix.of fun i j ↦ X (i, k₀) (j, k₀), ?_⟩
    ext ⟨p, k⟩ ⟨q, l⟩
    rw [kronecker_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      have := congr_fun (congr_fun (h (Matrix.single k₀ k 1)).eq (p, k₀)) (q, k)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
        single_apply, ite_and] at this
      simpa [Finset.sum_ite_eq, Finset.sum_ite_eq'] using this
    · have := congr_fun (congr_fun (h (Matrix.single k k 1)).eq (p, k)) (q, l)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
        single_apply, ite_and] at this
      simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', hkl, Ne.symm hkl] using this
  · rintro ⟨A, rfl⟩ B
    change (1 ⊗ₖ B) * (A ⊗ₖ 1) = (A ⊗ₖ 1) * (1 ⊗ₖ B)
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]

/-- The `J`-th diagonal block of an operator in block form. -/
def diagBlock (X : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ) (J : ι) :
    Matrix (a J × b J) (a J × b J) ℂ :=
  Matrix.of fun p q ↦ X ⟨J, p⟩ ⟨J, q⟩

/-- An operator commuting with the block projectors `⊕_J δ_{J J₀} 1` is block diagonal. -/
theorem eq_blockDiagonal'_of_commute (X : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ)
    (h : ∀ J₀, Commute (errorOp b (Pi.single J₀ 1)) X) :
    X = blockDiagonal' (diagBlock X) := by
  ext ⟨J, p⟩ ⟨J', q⟩
  by_cases hJ : J = J'
  · subst hJ
    rw [blockDiagonal'_apply_eq]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ hJ]
    have := congr_fun (congr_fun (h J).eq ⟨J, p⟩) ⟨J', q⟩
    rw [errorOp, blockDiagonal'_mul_apply, mul_blockDiagonal'_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Ne.symm hJ), one_kronecker_one, zero_kronecker] at this
    simpa [Matrix.one_apply] using this

omit [∀ J, DecidableEq (a J)] in
/-- The diagonal blocks of an operator commuting with `⊕_J (A_J ⊗ 1)` commute with every
`A ⊗ 1`. -/
theorem diagBlock_commute (X : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ)
    (h : ∀ A : ∀ J, Matrix (a J) (a J) ℂ, Commute (errorOp b A) X) (J : ι)
    (A : Matrix (a J) (a J) ℂ) : Commute (A ⊗ₖ (1 : Matrix (b J) (b J) ℂ)) (diagBlock X J) := by
  ext p q
  have := congr_fun (congr_fun (h (Pi.single J A)).eq ⟨J, p⟩) ⟨J, q⟩
  rw [errorOp, blockDiagonal'_mul_apply, mul_blockDiagonal'_apply, Pi.single_eq_same] at this
  simpa [Matrix.mul_apply, diagBlock] using this

/-- **The commutant of the error algebra** (Knill–Laflamme–Viola; Gottesman, Section 18.1): in
the block decomposition `⊕_J ℂ^{n_J} ⊗ ℂ^{m_J}` in which the error algebra is
`⊕_J M_{n_J} ⊗ 1_{m_J}`, an operator commutes with every error operator iff it is
`⊕_J (1_{n_J} ⊗ B_J)`: the operators preserving the error algebra act on the noiseless factors
`ℂ^{m_J}` only. -/
theorem commute_errorOp_iff (X : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ) :
    (∀ A : ∀ J, Matrix (a J) (a J) ℂ, Commute (errorOp b A) X) ↔
      ∃ B : ∀ J, Matrix (b J) (b J) ℂ, X = noiselessOp a B := by
  constructor
  · intro h
    choose B hB using fun J ↦
      (DecoherenceFree.commute_kronecker_one_iff (diagBlock X J)).mp (diagBlock_commute X h J)
    refine ⟨B, ?_⟩
    rw [eq_blockDiagonal'_of_commute X fun J₀ ↦ h _, noiselessOp]
    exact congrArg blockDiagonal' (funext hB)
  · rintro ⟨B, rfl⟩ A
    change errorOp b A * noiselessOp a B = noiselessOp a B * errorOp b A
    simp only [errorOp, noiselessOp, ← blockDiagonal'_mul]
    congr 1
    funext J
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp

/-- **The bicommutant**: conversely, the operators commuting with every `⊕_J (1 ⊗ B_J)` are
exactly the `⊕_J (A_J ⊗ 1)`. The error algebra and the algebra of the noiseless factors are each
other's commutants. -/
theorem commute_noiselessOp_iff (X : Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ) :
    (∀ B : ∀ J, Matrix (b J) (b J) ℂ, Commute (noiselessOp a B) X) ↔
      ∃ A : ∀ J, Matrix (a J) (a J) ℂ, X = errorOp b A := by
  constructor
  · intro h
    have hX : X = blockDiagonal' (diagBlock X) := by
      refine eq_blockDiagonal'_of_commute X fun J₀ ↦ ?_
      have h1 : errorOp b (Pi.single J₀ (1 : Matrix (a J₀) (a J₀) ℂ)) =
          noiselessOp a (Pi.single J₀ 1) := by
        simp only [errorOp, noiselessOp]
        congr 1
        funext J
        by_cases hJ : J = J₀
        · subst hJ
          simp
        · simp [Pi.single_eq_of_ne hJ]
      rw [h1]
      exact h _
    have hdiag : ∀ J (B : Matrix (b J) (b J) ℂ),
        Commute ((1 : Matrix (a J) (a J) ℂ) ⊗ₖ B) (diagBlock X J) := by
      intro J B
      ext p q
      have := congr_fun (congr_fun (h (Pi.single J B)).eq ⟨J, p⟩) ⟨J, q⟩
      rw [noiselessOp, blockDiagonal'_mul_apply, mul_blockDiagonal'_apply,
        Pi.single_eq_same] at this
      simpa [Matrix.mul_apply, diagBlock] using this
    choose A hA using fun J ↦ (commute_one_kronecker_iff (diagBlock X J)).mp (hdiag J)
    refine ⟨A, ?_⟩
    rw [hX, errorOp]
    exact congrArg blockDiagonal' (funext hA)
  · rintro ⟨A, rfl⟩ B
    exact ((commute_errorOp_iff (noiselessOp a B)).mpr ⟨B, rfl⟩ A).symm

/-- **The commutant in an arbitrary orthonormal basis**: if the unitary `W` brings the error
algebra to the block form `W (⊕_J M_{n_J} ⊗ 1) Wᴴ`, the operators commuting with all errors are
exactly `W (⊕_J 1 ⊗ B_J) Wᴴ`. -/
theorem commute_conj_errorOp_iff {n : Type} [Fintype n] [DecidableEq n]
    {W : Matrix n (Σ J, a J × b J) ℂ} (hW₁ : Wᴴ * W = 1) (hW₂ : W * Wᴴ = 1)
    (X : Matrix n n ℂ) :
    (∀ A : ∀ J, Matrix (a J) (a J) ℂ, Commute (W * errorOp b A * Wᴴ) X) ↔
      ∃ B : ∀ J, Matrix (b J) (b J) ℂ, X = W * noiselessOp a B * Wᴴ := by
  have hconj : ∀ M, Commute (W * M * Wᴴ) X ↔ Commute M (Wᴴ * X * W) := by
    intro M
    constructor
    · intro hc
      have := congrArg (fun Y ↦ Wᴴ * Y * W) hc.eq
      simp only [Matrix.mul_assoc] at this
      simp only [← Matrix.mul_assoc Wᴴ W, hW₁, Matrix.one_mul] at this
      rw [Commute, SemiconjBy]
      simpa only [Matrix.mul_assoc, Matrix.mul_one] using this
    · intro hc
      have := congrArg (fun Y ↦ W * Y * Wᴴ) hc.eq
      simp only [Matrix.mul_assoc] at this
      simp only [← Matrix.mul_assoc W Wᴴ, hW₂, Matrix.one_mul] at this
      rw [Commute, SemiconjBy]
      simpa only [Matrix.mul_assoc, Matrix.mul_one] using this
  simp only [hconj, commute_errorOp_iff]
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B, ?_⟩
    rw [← hB]
    simp only [← Matrix.mul_assoc, hW₂, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW₂, Matrix.mul_one]
  · rintro ⟨B, rfl⟩
    refine ⟨B, ?_⟩
    simp only [← Matrix.mul_assoc, hW₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, hW₁, Matrix.mul_one]

/-! #### Noise in the error algebra leaves every noiseless factor untouched -/

/-- The embedding of an operator on the `J`-th block `ℂ^{n_J} ⊗ ℂ^{m_J}` into the whole space. -/
def blockEmbed (J : ι) (ρ : Matrix (a J × b J) (a J × b J) ℂ) :
    Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ :=
  blockDiagonal' (Pi.single J ρ)

omit [Fintype ι] [∀ J, Fintype (a J)] [∀ J, Fintype (b J)] [∀ J, DecidableEq (a J)]
  [∀ J, DecidableEq (b J)] in
theorem blockEmbed_sum {κ : Type} [Fintype κ] (J : ι)
    (ρ : κ → Matrix (a J × b J) (a J × b J) ℂ) :
    ∑ k, blockEmbed J (ρ k) = blockEmbed J (∑ k, ρ k) := by
  let f : Matrix (a J × b J) (a J × b J) ℂ →+ Matrix (Σ J, a J × b J) (Σ J, a J × b J) ℂ :=
    (blockDiagonal'AddMonoidHom (fun J ↦ a J × b J) (fun J ↦ a J × b J) ℂ).comp
      (AddMonoidHom.single (fun J ↦ Matrix (a J × b J) (a J × b J) ℂ) J)
  exact (map_sum f ρ Finset.univ).symm

variable (b) in
/-- A noise channel whose Kraus operators lie in the error algebra:
`K_k = ⊕_J (A_k J ⊗ 1_{m_J})`. -/
def blockNoise {κ : Type} [Fintype κ] (A : κ → ∀ J, Matrix (a J) (a J) ℂ) :
    KrausFamily (Σ J, a J × b J) (Σ J, a J × b J) :=
  ⟨κ, fun k ↦ errorOp b (A k)⟩

/-- The Kraus operators `A_k J` of a block noise channel on the error factor of the block `J`. -/
def blockKraus {κ : Type} [Fintype κ] (A : κ → ∀ J, Matrix (a J) (a J) ℂ) (J : ι) :
    KrausFamily (a J) (a J) :=
  ⟨κ, fun k ↦ A k J⟩

omit [∀ J, DecidableEq (a J)] in
/-- Block noise maps a state of the block `J` to a state of the block `J`, acting there by the
Kraus operators `A_k J ⊗ 1`. -/
theorem blockNoise_map_blockEmbed {κ : Type} [Fintype κ] (A : κ → ∀ J, Matrix (a J) (a J) ℂ)
    (J : ι) (ρ : Matrix (a J × b J) (a J × b J) ℂ) :
    (blockNoise b A).map (blockEmbed J ρ) =
      blockEmbed J (((blockKraus A J).tensorOne (b J)).map ρ) := by
  have hterm : ∀ k, errorOp b (A k) * blockEmbed J ρ * (errorOp b (A k))ᴴ =
      blockEmbed J ((A k J ⊗ₖ (1 : Matrix (b J) (b J) ℂ)) * ρ *
        (A k J ⊗ₖ (1 : Matrix (b J) (b J) ℂ))ᴴ) := by
    intro k
    simp only [errorOp, blockEmbed, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul]
    congr 1
    funext J'
    by_cases h : J' = J
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  simp only [blockNoise, hterm]
  exact blockEmbed_sum J _

/-- If a block noise channel is trace preserving, so is its action on the error factor of every
block with a nonempty noiseless factor. -/
theorem blockKraus_isTP {κ : Type} [Fintype κ] {A : κ → ∀ J, Matrix (a J) (a J) ℂ}
    (hK : (blockNoise b A).IsTP) (J : ι) [Nonempty (b J)] : (blockKraus A J).IsTP := by
  obtain ⟨k₀⟩ := ‹Nonempty (b J)›
  rw [KrausFamily.isTP_iff_effect_eq_one] at hK ⊢
  rw [← blockDiagonal'_one] at hK
  ext i i'
  have := congr_fun (congr_fun hK ⟨J, (i, k₀)⟩) ⟨J, (i', k₀)⟩
  simp only [KrausFamily.effect, Matrix.sum_apply, blockNoise, errorOp,
    blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, blockDiagonal'_apply_eq,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    kronecker_apply, mul_one, Pi.one_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
    ↓reduceIte] at this
  have h2 : (blockKraus A J).effect i i' = ∑ k, ((A k J)ᴴ * A k J) i i' := by
    simp only [KrausFamily.effect, Matrix.sum_apply, blockKraus]
    rfl
  rw [h2, Matrix.one_apply]
  exact this

/-- **Noiseless subsystems of a block decomposition** (Knill–Laflamme–Viola; Gottesman,
Section 18.1): a quantum channel whose Kraus operators lie in the error algebra
`⊕_J M_{n_J} ⊗ 1_{m_J}` maps every state `ρ` of a block `ℂ^{n_J} ⊗ ℂ^{m_J}` to a state `ρ'` of the
same block whose reduced state on the noiseless factor `ℂ^{m_J}` is that of `ρ`: information
stored in `ℂ^{m_J}` needs no correction, even when entangled with the error factor. -/
theorem traceSys_blockNoise {κ : Type} [Fintype κ] {A : κ → ∀ J, Matrix (a J) (a J) ℂ}
    (hK : (blockNoise b A).IsTP) (J : ι) (ρ : Matrix (a J × b J) (a J × b J) ℂ) :
    ∃ ρ', (blockNoise b A).map (blockEmbed J ρ) = blockEmbed J ρ' ∧
      DecoherenceFree.traceSys ρ' = DecoherenceFree.traceSys ρ := by
  refine ⟨_, blockNoise_map_blockEmbed A J ρ, ?_⟩
  rcases isEmpty_or_nonempty (b J) with hb | hb
  · ext k
    exact isEmptyElim k
  · exact DecoherenceFree.traceSys_map_tensorOne (blockKraus_isTP hK J) ρ

end Commutant

/-! ### The abelian case: decomposition into decoherence-free subspaces -/

section Abelian

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The joint eigenspace of the errors `𝓔` for the eigenvalue assignment `χ`:
`{ψ | E ψ = χ(E) ψ for all E ∈ 𝓔}`. -/
def jointEigenspace (𝓔 : Set (Matrix n n ℂ)) (χ : 𝓔 → ℂ) : QCode n where
  carrier := {ψ | ∀ E : 𝓔, (E : Matrix n n ℂ) *ᵥ ψ = χ E • ψ}
  add_mem' hψ hφ E := by rw [mulVec_add, hψ E, hφ E, smul_add]
  zero_mem' E := by rw [mulVec_zero, smul_zero]
  smul_mem' c ψ hψ E := by rw [mulVec_smul, hψ E, smul_comm]

omit [DecidableEq n] in
theorem mem_jointEigenspace {𝓔 : Set (Matrix n n ℂ)} {χ : 𝓔 → ℂ} {ψ : n → ℂ} :
    ψ ∈ jointEigenspace 𝓔 χ ↔ ∀ E : 𝓔, (E : Matrix n n ℂ) *ᵥ ψ = χ E • ψ :=
  Iff.rfl

/-- Every joint eigenspace is a decoherence-free subspace for the errors. -/
theorem jointEigenspace_isDecoherenceFree (𝓔 : Set (Matrix n n ℂ)) (χ : 𝓔 → ℂ) :
    (jointEigenspace 𝓔 χ).IsDecoherenceFree 𝓔 :=
  fun E hE ↦ ⟨χ ⟨E, hE⟩, fun _ hψ ↦ hψ ⟨E, hE⟩⟩

omit [DecidableEq n] in
/-- For a `†`-closed set of errors, joint eigenspaces with different eigenvalue assignments are
orthogonal. -/
theorem jointEigenspace_orthogonal {𝓔 : Set (Matrix n n ℂ)} (hstar : ∀ E ∈ 𝓔, Eᴴ ∈ 𝓔)
    {χ χ' : 𝓔 → ℂ} (hne : χ ≠ χ') {ψ φ : n → ℂ} (hψ : ψ ∈ jointEigenspace 𝓔 χ)
    (hφ : φ ∈ jointEigenspace 𝓔 χ') : star ψ ⬝ᵥ φ = 0 := by
  by_cases hψ0 : ψ = 0
  · simp [hψ0]
  obtain ⟨E, hE⟩ : ∃ E, χ E ≠ χ' E := by
    by_contra h
    push Not at h
    exact hne (funext h)
  set E' : 𝓔 := ⟨(E : Matrix n n ℂ)ᴴ, hstar _ E.property⟩
  have hnorm : star ψ ⬝ᵥ ψ ≠ 0 := mt star_dotProduct_self_eq_zero.mp hψ0
  -- the eigenvalue of `Eᴴ` is the conjugate of that of `E`
  have hconj : χ E' = star (χ E) := by
    have h1 : star ψ ⬝ᵥ ((E : Matrix n n ℂ)ᴴ *ᵥ ψ) = χ E' * (star ψ ⬝ᵥ ψ) := by
      rw [show ((E : Matrix n n ℂ)ᴴ *ᵥ ψ) = χ E' • ψ from hψ E', dotProduct_smul, smul_eq_mul]
    rw [star_dotProduct_conjTranspose_mulVec_eq, hψ E, star_smul, smul_dotProduct,
      smul_eq_mul] at h1
    exact (mul_right_cancel₀ hnorm h1).symm
  have h2 : star ψ ⬝ᵥ ((E : Matrix n n ℂ) *ᵥ φ) = χ' E * (star ψ ⬝ᵥ φ) := by
    rw [hφ E, dotProduct_smul, smul_eq_mul]
  rw [star_dotProduct_mulVec, show ((E : Matrix n n ℂ)ᴴ *ᵥ ψ) = χ E' • ψ from hψ E', hconj,
    star_smul, star_star, smul_dotProduct, smul_eq_mul] at h2
  have h3 : (χ E - χ' E) * (star ψ ⬝ᵥ φ) = 0 := by rw [sub_mul, h2, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hE)

/-- The Hermitian parts `(E + Eᴴ)/2` and `(E - Eᴴ)/(2i)` of an operator. -/
noncomputable def hermitianPart (E : Matrix n n ℂ) : Bool → Matrix n n ℂ
  | false => (1 / 2 : ℂ) • (E + Eᴴ)
  | true => (-Complex.I / 2) • (E - Eᴴ)

omit [Fintype n] [DecidableEq n] in
theorem hermitianPart_isHermitian (E : Matrix n n ℂ) (s : Bool) :
    (hermitianPart E s).IsHermitian := by
  cases s
  · simp only [hermitianPart, IsHermitian, conjTranspose_smul, conjTranspose_add,
      conjTranspose_conjTranspose]
    rw [add_comm]
    congr 1
    simp
  · simp only [hermitianPart, IsHermitian, conjTranspose_smul, conjTranspose_sub,
      conjTranspose_conjTranspose]
    rw [← neg_sub, smul_neg, ← neg_smul]
    congr 1
    simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_I, neg_neg, map_ofNat]
    ring

omit [Fintype n] [DecidableEq n] in
theorem hermitianPart_eq (E : Matrix n n ℂ) (s : Bool) :
    ∃ α β : ℂ, hermitianPart E s = α • E + β • Eᴴ := by
  cases s
  · exact ⟨1 / 2, 1 / 2, smul_add _ _ _⟩
  · refine ⟨-Complex.I / 2, Complex.I / 2, ?_⟩
    simp only [hermitianPart]
    module

omit [DecidableEq n] in
theorem commute_smul_add {A B C D : Matrix n n ℂ} (h1 : Commute A C) (h2 : Commute A D)
    (h3 : Commute B C) (h4 : Commute B D) (α β γ δ : ℂ) :
    Commute (α • A + β • B) (γ • C + δ • D) :=
  (((h1.smul_left α).smul_right γ).add_right ((h2.smul_left α).smul_right δ)).add_left
    (((h3.smul_left β).smul_right γ).add_right ((h4.smul_left β).smul_right δ))

omit [Fintype n] [DecidableEq n] in
theorem hermitianPart_add (E : Matrix n n ℂ) :
    hermitianPart E false + Complex.I • hermitianPart E true = E := by
  simp only [hermitianPart, smul_smul]
  have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]
  rw [this]
  module

omit [DecidableEq n] in
/-- **Structure theorem, abelian case** (Zanardi–Rasetti; Knill–Laflamme–Viola; Gottesman,
Section 18.1): for a commuting, `†`-closed set `𝓔` of error operators (an abelian `†`-algebra
of errors, all `n_J = 1`), the state space is the orthogonal direct sum of the joint eigenspaces
of `𝓔`, and each of them is a decoherence-free subspace: every error acts on it as a scalar.
Here: the joint eigenspaces span the whole space. Orthogonality is
`jointEigenspace_orthogonal`, decoherence-freeness `jointEigenspace_isDecoherenceFree`. -/
theorem iSup_jointEigenspace_eq_top {𝓔 : Set (Matrix n n ℂ)}
    (hcomm : ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, Commute E F) (hstar : ∀ E ∈ 𝓔, Eᴴ ∈ 𝓔) :
    ⨆ χ : 𝓔 → ℂ, jointEigenspace 𝓔 χ = ⊤ := by
  classical
  let H : 𝓔 × Bool → Matrix n n ℂ := fun q ↦ hermitianPart (q.1 : Matrix n n ℂ) q.2
  have hHc : ∀ q q', Commute (H q) (H q') := by
    intro q q'
    obtain ⟨α, β, hq⟩ := hermitianPart_eq (q.1 : Matrix n n ℂ) q.2
    obtain ⟨γ, δ, hq'⟩ := hermitianPart_eq (q'.1 : Matrix n n ℂ) q'.2
    change Commute (hermitianPart _ q.2) (hermitianPart _ q'.2)
    rw [hq, hq']
    exact commute_smul_add (hcomm _ q.1.property _ q'.1.property)
      (hcomm _ q.1.property _ (hstar _ q'.1.property))
      (hcomm _ (hstar _ q.1.property) _ q'.1.property)
      (hcomm _ (hstar _ q.1.property) _ (hstar _ q'.1.property)) α β γ δ
  let T : 𝓔 × Bool → Module.End ℂ (EuclideanSpace ℂ n) := fun q ↦ Matrix.toEuclideanLin (H q)
  have hTs : ∀ q, (T q).IsSymmetric := fun q ↦
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hermitianPart_isHermitian _ _)
  have hTc : Pairwise (Commute on T) := fun q q' _ ↦ by
    change Matrix.toEuclideanLin (H q) * Matrix.toEuclideanLin (H q') =
      Matrix.toEuclideanLin (H q') * Matrix.toEuclideanLin (H q)
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, (hHc q q').eq]
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hTs hTc
  let e := WithLp.linearEquiv 2 ℂ (n → ℂ)
  -- each joint eigenspace of the Hermitian parts lies in a joint eigenspace of `𝓔`
  have hle : ∀ χ' : 𝓔 × Bool → ℂ, (⨅ q, Module.End.eigenspace (T q) (χ' q)).map e.toLinearMap ≤
      jointEigenspace 𝓔 fun E ↦ χ' (E, false) + Complex.I * χ' (E, true) := by
    rintro χ' _ ⟨x, hx, rfl⟩ E
    have hq : ∀ q, H q *ᵥ x.ofLp = χ' q • x.ofLp := fun q ↦ by
      have := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx q)
      have := congrArg WithLp.ofLp this
      simpa [T, Matrix.toLpLin_apply] using this
    change (E : Matrix n n ℂ) *ᵥ x.ofLp = _ • x.ofLp
    conv_lhs => rw [← hermitianPart_add (E : Matrix n n ℂ)]
    rw [add_mulVec, smul_mulVec, hq (E, false), hq (E, true), smul_smul, ← add_smul]
  rw [eq_top_iff]
  calc (⊤ : QCode n) = (⊤ : Submodule ℂ (EuclideanSpace ℂ n)).map e.toLinearMap := by
        rw [Submodule.map_top, LinearEquiv.range]
    _ = ⨆ χ' : 𝓔 × Bool → ℂ, (⨅ q, Module.End.eigenspace (T q) (χ' q)).map e.toLinearMap := by
        rw [← htop, Submodule.map_iSup]
    _ ≤ ⨆ χ : 𝓔 → ℂ, jointEigenspace 𝓔 χ :=
        iSup_le fun χ' ↦ (hle χ').trans (le_iSup (fun χ ↦ jointEigenspace 𝓔 χ) _)

end Abelian

/-! ### Normalizing an orthogonal integer frame -/

section Frame

variable {m k : Type} [Fintype m] [Fintype k] [DecidableEq k]

/-- The matrix with columns `M_c / ‖M_c‖` for an integer matrix `M` with orthogonal columns of
squared norms `g c`. -/
noncomputable def normalizedFrame (M : Matrix m k ℤ) (g : k → ℤ) : Matrix m k ℂ :=
  M.map (Int.cast : ℤ → ℂ) * diagonal fun c ↦ (((Real.sqrt (g c))⁻¹ : ℝ) : ℂ)

/-- An integer matrix with orthogonal columns of positive squared norms `g c` becomes an isometry
after normalizing its columns. The orthogonality `Mᵀ M = diag g` is checked by `decide` in the
examples below. -/
theorem normalizedFrame_isometry {M : Matrix m k ℤ} {g : k → ℤ} (hM : Mᵀ * M = diagonal g)
    (hg : ∀ c, 0 < g c) : (normalizedFrame M g)ᴴ * normalizedFrame M g = 1 := by
  have hT : (M.map (Int.cast : ℤ → ℂ))ᴴ = Mᵀ.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp [conjTranspose_apply]
  have hMM : (M.map (Int.cast : ℤ → ℂ))ᴴ * M.map (Int.cast : ℤ → ℂ) =
      diagonal fun c ↦ ((g c : ℤ) : ℂ) := by
    rw [hT]
    ext i j
    have h := congr_fun (congr_fun hM i) j
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply] at h
    simp only [Matrix.mul_apply, map_apply, transpose_apply, diagonal_apply]
    exact_mod_cast h
  rw [normalizedFrame, conjTranspose_mul, diagonal_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (M.map _), hMM, diagonal_mul_diagonal, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext c
  have hpos : (0 : ℝ) < g c := by exact_mod_cast hg c
  have hs : Real.sqrt (g c) ^ 2 = g c := Real.sq_sqrt hpos.le
  have hne : Real.sqrt (g c) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hreal : (Real.sqrt (g c))⁻¹ * ((g c : ℝ) * (Real.sqrt (g c))⁻¹) = 1 := by
    field_simp
    linarith
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hreal

end Frame

/-! ### Three qubits under collective noise: a noiseless qubit -/

section ThreeQubits

open DecoherenceFree

/-- The integer amplitudes `⟨x|c⟩` of a computational basis vector. -/
def ketZ (c x : ZMod 2) : ℤ := if x = c then 1 else 0

/-- The integer amplitudes of the singlet `|01⟩ - |10⟩`. -/
def singletZ (x y : ZMod 2) : ℤ := ketZ 0 x * ketZ 1 y - ketZ 1 x * ketZ 0 y

theorem ketZ_cast (c x : ZMod 2) : (ketZ c x : ℂ) = ket c x := by
  unfold ketZ ket
  split_ifs <;> simp

theorem singletZ_cast (x y : ZMod 2) : (singletZ x y : ℂ) = singlet x y := by
  simp [singletZ, singlet, ketZ_cast]

/-- The *spin-`1/2` states* of three qubits with multiplicity label `l ∈ Fin 2`, in integer
form: for `l = 0` the vector `|s⟩_{12} |j⟩_3`, for `l = 1` the vector
`|s⟩_{13} |j⟩_2 + |s⟩_{23} |j⟩_1` (Gottesman, Section 18.1; Knill–Laflamme–Viola). -/
def spinHalfZ (x : Fin 3 → ZMod 2) (p : ZMod 2 × Fin 2) : ℤ :=
  if p.2 = 0 then singletZ (x 0) (x 1) * ketZ p.1 (x 2)
  else singletZ (x 0) (x 2) * ketZ p.1 (x 1) + singletZ (x 1) (x 2) * ketZ p.1 (x 0)

/-- The orthogonal integer frame of three qubits: the four *Dicke states* (spin `3/2`, the
symmetric subspace, indexed by the Hamming weight `w ∈ Fin 4`) and the four spin-`1/2` states
`spinHalfZ` (spin `1/2` with multiplicity `2`). -/
def frame3Z : Matrix (Fin 3 → ZMod 2) (Fin 4 ⊕ (ZMod 2 × Fin 2)) ℤ := fun x c ↦
  match c with
  | .inl w => if bitWeight x = w.val then 1 else 0
  | .inr p => spinHalfZ x p

/-- The squared norms of the columns of `frame3Z`. -/
def frame3Norm : Fin 4 ⊕ (ZMod 2 × Fin 2) → ℤ :=
  Sum.elim ![1, 3, 3, 1] fun p ↦ if p.2 = 0 then 2 else 6

/-- **The eight vectors are orthogonal** (checked by the kernel). -/
theorem frame3Z_orthogonal : frame3Zᵀ * frame3Z = diagonal frame3Norm := by
  decide

theorem frame3Norm_pos (c : Fin 4 ⊕ (ZMod 2 × Fin 2)) : 0 < frame3Norm c := by
  revert c
  decide

/-- The orthonormal basis of `(ℂ²)^{⊗3}` adapted to collective noise: the normalized Dicke
states and spin-`1/2` states. -/
noncomputable def frame3 : Matrix (Fin 3 → ZMod 2) (Fin 4 ⊕ (ZMod 2 × Fin 2)) ℂ :=
  normalizedFrame frame3Z frame3Norm

/-- **`ℂ^8 = ℂ^4 ⊗ ℂ^1 ⊕ ℂ^2 ⊗ ℂ^2`**: the adapted basis of three qubits is orthonormal. -/
theorem frame3_isometry : frame3ᴴ * frame3 = 1 :=
  normalizedFrame_isometry frame3Z_orthogonal frame3Norm_pos

/-- The adapted basis is complete: `frame3` is unitary. -/
theorem frame3_unitary : frame3 * frame3ᴴ = 1 := by
  have e : (Fin 3 → ZMod 2) ≃ (Fin 4 ⊕ (ZMod 2 × Fin 2)) := Fintype.equivOfCardEq (by decide)
  exact (Matrix.mul_eq_one_comm_of_equiv e.symm).mp frame3_isometry

/-- The encoder of the **noiseless qubit** of three qubits: the spin-`1/2` part of `frame3`, as an
isometry from `ℂ² ⊗ ℂ²` (spin `1/2` ⊗ multiplicity) into `(ℂ²)^{⊗3}`. -/
noncomputable def noiselessEncoder3 : Matrix (Fin 3 → ZMod 2) (ZMod 2 × Fin 2) ℂ :=
  frame3.submatrix id Sum.inr

/-- The spin-`3/2` (symmetric) part of `frame3`. -/
noncomputable def symmetricEncoder3 : Matrix (Fin 3 → ZMod 2) (Fin 4) ℂ :=
  frame3.submatrix id Sum.inl

theorem noiselessEncoder3_isometry : noiselessEncoder3ᴴ * noiselessEncoder3 = 1 := by
  ext p q
  have := congr_fun (congr_fun frame3_isometry (Sum.inr p)) (Sum.inr q)
  simpa [Matrix.mul_apply, noiselessEncoder3, Matrix.one_apply] using this

theorem symmetricEncoder3_orthogonal : symmetricEncoder3ᴴ * noiselessEncoder3 = 0 := by
  ext w q
  have := congr_fun (congr_fun frame3_isometry (Sum.inl w)) (Sum.inr q)
  simpa [Matrix.mul_apply, noiselessEncoder3, symmetricEncoder3, Matrix.one_apply] using this

/-- The spin-`1/2` vectors `spinHalfZ` as complex vectors. -/
def spinHalf (p : ZMod 2 × Fin 2) : (Fin 3 → ZMod 2) → ℂ :=
  fun x ↦ (spinHalfZ x p : ℂ)

theorem spinHalf_zero (j : ZMod 2) :
    spinHalf (j, 0) = fun x ↦ singlet (x 0) (x 1) * ket j (x 2) := by
  funext x
  simp [spinHalf, spinHalfZ, singletZ_cast, ketZ_cast]

theorem spinHalf_one (j : ZMod 2) :
    spinHalf (j, 1) =
      fun x ↦ singlet (x 0) (x 2) * ket j (x 1) + singlet (x 1) (x 2) * ket j (x 0) := by
  funext x
  simp [spinHalf, spinHalfZ, singletZ_cast, ketZ_cast]

theorem sum_mul_ket (c : ZMod 2 → ℂ) (z : ZMod 2) : ∑ j, c j * ket j z = c z := by
  simp [ket, Finset.sum_ite_eq]

/-- `U^{⊗3} (|s⟩_{12} |j⟩_3) = det U |s⟩_{12} ⊗ U |j⟩`. -/
theorem piKron_mulVec_singlet_ket (U : Matrix (ZMod 2) (ZMod 2) ℂ) (j : ZMod 2) :
    Matrix.piKronecker (fun _ : Fin 3 ↦ U) *ᵥ (fun x ↦ singlet (x 0) (x 1) * ket j (x 2)) =
      fun y ↦ U.det * (singlet (y 0) (y 1) * U (y 2) j) := by
  have hv : (fun x : Fin 3 → ZMod 2 ↦ singlet (x 0) (x 1) * ket j (x 2)) =
      prodVec ![ket 0, ket 1, ket j] - prodVec ![ket 1, ket 0, ket j] := by
    funext x
    simp only [prodVec, Fin.prod_univ_three, Pi.sub_apply, singlet]
    simp
    ring
  rw [hv, mulVec_sub, piKronecker_mulVec_prodVec, piKronecker_mulVec_prodVec]
  funext y
  simp only [prodVec, Fin.prod_univ_three, Pi.sub_apply]
  simp only [Matrix.cons_val, mulVec_ket]
  linear_combination U (y 2) j * singlet_det U (y 0) (y 1)

/-- **Collective noise acts on the spin-`1/2` states as `det U · U` on the spin label only**:
`U^{⊗3} |j, l⟩ = det U ∑_{j'} U_{j' j} |j', l⟩`, the multiplicity label `l` untouched. -/
theorem piKron_mulVec_spinHalf (U : Matrix (ZMod 2) (ZMod 2) ℂ) (j : ZMod 2) (l : Fin 2) :
    Matrix.piKronecker (fun _ : Fin 3 ↦ U) *ᵥ spinHalf (j, l) =
      fun y ↦ U.det * ∑ j', U j' j * spinHalf (j', l) y := by
  fin_cases l
  · simp only [Fin.zero_eta, spinHalf_zero, piKron_mulVec_singlet_ket]
    funext y
    congr 1
    rw [← sum_mul_ket (fun j' ↦ U j' j) (y 2), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j' _ ↦ by ring
  · simp only [Fin.mk_one, spinHalf_one]
    set F : (Fin 3 → ZMod 2) → ℂ := fun x ↦ singlet (x 0) (x 1) * ket j (x 2)
    set σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    set σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hσ₁ : σ₁ 0 = 0 ∧ σ₁ 1 = 2 ∧ σ₁ 2 = 1 := by decide
    have hσ₂ : σ₂ 0 = 1 ∧ σ₂ 1 = 2 ∧ σ₂ 2 = 0 := by decide
    have h1 : (fun x : Fin 3 → ZMod 2 ↦
        singlet (x 0) (x 2) * ket j (x 1) + singlet (x 1) (x 2) * ket j (x 0)) =
        (fun x ↦ F (x ∘ σ₁)) + fun x ↦ F (x ∘ σ₂) := by
      funext x
      simp [F, hσ₁, hσ₂]
    rw [h1, mulVec_add, piKronecker_const_mulVec_perm, piKronecker_const_mulVec_perm,
      piKron_mulVec_singlet_ket]
    funext y
    simp only [Pi.add_apply, Function.comp_apply, hσ₁, hσ₂]
    rw [← sum_mul_ket (fun j' ↦ U j' j) (y 1), ← sum_mul_ket (fun j' ↦ U j' j) (y 0)]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j' _ ↦ by ring

/-- The normalization `1/√2` or `1/√6` of the spin-`1/2` states with multiplicity label `l`. -/
noncomputable def spinHalfNorm (l : Fin 2) : ℂ :=
  (((Real.sqrt (if l = 0 then 2 else 6 : ℤ))⁻¹ : ℝ) : ℂ)

theorem noiselessEncoder3_apply (x : Fin 3 → ZMod 2) (p : ZMod 2 × Fin 2) :
    noiselessEncoder3 x p = spinHalf p x * spinHalfNorm p.2 := by
  simp [noiselessEncoder3, frame3, normalizedFrame, mul_diagonal, frame3Z, frame3Norm, spinHalf,
    spinHalfNorm]

/-- **The noiseless qubit of three qubits** (Knill–Laflamme–Viola; Gottesman, Section 18.1): on
the spin-`1/2` sector `ℂ² ⊗ ℂ²` the collective operator `U^{⊗3}` acts as `(det U · U) ⊗ 1`. It
acts on the spin factor only; the two-dimensional multiplicity factor is untouched. -/
theorem piKronecker_mul_noiselessEncoder3 (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.piKronecker (fun _ : Fin 3 ↦ U) * noiselessEncoder3 =
      noiselessEncoder3 * ((U.det • U) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext x ⟨j, l⟩
  have hL : (Matrix.piKronecker (fun _ : Fin 3 ↦ U) * noiselessEncoder3) x (j, l) =
      (Matrix.piKronecker (fun _ : Fin 3 ↦ U) *ᵥ spinHalf (j, l)) x * spinHalfNorm l := by
    simp only [Matrix.mul_apply, noiselessEncoder3_apply, mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  rw [hL, piKron_mulVec_spinHalf, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [noiselessEncoder3_apply, kronecker_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j' _ ↦ by ring

/-- An operator intertwining an encoder, `A V = V B`, acts on encoded operators by `B`. -/
theorem conj_of_mul_eq {n p : Type} [Fintype n] [Fintype p] {A : Matrix n n ℂ}
    {V : Matrix n p ℂ} {B : Matrix p p ℂ} (h : A * V = V * B) (ρ : Matrix p p ℂ) :
    A * (V * ρ * Vᴴ) * Aᴴ = V * (B * ρ * Bᴴ) * Vᴴ :=
  calc A * (V * ρ * Vᴴ) * Aᴴ = (A * V) * ρ * (A * V)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = V * (B * ρ * Bᴴ) * Vᴴ := by rw [h]; simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- An operator intertwining an isometric encoder, `A V = V B`, has compressed effect
`Vᴴ Aᴴ A V = Bᴴ B`. -/
theorem effect_of_mul_eq {n p : Type} [Fintype n] [Fintype p] [DecidableEq p] {A : Matrix n n ℂ}
    {V : Matrix n p ℂ} {B : Matrix p p ℂ} (h : A * V = V * B) (hV : Vᴴ * V = 1) :
    Vᴴ * (Aᴴ * A) * V = Bᴴ * B :=
  calc Vᴴ * (Aᴴ * A) * V = (A * V)ᴴ * (A * V) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Bᴴ * B := by
        rw [h, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul]

/-- The three-qubit collective noise channel with Kraus operators `U_k^{⊗3}`. -/
def collectiveNoise3 {κ : Type} [Fintype κ] (U : κ → Matrix (ZMod 2) (ZMod 2) ℂ) :
    KrausFamily (Fin 3 → ZMod 2) (Fin 3 → ZMod 2) :=
  ⟨κ, fun k ↦ Matrix.piKronecker fun _ ↦ U k⟩

/-- The action `det U_k · U_k` of collective noise on the spin factor of the noiseless qubit. -/
noncomputable def spinKraus3 {κ : Type} [Fintype κ] (U : κ → Matrix (ZMod 2) (ZMod 2) ℂ) :
    KrausFamily (ZMod 2) (ZMod 2) :=
  ⟨κ, fun k ↦ (U k).det • U k⟩

/-- Collective noise maps the code `ℂ² ⊗ ℂ²` to itself, acting as `∑_k (B_k ⊗ 1) ρ (B_k ⊗ 1)ᴴ`
with `B_k = det U_k · U_k`. -/
theorem collectiveNoise3_map {κ : Type} [Fintype κ] (U : κ → Matrix (ZMod 2) (ZMod 2) ℂ)
    (ρ : Matrix (ZMod 2 × Fin 2) (ZMod 2 × Fin 2) ℂ) :
    (collectiveNoise3 U).map (noiselessEncoder3 * ρ * noiselessEncoder3ᴴ) =
      noiselessEncoder3 * ((spinKraus3 U).tensorOne (Fin 2)).map ρ * noiselessEncoder3ᴴ := by
  rw [KrausFamily.map_apply, KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact conj_of_mul_eq (piKronecker_mul_noiselessEncoder3 (U k)) ρ

/-- If the collective channel is trace preserving, so is its action on the spin factor. -/
theorem spinKraus3_isTP {κ : Type} [Fintype κ] {U : κ → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hN : (collectiveNoise3 U).IsTP) : (spinKraus3 U).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one] at hN ⊢
  have key : noiselessEncoder3ᴴ * (collectiveNoise3 U).effect * noiselessEncoder3 =
      (spinKraus3 U).effect ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [KrausFamily.effect, Matrix.mul_sum, Matrix.sum_mul]
    have hsum : ∑ k : κ, (((U k).det • U k)ᴴ * ((U k).det • U k)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ) = (∑ k : κ, ((U k).det • U k)ᴴ * ((U k).det • U k)) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext p q
      simp [Matrix.sum_apply, Finset.sum_mul]
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have := effect_of_mul_eq (piKronecker_mul_noiselessEncoder3 (U k)) noiselessEncoder3_isometry
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul] at this
    exact this
  rw [hN, Matrix.mul_one, noiselessEncoder3_isometry] at key
  ext i i'
  have := congr_fun (congr_fun key (i, 0)) (i', 0)
  simpa [Matrix.one_apply] using this.symm

/-- **The noiseless qubit of three spin-`1/2` particles under collective noise**
(Knill–Laflamme–Viola 2000; Gottesman, Section 18.1). For every quantum channel whose Kraus
operators are collective, `U_k^{⊗3}`, and every state `ρ` of the code `ℂ² ⊗ ℂ²`
(spin `1/2` ⊗ multiplicity), the channel maps the encoded state `V ρ Vᴴ` to an encoded state
`V ρ' Vᴴ` with the same reduced state on the multiplicity factor. A qubit stored in the
multiplicity factor needs no correction at all. -/
theorem collectiveNoise3_noiseless {κ : Type} [Fintype κ] {U : κ → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hN : (collectiveNoise3 U).IsTP) (ρ : Matrix (ZMod 2 × Fin 2) (ZMod 2 × Fin 2) ℂ) :
    ∃ ρ', (collectiveNoise3 U).map (noiselessEncoder3 * ρ * noiselessEncoder3ᴴ) =
        noiselessEncoder3 * ρ' * noiselessEncoder3ᴴ ∧ traceSys ρ' = traceSys ρ :=
  ⟨_, collectiveNoise3_map U ρ, traceSys_map_tensorOne (spinKraus3_isTP hN) ρ⟩

/-- **Collective noise is block diagonal in the adapted basis**: `Wᴴ U^{⊗3} W` is the direct sum
of an operator on the spin-`3/2` sector `ℂ^4 ⊗ ℂ^1` and `(det U · U) ⊗ 1` on the spin-`1/2`
sector `ℂ^2 ⊗ ℂ^2`: the decomposition `ℂ^8 = ℂ^4 ⊗ ℂ^1 ⊕ ℂ^2 ⊗ ℂ^2` of the error algebra
generated by collective operators. -/
theorem frame3_conj_piKronecker (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    frame3ᴴ * Matrix.piKronecker (fun _ : Fin 3 ↦ U) * frame3 =
      fromBlocks (symmetricEncoder3ᴴ * Matrix.piKronecker (fun _ : Fin 3 ↦ U) * symmetricEncoder3)
          0 0
        ((U.det • U) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  set P := Matrix.piKronecker (fun _ : Fin 3 ↦ U)
  have hsub : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α → Fin 4 ⊕ (ZMod 2 × Fin 2))
      (g : β → Fin 4 ⊕ (ZMod 2 × Fin 2)) (i : α) (j : β),
      (frame3ᴴ * P * frame3) (f i) (g j) =
        ((frame3.submatrix id f)ᴴ * P * frame3.submatrix id g) i j := by
    intros
    simp [Matrix.mul_apply]
  have hS : symmetricEncoder3ᴴ * noiselessEncoder3 = 0 := symmetricEncoder3_orthogonal
  have hS' : noiselessEncoder3ᴴ * symmetricEncoder3 = 0 := by
    rw [← conjTranspose_conjTranspose symmetricEncoder3, ← conjTranspose_mul, hS,
      conjTranspose_zero]
  have hPV : P * noiselessEncoder3 = noiselessEncoder3 * ((U.det • U) ⊗ₖ 1) :=
    piKronecker_mul_noiselessEncoder3 U
  have hPV' : Pᴴ * noiselessEncoder3 = noiselessEncoder3 * ((Uᴴ.det • Uᴴ) ⊗ₖ 1) := by
    rw [show Pᴴ = Matrix.piKronecker fun _ : Fin 3 ↦ Uᴴ from Matrix.conjTranspose_piKronecker _]
    exact piKronecker_mul_noiselessEncoder3 Uᴴ
  ext (w | p) (w' | q)
  · exact hsub Sum.inl Sum.inl w w'
  · rw [hsub Sum.inl Sum.inr w q, fromBlocks_apply₁₂]
    change (symmetricEncoder3ᴴ * P * noiselessEncoder3) w q = 0
    rw [Matrix.mul_assoc, hPV, ← Matrix.mul_assoc, hS, Matrix.zero_mul]
    rfl
  · rw [hsub Sum.inr Sum.inl p w', fromBlocks_apply₂₁]
    change (noiselessEncoder3ᴴ * P * symmetricEncoder3) p w' = 0
    have : noiselessEncoder3ᴴ * P = (Pᴴ * noiselessEncoder3)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [this, hPV', conjTranspose_mul, Matrix.mul_assoc, hS', Matrix.mul_zero]
    rfl
  · rw [hsub Sum.inr Sum.inr p q, fromBlocks_apply₂₂]
    change (noiselessEncoder3ᴴ * P * noiselessEncoder3) p q = _
    rw [Matrix.mul_assoc, hPV, ← Matrix.mul_assoc, noiselessEncoder3_isometry, Matrix.one_mul]

end ThreeQubits

/-! ### Encoded computation in the four-qubit decoherence-free subspace -/

section FourQubits

open DecoherenceFree

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The operator `P_σ` permuting the qubits: `(P_σ ψ)(x) = ψ(x ∘ σ)`. For a transposition `σ`
it is the `SWAP` of two qubits, the evolution operator of the *exchange* (Heisenberg)
interaction between them. -/
def permOp (σ : Equiv.Perm ι) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ if y = x ∘ σ then 1 else 0

theorem permOp_mulVec (σ : Equiv.Perm ι) (ψ : (ι → ZMod 2) → ℂ) :
    permOp σ *ᵥ ψ = fun x ↦ ψ (x ∘ σ) := by
  funext x
  simp [permOp, mulVec, dotProduct]

theorem permOp_mul_apply {κ : Type} (σ : Equiv.Perm ι) (M : Matrix (ι → ZMod 2) κ ℂ)
    (x : ι → ZMod 2) (i : κ) : (permOp σ * M) x i = M (x ∘ σ) i := by
  simp [permOp, Matrix.mul_apply]

/-- `P_σ P_τ = P_{σ τ}`. -/
theorem permOp_mul (σ τ : Equiv.Perm ι) : permOp σ * permOp τ = permOp (σ * τ) := by
  ext x y
  rw [permOp_mul_apply]
  simp only [permOp, Matrix.of_apply, Equiv.Perm.coe_mul]
  rfl

/-- A `SWAP` is an involution, `SWAP² = 1`; so the exchange evolution
`exp(-iθ SWAP) = cos θ - i sin θ SWAP` (`exchangeGate`). -/
theorem permOp_swap_mul_self (i j : ι) : permOp (Equiv.swap i j) * permOp (Equiv.swap i j) = 1 := by
  rw [permOp_mul, Equiv.swap_mul_self]
  ext x y
  simp [permOp, Matrix.one_apply, eq_comm]

/-- **Exchange interactions commute with collective noise**: `U^{⊗ n} P_σ = P_σ U^{⊗ n}`. -/
theorem piKron_mul_permOp (U : Matrix (ZMod 2) (ZMod 2) ℂ) (σ : Equiv.Perm ι) :
    Matrix.piKronecker (fun _ : ι ↦ U) * permOp σ = permOp σ * Matrix.piKronecker (fun _ : ι ↦ U)
        := by
  rw [ext_iff_mulVec]
  intro ψ
  rw [← mulVec_mulVec, ← mulVec_mulVec, permOp_mulVec, piKronecker_const_mulVec_perm, permOp_mulVec]

/-- The exchange gate `cos θ - i sin θ P_σ`, equal to `exp(-iθ P_σ)` for a transposition `σ`
since `P_σ² = 1` (`permOp_swap_mul_self`). -/
noncomputable def exchangeGate (σ : Equiv.Perm ι) (θ : ℝ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (Real.cos θ : ℂ) • 1 - (Complex.I * Real.sin θ) • permOp σ

theorem sum_zmod_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ i, f i = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- The logical Pauli `Z = diag(1, -1)`. -/
def logicalZ : Matrix (ZMod 2) (ZMod 2) ℂ := diagonal fun i ↦ if i = 0 then 1 else -1

/-- The logical Pauli `X`. -/
def logicalX : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1

/-- The integer amplitudes of the two orthogonal codewords of the four-qubit DFS: the column `0`
is `|s⟩_{12} |s⟩_{34}`, the column `1` is `2 |s⟩_{13} |s⟩_{24} - |s⟩_{12} |s⟩_{34}`. -/
def dfs4Z : Matrix (Fin 4 → ZMod 2) (ZMod 2) ℤ := fun x i ↦
  if i = 0 then singletZ (x 0) (x 1) * singletZ (x 2) (x 3)
  else 2 * (singletZ (x 0) (x 2) * singletZ (x 1) (x 3)) -
    singletZ (x 0) (x 1) * singletZ (x 2) (x 3)

/-- The squared norms `4` and `12` of the two columns of `dfs4Z`. -/
def dfs4Norm (i : ZMod 2) : ℤ := if i = 0 then 4 else 12

theorem dfs4Z_orthogonal : dfs4Zᵀ * dfs4Z = diagonal dfs4Norm := by
  decide

/-- The encoder of the four-qubit DFS against collective noise:
`|0_L⟩ = |s⟩_{12}|s⟩_{34} / 2`, `|1_L⟩ = (2 |s⟩_{13}|s⟩_{24} - |s⟩_{12}|s⟩_{34}) / (2√3)`. -/
noncomputable def dfs4Encoder : Matrix (Fin 4 → ZMod 2) (ZMod 2) ℂ :=
  normalizedFrame dfs4Z dfs4Norm

theorem dfs4Encoder_isometry : dfs4Encoderᴴ * dfs4Encoder = 1 :=
  normalizedFrame_isometry dfs4Z_orthogonal (by decide)

/-- `√3` as a complex number. -/
noncomputable def sqrt3 : ℂ := (Real.sqrt 3 : ℂ)

theorem sqrt3_mul_self : sqrt3 * sqrt3 = 3 := by
  rw [sqrt3, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem sqrt3_ne_zero : sqrt3 ≠ 0 := by
  rw [sqrt3, Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (by norm_num)).ne'

theorem dfs4Encoder_apply (x : Fin 4 → ZMod 2) (i : ZMod 2) :
    dfs4Encoder x i = if i = 0 then (dfs4Z x 0 : ℂ) / 2 else (dfs4Z x 1 : ℂ) / (2 * sqrt3) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rcases F2.eq_zero_or_eq_one i with rfl | rfl
  · simp [dfs4Encoder, normalizedFrame, mul_diagonal, dfs4Norm, h4, div_eq_mul_inv]
  · simp [dfs4Encoder, normalizedFrame, mul_diagonal, dfs4Norm, h12, sqrt3, div_eq_mul_inv]

theorem dfs4Z_swap01 (x : Fin 4 → ZMod 2) :
    dfs4Z (x ∘ Equiv.swap 0 1) 0 = -dfs4Z x 0 ∧ dfs4Z (x ∘ Equiv.swap 0 1) 1 = dfs4Z x 1 := by
  revert x
  decide

theorem dfs4Z_swap12 (x : Fin 4 → ZMod 2) :
    2 * dfs4Z (x ∘ Equiv.swap 1 2) 0 = dfs4Z x 0 + dfs4Z x 1 ∧
      2 * dfs4Z (x ∘ Equiv.swap 1 2) 1 = 3 * dfs4Z x 0 - dfs4Z x 1 := by
  revert x
  decide

/-- **The exchange `SWAP_{12}` acts on the DFS as the logical `-Z`** (Bacon–Kempe–Lidar–Whaley;
Gottesman, Section 18.1): `SWAP_{12} V = V (-Z)`. -/
theorem permOp_swap01_mul_dfs4Encoder :
    permOp (Equiv.swap (0 : Fin 4) 1) * dfs4Encoder = dfs4Encoder * -logicalZ := by
  ext x i
  rw [permOp_mul_apply, Matrix.mul_neg, Matrix.neg_apply, logicalZ, mul_diagonal,
    dfs4Encoder_apply, dfs4Encoder_apply]
  obtain ⟨h0, h1⟩ := dfs4Z_swap01 x
  rcases F2.eq_zero_or_eq_one i with rfl | rfl
  · simp only [↓reduceIte, h0, Int.cast_neg]
    ring
  · simp only [one_ne_zero, ↓reduceIte, h1]
    ring

/-- **The exchange `SWAP_{23}` acts on the DFS as `Z/2 + (√3/2) X`**. -/
theorem permOp_swap12_mul_dfs4Encoder :
    permOp (Equiv.swap (1 : Fin 4) 2) * dfs4Encoder =
      dfs4Encoder * ((1 / 2 : ℂ) • logicalZ + (sqrt3 / 2) • logicalX) := by
  ext x i
  rw [permOp_mul_apply, Matrix.mul_apply, sum_zmod_two]
  obtain ⟨h0, h1⟩ := dfs4Z_swap12 x
  have h0' : (dfs4Z (x ∘ Equiv.swap 1 2) 0 : ℂ) = ((dfs4Z x 0 : ℂ) + dfs4Z x 1) / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact_mod_cast h0
  have h1' : (dfs4Z (x ∘ Equiv.swap 1 2) 1 : ℂ) = (3 * (dfs4Z x 0 : ℂ) - dfs4Z x 1) / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm]
    exact_mod_cast h1
  have hs := sqrt3_mul_self
  have hne := sqrt3_ne_zero
  rcases F2.eq_zero_or_eq_one i with rfl | rfl
  · simp only [dfs4Encoder_apply, logicalZ, logicalX, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, Matrix.of_apply, smul_eq_mul]
    simp only [Fin.isValue, ↓reduceIte, h0']
    change _ = _ * _ + (dfs4Z x 1 : ℂ) / (2 * sqrt3) * _
    simp
    field_simp
  · simp only [dfs4Encoder_apply, logicalZ, logicalX, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply, Matrix.of_apply, smul_eq_mul]
    simp only [Fin.isValue, ↓reduceIte, h1']
    change _ = (dfs4Z x 0 : ℂ) / 2 * _ + (dfs4Z x 1 : ℂ) / (2 * sqrt3) * _
    simp
    field_simp
    linear_combination (-(dfs4Z x 0 : ℂ)) * hs

/-- **Logical `X` from exchange interactions**: the combination
`(2 SWAP_{23} + SWAP_{12}) / √3` of exchange operators acts on the DFS as the logical `X`. -/
theorem exchange_logicalX :
    ((2 / sqrt3) • permOp (Equiv.swap (1 : Fin 4) 2) +
        (1 / sqrt3) • permOp (Equiv.swap (0 : Fin 4) 1)) * dfs4Encoder =
      dfs4Encoder * logicalX := by
  have hne := sqrt3_ne_zero
  have hc1 : (2 / sqrt3) * (1 / 2) = 1 / sqrt3 := by field_simp
  have hc2 : (2 / sqrt3) * (sqrt3 / 2) = 1 := by field_simp
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, permOp_swap12_mul_dfs4Encoder,
    permOp_swap01_mul_dfs4Encoder, ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add,
    smul_add, smul_smul, smul_smul, hc1, hc2, one_smul, smul_neg]
  congr 1
  abel

/-- **Logical `Z` rotations from one exchange interaction**: the exchange gate
`exp(-iθ SWAP_{12}) = cos θ - i sin θ SWAP_{12}` acts on the DFS as `cos θ + i sin θ Z`, that
is `exp(iθ Z)`. -/
theorem exchangeGate_swap01_mul_dfs4Encoder (θ : ℝ) :
    exchangeGate (Equiv.swap (0 : Fin 4) 1) θ * dfs4Encoder =
      dfs4Encoder * ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • logicalZ) := by
  rw [exchangeGate, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    permOp_swap01_mul_dfs4Encoder, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.mul_neg, smul_neg, sub_neg_eq_add]

theorem dfs4Z_zero_cast (x : Fin 4 → ZMod 2) : (dfs4Z x 0 : ℂ) = singletPairs x := by
  simp [dfs4Z, singletPairs, singletZ_cast]

theorem dfs4Z_one_cast (x : Fin 4 → ZMod 2) :
    (dfs4Z x 1 : ℂ) = 2 * singletPairs' x - singletPairs x := by
  simp [dfs4Z, singletPairs, singletPairs', singletZ_cast]

/-- The columns of the encoder are in the span of the singlet pairs. -/
theorem dfs4Encoder_col (i : ZMod 2) :
    (fun x ↦ dfs4Encoder x i) = if i = 0 then (1 / 2 : ℂ) • singletPairs
      else (1 / sqrt3) • singletPairs' - (1 / (2 * sqrt3)) • singletPairs := by
  have hne := sqrt3_ne_zero
  funext x
  rw [dfs4Encoder_apply]
  rcases F2.eq_zero_or_eq_one i with rfl | rfl
  · simp [dfs4Z_zero_cast, div_eq_inv_mul]
  · simp only [one_ne_zero, ↓reduceIte, dfs4Z_one_cast, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp

/-- **The collective errors act on the encoded qubit as the scalar `det(U)²`**: the encoder
`V` of the four-qubit DFS satisfies `U^{⊗4} V = det(U)² V` for every `2 × 2` matrix `U`. -/
theorem piKronecker_mul_dfs4Encoder (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix.piKronecker (fun _ : Fin 4 ↦ U) * dfs4Encoder = (U.det ^ 2) • dfs4Encoder := by
  ext x i
  have hcol := dfs4Encoder_col i
  have h : (Matrix.piKronecker (fun _ : Fin 4 ↦ U) * dfs4Encoder) x i =
      (Matrix.piKronecker (fun _ : Fin 4 ↦ U) *ᵥ fun y ↦ dfs4Encoder y i) x := by
    simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [h, Matrix.smul_apply, show dfs4Encoder x i = (fun y ↦ dfs4Encoder y i) x from rfl, hcol]
  split_ifs
  · rw [mulVec_smul, piKronecker_mulVec_singletPairs, smul_comm]
    rfl
  · rw [mulVec_sub, mulVec_smul, mulVec_smul, piKronecker_mulVec_singletPairs,
      piKronecker_mulVec_singletPairs', smul_comm _ (U.det ^ 2), smul_comm _ (U.det ^ 2), ←
          smul_sub]
    rfl

/-- The encoder's range is the four-qubit DFS `singletSpace` against collective noise. -/
theorem range_dfs4Encoder : LinearMap.range dfs4Encoder.mulVecLin = singletSpace := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv : dfs4Encoder.mulVecLin v = ∑ i, v i • fun x ↦ dfs4Encoder x i := by
      funext x
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have ha : singletPairs ∈ singletSpace := Submodule.subset_span (by simp)
    have hb : singletPairs' ∈ singletSpace := Submodule.subset_span (by simp)
    rw [dfs4Encoder_col]
    split_ifs
    · exact Submodule.smul_mem _ _ ha
    · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
  · rw [finrank_singletSpace, finrank_range_mulVecLin_of_isometry dfs4Encoder_isometry]
    rfl

/-- **Exchange interactions preserve the DFS**: `SWAP_{12}` and `SWAP_{23}`, hence every
exchange Hamiltonian built from them and its evolution, map the four-qubit DFS to itself. -/
theorem permOp_mulVec_mem_singletSpace {σ : Equiv.Perm (Fin 4)}
    (hσ : σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2) {ψ : (Fin 4 → ZMod 2) → ℂ}
    (hψ : ψ ∈ singletSpace) : permOp σ *ᵥ ψ ∈ singletSpace := by
  rw [← range_dfs4Encoder] at hψ ⊢
  obtain ⟨v, rfl⟩ := hψ
  rcases hσ with rfl | rfl
  · refine ⟨(-logicalZ) *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, permOp_swap01_mul_dfs4Encoder]
  · refine ⟨((1 / 2 : ℂ) • logicalZ + (sqrt3 / 2) • logicalX) *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec, permOp_swap12_mul_dfs4Encoder]

/-- The Pauli `Y = [[0, -i], [i, 0]]`. -/
def pauliY : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then -Complex.I else Complex.I

/-- **The exchange interaction is the `SWAP`** (DiVincenzo–Bacon–Kempe–Burkard–Whaley): on two
qubits, `SWAP = (1 + X⊗X + Y⊗Y + Z⊗Z) / 2`; so the Heisenberg coupling `J S₁ · S₂` is
`(J/2) SWAP - J/4`, and evolving under it implements the exchange gates above. -/
theorem permOp_swap_eq_heisenberg :
    permOp (Equiv.swap (0 : Fin 2) 1) = (1 / 2 : ℂ) • (1 + Matrix.piKronecker (fun _ ↦ logicalX) +
      Matrix.piKronecker (fun _ ↦ pauliY) + Matrix.piKronecker (fun _ ↦ logicalZ)) := by
  have hfun : ∀ u v : Fin 2 → ZMod 2, u = v ↔ u 0 = v 0 ∧ u 1 = v 1 := fun u v ↦
    ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₀, h₁⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  ext x y
  simp only [permOp, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.piKronecker_apply, Fin.prod_univ_two, hfun, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, logicalX, pauliY, logicalZ, diagonal_apply, smul_eq_mul]
  rcases F2.eq_zero_or_eq_one (x 0) with h₁ | h₁ <;>
    rcases F2.eq_zero_or_eq_one (x 1) with h₂ | h₂ <;>
    rcases F2.eq_zero_or_eq_one (y 0) with h₃ | h₃ <;>
    rcases F2.eq_zero_or_eq_one (y 1) with h₄ | h₄ <;>
    simp [h₁, h₂, h₃, h₄] <;> ring_nf

end FourQubits

end NoiselessSubsystem
