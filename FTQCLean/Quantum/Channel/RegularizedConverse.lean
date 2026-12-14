/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErasureConverse
import FTQCLean.Quantum.Channel.NoCloningCapacity
import Mathlib.Analysis.Subadditive

/-!
# The regularized coherent-information converse and the entanglement-assisted converse

The converse half of the quantum capacity theorem of Lloyd, Shor and Devetak bounds the quantum
capacity of every channel `N` by its *regularized coherent information*:

  `Q(N) ≤ lim_{n → ∞} (1/n) Q⁽¹⁾(N^{⊗n}) / log 2`,

where `Q⁽¹⁾(L) = sup_ρ I(R⟩B)` is the largest coherent information `-S(R | B)` of the output of
`L ⊗ id_R` on a state `ρ` of the input and a reference `R` (`chanCohInfo`), in natural units.
This file proves this bound for every channel, together with the existence of the limit.

* **The one-shot coherent information.** `chanCohInfo L` is the supremum of `-S(R | B)` over
  all states of the input and a reference `Fin M` of any dimension. It lies in
  `[0, log d_out]` (`chanCohInfo_nonneg`, `chanCohInfo_le_log`): `-S(R | B) ≤ S(B)`, and a
  reference of dimension one gives `0`. (Purifying a mixed input and decomposing it into pure
  states shows that the supremum is the usual maximum over pure inputs; that identification is
  not needed here.)
* **Superadditivity** (`chanCohInfo_tensorPow_add`). Feeding the product of two states into
  `N^{⊗(m + n)}` gives the product of the two outputs, after regrouping the sites
  (`blockExt_tensorPow_add_kron`), and the coherent information of a product state is the sum
  (`refCondEntropy_reindex_kron`, from the additivity of the entropy on tensor products). Hence
  `Q⁽¹⁾(N^{⊗(m+n)}) ≥ Q⁽¹⁾(N^{⊗m}) + Q⁽¹⁾(N^{⊗n})`.
* **Fekete's lemma** (Mathlib's `Subadditive.tendsto_lim`) then shows that
  `Q⁽¹⁾(N^{⊗n}) / n` converges (`tendsto_regCohInfo`); its limit `regCohInfo N` is also the
  supremum of the sequence (`chanCohInfo_tensorPow_le`), and lies in `[0, log d_out]`.
* **The converse.** A code of dimension `M` and entanglement fidelity `F` for `n` uses of `N`
  has `log M ≤ Q⁽¹⁾(N^{⊗n}) + 2 √(1 - F) log M + 3` (`CapacityCode.log_le_chanCohInfo`, from
  `CapacityCode.log_le`), hence `(1 - 2√(1 - F)) log M ≤ n · regCohInfo N + 3`; letting
  `n → ∞` and `F → 1`, every achievable rate is at most `regCohInfo N / log 2`
  (`IsAchievableQRate.le_regCohInfo`, `quantumCapacity_le_regCohInfo`).

The achievability half of the theorem (Lloyd–Shor–Devetak, by random coding and decoupling) is
not proved here; for the erasure channel the bound is attained
(`quantumCapacity_erasureChannel_qubit`).

**Depolarizing channel.** As an application of data processing (not of the regularized bound),
the depolarizing channel `D_p` (each Pauli error with probability `p/3`) is a degraded erasure
channel: erase with probability `q = 4p/3` and replace the erasure flag by the maximally mixed
state (`map_unflagChannel_comp_erasureChannel`). Hence `Q(D_p) ≤ Q(E_{4p/3}) = 1 - 8p/3` for
`p ≤ 3/8` (`quantumCapacity_depolarizingChannel_le`), a nontrivial upper bound for every
`0 < p < 1/4`; together with `Q(D_p) = 0` for `p ≥ 1/4` (no-cloning,
`quantumCapacity_depolarizingChannel_eq_zero`) this bounds `Q(D_p)` on the whole range
`0 ≤ p ≤ 1`. The sharper bound `1 - 4p` (Cerf; Bruß et al., via the convex decomposition
`D_p = (1 - 4p) id + 4p D_{1/4}` and a flagged-channel argument) and the Smith–Smolin bound are
not proved here.

**Entanglement assistance.** The second half of the file defines entanglement-assisted codes
(`EACode`) and proves the regularized converse `Q_E(N) ≤ lim_n I_max(N^{⊗n}) / (2 n log 2)` for the
entanglement-assisted capacity (`eaCapacity_le_regMutualInfo`), with `I_max` the channel mutual
information; see the section docstring below.

Sources: S. Lloyd, *Capacity of the noisy quantum channel*, Phys. Rev. A 55 (1997) 1613;
P. W. Shor, *The quantum channel capacity and coherent information* (MSRI lecture, 2002);
I. Devetak, *The private classical capacity and quantum capacity of a quantum channel*, IEEE
Trans. Inf. Theory 51 (2005) 44; H. Barnum, E. Knill, M. A. Nielsen, *On quantum fidelities and
channel capacities*, IEEE Trans. Inf. Theory 46 (2000) 1317 (the converse);
M. M. Wilde, *Quantum Information Theory*, 2nd ed., Section 24.3 and Theorem 24.3.1;
M. Fekete, *Über die Verteilung der Wurzeln bei gewissen algebraischen Gleichungen mit
ganzzahligen Koeffizienten*, Math. Z. 17 (1923) 228; C. H. Bennett, D. P. DiVincenzo,
J. A. Smolin, *Capacities of quantum erasure channels*, Phys. Rev. Lett. 78 (1997) 3217;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft), Chapter 19.

Entanglement assistance: C. H. Bennett, P. W. Shor, J. A. Smolin, A. V. Thapliyal,
*Entanglement-assisted capacity of a quantum channel and the reverse Shannon theorem*, IEEE
Trans. Inf. Theory 48 (2002) 2637; A. S. Holevo, *On entanglement-assisted classical capacity*,
J. Math. Phys. 43 (2002) 4326; M. M. Wilde, *Quantum Information Theory*, 2nd ed., Chapter 21
(the converse via the mutual information); D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (2026 draft), Section 9.4 and Chapter 19.

## Main definitions

* `outCohInfo N ρ`: the coherent information `-S(R | B)` of `(N ⊗ id_R)(ρ)`.
* `cohInfoValues N`, `chanCohInfo N`: the one-shot coherent information `Q⁽¹⁾(N)`.
* `regCohInfo N`: the regularized coherent information `lim_n Q⁽¹⁾(N^{⊗n}) / n`.
* `splitRefEquiv`: regrouping `((A^m × R₁) × (A^n × R₂)) ≃ A^{m+n} × R₁R₂`.
* `unflagChannel`: replaces the erasure flag of a qubit by the maximally mixed state.
* `refMutualInfo X`: `I(R; B) = S(B) + S(R) - S(BR)` for a matrix on `B × R`.
* `mutualInfoValues N`, `chanMutualInfo N`: `I_max(N) = sup_ρ I(R; B)`.
* `regMutualInfo N`: `lim_n I_max(N^{⊗n}) / n`.
* `eaInput M K`: `Φ_M ⊗ Φ_K`, arranged as (message, `T_A`) and (`T_B`, reference).
* `EACode N n M K`, `EACode.decoded`, `EACode.fidelity`.
* `IsAchievableEARate N R`, `eaCapacity N`.

## Main statements

* `outCohInfo_le_log`, `chanCohInfo_nonneg`, `chanCohInfo_le_log`: `0 ≤ Q⁽¹⁾ ≤ log d_out`.
* `blockExt_tensorPow_add_kron`, `refCondEntropy_reindex_kron`: product inputs.
* `chanCohInfo_tensorPow_add`: superadditivity.
* `tendsto_regCohInfo`: **Fekete**, `Q⁽¹⁾(N^{⊗n}) / n → regCohInfo N`.
* `chanCohInfo_tensorPow_le`: `Q⁽¹⁾(N^{⊗n}) ≤ n · regCohInfo N`.
* `CapacityCode.log_le_chanCohInfo`, `CapacityCode.log_le_regCohInfo`: codes.
* `le_div_log_two_of_code_bound`: from one-code bounds to rate bounds.
* `IsAchievableQRate.le_regCohInfo`, `quantumCapacity_le_regCohInfo`,
  `quantumCapacity_le_of_tendsto`: **the regularized converse** `Q(N) ≤ regCohInfo N / log 2`.
* `map_unflagChannel_comp_erasureChannel`: `D_p` is a degraded `E_{4p/3}`.
* `quantumCapacity_depolarizingChannel_le`, `quantumCapacity_depolarizingChannel_le_of_le_quarter`:
  `Q(D_p) ≤ max(0, 1 - 8p/3)`.
* `log_le_of_overlap`: the continuity step, for any state close to `Φ_M`.
* `refMutualInfo_le_two_mul_log`, `chanMutualInfo_le_two_mul_log`: `I ≤ 2 log d_out`.
* `chanMutualInfo_tensorPow_add`: superadditivity; `tendsto_regMutualInfo`: Fekete.
* `ptrL_blockExt_of_isTP`: channels do not change the reference marginal.
* `EACode.two_mul_log_le`: **the converse for one entanglement-assisted code**.
* `IsAchievableEARate.le_regMutualInfo`, `eaCapacity_le_regMutualInfo`:
  **`Q_E(N) ≤ regMutualInfo N / (2 log 2)`**.
-/

open Matrix Finset Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder
open ConditionalMovement.QuantumSSA (traceEntropy ptrR ptrL reindexHom)
open IndependentNoise (blockExt blk)

namespace Capacity

/-! ### Entropies of reindexed and product states -/

section ProductEntropy

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The entropy is invariant under relabelling the basis. -/
theorem traceEntropy_reindex (e : m ≃ n) {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    traceEntropy (reindex e e A) = traceEntropy A :=
  ConditionalMovement.QuantumSSA.entropy_reindexHom e hA

/-- **The entropy is additive on product states**: `S(A ⊗ B) = S(A) + S(B)`. -/
theorem traceEntropy_kronecker {A : Matrix m m ℂ} {B : Matrix n n ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hA1 : A.trace = 1) (hB1 : B.trace = 1) :
    traceEntropy (A ⊗ₖ B) = traceEntropy A + traceEntropy B := by
  rw [traceEntropy_eq_vonNeumannEntropy (hA.kronecker hB).isHermitian,
    traceEntropy_eq_vonNeumannEntropy hA.isHermitian,
    traceEntropy_eq_vonNeumannEntropy hB.isHermitian]
  exact vonNeumannEntropy_kronecker hA hB hA1 hB1

/-- The entropy of a state is nonnegative. -/
theorem traceEntropy_nonneg {A : Matrix m m ℂ} (hA : A.PosSemidef) (hA1 : A.trace = 1) :
    0 ≤ traceEntropy A := by
  rw [traceEntropy_eq_vonNeumannEntropy hA.isHermitian]
  exact vonNeumannEntropy_nonneg_of_posSemidef_trace_one hA hA1

/-- The entropy of a state is at most the logarithm of the dimension. -/
theorem traceEntropy_le_log_card {A : Matrix m m ℂ} (hA : A.PosSemidef) (hA1 : A.trace = 1) :
    traceEntropy A ≤ Real.log (Fintype.card m) := by
  rw [traceEntropy_eq_vonNeumannEntropy hA.isHermitian]
  exact Entropy.vonNeumannEntropy_le_log_card hA hA1

omit [DecidableEq m] [DecidableEq n] in
/-- The trace of the partial trace. -/
theorem trace_ptrR (X : Matrix (m × n) (m × n) ℂ) : (ptrR X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, ptrR, Fintype.sum_prod_type]

end ProductEntropy

/-! ### The one-shot coherent information -/

section OneShot

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The coherent information `I(R⟩B) = -S(R | B)` of the output of `N ⊗ id_R` on a matrix `ρ`
on the input and a reference `R`. -/
noncomputable def outCohInfo (N : KrausFamily α β) {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Matrix (α × R) (α × R) ℂ) : ℝ :=
  -refCondEntropy (blockExt N.map R ρ)

/-- The coherent informations of the outputs of `N ⊗ id_R` on the states `ρ` of the input and a
reference `R = Fin M` of any dimension. -/
def cohInfoValues (N : KrausFamily α β) : Set ℝ :=
  {I | ∃ (M : ℕ) (ρ : Matrix (α × Fin M) (α × Fin M) ℂ), ρ.PosSemidef ∧ ρ.trace = 1 ∧
    outCohInfo N ρ = I}

/-- The **one-shot coherent information** `Q⁽¹⁾(N) = sup_ρ I(R⟩B)` of a channel, in natural
units: the supremum of the coherent information of the output over all input states with a
reference system. -/
noncomputable def chanCohInfo (N : KrausFamily α β) : ℝ :=
  sSup (cohInfoValues N)

omit [DecidableEq β] in
/-- The output of a channel tensored with the identity is a state. -/
theorem blockExt_state {N : KrausFamily α β} (hN : N.IsTP) {R : Type} [Fintype R]
    {ρ : Matrix (α × R) (α × R) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    (blockExt N.map R ρ).PosSemidef ∧ (blockExt N.map R ρ).trace = 1 :=
  ⟨IndependentNoise.posSemidef_blockExt _ hρ, by rw [trace_blockExt_of_isTP hN, hρ1]⟩

/-- **The coherent information is at most the log of the output dimension**:
`-S(R | B) = S(B) - S(BR) ≤ S(B) ≤ log d_B`. -/
theorem outCohInfo_le_log {N : KrausFamily α β} (hN : N.IsTP) {R : Type} [Fintype R]
    [DecidableEq R] {ρ : Matrix (α × R) (α × R) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    outCohInfo N ρ ≤ Real.log (Fintype.card β) := by
  obtain ⟨hω, hω1⟩ := blockExt_state hN hρ hρ1
  have h1 := traceEntropy_nonneg hω hω1
  have h2 := traceEntropy_le_log_card (ConditionalMovement.QuantumSSA.ptrR_posSemidef hω)
    (by rw [trace_ptrR, hω1])
  rw [outCohInfo, refCondEntropy]
  linarith

/-- A product state with a one-dimensional reference has coherent information zero. -/
theorem outCohInfo_kron_one {N : KrausFamily α β} (hN : N.IsTP) {σ : Matrix α α ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    outCohInfo N (σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
  have hb : blockExt N.map (Fin 1) (σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      N.map σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext ⟨b, r⟩ ⟨b', r'⟩
    have hr : r = r' := Subsingleton.elim _ _
    subst hr
    have hblk : blk (σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) r r = σ := by
      ext a a'
      simp [blk]
    rw [IndependentNoise.blockExt_apply, hblk]
    simp
  have hNσ : (N.map σ).PosSemidef := KrausFamily.map_posSemidef N hσ
  have hNσ1 : (N.map σ).trace = 1 := by rw [KrausFamily.trace_map hN, hσ1]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := PosSemidef.one
  have h11 : (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1 := by simp
  have hp : ptrR (N.map σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = N.map σ := by
    ext b b'
    simp [ptrR]
  have hS1 : traceEntropy (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
    have := traceEntropy_smul_one (k := Fin 1) 1
    rw [one_smul] at this
    rw [this]
    simp
  rw [outCohInfo, hb, refCondEntropy, hp, traceEntropy_kronecker hNσ h1 hNσ1 h11, hS1]
  ring

/-- The values of the coherent information are bounded above by `log d_out`. -/
theorem bddAbove_cohInfoValues {N : KrausFamily α β} (hN : N.IsTP) :
    BddAbove (cohInfoValues N) := by
  refine ⟨Real.log (Fintype.card β), ?_⟩
  rintro _ ⟨M, ρ, hρ, hρ1, rfl⟩
  exact outCohInfo_le_log hN hρ hρ1

/-- With a nonempty input there are states, so the set of values is nonempty; it contains `0`. -/
theorem zero_mem_cohInfoValues [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    (0 : ℝ) ∈ cohInfoValues N := by
  obtain ⟨a⟩ := ‹Nonempty α›
  have hσ : (Matrix.single a a (1 : ℂ)).PosSemidef := by
    have : Matrix.single a a (1 : ℂ) = vecMulVec (Pi.single a 1) (star (Pi.single a 1)) := by
      ext i j
      simp only [Matrix.single_apply, vecMulVec_apply, Pi.single_apply, Pi.star_apply]
      split_ifs <;> simp_all
    rw [this]
    exact posSemidef_vecMulVec_self_star _
  have hσ1 : (Matrix.single a a (1 : ℂ)).trace = 1 := trace_single_eq_same _ _
  refine ⟨1, _, hσ.kronecker PosSemidef.one, ?_, outCohInfo_kron_one hN hσ hσ1⟩
  rw [trace_kronecker, hσ1]
  simp

/-- A state's coherent information is at most `Q⁽¹⁾(N)`. -/
theorem outCohInfo_le_chanCohInfo {N : KrausFamily α β} (hN : N.IsTP) {M : ℕ}
    {ρ : Matrix (α × Fin M) (α × Fin M) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    outCohInfo N ρ ≤ chanCohInfo N :=
  le_csSup (bddAbove_cohInfoValues hN) ⟨M, ρ, hρ, hρ1, rfl⟩

/-- `Q⁽¹⁾(N) ≥ 0`. -/
theorem chanCohInfo_nonneg [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    0 ≤ chanCohInfo N :=
  le_csSup (bddAbove_cohInfoValues hN) (zero_mem_cohInfoValues hN)

/-- `Q⁽¹⁾(N) ≤ log d_out`. -/
theorem chanCohInfo_le_log [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    chanCohInfo N ≤ Real.log (Fintype.card β) :=
  csSup_le ⟨0, zero_mem_cohInfoValues hN⟩ fun _ ⟨_, _, hρ, hρ1, h⟩ ↦
    h ▸ outCohInfo_le_log hN hρ hρ1

/-- `Q⁽¹⁾(N^{⊗n}) ≤ n log d_out`. -/
theorem chanCohInfo_tensorPow_le_log [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (n : ℕ) : chanCohInfo (N.tensorPow n) ≤ n * Real.log (Fintype.card β) := by
  refine (chanCohInfo_le_log (KrausFamily.isTP_tensorPow hN n)).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

end OneShot

/-! ### Product inputs -/

section Product

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Regrouping the sites and the references of two blocks:
`((γ^m × R₁) × (γ^n × R₂)) ≃ γ^{m+n} × R₁R₂`. -/
def splitRefEquiv (γ : Type) (m n M₁ M₂ : ℕ) :
    ((Fin m → γ) × Fin M₁) × ((Fin n → γ) × Fin M₂) ≃ (Fin (m + n) → γ) × Fin (M₁ * M₂) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr (Fin.appendEquiv m n) finProdFinEquiv)

theorem splitRefEquiv_apply' (γ : Type) {m n M₁ M₂ : ℕ} (x₁ : Fin m → γ) (r₁ : Fin M₁)
    (x₂ : Fin n → γ) (r₂ : Fin M₂) :
    splitRefEquiv γ m n M₁ M₂ ((x₁, r₁), (x₂, r₂)) =
      (Fin.appendEquiv m n (x₁, x₂), finProdFinEquiv (r₁, r₂)) :=
  rfl

/-- A sum over strings of length `m + n` is a double sum over their two parts. -/
theorem sum_fin_append {γ : Type} [Fintype γ] {m n : ℕ} (f : (Fin (m + n) → γ) → ℂ) :
    ∑ x, f x = ∑ x₁ : Fin m → γ, ∑ x₂ : Fin n → γ, f (Fin.append x₁ x₂) := by
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over the Kraus indices of `N^{⊗(m+n)}` is a double sum. -/
theorem sum_tensorPow_index_add {α β : Type} (N : KrausFamily α β) {m n : ℕ}
    (f : (N.tensorPow (m + n)).Index → ℂ) :
    ∑ j, f j = ∑ j₁ : (N.tensorPow m).Index, ∑ j₂ : (N.tensorPow n).Index,
      f (Fin.append j₁ j₂) :=
  sum_fin_append (γ := N.Index) f

theorem splitRefEquiv_apply (γ : Type) {m n M₁ M₂ : ℕ} (x₁ : Fin m → γ) (r₁ : Fin M₁)
    (x₂ : Fin n → γ) (r₂ : Fin M₂) :
    splitRefEquiv γ m n M₁ M₂ ((x₁, r₁), (x₂, r₂)) =
      (Fin.append x₁ x₂, finProdFinEquiv (r₁, r₂)) :=
  rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The Kraus operators of `N^{⊗(m+n)}` on appended strings are products. -/
theorem tensorPow_op_append (N : KrausFamily α β) {m n : ℕ} (j₁ : Fin m → N.Index)
    (j₂ : Fin n → N.Index) (y₁ : Fin m → β) (y₂ : Fin n → β) (x₁ : Fin m → α)
    (x₂ : Fin n → α) :
    (N.tensorPow (m + n)).op (Fin.append j₁ j₂) (Fin.append y₁ y₂) (Fin.append x₁ x₂) =
      (N.tensorPow m).op j₁ y₁ x₁ * (N.tensorPow n).op j₂ y₂ x₂ := by
  simp [KrausFamily.tensorPow, ManyBody.prodFamily_op, piKronecker_apply, Fin.prod_univ_add]

/-- Entries of a reindexed matrix at relabelled indices. -/
theorem reindex_apply_apply {m n : Type} (e : m ≃ n) (A : Matrix m m ℂ) (x y : m) :
    reindex e e A (e x) (e y) = A x y := by
  simp

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The entries of `(K ⊗ id_R)(X)`. -/
theorem blockExt_map_apply {k l R : Type} [Fintype k] (K : KrausFamily k l)
    (X : Matrix (k × R) (k × R) ℂ) (b b' : l) (r r' : R) :
    blockExt K.map R X (b, r) (b', r') =
      ∑ i, ∑ a, ∑ a', K.op i b a * X (a, r) (a', r') * star (K.op i b' a') := by
  rw [IndependentNoise.blockExt_apply, KrausFamily.map_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, conjTranspose_apply, blk, of_apply, Finset.sum_mul]
  exact Finset.sum_comm

omit [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- **Product inputs give product outputs**: `N^{⊗(m+n)} ⊗ id` on `ρ₁ ⊗ ρ₂` (regrouped) is
`(N^{⊗m} ⊗ id)(ρ₁) ⊗ (N^{⊗n} ⊗ id)(ρ₂)` (regrouped). -/
theorem blockExt_tensorPow_add_kron (N : KrausFamily α β) {m n M₁ M₂ : ℕ}
    (ρ₁ : Matrix ((Fin m → α) × Fin M₁) ((Fin m → α) × Fin M₁) ℂ)
    (ρ₂ : Matrix ((Fin n → α) × Fin M₂) ((Fin n → α) × Fin M₂) ℂ) :
    blockExt (N.tensorPow (m + n)).map (Fin (M₁ * M₂))
        (reindex (splitRefEquiv α m n M₁ M₂) (splitRefEquiv α m n M₁ M₂) (ρ₁ ⊗ₖ ρ₂)) =
      reindex (splitRefEquiv β m n M₁ M₂) (splitRefEquiv β m n M₁ M₂)
        (blockExt (N.tensorPow m).map (Fin M₁) ρ₁ ⊗ₖ
          blockExt (N.tensorPow n).map (Fin M₂) ρ₂) := by
  ext p q
  obtain ⟨⟨⟨y₁, r₁⟩, ⟨y₂, r₂⟩⟩, rfl⟩ := (splitRefEquiv β m n M₁ M₂).surjective p
  obtain ⟨⟨⟨y₁', r₁'⟩, ⟨y₂', r₂'⟩⟩, rfl⟩ := (splitRefEquiv β m n M₁ M₂).surjective q
  rw [reindex_apply_apply, kroneckerMap_apply, splitRefEquiv_apply, splitRefEquiv_apply,
    blockExt_map_apply, blockExt_map_apply, blockExt_map_apply]
  rw [sum_tensorPow_index_add, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [sum_fin_append, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [sum_fin_append, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁' _ ↦ Finset.sum_congr rfl fun x₂' _ ↦ ?_
  have hρ : reindex (splitRefEquiv α m n M₁ M₂) (splitRefEquiv α m n M₁ M₂) (ρ₁ ⊗ₖ ρ₂)
      (Fin.append x₁ x₂, finProdFinEquiv (r₁, r₂))
      (Fin.append x₁' x₂', finProdFinEquiv (r₁', r₂')) =
      ρ₁ (x₁, r₁) (x₁', r₁') * ρ₂ (x₂, r₂) (x₂', r₂') := by
    rw [← splitRefEquiv_apply, ← splitRefEquiv_apply, reindex_apply_apply, kroneckerMap_apply]
  rw [hρ]
  erw [tensorPow_op_append N j₁ j₂ y₁ y₂ x₁ x₂, tensorPow_op_append N j₁ j₂ y₁' y₂' x₁' x₂']
  rw [star_mul']
  ring

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The partial trace over the references of a regrouped product. -/
theorem ptrR_reindex_kron {m n M₁ M₂ : ℕ}
    (ω₁ : Matrix ((Fin m → β) × Fin M₁) ((Fin m → β) × Fin M₁) ℂ)
    (ω₂ : Matrix ((Fin n → β) × Fin M₂) ((Fin n → β) × Fin M₂) ℂ) :
    ptrR (reindex (splitRefEquiv β m n M₁ M₂) (splitRefEquiv β m n M₁ M₂) (ω₁ ⊗ₖ ω₂)) =
      reindex (Fin.appendEquiv m n) (Fin.appendEquiv m n) (ptrR ω₁ ⊗ₖ ptrR ω₂) := by
  ext y y'
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (Fin.appendEquiv m n).surjective y
  obtain ⟨⟨y₁', y₂'⟩, rfl⟩ := (Fin.appendEquiv m n).surjective y'
  rw [reindex_apply_apply, kroneckerMap_apply]
  simp only [ptrR]
  rw [Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ ?_
  rw [← splitRefEquiv_apply', ← splitRefEquiv_apply', reindex_apply_apply, kroneckerMap_apply]

/-- **The coherent information of a product state is additive.** -/
theorem refCondEntropy_reindex_kron {m n M₁ M₂ : ℕ}
    {ω₁ : Matrix ((Fin m → β) × Fin M₁) ((Fin m → β) × Fin M₁) ℂ}
    {ω₂ : Matrix ((Fin n → β) × Fin M₂) ((Fin n → β) × Fin M₂) ℂ}
    (h₁ : ω₁.PosSemidef) (h₂ : ω₂.PosSemidef) (h₁1 : ω₁.trace = 1) (h₂1 : ω₂.trace = 1) :
    refCondEntropy
        (reindex (splitRefEquiv β m n M₁ M₂) (splitRefEquiv β m n M₁ M₂) (ω₁ ⊗ₖ ω₂)) =
      refCondEntropy ω₁ + refCondEntropy ω₂ := by
  have hp₁ := ConditionalMovement.QuantumSSA.ptrR_posSemidef h₁
  have hp₂ := ConditionalMovement.QuantumSSA.ptrR_posSemidef h₂
  have hp₁1 : (ptrR ω₁).trace = 1 := by rw [trace_ptrR, h₁1]
  have hp₂1 : (ptrR ω₂).trace = 1 := by rw [trace_ptrR, h₂1]
  rw [refCondEntropy, ptrR_reindex_kron, traceEntropy_reindex _ (h₁.kronecker h₂).isHermitian,
    traceEntropy_reindex _ (hp₁.kronecker hp₂).isHermitian,
    traceEntropy_kronecker h₁ h₂ h₁1 h₂1, traceEntropy_kronecker hp₁ hp₂ hp₁1 hp₂1,
    refCondEntropy, refCondEntropy]
  ring

/-- **Superadditivity of the coherent information of tensor powers**:
`Q⁽¹⁾(N^{⊗m}) + Q⁽¹⁾(N^{⊗n}) ≤ Q⁽¹⁾(N^{⊗(m+n)})`, by feeding product states. -/
theorem chanCohInfo_tensorPow_add [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (m n : ℕ) :
    chanCohInfo (N.tensorPow m) + chanCohInfo (N.tensorPow n) ≤
      chanCohInfo (N.tensorPow (m + n)) := by
  have hm := KrausFamily.isTP_tensorPow hN m
  have hn := KrausFamily.isTP_tensorPow hN n
  have hmn := KrausFamily.isTP_tensorPow hN (m + n)
  have key : ∀ a ∈ cohInfoValues (N.tensorPow m), ∀ b ∈ cohInfoValues (N.tensorPow n),
      a + b ≤ chanCohInfo (N.tensorPow (m + n)) := by
    rintro _ ⟨M₁, ρ₁, hρ₁, hρ₁1, rfl⟩ _ ⟨M₂, ρ₂, hρ₂, hρ₂1, rfl⟩
    set ρ := reindex (splitRefEquiv α m n M₁ M₂) (splitRefEquiv α m n M₁ M₂) (ρ₁ ⊗ₖ ρ₂)
    have hρ : ρ.PosSemidef := (hρ₁.kronecker hρ₂).submatrix _
    have hρ1 : ρ.trace = 1 := by
      change (reindexHom (splitRefEquiv α m n M₁ M₂) (ρ₁ ⊗ₖ ρ₂)).trace = 1
      rw [ConditionalMovement.QuantumSSA.reindexHom_trace, trace_kronecker, hρ₁1, hρ₂1,
        one_mul]
    have h := outCohInfo_le_chanCohInfo hmn hρ hρ1
    obtain ⟨hω₁, hω₁1⟩ := blockExt_state hm hρ₁ hρ₁1
    obtain ⟨hω₂, hω₂1⟩ := blockExt_state hn hρ₂ hρ₂1
    rw [outCohInfo, blockExt_tensorPow_add_kron, refCondEntropy_reindex_kron hω₁ hω₂ hω₁1
      hω₂1] at h
    rw [outCohInfo, outCohInfo]
    linarith
  have hne₁ : (cohInfoValues (N.tensorPow m)).Nonempty := ⟨0, zero_mem_cohInfoValues hm⟩
  have hne₂ : (cohInfoValues (N.tensorPow n)).Nonempty := ⟨0, zero_mem_cohInfoValues hn⟩
  have h1 : chanCohInfo (N.tensorPow m) ≤
      chanCohInfo (N.tensorPow (m + n)) - chanCohInfo (N.tensorPow n) := by
    refine csSup_le hne₁ fun a ha ↦ ?_
    have : chanCohInfo (N.tensorPow n) ≤ chanCohInfo (N.tensorPow (m + n)) - a :=
      csSup_le hne₂ fun b hb ↦ by linarith [key a ha b hb]
    linarith
  linarith

end Product

/-! ### The regularized coherent information: Fekete's lemma -/

section Regularized

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The **regularized coherent information** `lim_{n → ∞} Q⁽¹⁾(N^{⊗n}) / n` (in natural units);
the limit exists for every channel (`tendsto_regCohInfo`). -/
noncomputable def regCohInfo (N : KrausFamily α β) : ℝ :=
  limUnder atTop fun n : ℕ ↦ chanCohInfo (N.tensorPow n) / n

/-- `-Q⁽¹⁾(N^{⊗n})` is subadditive. -/
theorem subadditive_neg_chanCohInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    Subadditive fun n ↦ -chanCohInfo (N.tensorPow n) := fun m n ↦ by
  have := chanCohInfo_tensorPow_add hN m n
  simp only
  linarith

theorem bddBelow_neg_chanCohInfo_div [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    BddBelow (Set.range fun n : ℕ ↦ -chanCohInfo (N.tensorPow n) / n) := by
  have : Nonempty β := hN.nonempty_target
  have hlog : 0 ≤ Real.log (Fintype.card β) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine ⟨-Real.log (Fintype.card β), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hlog]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn']
    have := chanCohInfo_tensorPow_le_log hN n
    linarith

/-- **Fekete's lemma for the coherent information**: `Q⁽¹⁾(N^{⊗n}) / n` converges, to
`regCohInfo N`. -/
theorem tendsto_regCohInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    Tendsto (fun n : ℕ ↦ chanCohInfo (N.tensorPow n) / n) atTop (𝓝 (regCohInfo N)) := by
  have h := (subadditive_neg_chanCohInfo hN).tendsto_lim (bddBelow_neg_chanCohInfo_div hN)
  have h' : Tendsto (fun n : ℕ ↦ chanCohInfo (N.tensorPow n) / n) atTop
      (𝓝 (-(subadditive_neg_chanCohInfo hN).lim)) := by
    have := h.neg
    simp only [neg_div, neg_neg] at this
    exact this
  rwa [regCohInfo, h'.limUnder_eq]

/-- **The limit is the supremum**: `Q⁽¹⁾(N^{⊗n}) ≤ n · regCohInfo N` for every `n`. -/
theorem chanCohInfo_tensorPow_le [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) (n : ℕ) :
    chanCohInfo (N.tensorPow n) ≤ n * regCohInfo N := by
  have h := (subadditive_neg_chanCohInfo hN).tendsto_lim (bddBelow_neg_chanCohInfo_div hN)
  have hlim : regCohInfo N = -(subadditive_neg_chanCohInfo hN).lim := by
    have h' : Tendsto (fun n : ℕ ↦ chanCohInfo (N.tensorPow n) / n) atTop
        (𝓝 (-(subadditive_neg_chanCohInfo hN).lim)) := by
      have := h.neg
      simp only [neg_div, neg_neg] at this
      exact this
    rw [regCohInfo, h'.limUnder_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : chanCohInfo (N.tensorPow 0) = 0 := by
      have h00 := chanCohInfo_tensorPow_le_log hN 0
      have h01 := chanCohInfo_nonneg (KrausFamily.isTP_tensorPow hN 0)
      simp only [Nat.cast_zero, zero_mul] at h00
      linarith
    simp [h0]
  · have hle := (subadditive_neg_chanCohInfo hN).lim_le_div
      (bddBelow_neg_chanCohInfo_div hN) hn.ne'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hlim]
    rw [neg_div, le_neg, div_le_iff₀ hn'] at hle
    linarith

/-- `regCohInfo N ≥ 0`. -/
theorem regCohInfo_nonneg [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    0 ≤ regCohInfo N := by
  have h := chanCohInfo_tensorPow_le hN 1
  have h1 := chanCohInfo_nonneg (KrausFamily.isTP_tensorPow hN 1)
  simp only [Nat.cast_one, one_mul] at h
  linarith

/-- `regCohInfo N ≤ log d_out`. -/
theorem regCohInfo_le_log [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    regCohInfo N ≤ Real.log (Fintype.card β) := by
  refine le_of_tendsto (tendsto_regCohInfo hN) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn']
  linarith [chanCohInfo_tensorPow_le_log hN n]

end Regularized

/-! ### The converse -/

section Converse

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **The coherent-information bound for one code, in terms of `Q⁽¹⁾`**:
`log M ≤ Q⁽¹⁾(N^{⊗n}) + 2 √(1 - F) log M + 3`. -/
theorem CapacityCode.log_le_chanCohInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {n M : ℕ} [NeZero M] (C : CapacityCode N n M) :
    Real.log M ≤ chanCohInfo (N.tensorPow n) + 2 * √(1 - C.fidelity) * Real.log M + 3 := by
  have h := C.log_le hN
  set τ := blockExt C.enc.map (Fin M) (maxEntState (Fin M))
  have hΦ : (maxEntState (Fin M)).PosSemidef := by
    rw [maxEntState]
    exact posSemidef_self_mul_conjTranspose _
  have hΦ1 : (maxEntState (Fin M)).trace = 1 := by
    rw [maxEntState_fin_eq_omegaProj]
    exact trace_omegaProj (Nat.pos_of_ne_zero (NeZero.ne M))
  obtain ⟨hτ, hτ1⟩ := blockExt_state C.isTP_enc hΦ hΦ1
  have := outCohInfo_le_chanCohInfo (KrausFamily.isTP_tensorPow hN n) hτ hτ1
  rw [outCohInfo] at this
  linarith

/-- **The regularized bound for one code**:
`(1 - 2 √(1 - F)) log M ≤ n · regCohInfo N + 3`. -/
theorem CapacityCode.log_le_regCohInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {n M : ℕ} [NeZero M] (C : CapacityCode N n M) :
    (1 - 2 * √(1 - C.fidelity)) * Real.log M ≤ n * regCohInfo N + 3 := by
  have h1 := C.log_le_chanCohInfo hN
  have h2 := chanCohInfo_tensorPow_le hN n
  linarith

/-- **From one-code bounds to a rate bound.** Suppose that for every `ε > 0` and all large `n`
there are a dimension `M` with `log₂ M / n ≥ R - ε` and a fidelity `F ≥ 1 - ε` such that
`(1 - 2 √(1 - F)) log M ≤ n L + 3` whenever `M ≥ 1`, for a constant `L ≥ 0`. Then
`R ≤ L / log 2`. -/
theorem le_div_log_two_of_code_bound {L R : ℝ} (hL : 0 ≤ L)
    (hR : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M : ℕ, R - ε ≤ Real.logb 2 M / n ∧
      ∃ F : ℝ, 1 - ε ≤ F ∧ (0 < M → (1 - 2 * √(1 - F)) * Real.log M ≤ n * L + 3)) :
    R ≤ L / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := L / Real.log 2 with hc
  have hc0 : 0 ≤ c := div_nonneg hL hlog2.le
  have hclog : c * Real.log 2 = L := by rw [hc, div_mul_cancel₀ _ hlog2.ne']
  by_contra hRc
  push Not at hRc
  set gap := R - c with hgap
  have hgap0 : 0 < gap := by linarith
  set s := min (1 / 4) (gap / (4 * (|R| + 1))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs14 : s ≤ 1 / 4 := min_le_left _ _
  have hsg : s * (4 * (|R| + 1)) ≤ gap := by
    have := min_le_right (1 / 4 : ℝ) (gap / (4 * (|R| + 1)))
    rw [← hs, le_div_iff₀ (by positivity)] at this
    exact this
  set ε := s ^ 2 with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : ¬ R ≤ ε := by
    intro h
    have hR0 : 0 ≤ R := by linarith
    have : ε ≤ s := by nlinarith
    have habs : |R| = R := abs_of_nonneg hR0
    rw [habs] at hsg
    nlinarith
  obtain ⟨n₀, hn₀⟩ := hR ε hε0
  set n := n₀ + ⌈3 / (ε * Real.log 2)⌉₊ + 1 with hn
  obtain ⟨M, hrate, F, hF, hcode⟩ := hn₀ n (by omega)
  have hnpos : (0 : ℝ) < n := by positivity
  have hn3 : 3 ≤ ε * Real.log 2 * n := by
    have h1 : 3 / (ε * Real.log 2) ≤ n := by
      have := Nat.le_ceil (3 / (ε * Real.log 2))
      have : (⌈3 / (ε * Real.log 2)⌉₊ : ℝ) ≤ n := by
        rw [hn]
        push_cast
        linarith [(Nat.cast_nonneg n₀ : (0 : ℝ) ≤ n₀)]
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp only [Nat.cast_zero, Real.logb_zero, zero_div, sub_nonpos] at hrate
    exact hsmall hrate
  · have hcode' := hcode hM
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
    have hsqrt : √(1 - F) ≤ s := by
      rw [show s = √ε by rw [hε, Real.sqrt_sq hs0.le]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlogM2 : (R - ε) * n * Real.log 2 ≤ Real.log M := by
      have h := (le_div_iff₀ hnpos).1 hrate
      rw [Real.logb, le_div_iff₀ hlog2] at h
      linarith
    have hRε : 0 < R - ε := by
      by_contra h
      push Not at h
      exact hsmall (by linarith)
    have hkey : (1 - 2 * s) * ((R - ε) * n * Real.log 2) ≤ c * n * Real.log 2 + 3 := by
      have h1 : (1 - 2 * s) * Real.log M ≤ (1 - 2 * √(1 - F)) * Real.log M := by
        gcongr
      have h2 : (1 - 2 * s) * ((R - ε) * n * Real.log 2) ≤ (1 - 2 * s) * Real.log M := by
        gcongr
        linarith
      have h3 : c * n * Real.log 2 = n * L := by
        rw [mul_right_comm, hclog]
        ring
      linarith
    have hkey2 : (1 - 2 * s) * (R - ε) ≤ c + ε := by
      have hpos : 0 < n * Real.log 2 := by positivity
      have : (1 - 2 * s) * (R - ε) * (n * Real.log 2) ≤ (c + ε) * (n * Real.log 2) := by
        nlinarith
      exact le_of_mul_le_mul_right this hpos
    have hRabs : -|R| ≤ R := neg_abs_le R
    have hss : s ^ 2 ≤ s := by nlinarith
    nlinarith [abs_nonneg R, le_abs_self R]

/-- **The regularized coherent-information converse** (Barnum–Knill–Nielsen; Lloyd–Shor–Devetak
capacity theorem, converse half): every achievable rate of a channel `N` is at most its
regularized coherent information `lim_n Q⁽¹⁾(N^{⊗n}) / n`, in bits. -/
theorem IsAchievableQRate.le_regCohInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {R : ℝ} (hR : IsAchievableQRate N R) : R ≤ regCohInfo N / Real.log 2 := by
  refine le_div_log_two_of_code_bound (regCohInfo_nonneg hN) fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := hR ε hε
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, hrate, C, hF⟩ := hn₀ n hn
  refine ⟨M, hrate, C.fidelity, hF, fun hM ↦ ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  exact C.log_le_regCohInfo hN

/-- **The quantum capacity is at most the regularized coherent information**:
`Q(N) ≤ lim_{n → ∞} (1/n) max_ρ I(R⟩B^n) / log 2` for every channel `N`. -/
theorem quantumCapacity_le_regCohInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    quantumCapacity N ≤ regCohInfo N / Real.log 2 :=
  csSup_le ⟨0, isAchievableQRate_zero hN⟩ fun _ hR ↦ hR.le_regCohInfo hN

/-- **The converse with the limit made explicit**: `Q(N) log 2` is at most the limit of
`Q⁽¹⁾(N^{⊗n}) / n`, which exists. -/
theorem quantumCapacity_le_of_tendsto [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) {L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ chanCohInfo (N.tensorPow n) / n) atTop (𝓝 L)) :
    quantumCapacity N * Real.log 2 ≤ L := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := quantumCapacity_le_regCohInfo hN
  rw [tendsto_nhds_unique (tendsto_regCohInfo hN) hL, le_div_iff₀ hlog2] at h
  exact h

end Converse

/-! ### The depolarizing channel is a degraded erasure channel -/

section Depolarizing

/-- The channel from a qubit with an erasure flag back to a qubit that keeps an unerased qubit
and replaces the flag by the maximally mixed state: Kraus operators `Σ_b |b⟩⟨some b|` and
`|b⟩⟨flag| / √2`. -/
noncomputable def unflagChannel : KrausFamily (Option (ZMod 2)) (ZMod 2) :=
  ⟨Option (ZMod 2), fun j ↦ j.elim (Matrix.of fun b o ↦ if o = some b then 1 else 0)
    fun b ↦ ((√(1 / 2) : ℝ) : ℂ) • Matrix.single b none 1⟩

theorem unflagChannel_op_none_mul_someIncl :
    unflagChannel.op none * someIncl (ZMod 2) = 1 := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [unflagChannel, someIncl, Matrix.mul_apply]

theorem unflagChannel_op_some_mul_someIncl (b : ZMod 2) :
    unflagChannel.op (some b) * someIncl (ZMod 2) = 0 := by
  ext a c
  simp [unflagChannel, someIncl, Matrix.mul_apply, Matrix.single_apply]

theorem isTP_unflagChannel : unflagChannel.IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect]
  change ∑ j : Option (ZMod 2), (unflagChannel.op j)ᴴ * unflagChannel.op j = 1
  have h2 : (2 : ℂ) * ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast
    norm_num
  ext o o'
  rw [Fintype.sum_option, Matrix.add_apply, Matrix.sum_apply]
  simp only [unflagChannel, Option.elim_none, Option.elim_some]
  rcases o with _ | a <;> rcases o' with _ | a'
  · simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, of_apply,
      Matrix.single_apply, smul_eq_mul, one_apply_eq]
    simp [Complex.conj_ofReal]
    linear_combination h2
  · simp [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
  · simp [Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
  · simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, of_apply,
      Matrix.single_apply, smul_eq_mul]
    simp [Matrix.one_apply]

/-- **The depolarizing channel is a degraded erasure channel**: erasing with probability
`4p/3` and then replacing the flag by the maximally mixed state is `D_p`. -/
theorem map_unflagChannel_comp_erasureChannel {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 3 / 4) :
    (unflagChannel.comp (erasureChannel (ZMod 2) (4 * p / 3))).map =
      (depolarizingChannel p).map := by
  have hq : 0 ≤ 4 * p / 3 := by positivity
  have hq1 : 4 * p / 3 ≤ 1 := by linarith
  refine LinearMap.ext fun ρ ↦ ?_
  rw [KrausFamily.map_comp, map_erasureChannel hq hq1,
    map_depolarizingChannel' hp (by linarith), KrausFamily.map_apply]
  change ∑ j : Option (ZMod 2), _ = _
  rw [Fintype.sum_option]
  have hsq : ((√2 : ℝ) : ℂ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  have hA : ∀ j : Option (ZMod 2), unflagChannel.op j * (someIncl (ZMod 2) * ρ *
      (someIncl (ZMod 2))ᴴ) * (unflagChannel.op j)ᴴ =
      (unflagChannel.op j * someIncl (ZMod 2)) * ρ *
        (unflagChannel.op j * someIncl (ZMod 2))ᴴ := by
    intro j
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hA,
    unflagChannel_op_none_mul_someIncl, unflagChannel_op_some_mul_someIncl, Matrix.zero_mul,
    conjTranspose_one, Matrix.one_mul, Matrix.mul_one, smul_zero, zero_add]
  refine qubit_ext ?_ ?_ ?_ ?_ <;>
    simp [unflagChannel, Matrix.mul_apply, Matrix.single_apply, Fintype.sum_option, F2.sum_univ_two,
      trace, Complex.conj_ofReal] <;>
    ring_nf <;> rw [hsq] <;> ring

/-- **An upper bound on the quantum capacity of the depolarizing channel**:
`Q(D_p) ≤ max(0, 1 - 8p/3)` for `0 ≤ p ≤ 3/4`, since `D_p` is a degraded erasure channel
`E_{4p/3}` (data processing and `Q(E_q) = max(0, 1 - 2q)`). For `0 < p < 1/4` this is a
nontrivial bound, strictly below one. -/
theorem quantumCapacity_depolarizingChannel_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 3 / 4) :
    quantumCapacity (depolarizingChannel p) ≤ max 0 (1 - 8 * p / 3) := by
  have hq : 0 ≤ 4 * p / 3 := by positivity
  have hq1 : 4 * p / 3 ≤ 1 := by linarith
  have h := quantumCapacity_comp_le_left (isTP_erasureChannel (ZMod 2) hq hq1)
    isTP_unflagChannel
  rw [quantumCapacity_congr (map_unflagChannel_comp_erasureChannel hp hp1)] at h
  have he := quantumCapacity_erasureChannel_qubit hq hq1
  rw [show (1 : ℝ) - 2 * (4 * p / 3) = 1 - 8 * p / 3 by ring] at he
  exact h.trans_eq he

/-- **Upper bounds on `Q(D_p)` over the whole range**: `Q(D_p) ≤ 1 - 8p/3` for
`0 ≤ p ≤ 1/4`, and `Q(D_p) = 0` for `1/4 ≤ p ≤ 1` (no-cloning). -/
theorem quantumCapacity_depolarizingChannel_le_of_le_quarter {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 4) : quantumCapacity (depolarizingChannel p) ≤ 1 - 8 * p / 3 := by
  have h := quantumCapacity_depolarizingChannel_le hp (by linarith)
  rwa [max_eq_right (by linarith)] at h

end Depolarizing

/-!
## The converse for the entanglement-assisted quantum capacity

With unlimited entanglement shared between the sender and the receiver, a channel `N` can carry
quantum information at the rate `Q_E(N) = ½ max_ρ I(R; B)` qubits per use
(Bennett–Shor–Smolin–Thapliyal), where `I(R; B) = S(R) + S(B) - S(RB)` is the mutual information
of the output of `N ⊗ id_R` on a state of the input and a reference. This file defines
entanglement-assisted codes and proves the converse half of this formula in regularized form:

  `Q_E(N) ≤ lim_{n → ∞} (1/n) max_ρ I(R; B^n) / (2 log 2)`

for every channel `N` (`eaCapacity_le_regMutualInfo`), and the existence of this limit by
Fekete's lemma (`tendsto_regMutualInfo`).

**Entanglement-assisted codes** (`EACode N n M K`). The sender holds the message system `Fin M`
and one half `T_A` of a maximally entangled state `Φ_K` of `Fin K ⊗ Fin K`; the receiver holds
the other half `T_B`. The encoder is a channel from `Fin M × T_A` into `n` inputs of `N`, the
decoder a channel from the `n` outputs and `T_B` to `Fin M`. The fidelity of the code is the
overlap of the decoded state `(id_R ⊗ Λ)(Φ_M)` with `Φ_M` (the entanglement fidelity of the
composite channel `Λ` on the message system), `EACode.fidelity`.

**The converse for one code** (`EACode.two_mul_log_le`): with `ω` the state of the channel
outputs `B`, of `T_B` and of the reference `R`,

  `2 log M ≤ I(T_B R; B)_ω + 2 √(1 - F) log M + 3`.

The steps:

* the decoded state is close to `Φ_M`, so `-S(R | decoded) ≥ log M - 2√(1-F) log M - 3`
  (`log_le_of_overlap`, Fuchs–van de Graaf and Alicki–Fannes–Winter);
* data processing for the decoder: `-S(R | B T_B)_ω ≥ -S(R | decoded)`;
* the reference marginal of `ω` is the maximally mixed state of `T_B R`, so
  `S(T_B R) = log K + log M` and `S(T_B) = log K`; subadditivity, `S(B T_B) ≤ S(B) + log K`,
  then gives `-S(R | B T_B) ≤ I(T_B R; B) - log M`;
* `T_B R` is a reference for the input state of `N^{⊗n}`, so `I(T_B R; B) ≤ I_max(N^{⊗n})`.

**Regularization.** `I_max(N^{⊗n})` is superadditive (product inputs, as for the coherent
information above), so `I_max(N^{⊗n}) / n` converges to its supremum
`regMutualInfo N ≤ 2 log d_out`.

The additivity of the channel mutual information (`I_max(N^{⊗n}) = n I_max(N)`, which makes the
formula single-letter) and the achievability half (BSST) are not proved here; for Pauli channels
`FTQCLean.Stabilizer.EAHashingBound` proves that entanglement-assisted stabilizer codes reach
`1 - H₂(q)/2`, which is the value of `½ I_max / log 2` for Pauli channels.
-/

/-! ### Mutual information -/

section MutualInfo

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The mutual information `I(R; B) = S(B) + S(R) - S(BR)` of a matrix on a system `B` (first
factor) and a reference `R` (second factor). -/
noncomputable def refMutualInfo (X : Matrix (m × n) (m × n) ℂ) : ℝ :=
  traceEntropy (ptrR X) + traceEntropy (ptrL X) - traceEntropy X

/-- **The mutual information is at most twice the log of the dimension of the system**:
`S(B) ≤ log d_B` and `S(R) - S(BR) ≤ log d_B`. -/
theorem refMutualInfo_le_two_mul_log {X : Matrix (m × n) (m × n) ℂ} (hX : X.PosSemidef)
    (hX1 : X.trace = 1) : refMutualInfo X ≤ 2 * Real.log (Fintype.card m) := by
  obtain ⟨⟨a, b⟩⟩ := Entropy.Matrix.PosSemidef.nonempty_of_trace_eq_one hX1
  have : Nonempty m := ⟨a⟩
  have : Nonempty n := ⟨b⟩
  have h1 := traceEntropy_le_log_card (ConditionalMovement.QuantumSSA.ptrR_posSemidef hX)
    (by rw [trace_ptrR, hX1])
  have h2 := ConditionalMovement.QuantumSSA.conditional_abs_le_homogeneous hX
  rw [hX1, Complex.one_re, one_mul] at h2
  have h3 := (abs_le.1 h2).1
  unfold ConditionalMovement.QuantumSSA.conditionalEntropy at h3
  unfold refMutualInfo
  linarith

omit [DecidableEq m] [Fintype n] [DecidableEq n] in
/-- The partial trace over the system of a reindexed reference. -/
theorem ptrL_reindex_ref {R : Type} (e : n ≃ R)
    (X : Matrix (m × n) (m × n) ℂ) :
    ptrL (reindex (Equiv.prodCongr (Equiv.refl m) e) (Equiv.prodCongr (Equiv.refl m) e) X) =
      reindex e e (ptrL X) := by
  ext r r'
  rfl

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The partial trace over a reindexed reference. -/
theorem ptrR_reindex_ref {R : Type} [Fintype R] (e : n ≃ R) (X : Matrix (m × n) (m × n) ℂ) :
    ptrR (reindex (Equiv.prodCongr (Equiv.refl m) e) (Equiv.prodCongr (Equiv.refl m) e) X) =
      ptrR X := by
  ext b b'
  simp only [ptrR, reindex_apply, submatrix_apply, Equiv.prodCongr_symm, Equiv.refl_symm,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  exact e.symm.sum_comp fun z ↦ X (b, z) (b', z)

/-- The mutual information does not depend on the labelling of the reference. -/
theorem refMutualInfo_reindex_ref {R : Type} [Fintype R] [DecidableEq R] (e : n ≃ R)
    {X : Matrix (m × n) (m × n) ℂ} (hX : X.IsHermitian) :
    refMutualInfo
        (reindex (Equiv.prodCongr (Equiv.refl m) e) (Equiv.prodCongr (Equiv.refl m) e) X) =
      refMutualInfo X := by
  have hL : (ptrL X).IsHermitian := by
    ext r r'
    simp only [ptrL, conjTranspose_apply, star_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [← conjTranspose_apply, hX.eq]
  rw [refMutualInfo, refMutualInfo, ptrR_reindex_ref, ptrL_reindex_ref, traceEntropy_reindex _ hL,
    traceEntropy_reindex _ hX]

end MutualInfo

/-! ### Channels and the reference -/

section Reference

variable {k l R : Type} [Fintype k] [Fintype l]

omit [Fintype k] [Fintype l] in
/-- Reindexing the reference commutes with `Φ ⊗ id_R`. -/
theorem blockExt_reindex_ref {R' : Type} (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (e : R ≃ R')
    (Y : Matrix (k × R) (k × R) ℂ) :
    blockExt Φ R'
        (reindex (Equiv.prodCongr (Equiv.refl k) e) (Equiv.prodCongr (Equiv.refl k) e) Y) =
      reindex (Equiv.prodCongr (Equiv.refl l) e) (Equiv.prodCongr (Equiv.refl l) e)
        (blockExt Φ R Y) := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  rfl

/-- **A channel on the system does not change the reference marginal**:
`tr_B ((K ⊗ id_R) Y) = tr_B Y`. -/
theorem ptrL_blockExt_of_isTP [DecidableEq k] {K : KrausFamily k l} (hK : K.IsTP)
    (Y : Matrix (k × R) (k × R) ℂ) : ptrL (blockExt K.map R Y) = ptrL Y := by
  ext r r'
  change ∑ b, K.map (blk Y r r') b b = ∑ a, Y (a, r) (a, r')
  have h := KrausFamily.trace_map hK (blk Y r r')
  simp only [Matrix.trace, Matrix.diag] at h
  rw [h]
  rfl

end Reference

/-! ### The channel mutual information and its regularization -/

section ChannelMutualInfo

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The mutual informations `I(R; B)` of the outputs of `N ⊗ id_R` on the states of the input
and a reference `R = Fin M`. -/
def mutualInfoValues (N : KrausFamily α β) : Set ℝ :=
  {I | ∃ (M : ℕ) (ρ : Matrix (α × Fin M) (α × Fin M) ℂ), ρ.PosSemidef ∧ ρ.trace = 1 ∧
    refMutualInfo (blockExt N.map (Fin M) ρ) = I}

/-- The **channel mutual information** `I_max(N) = sup_ρ I(R; B)` (natural units). -/
noncomputable def chanMutualInfo (N : KrausFamily α β) : ℝ :=
  sSup (mutualInfoValues N)

theorem bddAbove_mutualInfoValues {N : KrausFamily α β} (hN : N.IsTP) :
    BddAbove (mutualInfoValues N) := by
  refine ⟨2 * Real.log (Fintype.card β), ?_⟩
  rintro _ ⟨M, ρ, hρ, hρ1, rfl⟩
  obtain ⟨hω, hω1⟩ := blockExt_state hN hρ hρ1
  exact refMutualInfo_le_two_mul_log hω hω1

/-- A basis projector is a state. -/
theorem posSemidef_single_one {γ : Type} [Finite γ] [DecidableEq γ] (a : γ) :
    (Matrix.single a a (1 : ℂ)).PosSemidef := by
  cases nonempty_fintype γ
  have : Matrix.single a a (1 : ℂ) = vecMulVec (Pi.single a 1) (star (Pi.single a 1)) := by
    ext i j
    simp only [Matrix.single_apply, vecMulVec_apply, Pi.single_apply, Pi.star_apply]
    split_ifs <;> simp_all
  rw [this]
  exact posSemidef_vecMulVec_self_star _

/-- A product input with a one-dimensional reference has mutual information zero. -/
theorem zero_mem_mutualInfoValues [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    (0 : ℝ) ∈ mutualInfoValues N := by
  set σ := Matrix.single (Classical.arbitrary α) (Classical.arbitrary α) (1 : ℂ)
  have hσpsd : σ.PosSemidef := posSemidef_single_one _
  have hσ1 : σ.trace = 1 := trace_single_eq_same _ _
  refine ⟨1, σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ), hσpsd.kronecker PosSemidef.one, ?_, ?_⟩
  · rw [trace_kronecker, hσ1]
    simp
  · have hb : blockExt N.map (Fin 1) (σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        N.map σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext ⟨b, r⟩ ⟨b', r'⟩
      have hr : r = r' := Subsingleton.elim _ _
      subst hr
      have hblk : blk (σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) r r = σ := by
        ext a a'
        simp [blk]
      rw [IndependentNoise.blockExt_apply, hblk]
      simp
    have hp : ptrR (N.map σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) = N.map σ := by
      ext b b'
      simp [ptrR]
    have hl : ptrL (N.map σ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (N.map σ).trace • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext r r'
      simp [ptrL, Matrix.trace, Subsingleton.elim r r']
    have hS1 : traceEntropy (1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
      have := traceEntropy_smul_one (k := Fin 1) 1
      rw [one_smul] at this
      rw [this]
      simp
    have hNσ : (N.map σ).PosSemidef := KrausFamily.map_posSemidef N hσpsd
    have hNσ1 : (N.map σ).trace = 1 := by rw [KrausFamily.trace_map hN, hσ1]
    rw [hb, refMutualInfo, hp, hl, hNσ1, one_smul, hS1,
      traceEntropy_kronecker hNσ PosSemidef.one hNσ1 (by simp), hS1]
    ring

/-- The mutual information of the output on any state, with any finite reference, is at most
`I_max(N)`. -/
theorem refMutualInfo_le_chanMutualInfo {N : KrausFamily α β} (hN : N.IsTP) {R : Type}
    [Fintype R] [DecidableEq R] {ρ : Matrix (α × R) (α × R) ℂ} (hρ : ρ.PosSemidef)
    (hρ1 : ρ.trace = 1) : refMutualInfo (blockExt N.map R ρ) ≤ chanMutualInfo N := by
  set e := Fintype.equivFin R
  set ρ' := reindex (Equiv.prodCongr (Equiv.refl α) e) (Equiv.prodCongr (Equiv.refl α) e) ρ
  have hρ' : ρ'.PosSemidef := hρ.submatrix _
  have hρ'1 : ρ'.trace = 1 := by
    change (reindexHom (Equiv.prodCongr (Equiv.refl α) e) ρ).trace = 1
    rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hρ1]
  have h := le_csSup (bddAbove_mutualInfoValues hN) ⟨_, ρ', hρ', hρ'1, rfl⟩
  rw [blockExt_reindex_ref, refMutualInfo_reindex_ref _
    (blockExt_state hN hρ hρ1).1.isHermitian] at h
  exact h

theorem chanMutualInfo_nonneg [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    0 ≤ chanMutualInfo N :=
  le_csSup (bddAbove_mutualInfoValues hN) (zero_mem_mutualInfoValues hN)

theorem chanMutualInfo_le_two_mul_log [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    chanMutualInfo N ≤ 2 * Real.log (Fintype.card β) :=
  csSup_le ⟨0, zero_mem_mutualInfoValues hN⟩ fun _ ⟨_, _, hρ, hρ1, h⟩ ↦
    h ▸ refMutualInfo_le_two_mul_log (blockExt_state hN hρ hρ1).1 (blockExt_state hN hρ hρ1).2

theorem chanMutualInfo_tensorPow_le [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) (n : ℕ) :
    chanMutualInfo (N.tensorPow n) ≤ 2 * (n * Real.log (Fintype.card β)) := by
  refine (chanMutualInfo_le_two_mul_log (KrausFamily.isTP_tensorPow hN n)).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- The partial trace over the systems of a regrouped product. -/
theorem ptrL_reindex_kron [Fintype β] {m n M₁ M₂ : ℕ}
    (ω₁ : Matrix ((Fin m → β) × Fin M₁) ((Fin m → β) × Fin M₁) ℂ)
    (ω₂ : Matrix ((Fin n → β) × Fin M₂) ((Fin n → β) × Fin M₂) ℂ) :
    ptrL (reindex (splitRefEquiv β m n M₁ M₂) (splitRefEquiv β m n M₁ M₂) (ω₁ ⊗ₖ ω₂)) =
      reindex finProdFinEquiv finProdFinEquiv (ptrL ω₁ ⊗ₖ ptrL ω₂) := by
  ext r r'
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨r₁', r₂'⟩, rfl⟩ := finProdFinEquiv.surjective r'
  rw [reindex_apply_apply, kroneckerMap_apply]
  simp only [ptrL]
  rw [Finset.sum_mul_sum, sum_fin_append]
  refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  rw [← splitRefEquiv_apply, ← splitRefEquiv_apply, reindex_apply_apply, kroneckerMap_apply]

/-- **The mutual information of a product state is additive.** -/
theorem refMutualInfo_reindex_kron {m n M₁ M₂ : ℕ}
    {ω₁ : Matrix ((Fin m → β) × Fin M₁) ((Fin m → β) × Fin M₁) ℂ}
    {ω₂ : Matrix ((Fin n → β) × Fin M₂) ((Fin n → β) × Fin M₂) ℂ}
    (h₁ : ω₁.PosSemidef) (h₂ : ω₂.PosSemidef) (h₁1 : ω₁.trace = 1) (h₂1 : ω₂.trace = 1) :
    refMutualInfo
        (reindex (splitRefEquiv β m n M₁ M₂) (splitRefEquiv β m n M₁ M₂) (ω₁ ⊗ₖ ω₂)) =
      refMutualInfo ω₁ + refMutualInfo ω₂ := by
  have hp₁ := ConditionalMovement.QuantumSSA.ptrR_posSemidef h₁
  have hp₂ := ConditionalMovement.QuantumSSA.ptrR_posSemidef h₂
  have hq₁ := ConditionalMovement.QuantumSSA.ptrL_posSemidef h₁
  have hq₂ := ConditionalMovement.QuantumSSA.ptrL_posSemidef h₂
  have hp₁1 : (ptrR ω₁).trace = 1 := by rw [trace_ptrR, h₁1]
  have hp₂1 : (ptrR ω₂).trace = 1 := by rw [trace_ptrR, h₂1]
  have hq₁1 : (ptrL ω₁).trace = 1 := by
    rw [ConditionalMovement.QuantumSSA.trace_ptrL, h₁1]
  have hq₂1 : (ptrL ω₂).trace = 1 := by
    rw [ConditionalMovement.QuantumSSA.trace_ptrL, h₂1]
  rw [refMutualInfo, ptrR_reindex_kron, ptrL_reindex_kron,
    traceEntropy_reindex _ (h₁.kronecker h₂).isHermitian,
    traceEntropy_reindex _ (hp₁.kronecker hp₂).isHermitian,
    traceEntropy_reindex _ (hq₁.kronecker hq₂).isHermitian,
    traceEntropy_kronecker h₁ h₂ h₁1 h₂1, traceEntropy_kronecker hp₁ hp₂ hp₁1 hp₂1,
    traceEntropy_kronecker hq₁ hq₂ hq₁1 hq₂1, refMutualInfo, refMutualInfo]
  ring

/-- **Superadditivity of the channel mutual information of tensor powers.** -/
theorem chanMutualInfo_tensorPow_add [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (m n : ℕ) :
    chanMutualInfo (N.tensorPow m) + chanMutualInfo (N.tensorPow n) ≤
      chanMutualInfo (N.tensorPow (m + n)) := by
  have hm := KrausFamily.isTP_tensorPow hN m
  have hn := KrausFamily.isTP_tensorPow hN n
  have hmn := KrausFamily.isTP_tensorPow hN (m + n)
  have key : ∀ a ∈ mutualInfoValues (N.tensorPow m), ∀ b ∈ mutualInfoValues (N.tensorPow n),
      a + b ≤ chanMutualInfo (N.tensorPow (m + n)) := by
    rintro _ ⟨M₁, ρ₁, hρ₁, hρ₁1, rfl⟩ _ ⟨M₂, ρ₂, hρ₂, hρ₂1, rfl⟩
    set ρ := reindex (splitRefEquiv α m n M₁ M₂) (splitRefEquiv α m n M₁ M₂) (ρ₁ ⊗ₖ ρ₂)
    have hρ : ρ.PosSemidef := (hρ₁.kronecker hρ₂).submatrix _
    have hρ1 : ρ.trace = 1 := by
      change (reindexHom (splitRefEquiv α m n M₁ M₂) (ρ₁ ⊗ₖ ρ₂)).trace = 1
      rw [ConditionalMovement.QuantumSSA.reindexHom_trace, trace_kronecker, hρ₁1, hρ₂1,
        one_mul]
    have h := refMutualInfo_le_chanMutualInfo hmn hρ hρ1
    obtain ⟨hω₁, hω₁1⟩ := blockExt_state hm hρ₁ hρ₁1
    obtain ⟨hω₂, hω₂1⟩ := blockExt_state hn hρ₂ hρ₂1
    rw [blockExt_tensorPow_add_kron, refMutualInfo_reindex_kron hω₁ hω₂ hω₁1 hω₂1] at h
    exact h
  have hne₁ : (mutualInfoValues (N.tensorPow m)).Nonempty := ⟨0, zero_mem_mutualInfoValues hm⟩
  have hne₂ : (mutualInfoValues (N.tensorPow n)).Nonempty := ⟨0, zero_mem_mutualInfoValues hn⟩
  have h1 : chanMutualInfo (N.tensorPow m) ≤
      chanMutualInfo (N.tensorPow (m + n)) - chanMutualInfo (N.tensorPow n) := by
    refine csSup_le hne₁ fun a ha ↦ ?_
    have : chanMutualInfo (N.tensorPow n) ≤ chanMutualInfo (N.tensorPow (m + n)) - a :=
      csSup_le hne₂ fun b hb ↦ by linarith [key a ha b hb]
    linarith
  linarith

/-- The **regularized mutual information** `lim_n I_max(N^{⊗n}) / n` (natural units). -/
noncomputable def regMutualInfo (N : KrausFamily α β) : ℝ :=
  limUnder atTop fun n : ℕ ↦ chanMutualInfo (N.tensorPow n) / n

theorem subadditive_neg_chanMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    Subadditive fun n ↦ -chanMutualInfo (N.tensorPow n) := fun m n ↦ by
  have := chanMutualInfo_tensorPow_add hN m n
  simp only
  linarith

theorem bddBelow_neg_chanMutualInfo_div [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    BddBelow (Set.range fun n : ℕ ↦ -chanMutualInfo (N.tensorPow n) / n) := by
  have : Nonempty β := hN.nonempty_target
  have hlog : 0 ≤ Real.log (Fintype.card β) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine ⟨-(2 * Real.log (Fintype.card β)), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hlog]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn']
    have := chanMutualInfo_tensorPow_le hN n
    linarith

theorem regMutualInfo_eq [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    Tendsto (fun n : ℕ ↦ chanMutualInfo (N.tensorPow n) / n) atTop
        (𝓝 (-(subadditive_neg_chanMutualInfo hN).lim)) ∧
      regMutualInfo N = -(subadditive_neg_chanMutualInfo hN).lim := by
  have h := (subadditive_neg_chanMutualInfo hN).tendsto_lim (bddBelow_neg_chanMutualInfo_div hN)
  have h' : Tendsto (fun n : ℕ ↦ chanMutualInfo (N.tensorPow n) / n) atTop
      (𝓝 (-(subadditive_neg_chanMutualInfo hN).lim)) := by
    have := h.neg
    simp only [neg_div, neg_neg] at this
    exact this
  exact ⟨h', by rw [regMutualInfo, h'.limUnder_eq]⟩

/-- **Fekete's lemma for the mutual information**: `I_max(N^{⊗n}) / n → regMutualInfo N`. -/
theorem tendsto_regMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    Tendsto (fun n : ℕ ↦ chanMutualInfo (N.tensorPow n) / n) atTop
      (𝓝 (regMutualInfo N)) := by
  rw [(regMutualInfo_eq hN).2]
  exact (regMutualInfo_eq hN).1

/-- **The limit is the supremum**: `I_max(N^{⊗n}) ≤ n · regMutualInfo N`. -/
theorem chanMutualInfo_tensorPow_le_mul [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    (n : ℕ) : chanMutualInfo (N.tensorPow n) ≤ n * regMutualInfo N := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h00 := chanMutualInfo_tensorPow_le hN 0
    have h01 := chanMutualInfo_nonneg (KrausFamily.isTP_tensorPow hN 0)
    simp only [Nat.cast_zero, zero_mul, mul_zero] at h00 ⊢
    exact h00
  · have hle := (subadditive_neg_chanMutualInfo hN).lim_le_div
      (bddBelow_neg_chanMutualInfo_div hN) hn.ne'
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [(regMutualInfo_eq hN).2]
    rw [neg_div, le_neg, div_le_iff₀ hn'] at hle
    linarith

theorem regMutualInfo_nonneg [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    0 ≤ regMutualInfo N := by
  have h := chanMutualInfo_tensorPow_le_mul hN 1
  have h1 := chanMutualInfo_nonneg (KrausFamily.isTP_tensorPow hN 1)
  simp only [Nat.cast_one, one_mul] at h
  linarith

/-- `regMutualInfo N ≤ 2 log d_out`. -/
theorem regMutualInfo_le_two_mul_log [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    regMutualInfo N ≤ 2 * Real.log (Fintype.card β) := by
  refine le_of_tendsto (tendsto_regMutualInfo hN) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [div_le_iff₀ hn']
  linarith [chanMutualInfo_tensorPow_le hN n]

end ChannelMutualInfo

/-! ### The continuity step -/

section Continuity

/-- **A state close to `Φ_M` has coherent information close to `log M`**:
`log M ≤ -S(R | B)_σ + 2 √(1 - F) log M + 3` with `F = ⟨Φ_M| σ |Φ_M⟩`. -/
theorem log_le_of_overlap {M : ℕ} [NeZero M] {σ : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ}
    (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1) :
    Real.log M ≤ -refCondEntropy σ + 2 * √(1 - maxEntangledOverlap M σ) * Real.log M + 3 := by
  set Φ := maxEntState (Fin M) with hΦdef
  have hΦ : Φ.PosSemidef := by
    rw [hΦdef, maxEntState]
    exact posSemidef_self_mul_conjTranspose _
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have htrΦ : Φ.trace = 1 := by
    rw [hΦdef, maxEntState_fin_eq_omegaProj]
    exact trace_omegaProj (Nat.pos_of_ne_zero (NeZero.ne M))
  set F := maxEntangledOverlap M σ
  have hF0 : 0 ≤ F := maxEntangledOverlap_nonneg_of_posSemidef hσ
  set e := Equiv.prodCongr (Equiv.refl (Fin M)) (Equiv.refl (Fin M)) |>.trans
    (Equiv.prodComm (Fin M) (Fin M))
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
    (reindexHom (Equiv.prodComm (Fin M) (Fin M)) σ) (reindexHom (Equiv.prodComm (Fin M) (Fin M)) Φ)
    with hTdef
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
  have hη := negMulLog_sub_negMulLog_one_add_le hT0 hT1
  have habs := (abs_le.1 hcont).2
  have h2T : 2 * T * Real.log M ≤ 2 * √(1 - F) * Real.log M := by gcongr
  linarith

end Continuity

/-! ### Entanglement-assisted codes -/

section EACodes

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Arranging `(message, R) × (T_A, T_B)` as `(message, T_A) × (T_B, R)`. -/
def eaEquiv (M K : ℕ) :
    ((Fin M × Fin M) × (Fin K × Fin K)) ≃ ((Fin M × Fin K) × (Fin K × Fin M)) where
  toFun p := ((p.1.1, p.2.1), (p.2.2, p.1.2))
  invFun q := ((q.1.1, q.2.2), (q.1.2, q.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The initial state of an entanglement-assisted code: the maximally entangled state `Φ_M` of
the message and the reference `R`, and the shared maximally entangled state `Φ_K` of `T_A` and
`T_B`; the sender holds (message, `T_A`), the rest is the reference of the encoder. -/
noncomputable def eaInput (M K : ℕ) :
    Matrix ((Fin M × Fin K) × (Fin K × Fin M)) ((Fin M × Fin K) × (Fin K × Fin M)) ℂ :=
  reindex (eaEquiv M K) (eaEquiv M K) (maxEntState (Fin M) ⊗ₖ maxEntState (Fin K))

/-- An **entanglement-assisted code** for `n` uses of `N`, of dimension `M`, with `K`-dimensional
shared entanglement: an encoder of the message and the sender's half `T_A`, and a decoder of the
channel outputs and the receiver's half `T_B`. -/
structure EACode (N : KrausFamily α β) (n M K : ℕ) where
  /-- The encoder, on the message and `T_A`. -/
  enc : KrausFamily (Fin M × Fin K) (Fin n → α)
  /-- The decoder, on the channel outputs and `T_B`. -/
  dec : KrausFamily ((Fin n → β) × Fin K) (Fin M)
  isTP_enc : enc.IsTP
  isTP_dec : dec.IsTP

namespace EACode

variable {N : KrausFamily α β} {n M K : ℕ}

/-- The state of the channel outputs, `T_B` and the reference. -/
noncomputable def output (C : EACode N n M K) :
    Matrix ((Fin n → β) × (Fin K × Fin M)) ((Fin n → β) × (Fin K × Fin M)) ℂ :=
  blockExt (N.tensorPow n).map (Fin K × Fin M) (blockExt C.enc.map (Fin K × Fin M) (eaInput M K))

/-- The decoded state `(id_R ⊗ Λ)(Φ_M)` of the message system and the reference. -/
noncomputable def decoded (C : EACode N n M K) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  blockExt C.dec.map (Fin M)
    (reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm C.output)

/-- The **fidelity** of an entanglement-assisted code: the overlap `⟨Φ_M| σ |Φ_M⟩` of the decoded
state with the maximally entangled state (the entanglement fidelity of the composite channel). -/
noncomputable def fidelity (C : EACode N n M K) : ℝ :=
  maxEntangledOverlap M C.decoded

end EACode

/-- A rate `R` (qubits per channel use) is **achievable with entanglement assistance** if for
every `ε > 0` and all large `n` there are entanglement-assisted codes for `n` uses of `N`, with
any amount of shared entanglement, of rate `log₂ M / n ≥ R - ε` and fidelity at least `1 - ε`. -/
def IsAchievableEARate (N : KrausFamily α β) (R : ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ M K : ℕ, R - ε ≤ Real.logb 2 M / n ∧
    ∃ C : EACode N n M K, 1 - ε ≤ C.fidelity

/-- The **entanglement-assisted quantum capacity** `Q_E(N)`: the supremum of the rates achievable
with entanglement assistance. -/
noncomputable def eaCapacity (N : KrausFamily α β) : ℝ :=
  sSup {R | IsAchievableEARate N R}

theorem maxEntState_posSemidef (k : Type) [Fintype k] [DecidableEq k] :
    (maxEntState k).PosSemidef := by
  rw [maxEntState]
  exact posSemidef_self_mul_conjTranspose _

theorem trace_maxEntState_fin (M : ℕ) [NeZero M] : (maxEntState (Fin M)).trace = 1 := by
  rw [maxEntState_fin_eq_omegaProj]
  exact trace_omegaProj (Nat.pos_of_ne_zero (NeZero.ne M))

theorem eaInput_posSemidef (M K : ℕ) : (eaInput M K).PosSemidef :=
  ((maxEntState_posSemidef _).kronecker (maxEntState_posSemidef _)).submatrix _

theorem trace_eaInput (M K : ℕ) [NeZero M] [NeZero K] : (eaInput M K).trace = 1 := by
  change (reindexHom (eaEquiv M K) _).trace = 1
  rw [ConditionalMovement.QuantumSSA.reindexHom_trace, trace_kronecker,
    trace_maxEntState_fin, trace_maxEntState_fin, one_mul]

/-- **The reference marginal of the initial state is maximally mixed**: the reduced state of
`T_B R` is `1 / (K M)`. -/
theorem ptrL_eaInput (M K : ℕ) [NeZero M] [NeZero K] :
    ptrL (eaInput M K) = ((K * M : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ) := by
  ext ⟨t, r⟩ ⟨t', r'⟩
  change ∑ z : Fin M × Fin K, eaInput M K (z, (t, r)) (z, (t', r')) = _
  rw [Fintype.sum_prod_type]
  have hz : ∀ x a, eaInput M K ((x, a), (t, r)) ((x, a), (t', r')) =
      maxEntState (Fin M) (x, r) (x, r') * maxEntState (Fin K) (a, t) (a, t') := by
    intro x a
    rw [show ((x, a), (t, r)) = eaEquiv M K ((x, r), (a, t)) from rfl,
      show ((x, a), (t', r')) = eaEquiv M K ((x, r'), (a, t')) from rfl, eaInput,
      reindex_apply_apply, kroneckerMap_apply]
  simp only [hz, maxEntState_apply, Fintype.card_fin, ← Finset.sum_mul_sum]
  simp only [ite_and, Finset.mem_univ, ite_true, Finset.sum_ite_eq']
  simp only [Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : r = r' <;> by_cases h2 : t = t' <;> simp [h1, h2, mul_comm]

/-- The entropy of the maximally mixed state of dimension `d` is `log d`. -/
theorem traceEntropy_maxMixed {k : Type} [Fintype k] [DecidableEq k] [Nonempty k] :
    traceEntropy (((Fintype.card k : ℕ) : ℝ)⁻¹ • (1 : Matrix k k ℂ)) =
      Real.log (Fintype.card k) := by
  rw [traceEntropy_smul_one, Real.negMulLog, Real.log_inv]
  have : (0 : ℝ) < Fintype.card k := Nat.cast_pos.mpr Fintype.card_pos
  field_simp

namespace EACode

variable {N : KrausFamily α β} {n M K : ℕ}

theorem output_state (C : EACode N n M K) (hN : N.IsTP) [NeZero M] [NeZero K] :
    C.output.PosSemidef ∧ C.output.trace = 1 := by
  obtain ⟨h1, h11⟩ := blockExt_state C.isTP_enc (eaInput_posSemidef M K) (trace_eaInput M K)
  exact blockExt_state (KrausFamily.isTP_tensorPow hN n) h1 h11

/-- The reference marginal of the output is still `1 / (K M)`. -/
theorem ptrL_output (C : EACode N n M K) (hN : N.IsTP) [NeZero M] [NeZero K] :
    ptrL C.output = ((K * M : ℕ) : ℝ)⁻¹ •
      (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ) := by
  rw [output, ptrL_blockExt_of_isTP (KrausFamily.isTP_tensorPow hN n),
    ptrL_blockExt_of_isTP C.isTP_enc, ptrL_eaInput]

/-- **The converse for one entanglement-assisted code**:
`2 log M ≤ I(T_B R; B)_ω + 2 √(1 - F) log M + 3`, where `ω` is the state of the channel
outputs, of the receiver's half `T_B` of the shared entanglement and of the reference. -/
theorem two_mul_log_le_refMutualInfo [Nonempty α] (C : EACode N n M K) (hN : N.IsTP)
    [NeZero M] [NeZero K] :
    2 * Real.log M ≤ refMutualInfo C.output + 2 * √(1 - C.fidelity) * Real.log M + 3 := by
  have : Nonempty β := hN.nonempty_target
  obtain ⟨hω, hω1⟩ := C.output_state hN
  set ω' := reindex (Equiv.prodAssoc (Fin n → β) (Fin K) (Fin M)).symm
    (Equiv.prodAssoc (Fin n → β) (Fin K) (Fin M)).symm C.output with hω'def
  have hω' : ω'.PosSemidef := hω.submatrix _
  have hω'1 : ω'.trace = 1 := by
    change (reindexHom _ C.output).trace = 1
    rw [ConditionalMovement.QuantumSSA.reindexHom_trace, hω1]
  obtain ⟨hσ, hσ1⟩ := blockExt_state C.isTP_dec hω' hω'1
  -- the continuity step and data processing for the decoder
  have h1 := log_le_of_overlap (σ := C.decoded) hσ hσ1
  have h2 : refCondEntropy ω' ≤ refCondEntropy C.decoded :=
    refCondEntropy_le_blockExt C.isTP_dec hω'
  -- the entropies of the marginals
  have hBT := ConditionalMovement.QuantumSSA.ptrR_posSemidef hω'
  have hBT1 : (ptrR ω').trace = 1 := by rw [trace_ptrR, hω'1]
  have hsub := ConditionalMovement.QuantumSSA.entropy_subadditive hBT
  rw [hBT1, Complex.one_re, Real.negMulLog_one, add_zero] at hsub
  have hB : ptrR (ptrR ω') = ptrR C.output := by
    ext b b'
    change ∑ t, ∑ r, C.output (b, (t, r)) (b', (t, r)) = ∑ z, C.output (b, z) (b', z)
    rw [Fintype.sum_prod_type]
  have hT : ptrL (ptrR ω') = ((K : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin K) (Fin K) ℂ) := by
    ext t t'
    change ∑ b, ∑ r, C.output (b, (t, r)) (b, (t', r)) = _
    rw [Finset.sum_comm]
    have : ∀ r : Fin M, ∑ b, C.output (b, (t, r)) (b, (t', r)) =
        (((K * M : ℕ) : ℝ)⁻¹ • (1 : Matrix (Fin K × Fin M) (Fin K × Fin M) ℂ)) (t, r) (t', r) :=
      fun r ↦ by rw [← C.ptrL_output hN]; rfl
    simp only [this, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.real_smul]
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hK : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
    split_ifs
    · push_cast
      field_simp
    · simp
  have hTR : traceEntropy (ptrL C.output) = Real.log K + Real.log M := by
    rw [C.ptrL_output hN]
    have := traceEntropy_maxMixed (k := Fin K × Fin M)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    rw [this, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne K))
      (Nat.cast_ne_zero.mpr (NeZero.ne M))]
  have hTent : traceEntropy (ptrL (ptrR ω')) = Real.log K := by
    rw [hT]
    have := traceEntropy_maxMixed (k := Fin K)
    rwa [Fintype.card_fin] at this
  have hS : traceEntropy ω' = traceEntropy C.output :=
    traceEntropy_reindex _ hω.isHermitian
  rw [hB, hTent] at hsub
  have h3 : -refCondEntropy ω' ≤ refMutualInfo C.output - Real.log M := by
    rw [refCondEntropy, hS, refMutualInfo, hTR]
    linarith
  rw [fidelity]
  linarith

/-- **The converse for one code, in terms of `I_max`**:
`2 log M ≤ I_max(N^{⊗n}) + 2 √(1 - F) log M + 3`. -/
theorem two_mul_log_le [Nonempty α] (C : EACode N n M K) (hN : N.IsTP) [NeZero M] [NeZero K] :
    2 * Real.log M ≤ chanMutualInfo (N.tensorPow n) + 2 * √(1 - C.fidelity) * Real.log M + 3 := by
  have h := C.two_mul_log_le_refMutualInfo hN
  obtain ⟨h1, h11⟩ := blockExt_state C.isTP_enc (eaInput_posSemidef M K) (trace_eaInput M K)
  have h2 := refMutualInfo_le_chanMutualInfo (KrausFamily.isTP_tensorPow hN n) h1 h11
  rw [← output] at h2
  linarith

end EACode

omit [DecidableEq α] in
/-- With `K = 0` there is no shared state (`Fin 0 × Fin 0` is empty) and the decoded state is
zero, so such a code has fidelity zero; the converse treats this degenerate case separately. -/
theorem EACode.fidelity_eq_zero_of_K_eq_zero {N : KrausFamily α β} {n M : ℕ}
    (C : EACode N n M 0) : C.fidelity = 0 := by
  have h : C.decoded = 0 := by
    ext p q
    simp only [EACode.decoded, IndependentNoise.blockExt_apply, Matrix.zero_apply]
    have hz : blk (reindex (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm C.output)
        p.2 q.2 = 0 := by
      ext a b
      exact (Fin.elim0 a.2)
    rw [hz, map_zero, Matrix.zero_apply]
  rw [EACode.fidelity, h, maxEntangledOverlap_def, Matrix.mul_zero, trace_zero, Complex.zero_re]

/-- **The regularized converse for entanglement-assisted codes**: every rate achievable with
entanglement assistance is at most `regMutualInfo N / (2 log 2)`, half the regularized channel
mutual information in bits. -/
theorem IsAchievableEARate.le_regMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP)
    {R : ℝ} (hR : IsAchievableEARate N R) : R ≤ regMutualInfo N / (2 * Real.log 2) := by
  have hL := regMutualInfo_nonneg hN
  rw [show regMutualInfo N / (2 * Real.log 2) = (regMutualInfo N / 2) / Real.log 2 by ring]
  refine le_div_log_two_of_code_bound (by linarith) fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := hR (min ε (1 / 2)) (lt_min hε (by norm_num))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨M, K, hrate, C, hF⟩ := hn₀ n hn
  refine ⟨M, hrate.trans' (by linarith [min_le_left ε (1 / 2)]), C.fidelity,
    hF.trans' (by linarith [min_le_left ε (1 / 2)]), fun hM ↦ ?_⟩
  have : NeZero M := ⟨hM.ne'⟩
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    rw [C.fidelity_eq_zero_of_K_eq_zero] at hF
    have := min_le_right ε (1 / 2)
    linarith
  · have : NeZero K := ⟨hK.ne'⟩
    have h1 := C.two_mul_log_le hN
    have h2 := chanMutualInfo_tensorPow_le_mul hN n
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
    have hs : 0 ≤ √(1 - C.fidelity) := Real.sqrt_nonneg _
    nlinarith

/-- **The entanglement-assisted capacity is at most half the regularized mutual information**:
`Q_E(N) ≤ lim_n I_max(N^{⊗n}) / (2 n log 2)`. -/
theorem eaCapacity_le_regMutualInfo [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    eaCapacity N ≤ regMutualInfo N / (2 * Real.log 2) :=
  Real.sSup_le (fun _ hR ↦ hR.le_regMutualInfo hN)
    (div_nonneg (regMutualInfo_nonneg hN) (by positivity))

/-- **`Q_E(N) ≤ log₂ d_out`**: entanglement assistance at most doubles the trivial bound on the
number of qubits per channel use in the sense that `Q_E ≤ (2 log d_out) / (2 log 2)`. -/
theorem eaCapacity_le_log [Nonempty α] {N : KrausFamily α β} (hN : N.IsTP) :
    eaCapacity N ≤ Real.logb 2 (Fintype.card β) := by
  refine (eaCapacity_le_regMutualInfo hN).trans ?_
  have h := regMutualInfo_le_two_mul_log hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_div_iff₀ (by positivity) hlog2]
  nlinarith

end EACodes

end Capacity
