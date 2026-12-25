/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianOverhead
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Non-Markovian error models, time-ordered exponentials and Lemma 15.6 in the limit

`FTQCLean.FT.Assumptions.NonMarkovian` proves Lemma 15.6 at a fixed fine time step, for given
interaction factors. This file adds the error model of Definition 15.2, the time-ordered
exponential and the Lie-Trotter formula (15.43), the passage to the limit `Δ → 0` in Lemma 15.6,
and the purified coherent error model of eqs. (15.33)-(15.38).

1. **Definition 15.2** (`NonMarkovianModel.Model`): `H = H_S + H_B + ∑_T H_T` on the computer
   qubits `Q` and a finite-dimensional bath `B`, with `H_S` a system operator, `H_B` a bath operator
   and `H_T` acting on the qubits of `T` and the bath (`ActsOn`), all possibly time-dependent;
   `t`-locality (`Model.IsLocal`), the noise strength (`Model.strengthAt`) and the restriction of
   multi-qubit terms to gate locations (`Model.IsGateLocal`) for the 2- and 3-local extensions.
2. **Time-ordered exponentials** (eq. (15.43)): in a Banach algebra, the Riemann products
   `∏_{j<N} e^{-i (T/N) H(jT/N)}` (later factors to the left) of a continuous generator form a
   Cauchy sequence (`cauchySeq_riemann`, from the refinement estimate
   `norm_riemann_sub_riemann_mul_le`); their limit is `timeOrderedExp H T`, equal to `e^{-iTh}`
   for a constant generator.
3. **The Lie-Trotter formula** (eq. (15.43)): `‖e^x e^y - e^{x+y}‖ ≤ (‖x‖+‖y‖)² e^{‖x‖+‖y‖}`, and
   for continuous terms `h_i` the split products `∏_j ∏_i e^{-iΔ h_i(jΔ)}` converge to
   `timeOrderedExp (∑ h_i)` (`tendsto_splitRiemann`).
4. **Lemma 15.6 in the limit**: in a finite-dimensional C⋆-algebra, the fine-grained evolution
   with `K` steps per unit time is the split Riemann product (`fineEvolution_apply`), its fault-path
   operators `W_{Ω,1/K}` are locally bounded with the rates `m_L η e^{η/K}`
   (`isLocallyBounded_fineW`), and a subsequence converges to operators `W_Ω` with
   `∑_Ω W_Ω = 𝒯 exp (-i ∫ H)` that are locally bounded with the rates `m_L η`
   (`exists_faultPathExpansion`; for a model of Definition 15.2,
   `Model.exists_faultPathExpansion`).
5. **Purified coherent errors** (eqs. (15.33)-(15.38)): `‖V U† - I‖ ≤ ‖V - U‖` for a unitary `U`,
   the faulty (non-identity Pauli) part of a near-identity operator has norm at most `3 ‖M - I‖`,
   and the Pauli fault-path operators of a circuit of purified noisy locations are locally bounded
   with the rate `3 ε` (`isLocallyBounded_purified`).

## Remarks on the book

* The book takes `W_Ω = lim_{Δ→0} W_{Ω,Δ}` without showing that the limit exists. Here the limit
  is taken along a subsequence, which exists by compactness of the bounded family
  `(W_{Ω,Δ})_Ω` in finite dimension; this suffices for eqs. (15.39) and (15.42).
* The noise strength bounds every term `H_T`; for a `1`-local model the rate of a location is
  `m_L η` with `m_L` its number of (time step, qubit) pairs, which is the `m p` of eq. (15.40).

Not formalized: infinite-dimensional baths, discontinuous Hamiltonians (the book's parenthetical
remark after eq. (15.43)), and the identification of the limit operators `W_Ω` with the ideal
evolution outside `Ω` (stated for each `W_{Ω,Δ}` in `FTQCLean.FT.Assumptions.NonMarkovian`).

The purifications within `ε` of eq. (15.33) are a hypothesis of `isLocallyBounded_purified`. Their
existence is `StinespringContinuity.exists_unitary_purification_close`, and
`StinespringContinuity.exists_isLocallyBounded_purified` starts from the diamond distances.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Definition 15.2, Lemma 15.6, eqs.
(15.39)-(15.58)).

## Main definitions

* `NonMarkovianModel.Model`: Definition 15.2.
* `NonMarkovianModel.tprod`, `NonMarkovianModel.riemann`, `NonMarkovianModel.timeOrderedExp`,
  `NonMarkovianModel.splitRiemann`: time-ordered products and exponentials.
* `NonMarkovianModel.fineEvolution`, `NonMarkovianModel.fineW`: the fine-grained evolution and
  its fault-path operators.
* `NonMarkovianModel.idealPart`, `NonMarkovianModel.faultPart`: the Pauli split of eq. (15.35).

## Main statements

* `NonMarkovianModel.commute_of_isSystemOp_of_isBathOp`,
  `NonMarkovianModel.Model.HSB_eq_sum_singleton`.
* `NonMarkovianModel.cauchySeq_riemann`, `NonMarkovianModel.tendsto_riemann`,
  `NonMarkovianModel.timeOrderedExp_const`.
* `NonMarkovianModel.norm_exp_mul_exp_sub_le`, `NonMarkovianModel.norm_prod_exp_sub_exp_sum_le`,
  `NonMarkovianModel.tendsto_splitRiemann`: the Lie-Trotter formula.
* `NonMarkovianModel.exists_faultPathExpansion`,
  `NonMarkovianModel.Model.exists_faultPathExpansion`: Lemma 15.6 in the limit.
* `NonMarkovianModel.isLocallyBounded_split`, `NonMarkovianModel.norm_faultPart_le`,
  `NonMarkovianModel.norm_mul_conjTranspose_sub_one_le`,
  `NonMarkovianModel.isLocallyBounded_purified`: eqs. (15.33)-(15.38).
-/

open Finset Matrix
open scoped Kronecker Matrix.Norms.L2Operator

namespace NonMarkovianModel

/-! ## Part 1: Definition 15.2 -/

section Model

variable (Q B : Type*) [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]

/-- The basis of the computer and its bath: a computational basis state of the qubits `Q` and a
basis state of the bath `B`. -/
abbrev Idx : Type _ := (Q → ZMod 2) × B

variable {Q B}

/-- An operator acting on the computer only: `K ⊗ I_bath`. -/
def IsSystemOp (M : Matrix (Idx Q B) (Idx Q B) ℂ) : Prop :=
  ∃ K : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ, M = K ⊗ₖ (1 : Matrix B B ℂ)

/-- An operator acting on the bath only: `I_computer ⊗ K`. -/
def IsBathOp (M : Matrix (Idx Q B) (Idx Q B) ℂ) : Prop :=
  ∃ K : Matrix B B ℂ, M = (1 : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) ⊗ₖ K

/-- An operator acting on the qubits of `T` and on the bath only: its matrix elements vanish
unless input and output agree on the qubits outside `T`, and otherwise depend only on the qubits
of `T` and on the bath. -/
def ActsOn (T : Finset Q) (M : Matrix (Idx Q B) (Idx Q B) ℂ) : Prop :=
  ∃ K : Matrix ((T → ZMod 2) × B) ((T → ZMod 2) × B) ℂ, ∀ x b y b',
    M (x, b) (y, b') =
      if ∀ q ∉ T, x q = y q then K (fun q => x q.val, b) (fun q => y q.val, b') else 0

/-- **Definition 15.2: a non-Markovian error model** `H = H_S + H_B + H_SB`, all terms possibly
time-dependent. `HS` acts on the computer only and implements the ideal gates (measurements and
classical processing are done coherently), `HB` acts on the bath only and may have arbitrary
internal dynamics (the bath is a finite-dimensional quantum system here), and the system-bath
Hamiltonian `H_SB = ∑_T H_T` is a sum of terms `H_T` acting on a nonempty set `T` of computer
qubits and the bath. -/
structure Model (Q B : Type*) [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] where
  /-- The system Hamiltonian. -/
  HS : ℝ → Matrix (Idx Q B) (Idx Q B) ℂ
  /-- The bath Hamiltonian. -/
  HB : ℝ → Matrix (Idx Q B) (Idx Q B) ℂ
  /-- The terms of the system-bath Hamiltonian, indexed by sets of computer qubits. -/
  HT : Finset Q → ℝ → Matrix (Idx Q B) (Idx Q B) ℂ
  isHermitian_HS : ∀ s, (HS s).IsHermitian
  isHermitian_HB : ∀ s, (HB s).IsHermitian
  isHermitian_HT : ∀ T s, (HT T s).IsHermitian
  isSystemOp_HS : ∀ s, IsSystemOp (HS s)
  isBathOp_HB : ∀ s, IsBathOp (HB s)
  actsOn_HT : ∀ T s, ActsOn T (HT T s)
  /-- A term acting on no computer qubit belongs to the bath Hamiltonian. -/
  HT_empty : ∀ s, HT ∅ s = 0

namespace Model

variable (M : Model Q B)

/-- The system-bath Hamiltonian `H_SB = ∑_T H_T`. -/
def HSB (s : ℝ) : Matrix (Idx Q B) (Idx Q B) ℂ := ∑ T, M.HT T s

/-- The total Hamiltonian `H = H_S + H_B + H_SB`. -/
def H (s : ℝ) : Matrix (Idx Q B) (Idx Q B) ℂ := M.HS s + M.HB s + M.HSB s

/-- The model is `t`-local: `H_SB` has no term acting on more than `t` computer qubits. -/
def IsLocal (t : ℕ) : Prop := ∀ T s, t < #T → M.HT T s = 0

/-- The noise strength at time `s`, `max_T ‖H_T(s)‖`. -/
noncomputable def strengthAt (s : ℝ) : ℝ :=
  (univ : Finset (Finset Q)).sup' univ_nonempty fun T => ‖M.HT T s‖

/-- The 2- and 3-local extensions of Definition 15.2: the terms acting on two or more computer
qubits act only within the gate locations `gates s` active at time `s`. -/
def IsGateLocal (gates : ℝ → Finset (Finset Q)) : Prop :=
  ∀ T s, 2 ≤ #T → M.HT T s ≠ 0 → ∃ g ∈ gates s, T ⊆ g

theorem norm_HT_le_strengthAt (T : Finset Q) (s : ℝ) : ‖M.HT T s‖ ≤ M.strengthAt s :=
  le_sup' (fun T => ‖M.HT T s‖) (mem_univ T)

theorem isHermitian_HSB (s : ℝ) : (M.HSB s).IsHermitian := by
  unfold HSB IsHermitian
  rw [conjTranspose_sum]
  exact sum_congr rfl fun T _ => M.isHermitian_HT T s

theorem isHermitian_H (s : ℝ) : (M.H s).IsHermitian :=
  ((M.isHermitian_HS s).add (M.isHermitian_HB s)).add (M.isHermitian_HSB s)

/-- A `1`-local model has `H_SB = ∑_q H_{{q}}`: one term per computer qubit. -/
theorem HSB_eq_sum_singleton {M : Model Q B} (hM : M.IsLocal 1) (s : ℝ) :
    M.HSB s = ∑ q, M.HT {q} s := by
  unfold HSB
  rw [← sum_subset (subset_univ (powersetCard 1 (univ : Finset Q))) fun T _ hT => ?_,
    powersetCard_one, sum_map]
  · rfl
  · rcases Nat.lt_or_ge 1 #T with h | h
    · exact hM T s h
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
      · rw [card_eq_zero.mp h0, M.HT_empty]
      · exact absurd (mem_powersetCard.mpr ⟨subset_univ T, h1⟩) hT

end Model

/-- System and bath operators commute: this is why the system evolution of a location without
insertions of `H_SB` is its ideal unitary (Gottesman, eq. (15.55)). -/
theorem commute_of_isSystemOp_of_isBathOp {M M' : Matrix (Idx Q B) (Idx Q B) ℂ}
    (hM : IsSystemOp M) (hM' : IsBathOp M') : Commute M M' := by
  obtain ⟨K, rfl⟩ := hM
  obtain ⟨K', rfl⟩ := hM'
  change (K ⊗ₖ 1) * (1 ⊗ₖ K') = (1 ⊗ₖ K') * (K ⊗ₖ 1)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one]

end Model


/-! ## Part 2: time-ordered exponentials -/

section TimeOrdered

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- The time-ordered product `f (N - 1) ⋯ f 1 f 0`: later factors to the left. -/
def tprod (f : ℕ → A) : ℕ → A
  | 0 => 1
  | N + 1 => f N * tprod f N

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
@[simp] theorem tprod_zero (f : ℕ → A) : tprod f 0 = 1 := rfl

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
theorem tprod_succ (f : ℕ → A) (N : ℕ) : tprod f (N + 1) = f N * tprod f N := rfl

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
theorem tprod_add (f : ℕ → A) (a b : ℕ) :
    tprod f (a + b) = tprod (fun k => f (a + k)) b * tprod f a := by
  induction b with
  | zero => simp
  | succ b ih => rw [← add_assoc, tprod_succ, ih, tprod_succ, mul_assoc]

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
/-- Grouping a time-ordered product into blocks of `M` consecutive factors. -/
theorem tprod_mul (f : ℕ → A) (N M : ℕ) :
    tprod f (N * M) = tprod (fun j => tprod (fun k => f (j * M + k)) M) N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, tprod_add, ih, tprod_succ]

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
theorem tprod_const (a : A) (N : ℕ) : tprod (fun _ => a) N = a ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [tprod_succ, ih, pow_succ']

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
theorem tprod_congr {f g : ℕ → A} {N : ℕ} (h : ∀ k < N, f k = g k) : tprod f N = tprod g N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [tprod_succ, tprod_succ, h N (by omega), ih fun k hk => h k (by omega)]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
theorem norm_tprod_le {f : ℕ → A} {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ k < N, ‖f k‖ ≤ r) :
    ‖tprod f N‖ ≤ r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [tprod_succ, pow_succ']
    exact (norm_mul_le _ _).trans
      (mul_le_mul (h N (by omega)) (ih fun k hk => h k (by omega)) (norm_nonneg _) hr)

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- **Telescoping** for time-ordered products of factors of norm at most `r ≥ 1`. -/
theorem norm_tprod_sub_le {f g : ℕ → A} {N : ℕ} {r : ℝ} (hr : 1 ≤ r) (hf : ∀ k < N, ‖f k‖ ≤ r)
    (hg : ∀ k < N, ‖g k‖ ≤ r) :
    ‖tprod f N - tprod g N‖ ≤ (∑ k ∈ range N, ‖f k - g k‖) * r ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hr0 : 0 ≤ r := by linarith
    have ih' := ih (fun k hk => hf k (by omega)) (fun k hk => hg k (by omega))
    have hgN := norm_tprod_le hr0 fun k (hk : k < N) => hg k (by omega)
    rw [tprod_succ, tprod_succ, sum_range_succ]
    have hsplit : f N * tprod f N - g N * tprod g N =
        f N * (tprod f N - tprod g N) + (f N - g N) * tprod g N := by noncomm_ring
    rw [hsplit]
    have hS : 0 ≤ ∑ k ∈ range N, ‖f k - g k‖ := sum_nonneg fun _ _ => norm_nonneg _
    have hrN : 0 ≤ r ^ N := pow_nonneg hr0 N
    have hd : ‖f N - g N‖ * r ^ N ≤ ‖f N - g N‖ * (r * r ^ N) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hrN hr) (norm_nonneg _)
    calc ‖f N * (tprod f N - tprod g N) + (f N - g N) * tprod g N‖
        ≤ ‖f N‖ * ‖tprod f N - tprod g N‖ + ‖f N - g N‖ * ‖tprod g N‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ r * ((∑ k ∈ range N, ‖f k - g k‖) * r ^ N) + ‖f N - g N‖ * r ^ N := by
          gcongr
          exact hf N (by omega)
      _ ≤ (∑ k ∈ range N, ‖f k - g k‖ + ‖f N - g N‖) * r ^ (N + 1) := by
          rw [pow_succ']
          nlinarith

/-- One step `e^{-i Δ h}` of the evolution generated by `h` during the time `Δ`. -/
noncomputable def stepExp (h : A) (Δ : ℝ) : A :=
  NormedSpace.exp ((-(Δ : ℂ) * Complex.I) • h)

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_smul_step (h : A) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖(-(Δ : ℂ) * Complex.I) • h‖ = Δ * ‖h‖ := by
  rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hΔ]

theorem norm_stepExp_le (h : A) {Δ : ℝ} (hΔ : 0 ≤ Δ) : ‖stepExp h Δ‖ ≤ Real.exp (Δ * ‖h‖) := by
  unfold stepExp
  rw [← norm_smul_step h hΔ]
  exact NonMarkovianOverhead.norm_exp_le' _

theorem norm_stepExp_le_of_le (h : A) {Δ η : ℝ} (hΔ : 0 ≤ Δ) (hh : ‖h‖ ≤ η) :
    ‖stepExp h Δ‖ ≤ Real.exp (Δ * η) :=
  (norm_stepExp_le h hΔ).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hΔ))

theorem norm_stepExp_sub_one_le (h : A) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ‖stepExp h Δ - 1‖ ≤ Δ * ‖h‖ * Real.exp (Δ * ‖h‖) := by
  unfold stepExp
  refine (FaultPathExpansion.norm_exp_sub_one_le _).trans ?_
  rw [norm_smul_step h hΔ]
  exact FaultPathExpansion.exp_sub_one_le_mul_exp

omit [NormOneClass A] in
/-- Nearby generators give nearby steps: `‖e^{-iΔh} - e^{-iΔh'}‖ ≤ Δ ‖h - h'‖ + (Δ η)² e^{Δ η}`. -/
theorem norm_stepExp_sub_le (h h' : A) {Δ η : ℝ} (hΔ : 0 ≤ Δ) (hh : ‖h‖ ≤ η) (hh' : ‖h'‖ ≤ η) :
    ‖stepExp h Δ - stepExp h' Δ‖ ≤ Δ * ‖h - h'‖ + (Δ * η) ^ 2 * Real.exp (Δ * η) := by
  set c : ℂ := -(Δ : ℂ) * Complex.I
  have hrem : ∀ k : A, ‖k‖ ≤ η →
      ‖NormedSpace.exp (c • k) - 1 - c • k‖ ≤ (Δ * η) ^ 2 / 2 * Real.exp (Δ * η) := by
    intro k hk
    refine (NonMarkovianOverhead.norm_exp_sub_one_sub_le _).trans ?_
    rw [norm_smul_step k hΔ]
    have h1 : Δ * ‖k‖ ≤ Δ * η := mul_le_mul_of_nonneg_left hk hΔ
    have h0 : 0 ≤ Δ * ‖k‖ := mul_nonneg hΔ (norm_nonneg _)
    gcongr
  have hsplit : stepExp h Δ - stepExp h' Δ =
      (NormedSpace.exp (c • h) - 1 - c • h) - (NormedSpace.exp (c • h') - 1 - c • h') +
        c • (h - h') := by
    simp only [stepExp, c, smul_sub]
    abel
  rw [hsplit]
  calc ‖(NormedSpace.exp (c • h) - 1 - c • h) - (NormedSpace.exp (c • h') - 1 - c • h') +
        c • (h - h')‖
      ≤ ‖NormedSpace.exp (c • h) - 1 - c • h‖ + ‖NormedSpace.exp (c • h') - 1 - c • h'‖ +
          ‖c • (h - h')‖ := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ (Δ * η) ^ 2 / 2 * Real.exp (Δ * η) + (Δ * η) ^ 2 / 2 * Real.exp (Δ * η) +
          Δ * ‖h - h'‖ := by
        rw [norm_smul_step _ hΔ]
        gcongr
        · exact hrem h hh
        · exact hrem h' hh'
    _ = Δ * ‖h - h'‖ + (Δ * η) ^ 2 * Real.exp (Δ * η) := by ring

omit [NormOneClass A] in
/-- `e^{-i M Δ h} = (e^{-i Δ h}) ^ M`. -/
theorem stepExp_mul_eq_pow (h : A) (Δ : ℝ) (M : ℕ) : stepExp h (M * Δ) = stepExp h Δ ^ M := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  unfold stepExp
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 2
  push_cast
  ring

/-- The Riemann product of a time-dependent generator `H` over `[0, T]` with `N` steps: the
time-ordered product of `e^{-i (T/N) H (j T/N)}`, `j < N` (eq. (15.43)). -/
noncomputable def riemann (H : ℝ → A) (T : ℝ) (N : ℕ) : A :=
  tprod (fun j => stepExp (H (j * (T / N))) (T / N)) N

/-- **Refining a Riemann product** (the estimate behind the time-ordered exponential, eq. (15.43)):
if `‖H‖ ≤ η` on `[0, T]` and `H` varies by at most `ε` over intervals of length `T / N`, the
products with `N` and with `N M` steps differ by at most
`T (ε + (T / N) η² e^{T η}) e^{2 T η}`. -/
theorem norm_riemann_sub_riemann_mul_le {H : ℝ → A} {T η ε : ℝ} (hT : 0 ≤ T)
    (hη : ∀ s ∈ Set.Icc 0 T, ‖H s‖ ≤ η) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (hω : ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, |s - s'| ≤ T / N → ‖H s - H s'‖ ≤ ε) :
    ‖riemann H T N - riemann H T (N * M)‖ ≤
      T * (ε + T / N * η ^ 2 * Real.exp (T * η)) * Real.exp (2 * (T * η)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 ⟨le_rfl, hT⟩)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hω 0 ⟨le_rfl, hT⟩ 0 ⟨le_rfl, hT⟩
    (by rw [sub_self, abs_zero]; positivity))
  set Δ : ℝ := T / N with hΔ
  set δ : ℝ := T / (N * M) with hδ
  have hΔ0 : 0 ≤ Δ := div_nonneg hT hN0.le
  have hδ0 : 0 ≤ δ := div_nonneg hT (by positivity)
  have hMδ : (M : ℝ) * δ = Δ := by rw [hδ, hΔ]; field_simp
  have hNΔ : (N : ℝ) * Δ = T := by rw [hΔ]; field_simp
  have hNMδ : (N : ℝ) * M * δ = T := by rw [hδ]; field_simp
  have hΔT : Δ ≤ T := by rw [hΔ]; exact div_le_self hT hNr
  have hδΔ : δ ≤ Δ := by rw [← hMδ]; exact le_mul_of_one_le_left hδ0 hMr
  set g : ℕ → A := fun j => stepExp (H (j * Δ)) Δ with hg
  set f : ℕ → A := fun i => stepExp (H (i * δ)) δ with hf
  have hPN : riemann H T N = tprod g N := rfl
  have hPNM : riemann H T (N * M) = tprod (fun j => tprod (fun k => f (j * M + k)) M) N := by
    rw [← tprod_mul]
    simp only [riemann, hf, hδ, Nat.cast_mul]
  have hmem : ∀ i : ℕ, i ≤ N * M → (i : ℝ) * δ ∈ Set.Icc 0 T := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    have : (i : ℝ) ≤ N * M := by exact_mod_cast hi
    calc (i : ℝ) * δ ≤ (N * M) * δ := mul_le_mul_of_nonneg_right this hδ0
      _ = T := hNMδ
  have hmemg : ∀ j : ℕ, j ≤ N → (j : ℝ) * Δ ∈ Set.Icc 0 T := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    have : (j : ℝ) ≤ N := by exact_mod_cast hj
    calc (j : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right this hΔ0
      _ = T := hNΔ
  have hidx : ∀ j < N, ∀ k < M, j * M + k ≤ N * M := fun j hj k hk => by nlinarith
  have hgj : ∀ j, g j = tprod (fun _ => stepExp (H (j * Δ)) δ) M := by
    intro j
    rw [tprod_const, ← stepExp_mul_eq_pow, hMδ]
  set R : ℝ := Real.exp (Δ * η) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hRpow : Real.exp (δ * η) ^ M = R := by
    rw [← Real.exp_natCast_mul, hR, ← hMδ]
    ring_nf
  have hgnorm : ∀ j < N, ‖g j‖ ≤ R := fun j hj =>
    norm_stepExp_le_of_le _ hΔ0 (hη _ (hmemg j hj.le))
  have hblock : ∀ j < N, ‖tprod (fun k => f (j * M + k)) M‖ ≤ R := by
    intro j hj
    rw [← hRpow]
    exact norm_tprod_le (Real.exp_pos _).le fun k hk =>
      norm_stepExp_le_of_le _ hδ0 (hη _ (hmem _ (hidx j hj k hk)))
  have hdiff : ∀ j < N, ‖g j - tprod (fun k => f (j * M + k)) M‖ ≤
      (Δ * ε + Δ * δ * η ^ 2 * Real.exp (δ * η)) * R := by
    intro j hj
    rw [hgj j]
    refine (norm_tprod_sub_le (Real.one_le_exp (by positivity))
      (fun k _ => norm_stepExp_le_of_le _ hδ0 (hη _ (hmemg j hj.le)))
      (fun k hk => norm_stepExp_le_of_le _ hδ0 (hη _ (hmem _ (hidx j hj k hk))))).trans ?_
    have hterm : ∀ k ∈ range M, ‖stepExp (H (j * Δ)) δ - f (j * M + k)‖ ≤
        δ * ε + (δ * η) ^ 2 * Real.exp (δ * η) := by
      intro k hk
      rw [mem_range] at hk
      have hmk := hmem _ (hidx j hj k hk)
      refine (norm_stepExp_sub_le _ _ hδ0 (hη _ (hmemg j hj.le)) (hη _ hmk)).trans ?_
      have hd : ‖H (j * Δ) - H (↑(j * M + k) * δ)‖ ≤ ε := by
        refine hω _ (hmemg j hj.le) _ hmk ?_
        have he : (↑(j * M + k) : ℝ) * δ = j * Δ + k * δ := by
          push_cast
          rw [← hMδ]
          ring
        rw [he, show (j : ℝ) * Δ - (j * Δ + k * δ) = -(k * δ) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
        have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk.le
        calc (k : ℝ) * δ ≤ M * δ := mul_le_mul_of_nonneg_right hk' hδ0
          _ = T / N := hMδ
      have := mul_le_mul_of_nonneg_left hd hδ0
      linarith
    calc (∑ k ∈ range M, ‖stepExp (H (j * Δ)) δ - f (j * M + k)‖) * Real.exp (δ * η) ^ M
        ≤ (∑ _k ∈ range M, (δ * ε + (δ * η) ^ 2 * Real.exp (δ * η))) *
            Real.exp (δ * η) ^ M := by
          gcongr with k hk
          exact hterm k hk
      _ = (Δ * ε + Δ * δ * η ^ 2 * Real.exp (δ * η)) * R := by
          rw [sum_const, card_range, nsmul_eq_mul, hRpow, ← hMδ]
          ring
  rw [hPN, hPNM]
  refine (norm_tprod_sub_le hR1 hgnorm hblock).trans ?_
  have h1 : R * R ^ N ≤ Real.exp (2 * (T * η)) := by
    rw [hR, ← Real.exp_natCast_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (N : ℝ) * (Δ * η) = T * η := by rw [← hNΔ]; ring
    nlinarith [mul_le_mul_of_nonneg_right hΔT hη0]
  have h2 : ε + δ * η ^ 2 * Real.exp (δ * η) ≤ ε + T / N * η ^ 2 * Real.exp (T * η) := by
    have h3 : Real.exp (δ * η) ≤ Real.exp (T * η) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hδΔ.trans hΔT) hη0)
    gcongr
  calc (∑ j ∈ range N, ‖g j - tprod (fun k => f (j * M + k)) M‖) * R ^ N
      ≤ (∑ _j ∈ range N, (Δ * ε + Δ * δ * η ^ 2 * Real.exp (δ * η)) * R) * R ^ N := by
        gcongr with j hj
        exact hdiff j (mem_range.mp hj)
    _ = T * (ε + δ * η ^ 2 * Real.exp (δ * η)) * (R * R ^ N) := by
        rw [sum_const, card_range, nsmul_eq_mul, ← hNΔ]
        ring
    _ ≤ T * (ε + T / N * η ^ 2 * Real.exp (T * η)) * Real.exp (2 * (T * η)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 hT) h1 (by positivity) (by positivity)

/-- **The Riemann products of a continuous generator form a Cauchy sequence**, so the
time-ordered exponential exists (eq. (15.43)). -/
theorem cauchySeq_riemann {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (hH : ContinuousOn H (Set.Icc 0 T)) :
    CauchySeq (riemann H T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  set η := max C 0 with hηdef
  have hη : ∀ s ∈ Set.Icc 0 T, ‖H s‖ ≤ η := fun s hs => (hC s hs).trans (le_max_left _ _)
  have hη0 : 0 ≤ η := le_max_right _ _
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hH
  rw [Metric.cauchySeq_iff]
  intro ε₀ hε₀
  set K := Real.exp (2 * (T * η)) with hKdef
  have hK : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := ε₀ / (4 * (T + 1) * K) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ + 4 * T * T * η ^ 2 * Real.exp (T * η) * K / ε₀)
  have hA0 : 0 ≤ T / δ := div_nonneg hT hδ.le
  have hB0 : 0 ≤ 4 * T * T * η ^ 2 * Real.exp (T * η) * K / ε₀ := by positivity
  have key : ∀ N, N₀ + 1 ≤ N → ∀ M, 1 ≤ M →
      ‖riemann H T N - riemann H T (N * M)‖ < ε₀ / 2 := by
    intro N hN M hM
    have hNr : (N₀ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
    have hN₀' : (N₀ : ℝ) < N := by linarith
    have hTN : T / N < δ := by
      have h1 : T / δ < N := by linarith
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ hNpos]
      linarith
    have hω : ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, |s - s'| ≤ T / N → ‖H s - H s'‖ ≤ ε := by
      intro s hs s' hs' hss'
      have := hδ' s hs s' hs' (by rw [Real.dist_eq]; linarith)
      rw [dist_eq_norm] at this
      exact this.le
    refine (norm_riemann_sub_riemann_mul_le hT hη (by omega) hM hω).trans_lt ?_
    have h1 : T * ε * K ≤ ε₀ / 4 := by
      have : T * ε * K = T / (T + 1) * (ε₀ / 4) := by
        rw [hεdef]
        field_simp
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
    have h2 : T * (T / N * η ^ 2 * Real.exp (T * η)) * K < ε₀ / 4 := by
      have hX : 4 * T * T * η ^ 2 * Real.exp (T * η) * K / ε₀ < N := by linarith
      rw [div_lt_iff₀ hε₀] at hX
      have : T * (T / N * η ^ 2 * Real.exp (T * η)) * K =
          (T * T * η ^ 2 * Real.exp (T * η) * K) / N := by
        field_simp
      rw [this, div_lt_iff₀ hNpos]
      linarith
    calc T * (ε + T / N * η ^ 2 * Real.exp (T * η)) * K
        = T * ε * K + T * (T / N * η ^ 2 * Real.exp (T * η)) * K := by ring
      _ < ε₀ / 2 := by linarith
  refine ⟨N₀ + 1, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  calc ‖riemann H T m - riemann H T n‖
      ≤ ‖riemann H T m - riemann H T (m * n)‖ + ‖riemann H T (n * m) - riemann H T n‖ := by
        rw [mul_comm m n]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε₀ / 2 + ε₀ / 2 :=
        add_lt_add (key m hm n (by omega)) (by rw [norm_sub_rev]; exact key n hn m (by omega))
    _ = ε₀ := by ring

/-- **The time-ordered exponential** `𝒯 exp (-i ∫₀ᵀ H)`, the limit of the Riemann products
(eq. (15.43)). -/
noncomputable def timeOrderedExp (H : ℝ → A) (T : ℝ) : A :=
  Filter.limUnder Filter.atTop (riemann H T)

theorem tendsto_riemann {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (hH : ContinuousOn H (Set.Icc 0 T)) :
    Filter.Tendsto (riemann H T) Filter.atTop (nhds (timeOrderedExp H T)) :=
  (cauchySeq_riemann hT hH).tendsto_limUnder

omit [NormOneClass A] in
theorem riemann_const (h : A) (T : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    riemann (fun _ => h) T N = stepExp h T := by
  unfold riemann
  rw [tprod_const, ← stepExp_mul_eq_pow]
  congr 1
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- For a time-independent generator the time-ordered exponential is `e^{-i T h}`. -/
theorem timeOrderedExp_const (h : A) {T : ℝ} (hT : 0 ≤ T) :
    timeOrderedExp (fun _ => h) T = stepExp h T :=
  tendsto_nhds_unique (tendsto_riemann hT continuousOn_const)
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun _ hN => riemann_const h T hN)

/-! ## Part 3: the Lie-Trotter formula (eq. (15.43)) -/

/-- **The Baker-Campbell-Hausdorff remainder at second order**:
`‖e^x e^y - e^{x+y}‖ ≤ (‖x‖ + ‖y‖)² e^{‖x‖ + ‖y‖}`. -/
theorem norm_exp_mul_exp_sub_le (x y : A) :
    ‖NormedSpace.exp x * NormedSpace.exp y - NormedSpace.exp (x + y)‖ ≤
      (‖x‖ + ‖y‖) ^ 2 * Real.exp (‖x‖ + ‖y‖) := by
  have ha : 0 ≤ ‖x‖ := norm_nonneg _
  have hb : 0 ≤ ‖y‖ := norm_nonneg _
  have hsplit : NormedSpace.exp x * NormedSpace.exp y - NormedSpace.exp (x + y) =
      (NormedSpace.exp x - 1 - x) * NormedSpace.exp y + (1 + x) * (NormedSpace.exp y - 1 - y) +
        x * y - (NormedSpace.exp (x + y) - 1 - (x + y)) := by noncomm_ring
  have h1 := NonMarkovianOverhead.norm_exp_sub_one_sub_le x
  have h2 := NonMarkovianOverhead.norm_exp_sub_one_sub_le y
  have h3 := NonMarkovianOverhead.norm_exp_sub_one_sub_le (x + y)
  have hey := NonMarkovianOverhead.norm_exp_le' y
  have hxy : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
  have h1x : ‖1 + x‖ ≤ Real.exp ‖x‖ := (norm_add_le _ _).trans (by
    rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
  have hexp : Real.exp ‖x‖ * Real.exp ‖y‖ = Real.exp (‖x‖ + ‖y‖) := (Real.exp_add _ _).symm
  have heab : 1 ≤ Real.exp (‖x‖ + ‖y‖) := Real.one_le_exp (by positivity)
  have h3' : ‖NormedSpace.exp (x + y) - 1 - (x + y)‖ ≤
      (‖x‖ + ‖y‖) ^ 2 / 2 * Real.exp (‖x‖ + ‖y‖) := h3.trans (by gcongr)
  have t1 : ‖NormedSpace.exp x - 1 - x‖ * ‖NormedSpace.exp y‖ ≤
      ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ * Real.exp ‖y‖ :=
    mul_le_mul h1 hey (norm_nonneg _) (by positivity)
  have t2 : ‖1 + x‖ * ‖NormedSpace.exp y - 1 - y‖ ≤ Real.exp ‖x‖ * (‖y‖ ^ 2 / 2 * Real.exp ‖y‖) :=
    mul_le_mul h1x h2 (norm_nonneg _) (by positivity)
  have t3 : ‖x‖ * ‖y‖ ≤ ‖x‖ * ‖y‖ * Real.exp (‖x‖ + ‖y‖) :=
    le_mul_of_one_le_right (by positivity) heab
  have e1 := norm_sub_le ((NormedSpace.exp x - 1 - x) * NormedSpace.exp y +
    (1 + x) * (NormedSpace.exp y - 1 - y) + x * y) (NormedSpace.exp (x + y) - 1 - (x + y))
  have e2 := norm_add_le ((NormedSpace.exp x - 1 - x) * NormedSpace.exp y +
    (1 + x) * (NormedSpace.exp y - 1 - y)) (x * y)
  have e3 := norm_add_le ((NormedSpace.exp x - 1 - x) * NormedSpace.exp y)
    ((1 + x) * (NormedSpace.exp y - 1 - y))
  have e4 := norm_mul_le (NormedSpace.exp x - 1 - x) (NormedSpace.exp y)
  have e5 := norm_mul_le (1 + x) (NormedSpace.exp y - 1 - y)
  have e6 := norm_mul_le x y
  have hfin : ‖x‖ ^ 2 / 2 * Real.exp ‖x‖ * Real.exp ‖y‖ +
      Real.exp ‖x‖ * (‖y‖ ^ 2 / 2 * Real.exp ‖y‖) + ‖x‖ * ‖y‖ * Real.exp (‖x‖ + ‖y‖) +
      (‖x‖ + ‖y‖) ^ 2 / 2 * Real.exp (‖x‖ + ‖y‖) = (‖x‖ + ‖y‖) ^ 2 * Real.exp (‖x‖ + ‖y‖) := by
    rw [← hexp]
    ring
  rw [hsplit]
  linarith

/-- **The Lie-Trotter step for `r` factors**:
`‖e^{x_0} ⋯ e^{x_{r-1}} - e^{x_0 + ⋯ + x_{r-1}}‖ ≤ r (∑ ‖x_i‖)² e^{∑ ‖x_i‖}`. -/
theorem norm_prod_exp_sub_exp_sum_le : ∀ (r : ℕ) (x : Fin r → A),
    ‖(List.ofFn fun i => NormedSpace.exp (x i)).prod - NormedSpace.exp (∑ i, x i)‖ ≤
      r * (∑ i, ‖x i‖) ^ 2 * Real.exp (∑ i, ‖x i‖)
  | 0, x => by simp
  | r + 1, x => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Fin.sum_univ_succ]
    set P := (List.ofFn fun i : Fin r => NormedSpace.exp (x i.succ)).prod
    set S := ∑ i : Fin r, x i.succ
    set s' := ∑ i : Fin r, ‖x i.succ‖
    set a := ‖x 0‖
    have ha : 0 ≤ a := norm_nonneg _
    have hs' : 0 ≤ s' := sum_nonneg fun _ _ => norm_nonneg _
    have ih := norm_prod_exp_sub_exp_sum_le r fun i => x i.succ
    have hS : ‖S‖ ≤ s' := norm_sum_le _ _
    have h2 := norm_exp_mul_exp_sub_le (x 0) S
    have h2' : ‖NormedSpace.exp (x 0) * NormedSpace.exp S - NormedSpace.exp (x 0 + S)‖ ≤
        (a + s') ^ 2 * Real.exp (a + s') := h2.trans (by gcongr)
    have hsplit : NormedSpace.exp (x 0) * P - NormedSpace.exp (x 0 + S) =
        NormedSpace.exp (x 0) * (P - NormedSpace.exp S) +
          (NormedSpace.exp (x 0) * NormedSpace.exp S - NormedSpace.exp (x 0 + S)) := by
      noncomm_ring
    rw [hsplit]
    have he0 := NonMarkovianOverhead.norm_exp_le' (x 0)
    calc ‖NormedSpace.exp (x 0) * (P - NormedSpace.exp S) +
          (NormedSpace.exp (x 0) * NormedSpace.exp S - NormedSpace.exp (x 0 + S))‖
        ≤ Real.exp a * (r * s' ^ 2 * Real.exp s') + (a + s') ^ 2 * Real.exp (a + s') :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul he0 ih (norm_nonneg _) (Real.exp_pos _).le)) h2')
      _ ≤ (r + 1 : ℕ) * (a + s') ^ 2 * Real.exp (a + s') := by
          rw [Real.exp_add]
          push_cast
          have : s' ^ 2 ≤ (a + s') ^ 2 := by gcongr; linarith
          have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          have key := mul_le_mul_of_nonneg_left this
            (mul_nonneg hr (mul_pos (Real.exp_pos a) (Real.exp_pos s')).le)
          nlinarith [key]

/-- The product of the split steps `e^{-iΔ h_0(s)} ⋯ e^{-iΔ h_{r-1}(s)}`. -/
noncomputable def splitStep {r : ℕ} (h : Fin r → ℝ → A) (Δ s : ℝ) : A :=
  (List.ofFn fun i => stepExp (h i s) Δ).prod

/-- The split Riemann product of eq. (15.43): in each of the `N` fine steps the factors
`e^{-iΔ h_i}` of the terms of the Hamiltonian are applied one after the other. -/
noncomputable def splitRiemann {r : ℕ} (h : Fin r → ℝ → A) (T : ℝ) (N : ℕ) : A :=
  tprod (fun j => splitStep h (T / N) (j * (T / N))) N

theorem norm_splitStep_le {r : ℕ} (h : Fin r → ℝ → A) {Δ s : ℝ} (hΔ : 0 ≤ Δ) {η : Fin r → ℝ}
    (hh : ∀ i, ‖h i s‖ ≤ η i) : ‖splitStep h Δ s‖ ≤ Real.exp (Δ * ∑ i, η i) := by
  unfold splitStep
  refine (List.norm_prod_le _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn, mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => norm_stepExp_le_of_le _ hΔ (hh i)

/-- **The Lie-Trotter formula (eq. (15.43))**: for continuous terms `h_i` of a Hamiltonian, the
split Riemann products converge to the time-ordered exponential of `∑ h_i`. -/
theorem tendsto_splitRiemann {r : ℕ} {h : Fin r → ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hh : ∀ i, ContinuousOn (h i) (Set.Icc 0 T)) :
    Filter.Tendsto (splitRiemann h T) Filter.atTop
      (nhds (timeOrderedExp (fun s => ∑ i, h i s) T)) := by
  have hcont : ContinuousOn (fun s => ∑ i, h i s) (Set.Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ => hh i
  have hbd : ∀ i, ∃ C, ∀ s ∈ Set.Icc 0 T, ‖h i s‖ ≤ C := fun i =>
    isCompact_Icc.exists_bound_of_continuousOn (hh i)
  choose C hC using hbd
  set η : Fin r → ℝ := fun i => max (C i) 0
  have hη : ∀ i, ∀ s ∈ Set.Icc 0 T, ‖h i s‖ ≤ η i := fun i s hs =>
    (hC i s hs).trans (le_max_left _ _)
  set σ := ∑ i, η i with hσ
  have hσ0 : 0 ≤ σ := sum_nonneg fun i _ => le_max_right _ _
  have hdiff : ∀ N : ℕ, 1 ≤ N → ‖splitRiemann h T N - riemann (fun s => ∑ i, h i s) T N‖ ≤
      r * T ^ 2 * σ ^ 2 * Real.exp (2 * (T * σ)) * (1 / N) := by
    intro N hN
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    set Δ := T / N with hΔ
    have hΔ0 : 0 ≤ Δ := div_nonneg hT hN0.le
    have hNΔ : (N : ℝ) * Δ = T := by rw [hΔ]; field_simp
    have hΔT : Δ ≤ T := by rw [hΔ]; exact div_le_self hT hNr
    have hmem : ∀ j < N, (j : ℝ) * Δ ∈ Set.Icc 0 T := by
      intro j hj
      refine ⟨by positivity, ?_⟩
      have : (j : ℝ) ≤ N := by exact_mod_cast hj.le
      calc (j : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right this hΔ0
        _ = T := hNΔ
    set R := Real.exp (Δ * σ)
    have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
    have hsum_le : ∀ s ∈ Set.Icc 0 T, ‖∑ i, h i s‖ ≤ σ := fun s hs =>
      (norm_sum_le _ _).trans (sum_le_sum fun i _ => hη i s hs)
    have hstep : ∀ j < N, ‖splitStep h Δ (j * Δ) - stepExp (∑ i, h i (j * Δ)) Δ‖ ≤
        r * (Δ * σ) ^ 2 * R := by
      intro j hj
      have hx := norm_prod_exp_sub_exp_sum_le r fun i => (-(Δ : ℂ) * Complex.I) • h i (j * Δ)
      have hsx : ∑ i, ‖(-(Δ : ℂ) * Complex.I) • h i (j * Δ)‖ ≤ Δ * σ := by
        simp_rw [norm_smul_step _ hΔ0]
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hη i _ (hmem j hj)) hΔ0
      have hs0 : 0 ≤ ∑ i, ‖(-(Δ : ℂ) * Complex.I) • h i (j * Δ)‖ :=
        sum_nonneg fun _ _ => norm_nonneg _
      unfold splitStep stepExp
      rw [smul_sum]
      refine hx.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hsx 2)
        (Nat.cast_nonneg r)) (Real.exp_le_exp.mpr hsx) (Real.exp_pos _).le (by positivity)
    refine (norm_tprod_sub_le hR1
      (fun j hj => norm_splitStep_le h hΔ0 fun i => hη i _ (hmem j hj))
      (fun j hj => norm_stepExp_le_of_le _ hΔ0 (hsum_le _ (hmem j hj)))).trans ?_
    have hRN : R * R ^ N ≤ Real.exp (2 * (T * σ)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : (N : ℝ) * (Δ * σ) = T * σ := by rw [← hNΔ]; ring
      nlinarith [mul_le_mul_of_nonneg_right hΔT hσ0]
    calc (∑ j ∈ range N, ‖splitStep h Δ (j * Δ) - stepExp (∑ i, h i (j * Δ)) Δ‖) * R ^ N
        ≤ (∑ _j ∈ range N, r * (Δ * σ) ^ 2 * R) * R ^ N := by
          gcongr with j hj
          exact hstep j (mem_range.mp hj)
      _ = r * T ^ 2 * σ ^ 2 * (R * R ^ N) * (1 / N) := by
          rw [sum_const, card_range, nsmul_eq_mul, hΔ]
          field_simp
      _ ≤ r * T ^ 2 * σ ^ 2 * Real.exp (2 * (T * σ)) * (1 / N) := by gcongr
  have hlim : Filter.Tendsto (fun N : ℕ => splitRiemann h T N -
      riemann (fun s => ∑ i, h i s) T N) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN => hdiff N hN⟩) ?_
    have := tendsto_one_div_atTop_nhds_zero_nat.const_mul
      (r * T ^ 2 * σ ^ 2 * Real.exp (2 * (T * σ)))
    simpa using this
  simpa using hlim.add (tendsto_riemann hT hcont)

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
/-- A product read off in the reverse order of `List.ofFn` is a time-ordered product. -/
theorem ofFn_rev_prod (g : ℕ → A) : ∀ N : ℕ,
    (List.ofFn fun i : Fin N => g (N - 1 - i)).prod = tprod g N
  | 0 => rfl
  | N + 1 => by
    rw [List.ofFn_succ, List.prod_cons, tprod_succ, ← ofFn_rev_prod g N]
    have e1 : N + 1 - 1 - ((0 : Fin (N + 1)) : ℕ) = N := by simp
    have e2 : ∀ i : Fin N, N + 1 - 1 - ((i.succ : Fin (N + 1)) : ℕ) = N - 1 - i := fun i => by
      simp only [Fin.val_succ]
      omega
    simp only [e1, e2]

end TimeOrdered

/-! ## Part 4: Lemma 15.6 in the limit `Δ → 0` -/

section Limit

variable {A : Type*} [CStarAlgebra A]

theorem stepExp_mem_unitary {h : A} (hh : IsSelfAdjoint h) (Δ : ℝ) :
    stepExp h Δ ∈ unitary A := by
  have hc : (-(Δ : ℂ) * Complex.I) = Complex.I * ((-Δ : ℝ) : ℂ) := by
    push_cast
    ring
  have : (-(Δ : ℂ) * Complex.I) • h = Complex.I • ((-Δ : ℝ) • h) := by
    rw [hc, mul_smul, Complex.coe_smul]
  unfold stepExp
  rw [this]
  exact NonMarkovianOverhead.exp_I_smul_mem_unitary ((IsSelfAdjoint.all (-Δ)).smul hh)

theorem norm_stepExp_le_one [Nontrivial A] {h : A} (hh : IsSelfAdjoint h) (Δ : ℝ) :
    ‖stepExp h Δ‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary (stepExp_mem_unitary hh Δ)).le

variable {r : ℕ}

/-- The term (slot) of the fine-grained location `k`: the fine-grained locations of one fine time
step are the `r + 1` terms of `H_SB`. -/
def slot (r k : ℕ) : Fin (r + 1) := ⟨k % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

/-- The fine time step of the fine-grained location `k`, counted in time order (the products are
written with the latest step first). -/
def fstep (r N k : ℕ) : ℕ := N - 1 - k / (r + 1)

/-- The fine time step `Δ = D / (D K) = 1 / K` for `K` fine steps per unit time. -/
noncomputable def fineΔ (D K : ℕ) : ℝ := (D : ℝ) / ((D * K : ℕ) : ℝ)

/-- The time of the fine-grained location `k`. -/
noncomputable def ftime (r D K k : ℕ) : ℝ := (fstep r (D * K) k : ℝ) * fineΔ D K

variable (HS HB : ℝ → A) (h : Fin (r + 1) → ℝ → A)

/-- The interaction factor `e^{-i Δ H_a(t)}` at the fine-grained location `k`. -/
noncomputable def fineX (D K k : ℕ) : A :=
  stepExp (h (slot r k) (ftime r D K k)) (fineΔ D K)

/-- The ideal evolution `e^{-i Δ H_S(t)} e^{-i Δ H_B(t)}` at the first fine-grained location of a
fine step, and the identity at the others. -/
noncomputable def fineG (D K k : ℕ) : A :=
  if k % (r + 1) = 0 then
    stepExp (HS (ftime r D K k)) (fineΔ D K) * stepExp (HB (ftime r D K k)) (fineΔ D K)
  else 1

/-- The evolution of system and bath with `K` fine steps per unit time as a multilinear function
of the interaction factors of the fine-grained locations (eqs. (15.43)-(15.47)). -/
noncomputable def fineEvolution (D K : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (D * K * (r + 1)) => A) A :=
  FaultPathExpansion.interleavedProduct (D * K * (r + 1)) fun k => fineG (r := r) HS HB D K k

/-- The location of the circuit to which the fine-grained location `k` belongs: the location
`cloc τ a` of the term `a` during the time step `τ`. -/
def fineLoc {Loc : Type*} (cloc : ℕ → Fin (r + 1) → Loc) (D K : ℕ)
    (k : Fin (D * K * (r + 1))) : Loc :=
  cloc (fstep r (D * K) k / K) (slot r k)

/-- **The fault-path operators `W_{Ω,Δ}`** of Lemma 15.6 at the fine step `Δ = 1 / K`
(eq. (15.49)). -/
noncomputable def fineW {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc)
    (D K : ℕ) (Ω : Finset Loc) : A :=
  FaultPathExpansion.fineWeight (fineEvolution (r := r) HS HB D K) (fineLoc cloc D K)
    (fun k => fineX h D K k) Ω

/-- The full family of terms of the Hamiltonian, `H_S, H_B, H_0, …, H_r`. -/
def fullTerms : Fin (r + 3) → ℝ → A := Fin.cons HS (Fin.cons HB h)

theorem slot_eq {i a : ℕ} (ha : a < r + 1) : slot r (i * (r + 1) + a) = ⟨a, ha⟩ := by
  ext
  simp [slot, Nat.add_mod, Nat.mod_eq_of_lt ha]

theorem div_eq_of_lt {i a : ℕ} (ha : a < r + 1) : (i * (r + 1) + a) / (r + 1) = i := by
  rw [add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt ha, zero_add]

/-- One fine time step of the fine-grained evolution is the split step of all the terms of the
Hamiltonian. -/
theorem fineBlock_eq (D K i : ℕ) :
    (List.ofFn fun a : Fin (r + 1) => fineG (r := r) HS HB D K (i * (r + 1) + a) *
      fineX h D K (i * (r + 1) + a)).prod =
    splitStep (fullTerms HS HB h) (fineΔ D K) (((D * K - 1 - i : ℕ) : ℝ) * fineΔ D K) := by
  set t : ℝ := ((D * K - 1 - i : ℕ) : ℝ) * fineΔ D K with ht
  have htime : ∀ a : ℕ, a < r + 1 → ftime r D K (i * (r + 1) + a) = t := by
    intro a ha
    simp only [ftime, fstep, div_eq_of_lt ha, ht]
  have htime0 : ftime r D K (i * (r + 1)) = t := by simpa using htime 0 (Nat.succ_pos r)
  have hX0 : fineX h D K (i * (r + 1)) = stepExp (h 0 t) (fineΔ D K) := by
    have h1 := slot_eq (i := i) (Nat.succ_pos r)
    simp only [add_zero] at h1
    simp only [fineX, h1, htime0]
    rfl
  have hXs : ∀ a : Fin r, fineX h D K (i * (r + 1) + (a + 1)) =
      stepExp (h a.succ t) (fineΔ D K) := by
    intro a
    have ha : (a : ℕ) + 1 < r + 1 := by omega
    simp only [fineX, slot_eq ha, htime _ ha]
    rfl
  have hG0 : fineG (r := r) HS HB D K (i * (r + 1)) =
      stepExp (HS t) (fineΔ D K) * stepExp (HB t) (fineΔ D K) := by
    simp [fineG, htime0]
  have hGs : ∀ a : Fin r, fineG (r := r) HS HB D K (i * (r + 1) + (a + 1)) = 1 := by
    intro a
    simp only [fineG]
    rw [ite_eq_right (by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : (a : ℕ) + 1 < r + 1)]
      omega)]
  simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, add_zero, Fin.val_succ, hG0, hX0, hGs,
    hXs, one_mul, splitStep, fullTerms, Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- **The fine-grained evolution is the split Riemann product** of the Hamiltonian
`H_S + H_B + ∑_a H_a` (eqs. (15.43)-(15.47)). -/
theorem fineEvolution_apply (D K : ℕ) :
    fineEvolution (r := r) HS HB D K (fun k => fineX h D K k) =
      splitRiemann (fullTerms HS HB h) D (D * K) := by
  rw [fineEvolution, FaultPathExpansion.interleavedProduct_apply,
    List.ofFn_mul (m := D * K) (n := r + 1), List.prod_flatten, List.map_ofFn, splitRiemann,
    ← ofFn_rev_prod]
  congr 1
  refine List.ofFn_inj.mpr (funext fun i => ?_)
  exact fineBlock_eq HS HB h D K i

/-- The number of pairs (time step, term of `H_SB`) that make up the location `L`; for a
`1`-local model whose locations act on at most `m` qubits for one time step, it is at most `m`. -/
def locCount {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc) (D : ℕ) (L : Loc) :
    ℕ :=
  #((range D ×ˢ (univ : Finset (Fin (r + 1)))).filter fun p => cloc p.1 p.2 = L)

omit [CStarAlgebra A] in
theorem fstep_lt {D K : ℕ} (k : Fin (D * K * (r + 1))) (hDK : 1 ≤ D * K) :
    fstep r (D * K) k < D * K := by
  unfold fstep
  have h1 : D * K - 1 - (k : ℕ) / (r + 1) ≤ D * K - 1 := Nat.sub_le _ _
  omega

omit [CStarAlgebra A] in
/-- A location of the circuit contains at most `K` fine-grained locations per (time step, term). -/
theorem card_block_fineLoc_le {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc)
    {D K : ℕ} (hDK : 1 ≤ D * K) (L : Loc) :
    #(FaultPathExpansion.block (fineLoc cloc D K) L) ≤ K * locCount cloc D L := by
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => by simp [h] at hDK
  refine card_le_mul_card_image_of_maps_to
    (f := fun k : Fin (D * K * (r + 1)) => (fstep r (D * K) k / K, slot r k)) ?_ K ?_
  · intro k hk
    rw [FaultPathExpansion.mem_block] at hk
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true]
    refine ⟨?_, hk⟩
    rw [Nat.div_lt_iff_lt_mul hK]
    exact fstep_lt k hDK
  · intro p _
    have hsub : ∀ k ∈ (FaultPathExpansion.block (fineLoc cloc D K) L).filter
        (fun k : Fin (D * K * (r + 1)) => (fstep r (D * K) k / K, slot r k) = p),
        fstep r (D * K) k ∈ Ico (p.1 * K) (p.1 * K + K) := by
      intro k hk
      have h1 := (mem_filter.mp hk).2
      have h2 : fstep r (D * K) k / K = p.1 := congrArg Prod.fst h1
      have h3 := Nat.div_mul_le_self (fstep r (D * K) k) K
      have h4 := Nat.lt_div_mul_add (a := fstep r (D * K) k) hK
      rw [h2] at h3 h4
      simp only [mem_Ico]
      exact ⟨h3, h4⟩
    refine (card_le_card_of_injOn (fun k : Fin (D * K * (r + 1)) => fstep r (D * K) k)
      (fun k hk => mem_coe.mpr (hsub k (mem_coe.mp hk))) ?_).trans (le_of_eq (by simp))
    intro k₁ hk₁ k₂ hk₂ heq
    have hs₁ : slot r k₁ = p.2 := congrArg Prod.snd (mem_filter.mp hk₁).2
    have hs₂ : slot r k₂ = p.2 := congrArg Prod.snd (mem_filter.mp hk₂).2
    have hm : (k₁ : ℕ) % (r + 1) = (k₂ : ℕ) % (r + 1) := by
      have := hs₁.trans hs₂.symm
      simpa [slot] using this
    have hb₁ : (k₁ : ℕ) / (r + 1) < D * K := (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr k₁.isLt
    have hb₂ : (k₂ : ℕ) / (r + 1) < D * K := (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr k₂.isLt
    have hd : (k₁ : ℕ) / (r + 1) = (k₂ : ℕ) / (r + 1) := by
      simp only [fstep] at heq
      omega
    exact Fin.ext (by rw [← Nat.div_add_mod (k₁ : ℕ) (r + 1), ← Nat.div_add_mod (k₂ : ℕ) (r + 1),
      hd, hm])

theorem fineΔ_eq {D K : ℕ} (hD : 1 ≤ D) : fineΔ D K = 1 / K := by
  unfold fineΔ
  have : (D : ℝ) ≠ 0 := by positivity
  push_cast
  rcases Nat.eq_zero_or_pos K with hK | hK
  · simp [hK]
  · field_simp

omit [CStarAlgebra A] in
theorem ftime_mem {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) (k : Fin (D * K * (r + 1))) :
    ftime r D K k ∈ Set.Icc (0 : ℝ) D := by
  have hDK : 1 ≤ D * K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt := fstep_lt k hDK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  unfold ftime
  rw [fineΔ_eq hD]
  refine ⟨by positivity, ?_⟩
  have : (fstep r (D * K) k : ℝ) ≤ D * K := by exact_mod_cast hlt.le
  calc (fstep r (D * K) k : ℝ) * (1 / K) ≤ (D * K) * (1 / K) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = D := by field_simp

/-- **The rate of a location** at the fine step `1 / K`: the sum of `‖e^{-iΔ H_a} - 1‖` over its
fine-grained locations is at most `m_L η e^{η / K}` (eqs. (15.52)-(15.54)). -/
theorem sum_fineX_sub_one_le [Nontrivial A] {Loc : Type*} [DecidableEq Loc]
    (cloc : ℕ → Fin (r + 1) → Loc) {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) (L : Loc) :
    ∑ k ∈ FaultPathExpansion.block (fineLoc cloc D K) L, ‖fineX h D K k - 1‖ ≤
      locCount cloc D L * η * Real.exp (η / K) := by
  have hDK : 1 ≤ D * K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, by positivity⟩)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set Δ := fineΔ D K with hΔ
  have hΔK : Δ = 1 / K := fineΔ_eq hD
  have hΔ0 : 0 ≤ Δ := by rw [hΔK]; positivity
  have hterm : ∀ k : Fin (D * K * (r + 1)),
      ‖fineX h D K k - 1‖ ≤ Δ * η * Real.exp (Δ * η) := by
    intro k
    have hhk := hη (slot r k) _ (ftime_mem hD hK k)
    refine (norm_stepExp_sub_one_le _ hΔ0).trans ?_
    have h1 : Δ * ‖h (slot r k) (ftime r D K k)‖ ≤ Δ * η := mul_le_mul_of_nonneg_left hhk hΔ0
    exact mul_le_mul h1 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le (by positivity)
  calc ∑ k ∈ FaultPathExpansion.block (fineLoc cloc D K) L, ‖fineX h D K k - 1‖
      ≤ ∑ _k ∈ FaultPathExpansion.block (fineLoc cloc D K) L, Δ * η * Real.exp (Δ * η) :=
        sum_le_sum fun k _ => hterm k
    _ = #(FaultPathExpansion.block (fineLoc cloc D K) L) * (Δ * η * Real.exp (Δ * η)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (K * locCount cloc D L : ℕ) * (Δ * η * Real.exp (Δ * η)) := by
        gcongr
        exact_mod_cast card_block_fineLoc_le cloc hDK L
    _ = locCount cloc D L * η * Real.exp (η / K) := by
        rw [hΔK]
        push_cast
        field_simp

variable [Nontrivial A]

theorem norm_fineG_le {D K : ℕ} (hHS : ∀ s, IsSelfAdjoint (HS s))
    (hHB : ∀ s, IsSelfAdjoint (HB s)) (k : ℕ) : ‖fineG (r := r) HS HB D K k‖ ≤ 1 := by
  unfold fineG
  split_ifs
  · exact (norm_mul_le _ _).trans (by
      have := norm_stepExp_le_one (hHS (ftime r D K k)) (fineΔ D K)
      have := norm_stepExp_le_one (hHB (ftime r D K k)) (fineΔ D K)
      nlinarith [norm_nonneg (stepExp (HS (ftime r D K k)) (fineΔ D K))])
  · exact norm_one.le

/-- **Lemma 15.6 at the fine step `1 / K`** (eqs. (15.39)-(15.54)): the operators `W_{Ω,Δ}` sum to
the split Riemann product and are locally bounded with the rates `m_L η e^{η / K}`. -/
theorem isLocallyBounded_fineW {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    (cloc : ℕ → Fin (r + 1) → Loc) {D K : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    (∑ Ω, fineW HS HB h cloc D K Ω = splitRiemann (fullTerms HS HB h) D (D * K)) ∧
      IsLocallyBounded (fineW HS HB h cloc D K)
        fun L => locCount cloc D L * η * Real.exp (η / K) := by
  have hM : ∀ y, ‖fineEvolution (r := r) HS HB D K y‖ ≤ ∏ k, ‖y k‖ :=
    FaultPathExpansion.norm_interleavedProduct_le fun k => norm_fineG_le HS HB hHS hHB k
  have hX : ∀ k : Fin (D * K * (r + 1)), ‖fineX h D K k‖ ≤ 1 := fun k =>
    norm_stepExp_le_one (hh _ _) _
  refine ⟨?_, fun S => ?_⟩
  · rw [← fineEvolution_apply HS HB h D K]
    exact FaultPathExpansion.sum_fineWeight _ _ _
  · refine (FaultPathExpansion.isLocallyBounded_fineWeight _ hM (fineLoc cloc D K) _ hX S).trans
      (prod_le_prod₀ (fun L _ => sum_nonneg fun _ _ => norm_nonneg _) fun L _ =>
        sum_fineX_sub_one_le h cloc hD hK hη L)

omit [Nontrivial A] in
/-- The full family of terms is continuous when each term is. -/
theorem continuousOn_fullTerms {T : ℝ} (hcS : ContinuousOn HS (Set.Icc 0 T))
    (hcB : ContinuousOn HB (Set.Icc 0 T)) (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 T)) :
    ∀ i, ContinuousOn (fullTerms HS HB h i) (Set.Icc 0 T) := by
  intro i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun a => ?_) i) i
  · simpa [fullTerms] using hcS
  · simpa [fullTerms] using hcB
  · simpa [fullTerms] using hch a

omit [Nontrivial A] in
theorem sum_fullTerms (s : ℝ) : ∑ i, fullTerms HS HB h i s = HS s + HB s + ∑ a, h a s := by
  simp [fullTerms, Fin.sum_univ_succ, add_assoc]

/-- **Lemma 15.6 of Gottesman, in the limit `Δ → 0`** (eqs. (15.39)-(15.42)). Let a computation
last `D ≥ 1` time steps under the Hamiltonian `H_S + H_B + ∑_a H_a` with continuous self-adjoint
terms, the interaction terms bounded by the noise strength `η`, and let `cloc τ a` be the location
of the circuit to which the term `a` belongs during the time step `τ`. Then the evolution
`U = 𝒯 exp (-i ∫₀ᴰ H)` is a sum `∑_Ω W_Ω` over the fault paths, where `W_Ω` is the limit (along a
subsequence of fine steps `Δ = 1 / K → 0`) of the operators `W_{Ω,Δ}` that perform the
interaction-free evolution outside `Ω`, and the `W_Ω` are locally bounded with the rate
`m_L η` at the location `L`, `m_L` the number of (time step, term) pairs of `L`
(`m_L ≤ m` for `m`-qubit locations of a `1`-local model: eq. (15.42), `‖E_Ω‖ ≤ (m p) ^ |Ω|`).
The bath is arbitrary and may have memory. -/
theorem exists_faultPathExpansion [ProperSpace A] {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    (cloc : ℕ → Fin (r + 1) → Loc) {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hcS : ContinuousOn HS (Set.Icc 0 (D : ℝ)))
    (hcB : ContinuousOn HB (Set.Icc 0 (D : ℝ))) (hch : ∀ a, ContinuousOn (h a) (Set.Icc 0 (D : ℝ)))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    ∃ W : Finset Loc → A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ Ω, Filter.Tendsto (fun n => fineW HS HB h cloc D (φ n + 1) Ω) Filter.atTop
        (nhds (W Ω))) ∧
      ∑ Ω, W Ω = timeOrderedExp (fun s => HS s + HB s + ∑ a, h a s) D ∧
      IsLocallyBounded W fun L => locCount cloc D L * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, by positivity⟩)
  set u : ℕ → Finset Loc → A := fun n Ω => fineW HS HB h cloc D (n + 1) Ω with hu
  set B : Finset Loc → ℝ := fun Ω => ∏ L ∈ Ω, (locCount cloc D L * η * Real.exp η) with hB
  have hB0 : ∀ Ω, 0 ≤ B Ω := fun Ω => prod_nonneg fun L _ => by positivity
  have hfine := fun n : ℕ => isLocallyBounded_fineW HS HB h cloc hD (Nat.succ_pos n) hHS hHB hh hη
  have hbound : ∀ n Ω, ‖u n Ω‖ ≤ B Ω := by
    intro n Ω
    have hM : ∀ y, ‖fineEvolution (r := r) HS HB D (n + 1) y‖ ≤ ∏ k, ‖y k‖ :=
      FaultPathExpansion.norm_interleavedProduct_le fun k => norm_fineG_le HS HB hHS hHB k
    refine (FaultPathExpansion.norm_fineWeight_le _ hM _ _ (fun k => norm_stepExp_le_one (hh _ _) _)
      Ω).trans (prod_le_prod₀ (fun L _ => sum_nonneg fun _ _ => norm_nonneg _) fun L _ => ?_)
    refine (sum_fineX_sub_one_le h cloc hD (Nat.succ_pos n) hη L).trans ?_
    have h1 : η / ((n + 1 : ℕ) : ℝ) ≤ η := div_le_self hη0 (by exact_mod_cast Nat.succ_pos n)
    gcongr
  set R := ∑ Ω, B Ω
  have hR0 : 0 ≤ R := sum_nonneg fun Ω _ => hB0 Ω
  have hmem : ∀ n, u n ∈ Metric.closedBall (0 : Finset Loc → A) R := by
    intro n
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR0]
    exact fun Ω => (hbound n Ω).trans (single_le_sum (fun Ω _ => hB0 Ω) (mem_univ Ω))
  obtain ⟨W, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have hcoord : ∀ Ω, Filter.Tendsto (fun n => u (φ n) Ω) Filter.atTop (nhds (W Ω)) :=
    fun Ω => tendsto_pi_nhds.mp hlim Ω
  refine ⟨W, φ, hφ, hcoord, ?_, fun S => ?_⟩
  · have h1 : Filter.Tendsto (fun n => ∑ Ω, u (φ n) Ω) Filter.atTop (nhds (∑ Ω, W Ω)) :=
      tendsto_finsetSum _ fun Ω _ => hcoord Ω
    have hDφ : Filter.Tendsto (fun n => D * (φ n + 1)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun n => ?_)
        ((hφ.tendsto_atTop).comp (Filter.tendsto_id))
      simp only [Function.comp_apply, id]
      nlinarith
    have h2 := (tendsto_splitRiemann (Nat.cast_nonneg D)
      (continuousOn_fullTerms HS HB h hcS hcB hch)).comp hDφ
    have h3 : (fun n => ∑ Ω, u (φ n) Ω) =
        (splitRiemann (fullTerms HS HB h) D) ∘ fun n => D * (φ n + 1) := by
      funext n
      exact (hfine (φ n)).1
    rw [h3] at h1
    rw [tendsto_nhds_unique h1 h2]
    congr 1
    funext s
    exact sum_fullTerms HS HB h s
  · have hf : Filter.Tendsto (fun n => ‖∑ Ω with S ⊆ Ω, u (φ n) Ω‖) Filter.atTop
        (nhds ‖∑ Ω with S ⊆ Ω, W Ω‖) :=
      (tendsto_finsetSum _ fun Ω _ => hcoord Ω).norm
    have hexp : ∀ L : Loc, Filter.Tendsto (fun n : ℕ => locCount cloc D L * η *
        Real.exp (η / ((φ n + 1 : ℕ) : ℝ))) Filter.atTop (nhds (locCount cloc D L * η)) := by
      intro L
      have hinv : Filter.Tendsto (fun n : ℕ => η / ((φ n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul η
        rw [mul_zero] at h1
        refine h1.congr fun n => ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h2 := ((Real.continuous_exp.tendsto 0).comp hinv).const_mul (locCount cloc D L * η)
      rw [Real.exp_zero, mul_one] at h2
      exact h2
    have hg := tendsto_finsetProd S fun L _ => hexp L
    refine le_of_tendsto_of_tendsto' hf hg fun n => ?_
    exact (hfine (φ n)).2 S

end Limit

/-! ## Part 5: purified coherent errors (eqs. (15.33)-(15.38)) -/

section Purification

/-- **Splitting every location into an ideal and a faulty part** (eqs. (15.34), (15.37),
(15.38)). Let the evolution be a factorwise contractive multilinear function `M` of the location
operators `G_l + D_l`, each a contraction. Then `M (G + D) = ∑_Ω W_Ω`, where `W_Ω` has the faulty
part `D_l` at the locations of `Ω` and the ideal part `G_l` elsewhere, and the `W_Ω` are locally
bounded with the rates `‖D_l‖`: the amplitude of faults at a given set of locations, whatever
happens elsewhere, is at most `∏ ‖D_l‖`. -/
theorem isLocallyBounded_split {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    {J : Type*} [Fintype J] [DecidableEq J] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖) (G D : J → A) (hGD : ∀ j, ‖G j + D j‖ ≤ 1) :
    ∑ Ω : Finset J, M (Ω.piecewise D G) = M (fun j => G j + D j) ∧
      IsLocallyBounded (fun Ω : Finset J => M (Ω.piecewise D G)) fun j => ‖D j‖ := by
  refine ⟨?_, fun S => ?_⟩
  · rw [show (fun j => G j + D j) = D + G by funext j; simp [add_comm], M.map_add_univ]
  · have h := FaultPathExpansion.sum_piecewise_subset_disjoint M D G (disjoint_empty_right S)
    have hfilt : (univ.filter fun F : Finset J => S ⊆ F ∧ Disjoint F ∅) =
        univ.filter fun F => S ⊆ F := by
      ext F
      simp
    rw [hfilt] at h
    rw [h]
    refine (hM _).trans ?_
    calc ∏ j, ‖if j ∈ S then D j else if j ∈ (∅ : Finset J) then G j else D j + G j‖
        ≤ ∏ j, (if j ∈ S then ‖D j‖ else 1) := by
          refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h2 (notMem_empty j)
          · rw [add_comm]; exact hGD j
      _ = ∏ j ∈ S, ‖D j‖ := by rw [prod_ite_mem, univ_inter]

open NonMarkovianOverhead

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The identity-Pauli part `I ⊗ A_I` of an operator on a qubit and its environment
(eq. (15.35)). -/
noncomputable def idealPart (Mq : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ :=
  pauli4 0 ⊗ₖ pauliCoeff Mq 0

/-- The non-identity Pauli part `X ⊗ A_X + Y ⊗ A_Y + Z ⊗ A_Z` (eq. (15.35)). -/
noncomputable def faultPart (Mq : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ :=
  ∑ k ∈ univ.erase (0 : Fin 4), pauli4 k ⊗ₖ pauliCoeff Mq k

theorem idealPart_add_faultPart (Mq : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    idealPart Mq + faultPart Mq = Mq := by
  rw [idealPart, faultPart,
    add_sum_erase univ (fun k => pauli4 k ⊗ₖ pauliCoeff Mq k) (mem_univ 0)]
  exact sum_pauli4_kronecker_pauliCoeff Mq

/-- **Eq. (15.36)**: the faulty part of a near-identity operator is small,
`‖X ⊗ A_X + Y ⊗ A_Y + Z ⊗ A_Z‖ ≤ 3 ‖M - I‖`. -/
theorem norm_faultPart_le (Mq : Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) :
    ‖faultPart Mq‖ ≤ 3 * ‖Mq - 1‖ := by
  unfold faultPart
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ univ.erase (0 : Fin 4), ‖pauli4 k ⊗ₖ pauliCoeff Mq k‖ ≤ ‖Mq - 1‖ := by
    intro k hk
    rw [l2_opNorm_kronecker]
    have h1 : ‖pauli4 k‖ ≤ 1 :=
      l2_opNorm_unitary_le_one (mem_unitaryGroup_iff'.mpr (pauli4_unitary k))
    calc ‖pauli4 k‖ * ‖pauliCoeff Mq k‖ ≤ 1 * ‖Mq - 1‖ :=
          mul_le_mul h1 (norm_pauliCoeff_le_of_ne (ne_of_mem_erase hk) Mq) (norm_nonneg _)
            zero_le_one
      _ = ‖Mq - 1‖ := one_mul _
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **Eq. (15.33)**: if the purification `V` of a noisy location is within `ε` of the purification
`U` of the ideal one (a unitary), the coherent error `V U†` is within `ε` of the identity. -/
theorem norm_mul_conjTranspose_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖V * Uᴴ - 1‖ ≤ ‖V - U‖ := by
  have h1 : V * Uᴴ - 1 = (V - U) * Uᴴ := by
    rw [Matrix.sub_mul, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU]
  rw [h1]
  refine (l2_opNorm_mul _ _).trans ?_
  have : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact l2_opNorm_unitary_le_one hU
  calc ‖V - U‖ * ‖Uᴴ‖ ≤ ‖V - U‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = ‖V - U‖ := mul_one _

/-- **The independent coherent error model, purified (eqs. (15.33)-(15.38))**. Every location `l`
of a circuit acts on a qubit and its own environment through its purification `V l`, a unitary
within `ε` of the purification `U l` of the ideal location (eq. (15.33)); it is placed into the
circuit by a norm-nonincreasing linear map `ι l`, and the circuit is a factorwise contractive
multilinear function `M` of the location operators. Write the coherent error `V l (U l)†` as its
identity-Pauli part plus its faulty part (eq. (15.35)). Then the noisy circuit `M (ι ∘ V U†)` is the
sum over the Pauli fault paths of eq. (15.34), and the fault-path operators are locally bounded
with the rate `3 ε` (eqs. (15.36)-(15.38), `c = 3`). -/
theorem isLocallyBounded_purified {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]
    {J : Type*} [Fintype J] [DecidableEq J] (M : MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A)
    (hM : ∀ y, ‖M y‖ ≤ ∏ j, ‖y j‖)
    (ι : J → Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ →ₗ[ℂ] A) (hι : ∀ j x, ‖ι j x‖ ≤ ‖x‖)
    (U V : J → Matrix (ZMod 2 × E) (ZMod 2 × E) ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup _ ℂ)
    (hV : ∀ j, V j ∈ Matrix.unitaryGroup _ ℂ) {ε : ℝ} (hε : ∀ j, ‖V j - U j‖ ≤ ε) :
    (∑ Ω : Finset J, M (Ω.piecewise (fun j => ι j (faultPart (V j * (U j)ᴴ)))
        fun j => ι j (idealPart (V j * (U j)ᴴ)))) = M (fun j => ι j (V j * (U j)ᴴ)) ∧
      IsLocallyBounded (fun Ω : Finset J => M (Ω.piecewise (fun j => ι j (faultPart (V j * (U j)ᴴ)))
        fun j => ι j (idealPart (V j * (U j)ᴴ)))) fun _ => 3 * ε := by
  have hsum : ∀ j, ι j (idealPart (V j * (U j)ᴴ)) + ι j (faultPart (V j * (U j)ᴴ)) =
      ι j (V j * (U j)ᴴ) := fun j => by rw [← map_add, idealPart_add_faultPart]
  have hcontr : ∀ j, ‖ι j (idealPart (V j * (U j)ᴴ)) + ι j (faultPart (V j * (U j)ᴴ))‖ ≤ 1 := by
    intro j
    rw [hsum]
    refine (hι j _).trans ?_
    have hVU : V j * (U j)ᴴ ∈ Matrix.unitaryGroup _ ℂ :=
      mul_mem (hV j) (by rw [← star_eq_conjTranspose]; exact Unitary.star_mem (hU j))
    exact l2_opNorm_unitary_le_one hVU
  obtain ⟨h1, h2⟩ := isLocallyBounded_split M hM (fun j => ι j (idealPart (V j * (U j)ᴴ)))
    (fun j => ι j (faultPart (V j * (U j)ᴴ))) hcontr
  refine ⟨h1.trans (by simp only [hsum]), fun S => (h2 S).trans ?_⟩
  refine prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  calc ‖ι j (faultPart (V j * (U j)ᴴ))‖ ≤ ‖faultPart (V j * (U j)ᴴ)‖ := hι j _
    _ ≤ 3 * ‖V j * (U j)ᴴ - 1‖ := norm_faultPart_le _
    _ ≤ 3 * ε := by
        gcongr
        exact (norm_mul_conjTranspose_sub_one_le (hU j)).trans (hε j)

end Purification

/-! ## Part 6: Lemma 15.6 for the error models of Definition 15.2 -/

section ModelLimit

variable {Q B : Type*} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Lemma 15.6 for a `1`-local non-Markovian error model** (Definition 15.2, eqs.
(15.39)-(15.42)). Let the Hamiltonian terms be continuous, the noise strength at most `η` during
the `D ≥ 1` time steps of the computation, and let `cloc τ q` be the location of the circuit that
contains the qubit `q` at the time step `τ`. Then the evolution `U = 𝒯 exp (-i ∫₀ᴰ H)` of computer
and bath is `∑_Ω W_Ω` with fault-path operators locally bounded with the rate `m_L η` at the
location `L`, `m_L` the number of (time step, qubit) pairs of `L`; for locations on at most `m`
qubits lasting one time step, `m_L ≤ m` and this is eq. (15.42), `‖E_Ω‖ ≤ (m η) ^ |Ω|`. -/
theorem Model.exists_faultPathExpansion (M : Model Q B) (hM : M.IsLocal 1) {D : ℕ} (hD : 1 ≤ D)
    (hcS : ContinuousOn M.HS (Set.Icc 0 (D : ℝ))) (hcB : ContinuousOn M.HB (Set.Icc 0 (D : ℝ)))
    (hcT : ∀ T, ContinuousOn (M.HT T) (Set.Icc 0 (D : ℝ))) {η : ℝ}
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) D, M.strengthAt s ≤ η) {Loc : Type*} [Fintype Loc]
    [DecidableEq Loc] (cloc : ℕ → Q → Loc) {r : ℕ} (hQ : Fintype.card Q = r + 1) :
    ∃ W : Finset Loc → Matrix (Idx Q B) (Idx Q B) ℂ,
      ∑ Ω, W Ω = timeOrderedExp M.H D ∧
      IsLocallyBounded W fun L =>
        #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η := by
  let e : Q ≃ Fin (r + 1) := (Fintype.equivFin Q).trans (finCongr hQ)
  have hsa : ∀ (X : ℝ → Matrix (Idx Q B) (Idx Q B) ℂ), (∀ s, (X s).IsHermitian) →
      ∀ s, IsSelfAdjoint (X s) := fun X hX s => hX s
  obtain ⟨W, -, -, -, hsum, hW⟩ := NonMarkovianModel.exists_faultPathExpansion M.HS M.HB
    (fun a => M.HT {e.symm a}) (fun τ a => cloc τ (e.symm a)) hD
    (hsa _ M.isHermitian_HS) (hsa _ M.isHermitian_HB)
    (fun a s => M.isHermitian_HT _ s) hcS hcB (fun a => hcT _)
    (fun a s hs => (M.norm_HT_le_strengthAt _ s).trans (hη s hs))
  refine ⟨W, ?_, ?_⟩
  · rw [hsum]
    congr 1
    funext s
    rw [Model.H, Model.HSB_eq_sum_singleton hM s]
    congr 1
    exact (Equiv.sum_comp e.symm fun q => M.HT {q} s)
  · intro S
    refine (hW S).trans (le_of_eq (prod_congr rfl fun L _ => ?_))
    dsimp only
    unfold locCount
    congr 2
    refine card_nbij' (fun p => (p.1, e.symm p.2)) (fun p => (p.1, e p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      exact hp
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      simpa using hp
    · intro p _
      simp
    · intro p _
      simp

end ModelLimit

end NonMarkovianModel
