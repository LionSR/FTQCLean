/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.Line.UnivPaths
/-!
# Universal circuits that tolerate fault paths

Gottesman, Section 13.4 with Section 15.8.3. On the line the non-Clifford resources are raw
states encoded by unprotected circuits, so a logical circuit with a magic register is run with
faults of amplitude of the order of the physical one on the first waits of its register, and
with faults of vanishing amplitude elsewhere. The logical circuit must itself remove the
former: it distills. This file states what the threshold theorem needs of the logical circuit,
for fault-path operators rather than probabilities: a family of fault paths that the circuit
tolerates (Pauli faults confined to them never give an outcome that the ideal circuit does not
give) whose complement has small amplitude for every locally bounded family of operators.

## Main definitions

* `BS5Tower.UCirc.faultLaw`: the outcome distribution of a universal circuit with Pauli
  faults.
* `BS5Tower.UCirc.IsTolerant`: the circuit tolerates fault paths up to the amplitude `η` for
  the rates `r`.
* `BS5Tower.cellBad`, `BS5Tower.cellRate`: the cells with more faults than a threshold, and
  their amplitude.

## Main statements

* `BS5Tower.UCirc.isTolerant_empty`: every circuit tolerates the empty fault path, with
  `η = ∏ (1 + r l) - 1`.
* `BS5Tower.UCirc.isTolerant_of_bad`: a circuit tolerates the fault paths with no bad cell.
* `BS5Tower.isLocallyBounded_cellBad`: the cells with more than `t` faults are locally bounded
  with the amplitude `cellRate`, of order `t + 1` in the rates (one round of distillation).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (magic state distillation), Section 15.8.3 (eqs. (15.97)-(15.102), p. 316).
-/

open Finset Matrix
open CSSTower (Circuit Op Fault)
open CSSInput (recDistI bornLawI rebase)

universe u

namespace BS5Tower

variable {Out : Type}

/-- **The outcome distribution of a universal circuit with Pauli faults `G`**: the Born rule on
the records, every record in the circuit with the bases chosen on it. -/
noncomputable def UCirc.faultLaw [DecidableEq Out] (A : UCirc Out) (G : A.C.L → Fault)
    (x : Out) : ℝ :=
  ∑ κ, if A.C.readout κ = x then recDistI (rebase A.C (A.bas κ)) A.ρ G κ else 0

/-- Without faults it is the ideal outcome distribution. -/
theorem UCirc.faultLaw_zero [DecidableEq Out] (A : UCirc Out) : A.faultLaw 0 = A.bornLaw :=
  rfl

/-- **A universal circuit tolerates fault paths up to the amplitude `η`, for the rates `r`**:
there is a family `𝒯` of fault paths such that Pauli faults confined to a path of `𝒯` never
give an outcome that the ideal circuit does not give, and such that, for every family of
operators `W` on the fault paths locally bounded with the rates `r`, the paths outside `𝒯` sum
to at most `η` in norm. A circuit that distills its magic states tolerates the faults of
their preparation: `r` is then large on the first waits of the register. -/
def UCirc.IsTolerant [DecidableEq Out] (A : UCirc Out) (r : A.C.L → ℝ) (η : ℝ) : Prop :=
  ∃ 𝒯 : Finset (Finset A.C.L),
    (∀ Ω ∈ 𝒯, ∀ G : A.C.L → Fault, (∀ l, l ∉ Ω → G l = 0) →
      ∀ x, A.bornLaw x = 0 → A.faultLaw G x = 0) ∧
    ∀ (E : Type u) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (W : Finset A.C.L → E),
      IsLocallyBounded W r → ‖∑ Ω ∈ 𝒯ᶜ, W Ω‖ ≤ η

theorem UCirc.IsTolerant.mono [DecidableEq Out] {A : UCirc Out} {r : A.C.L → ℝ} {η η' : ℝ}
    (h : A.IsTolerant.{u} r η) (hη : η ≤ η') : A.IsTolerant.{u} r η' := by
  obtain ⟨𝒯, h1, h2⟩ := h
  exact ⟨𝒯, h1, fun E _ _ W hW => (h2 E W hW).trans hη⟩

/-- **Every circuit tolerates the empty fault path** (eqs. (15.97)-(15.102)): the nonempty
fault paths have amplitude at most `∏ (1 + r l) - 1`. This is the circuit run with its raw
magic states, without distillation. -/
theorem UCirc.isTolerant_empty [DecidableEq Out] (A : UCirc Out) (r : A.C.L → ℝ) :
    A.IsTolerant.{u} r (∏ l, (1 + r l) - 1) := by
  refine ⟨{∅}, fun Ω hΩ G hG x hx => ?_, fun E _ _ W hW => ?_⟩
  · obtain rfl := mem_singleton.mp hΩ
    obtain rfl : G = 0 := funext fun l => hG l (notMem_empty l)
    exact hx
  · have h := NonMarkovianThreshold.norm_sum_nonempty_le hW
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine sum_congr (Finset.ext fun Ω => ?_) fun _ _ => rfl
    simp only [mem_compl, mem_singleton, mem_filter, mem_univ, true_and]
    exact ne_empty_iff_nonempty

/-- **A circuit tolerates the fault paths without bad cells.** Let `b` send a fault path to its
set of bad cells. If the operators of the bad cells are locally bounded with the rates `r'`
whenever the fault-path operators are with the rates `r`, and Pauli faults confined to a path
without bad cells never give an outcome that the ideal circuit does not give, the circuit
tolerates fault paths up to `∏ (1 + r' c) - 1`. -/
theorem UCirc.isTolerant_of_bad [DecidableEq Out] (A : UCirc Out) {Cell : Type} [Fintype Cell]
    [DecidableEq Cell] (b : Finset A.C.L → Finset Cell) {r : A.C.L → ℝ} {r' : Cell → ℝ}
    (hloc : ∀ (E : Type u) [SeminormedAddCommGroup E] [NormedSpace ℝ E] (W : Finset A.C.L → E),
      IsLocallyBounded W r → IsLocallyBounded (fun Ω' => ∑ Ω with b Ω = Ω', W Ω) r')
    (hsem : ∀ Ω, b Ω = ∅ → ∀ G : A.C.L → Fault, (∀ l, l ∉ Ω → G l = 0) →
      ∀ x, A.bornLaw x = 0 → A.faultLaw G x = 0) :
    A.IsTolerant.{u} r (∏ c, (1 + r' c) - 1) := by
  refine ⟨univ.filter fun Ω => b Ω = ∅, fun Ω hΩ => hsem Ω (mem_filter.mp hΩ).2,
    fun E _ _ W hW => ?_⟩
  have h := NonMarkovianThreshold.norm_sum_nonempty_le (hloc E W hW)
  rw [sum_fiberwise_eq_sum_filter] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr (Finset.ext fun Ω => ?_) fun _ _ => rfl
  simp

/-! ### Cells with more faults than a threshold -/

section Cells

variable {L Cell : Type}

/-- **The bad cells of a fault path**: the cells `c` with more than `t c` faulty locations. -/
def cellBad [DecidableEq L] [Fintype Cell] (cell : Cell → Finset L) (t : Cell → ℕ)
    (Φ : Finset L) : Finset Cell :=
  univ.filter fun c => t c < #(Φ ∩ cell c)

/-- **The amplitude of a bad cell**: the sum over the sets `T` of more than `t c` locations of
the cell of `C(|T| - 1, t c) ∏_{l ∈ T} r l`; of order `t c + 1` in the rates. -/
noncomputable def cellRate (cell : Cell → Finset L) (t : Cell → ℕ) (r : L → ℝ) (c : Cell) : ℝ :=
  ∑ T ∈ (cell c).powerset with t c < #T, ((#T - 1).choose (t c) : ℝ) * ∏ l ∈ T, r l

theorem cellRate_nonneg (cell : Cell → Finset L) (t : Cell → ℕ) {r : L → ℝ} (hr : ∀ l, 0 ≤ r l)
    (c : Cell) : 0 ≤ cellRate cell t r c :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun l _ => hr l)

/-- The coefficient of a set of `m` elements in the expansion of the indicator of having more
than `t` elements over subsets: `(-1) ^ (m - t - 1) C(m - 1, t)` if `t < m`, and `0`
otherwise. -/
private def gtCoeff (t m : ℕ) : ℤ :=
  if t < m then (-1) ^ (m - t - 1) * ((m - 1).choose t : ℤ) else 0

/-- Pascal's rule for the coefficients `gtCoeff`. -/
private theorem gtCoeff_succ_succ (s m : ℕ) :
    gtCoeff (s + 1) (m + 1) = gtCoeff s m - gtCoeff (s + 1) m := by
  unfold gtCoeff
  rcases lt_trichotomy m (s + 1) with h | rfl | h
  · simp [show ¬s + 1 < m + 1 by omega, show ¬s < m by omega, show ¬s + 1 < m by omega]
  · simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp only [show s + 1 < s + 1 + j + 1 + 1 by omega, show s < s + 1 + j + 1 by omega,
      show s + 1 < s + 1 + j + 1 by omega, ↓reduceIte,
      show s + 1 + j + 1 + 1 - (s + 1) - 1 = j + 1 by omega,
      show s + 1 + j + 1 - s - 1 = j + 1 by omega, show s + 1 + j + 1 - (s + 1) - 1 = j by omega,
      show s + 1 + j + 1 + 1 - 1 = s + j + 1 + 1 by omega,
      show s + 1 + j + 1 - 1 = s + j + 1 by omega, Nat.choose_succ_succ (s + j + 1) s]
    push_cast
    ring

/-- The coefficient `gtCoeff 0 (m + 1)` is `(-1) ^ m`. -/
private theorem gtCoeff_zero_succ (m : ℕ) : gtCoeff 0 (m + 1) = (-1) ^ m := by
  simp [gtCoeff]

/-- **The indicator of having more than `t` elements, expanded over subsets**: the coefficients
`gtCoeff t` sum over the subsets of `X` to `1` if `X` has more than `t` elements and to `0`
otherwise. -/
private theorem sum_powerset_gtCoeff {α : Type*} (X : Finset α) (t : ℕ) :
    ∑ T ∈ X.powerset, gtCoeff t #T = if t < #X then 1 else 0 := by
  classical
  induction X using Finset.induction_on generalizing t with
  | empty => simp [gtCoeff]
  | insert x X hx ih =>
    have hc : ∀ T ∈ X.powerset, #(insert x T) = #T + 1 := fun T hT =>
      card_insert_of_notMem fun h => hx (mem_powerset.mp hT h)
    rw [sum_powerset_insert hx, sum_congr rfl fun T hT => congrArg (gtCoeff t) (hc T hT), ih,
      card_insert_of_notMem hx]
    cases t with
    | zero =>
      simp only [gtCoeff_zero_succ, sum_powerset_neg_one_pow_card]
      by_cases h : X = ∅
      · simp [h]
      · simp [h, card_pos.mpr (nonempty_of_ne_empty h)]
    | succ s =>
      simp only [gtCoeff_succ_succ, sum_sub_distrib, ih, Nat.add_lt_add_iff_right]
      ring

/-- The absolute value of the coefficient `gtCoeff t m` is `C(m - 1, t)` if `t < m`. -/
private theorem norm_gtCoeff (t m : ℕ) :
    ‖(gtCoeff t m : ℝ)‖ = if t < m then ((m - 1).choose t : ℝ) else 0 := by
  unfold gtCoeff
  split_ifs <;> simp

variable [Fintype L] [DecidableEq L] [Fintype Cell] [DecidableEq Cell] {E : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inductive form of `isLocallyBounded_cellBad`: the fault paths containing `U` with more
than `t c` faults in every cell `c ∈ S` sum to at most `(∏ c ∈ S, cellRate c) ∏ l ∈ U, r l` in
norm, when `U` meets none of these cells. -/
private theorem norm_sum_cellBad_le (cell : Cell → Finset L)
    (hd : ∀ a b, a ≠ b → Disjoint (cell a) (cell b)) (t : Cell → ℕ) {r : L → ℝ}
    {W : Finset L → E} (hW : IsLocallyBounded W r) (S : Finset Cell) :
    ∀ U : Finset L, (∀ c ∈ S, Disjoint U (cell c)) →
      ‖∑ Ω with U ⊆ Ω ∧ ∀ c ∈ S, t c < #(Ω ∩ cell c), W Ω‖ ≤
        (∏ c ∈ S, cellRate cell t r c) * ∏ l ∈ U, r l := by
  induction S using Finset.induction_on with
  | empty =>
    intro U _
    simpa using hW U
  | insert c S hc ih =>
    intro U hU
    have hexp : ∑ Ω with U ⊆ Ω ∧ ∀ c' ∈ insert c S, t c' < #(Ω ∩ cell c'), W Ω =
        ∑ T ∈ (cell c).powerset, gtCoeff (t c) #T •
          ∑ Ω with U ∪ T ⊆ Ω ∧ ∀ c' ∈ S, t c' < #(Ω ∩ cell c'), W Ω := by
      calc _ = ∑ Ω with U ⊆ Ω ∧ ∀ c' ∈ S, t c' < #(Ω ∩ cell c'),
            (if t c < #(Ω ∩ cell c) then (1 : ℤ) else 0) • W Ω := by
            simp only [ite_smul, one_smul, zero_smul]
            rw [← sum_filter, filter_filter]
            refine sum_congr (filter_congr fun Ω _ => ?_) fun _ _ => rfl
            simp only [forall_mem_insert]
            tauto
        _ = ∑ Ω with U ⊆ Ω ∧ ∀ c' ∈ S, t c' < #(Ω ∩ cell c'),
            ∑ T ∈ (Ω ∩ cell c).powerset, gtCoeff (t c) #T • W Ω := by
            refine sum_congr rfl fun Ω _ => ?_
            rw [← sum_powerset_gtCoeff, sum_smul]
        _ = ∑ T ∈ (cell c).powerset, ∑ Ω with U ∪ T ⊆ Ω ∧ ∀ c' ∈ S, t c' < #(Ω ∩ cell c'),
            gtCoeff (t c) #T • W Ω := by
            refine sum_comm' fun Ω T => ?_
            simp only [mem_filter, mem_univ, true_and, mem_powerset, subset_inter_iff,
              union_subset_iff]
            tauto
        _ = _ := sum_congr rfl fun T _ => (smul_sum ..).symm
    rw [hexp]
    calc _ ≤ ∑ T ∈ (cell c).powerset, ‖gtCoeff (t c) #T •
            ∑ Ω with U ∪ T ⊆ Ω ∧ ∀ c' ∈ S, t c' < #(Ω ∩ cell c'), W Ω‖ := norm_sum_le _ _
      _ ≤ ∑ T ∈ (cell c).powerset, if t c < #T then ((#T - 1).choose (t c) : ℝ) *
            ((∏ c ∈ S, cellRate cell t r c) * ∏ l ∈ U ∪ T, r l) else 0 := by
          refine sum_le_sum fun T hT => ?_
          rw [norm_zsmul ℝ, norm_gtCoeff]
          split_ifs
          · refine mul_le_mul_of_nonneg_left (ih _ fun c' hc' => ?_) (Nat.cast_nonneg _)
            exact disjoint_union_left.mpr ⟨hU c' (mem_insert_of_mem hc'),
              (hd c' c (ne_of_mem_of_not_mem hc' hc)).symm.mono_left (mem_powerset.mp hT)⟩
          · rw [zero_mul]
      _ = (∏ c ∈ insert c S, cellRate cell t r c) * ∏ l ∈ U, r l := by
          rw [← sum_filter, prod_insert hc, cellRate, mul_assoc, sum_mul]
          refine sum_congr rfl fun T hT => ?_
          rw [prod_union ((hU c (mem_insert_self c S)).mono_right
            (mem_powerset.mp (mem_filter.mp hT).1))]
          ring

-- The bound holds for rates of any sign: only the norms of the superset sums are bounded.
set_option linter.unusedVariables false in
/-- **Cells with more than `t` faults are locally bounded** (the counting of eq. (15.67) for
arbitrary disjoint cells and rates): if the fault-path operators are locally bounded with the
rates `r` and the cells are pairwise disjoint, the operators of the sets of bad cells are
locally bounded with the amplitudes `cellRate`. One round of a distillation protocol that
detects `t` faulty inputs is a family of such cells. -/
theorem isLocallyBounded_cellBad (cell : Cell → Finset L)
    (hd : ∀ a b, a ≠ b → Disjoint (cell a) (cell b)) (t : Cell → ℕ) {r : L → ℝ}
    (hr : ∀ l, 0 ≤ r l) {W : Finset L → E} (hW : IsLocallyBounded W r) :
    IsLocallyBounded (fun Ω' => ∑ Ω with cellBad cell t Ω = Ω', W Ω) (cellRate cell t r) := by
  intro S
  rw [sum_fiberwise_eq_sum_filter]
  have h := norm_sum_cellBad_le cell hd t hW S ∅ fun _ _ => disjoint_empty_left _
  rw [prod_empty, mul_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr (filter_congr fun Ω _ => ?_) fun _ _ => rfl
  simp [cellBad, subset_iff]

end Cells

end BS5Tower
