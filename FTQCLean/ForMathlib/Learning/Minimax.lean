/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Hedge

/-!
# Von Neumann's minimax theorem via multiplicative weights

A finite two-player zero-sum game has payoff matrix `A : ι → κ → ℝ`. The row player picks a
mixed strategy `p` and wants a small payoff; the column player picks `q` and wants a large one.
Define `upper p = maxⱼ ∑ᵢ pᵢ Aᵢⱼ` (the row player's guaranteed ceiling) and
`lower q = minᵢ ∑ⱼ Aᵢⱼ qⱼ` (the column player's guaranteed floor).

* `Minimax.lower_le_upper` (weak duality): `lower q ≤ upper p` for every pair of strategies.
* `Minimax.exists_approx`: for every `ε > 0` there are strategies with
  `upper p ≤ lower q + ε`.
* `Minimax.minimax` (**von Neumann 1928**): `sup_q lower q = inf_p upper p`.

The proof of `exists_approx` follows Freund and Schapire and needs no fixed-point theorem or LP
duality. The row player runs Hedge (`FTQCLean.ForMathlib.Learning.Hedge`) on the rows. In each
round the column player best-responds to the row player's current distribution. The averages
`p̄` of the Hedge distributions and `q̄` of the best responses satisfy
`upper p̄ ≤ (1/T)·(Hedge loss) ≤ lower q̄ + η + log|ι|/(ηT)` by the regret bound.

## References

* J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928).
* Y. Freund and R. E. Schapire, *Adaptive game playing using multiplicative weights*,
  Games Econom. Behav. 29 (1999).
-/

open Finset Real

namespace Minimax

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ] (A : ι → κ → ℝ)

/-- A probability vector. -/
def IsDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Expected payoff when the row player mixes with `p` and the column player picks `j`. -/
def colPay (p : ι → ℝ) (j : κ) : ℝ := ∑ i, p i * A i j

/-- Expected payoff when the row player picks `i` and the column player mixes with `q`. -/
def rowPay (q : κ → ℝ) (i : ι) : ℝ := ∑ j, A i j * q j

/-- The most the column player can extract against `p`. -/
noncomputable def upper (p : ι → ℝ) : ℝ := univ.sup' univ_nonempty (colPay A p)

/-- The least the row player can concede against `q`. -/
noncomputable def lower (q : κ → ℝ) : ℝ := univ.inf' univ_nonempty (rowPay A q)

/-- **Weak duality**. -/
theorem lower_le_upper {p : ι → ℝ} {q : κ → ℝ} (hp : IsDist p) (hq : IsDist q) :
    lower A q ≤ upper A p := by
  calc lower A q = ∑ i, p i * lower A q := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ ∑ i, p i * rowPay A q i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ i)) (hp.1 i)
    _ = ∑ j, colPay A p j * q j := by
        simp only [rowPay, colPay, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j, upper A p * q j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_sup' _ (mem_univ j)) (hq.1 j)
    _ = upper A p := by rw [← mul_sum, hq.2, mul_one]

/-- A best response of the column player to `p`. -/
noncomputable def br (p : ι → ℝ) : κ :=
  (exists_max_image univ (colPay A p) univ_nonempty).choose

omit [Nonempty ι] in
theorem upper_eq_br (p : ι → ℝ) : upper A p = colPay A p (br A p) :=
  le_antisymm (sup'_le _ _ fun j _ =>
      (exists_max_image univ (colPay A p) univ_nonempty).choose_spec.2 j (mem_univ j))
    (le_sup' _ (mem_univ _))

/-- Hedge's distribution for the cumulative loss vector `C`. -/
noncomputable def soft (η : ℝ) (C : ι → ℝ) (i : ι) : ℝ :=
  exp (-η * C i) / ∑ i', exp (-η * C i')

/-- Cumulative row losses when the row player runs Hedge and the column player best-responds. -/
noncomputable def cumC (η : ℝ) : ℕ → ι → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun i => cumC η t i + A i (br A (soft η (cumC η t)))

/-- The column played in round `t`. -/
noncomputable def col (η : ℝ) (t : ℕ) : κ := br A (soft η (cumC A η t))

/-- The loss sequence seen by Hedge. -/
noncomputable def loss (η : ℝ) (t : ℕ) (i : ι) : ℝ := A i (col A η t)

omit [Nonempty ι] in
theorem cumC_eq (η : ℝ) (t : ℕ) : cumC A η t = Hedge.cum (loss A η) t := by
  induction t with
  | zero => funext i; simp [cumC, Hedge.cum]
  | succ t ih =>
    funext i
    simp only [cumC, Hedge.cum, sum_range_succ, loss, col]
    rw [ih]
    rfl

omit [Nonempty ι] in
theorem prob_eq (η : ℝ) (t : ℕ) : Hedge.prob η (loss A η) t = soft η (cumC A η t) := by
  funext i
  simp only [Hedge.prob, Hedge.wt, Hedge.tot, soft, cumC_eq]

/-- **Approximate minimax**: for every `ε > 0` there are strategies with
`upper p ≤ lower q + ε`. -/
theorem exists_approx (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ι → ℝ, ∃ q : κ → ℝ, IsDist p ∧ IsDist q ∧ upper A p ≤ lower A q + ε := by
  classical
  set η : ℝ := min 1 (ε / 2)
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : η ≤ ε / 2 := min_le_right _ _
  have hL : 0 ≤ log (Fintype.card ι) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  set T : ℕ := ⌈2 * log (Fintype.card ι) / (η * ε)⌉₊ + 1
  have hT : (0 : ℝ) < T := by positivity
  have hTL : log (Fintype.card ι) / η / T ≤ ε / 2 := by
    have h1 : 2 * log (Fintype.card ι) / (η * ε) ≤ T := by
      have := Nat.le_ceil (2 * log (Fintype.card ι) / (η * ε)); push_cast [T]; linarith
    rw [div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h1
    nlinarith
  have hℓ : ∀ t i, 0 ≤ loss A η t i ∧ loss A η t i ≤ 1 := fun t i => hA i _
  set P : ℕ → ι → ℝ := fun t => soft η (cumC A η t)
  refine ⟨fun i => (∑ t ∈ range T, P t i) / T,
    fun j => (∑ t ∈ range T, if col A η t = j then (1 : ℝ) else 0) / T, ⟨fun i => ?_, ?_⟩,
    ⟨fun j => ?_, ?_⟩, ?_⟩
  · refine div_nonneg (sum_nonneg fun t _ => ?_) hT.le
    change 0 ≤ soft η (cumC A η t) i
    rw [← prob_eq]
    exact div_nonneg (exp_pos _).le (Hedge.tot_pos t).le
  · rw [← sum_div, sum_comm]
    have : ∀ t, ∑ i, P t i = 1 := fun t => by
      change ∑ i, soft η (cumC A η t) i = 1
      rw [← prob_eq]
      exact Hedge.sum_prob t
    simp only [this, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact div_self hT.ne'
  · exact div_nonneg (sum_nonneg fun t _ => by split_ifs <;> norm_num) hT.le
  · rw [← sum_div, sum_comm]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact div_self hT.ne'
  -- the Hedge loss equals the sum of the best-response values
  have halg : Hedge.alg η (loss A η) T = ∑ t ∈ range T, upper A (P t) := by
    refine sum_congr rfl fun t _ => ?_
    rw [upper_eq_br, Hedge.roundLoss, prob_eq]
    rfl
  have hup : upper A (fun i => (∑ t ∈ range T, P t i) / T) ≤
      Hedge.alg η (loss A η) T / T := by
    refine sup'_le _ _ fun j _ => ?_
    rw [halg]
    calc colPay A (fun i => (∑ t ∈ range T, P t i) / T) j
        = (∑ t ∈ range T, colPay A (P t) j) / T := by
          simp only [colPay, sum_div, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring
      _ ≤ (∑ t ∈ range T, upper A (P t)) / T :=
          div_le_div_of_nonneg_right (sum_le_sum fun t _ => le_sup' _ (mem_univ j)) hT.le
  have hrow : ∀ i, rowPay A (fun j => (∑ t ∈ range T,
      if col A η t = j then (1 : ℝ) else 0) / T) i = Hedge.cum (loss A η) T i / T := by
    intro i
    simp only [rowPay, Hedge.cum, loss, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  have key : ∀ i, Hedge.alg η (loss A η) T / T - ε ≤ rowPay A (fun j => (∑ t ∈ range T,
      if col A η t = j then (1 : ℝ) else 0) / T) i := by
    intro i
    rw [hrow]
    have hr := Hedge.regret_le hℓ hη0 hη1 T i
    calc Hedge.alg η (loss A η) T / T - ε
        ≤ (Hedge.cum (loss A η) T i + η * T + log (Fintype.card ι) / η) / T - ε := by
          gcongr
      _ = Hedge.cum (loss A η) T i / T + η + log (Fintype.card ι) / η / T - ε := by
          rw [add_div, add_div, mul_div_cancel_right₀ _ hT.ne']
      _ ≤ Hedge.cum (loss A η) T i / T := by linarith
  have hlow := le_inf' univ_nonempty _ fun i (_ : i ∈ univ) => key i
  simp only [lower] at hlow ⊢
  linarith

theorem isDist_unif : IsDist (fun _ : ι => (1 : ℝ) / Fintype.card ι) := by
  refine ⟨fun _ => by positivity, ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- **Von Neumann's minimax theorem**: the column player's best guaranteed floor equals the row
player's best guaranteed ceiling. -/
theorem minimax (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) :
    sSup {v | ∃ q : κ → ℝ, IsDist q ∧ lower A q = v} =
      sInf {v | ∃ p : ι → ℝ, IsDist p ∧ upper A p = v} := by
  have hne1 : {v | ∃ q : κ → ℝ, IsDist q ∧ lower A q = v}.Nonempty :=
    ⟨_, _, isDist_unif, rfl⟩
  have hne2 : {v | ∃ p : ι → ℝ, IsDist p ∧ upper A p = v}.Nonempty :=
    ⟨_, _, isDist_unif, rfl⟩
  have hbdd1 : BddAbove {v | ∃ q : κ → ℝ, IsDist q ∧ lower A q = v} :=
    ⟨_, fun _ ⟨_, hq, h⟩ => h ▸ lower_le_upper A isDist_unif hq⟩
  have hbdd2 : BddBelow {v | ∃ p : ι → ℝ, IsDist p ∧ upper A p = v} :=
    ⟨_, fun _ ⟨_, hp, h⟩ => h ▸ lower_le_upper A hp isDist_unif⟩
  refine le_antisymm (csSup_le hne1 fun v ⟨q, hq, hv⟩ => le_csInf hne2 fun w ⟨p, hp, hw⟩ =>
    hv ▸ hw ▸ lower_le_upper A hp hq) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨p, q, hp, hq, h⟩ := exists_approx A hA hε
  calc sInf {v | ∃ p : ι → ℝ, IsDist p ∧ upper A p = v} ≤ upper A p :=
        csInf_le hbdd2 ⟨p, hp, rfl⟩
    _ ≤ lower A q + ε := h
    _ ≤ _ := by gcongr; exact le_csSup hbdd1 ⟨q, hq, rfl⟩

end Minimax
