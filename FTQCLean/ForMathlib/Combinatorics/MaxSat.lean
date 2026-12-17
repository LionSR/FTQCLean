/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.LovaszLocalLemmaApps
import Mathlib.Algebra.BigOperators.Fin

/-!
# MAX-SAT: random assignments and the method of conditional expectations

Clause `i` of a CNF formula has variable set `X i` and is falsified exactly by the assignments
agreeing with the pattern `σ i` on `X i` (the representation of `LLL.exists_satisfying`).

* `MaxSat.sum_numSat`: summed over all `2^n` assignments, the number of satisfied clauses is
  `∑_i (2^n - 2^{n - |X i|})`; i.e. a uniformly random assignment satisfies clause `i` with
  probability `1 - 2^{-|X i|}`.
* `MaxSat.exists_good` (Johnson 1974): some assignment satisfies at least
  `∑_i (1 - 2^{-|X i|})` clauses; with clauses of size `≥ k`, at least `(1 - 2^{-k}) m`.
* `MaxSat.satisfiable_of_lt`: a CNF with fewer than `2^k` clauses, each of size `≥ k`, is
  satisfiable.
* `MaxSat.avg_le_greedy`: the **method of conditional expectations** — fixing the variables one at
  a time, each time to the value with the larger conditional average, finds an assignment at
  least as good as the average, for any objective `F : (Fin n → Bool) → ℝ`.
* `MaxSat.greedy_good`: so the greedy derandomisation achieves Johnson's bound.

## References

* D. S. Johnson, *Approximation algorithms for combinatorial problems*, J. Comput. System Sci. 9
  (1974).
* N. Alon, J. Spencer, *The Probabilistic Method*, §16.1.
-/

namespace MaxSat

open Finset

section Count

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]
  (X : ι → Finset V) (σ : ι → V → Bool)

/-- Clause `i` is satisfied by `ω`. -/
abbrev Sat (ω : V → Bool) (i : ι) : Prop := ∃ v ∈ X i, ω v ≠ σ i v

/-- Number of clauses satisfied by `ω`. -/
def numSat (ω : V → Bool) : ℕ := #(univ.filter fun i => Sat X σ ω i)

omit [Fintype ι] in
/-- Number of assignments satisfying clause `i`. -/
lemma card_sat (i : ι) :
    (#(univ.filter fun ω : V → Bool => Sat X σ ω i) : ℝ) =
      2 ^ Fintype.card V - 2 ^ Fintype.card V / 2 ^ #(X i) := by
  have hcompl := card_filter_add_card_filter_not
    (s := (univ : Finset (V → Bool))) (fun ω => Sat X σ ω i)
  have hneg : (univ.filter fun ω : V → Bool => ¬ Sat X σ ω i) =
      univ.filter fun ω : V → Bool => ∀ v ∈ X i, ω v = σ i v := by
    ext ω
    simp [Sat]
  rw [hneg, card_univ] at hcompl
  have hfal := LLL.card_filter_eq_on (X i) (σ i)
  simp only [Fintype.card_fun, Fintype.card_bool] at hcompl hfal
  have h2 : (0 : ℝ) < 2 ^ #(X i) := by positivity
  have hfal' : (#(univ.filter fun ω : V → Bool => ∀ v ∈ X i, ω v = σ i v) : ℝ) =
      2 ^ Fintype.card V / 2 ^ #(X i) := by
    rw [eq_div_iff h2.ne']
    exact_mod_cast hfal
  have : (#(univ.filter fun ω : V → Bool => Sat X σ ω i) : ℝ) +
      #(univ.filter fun ω : V → Bool => ∀ v ∈ X i, ω v = σ i v) = 2 ^ Fintype.card V := by
    exact_mod_cast hcompl
  rw [hfal'] at this
  linarith

/-- **Expected number of satisfied clauses.** -/
theorem sum_numSat :
    ∑ ω : V → Bool, (numSat X σ ω : ℝ) =
      ∑ i, (2 ^ Fintype.card V - 2 ^ Fintype.card V / 2 ^ #(X i)) := by
  simp only [numSat, card_filter]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_sat X σ i, card_filter]
  push_cast
  rfl

omit [Fintype V] [DecidableEq V] in
/-- **Johnson's bound**: some assignment satisfies `∑_i (1 - 2^{-|X i|})` clauses. -/
theorem exists_good [Finite V] :
    ∃ ω : V → Bool, ∑ i, (1 - 1 / 2 ^ #(X i) : ℝ) ≤ numSat X σ ω := by
  classical
  have := Fintype.ofFinite V
  by_contra h
  simp only [not_exists, not_le] at h
  have hN : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
  have hlt := sum_lt_sum_of_nonempty (s := (univ : Finset (V → Bool))) univ_nonempty
    fun ω _ => h ω
  rw [sum_numSat, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul] at hlt
  have : ∑ i, (2 ^ Fintype.card V - 2 ^ Fintype.card V / 2 ^ #(X i) : ℝ) =
      (2 ^ Fintype.card V : ℕ) * ∑ i, (1 - 1 / 2 ^ #(X i) : ℝ) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [this] at hlt
  exact lt_irrefl _ hlt

omit [Fintype V] [DecidableEq V] in
/-- With clauses of size at least `k`, some assignment satisfies a `1 - 2^{-k}` fraction. -/
theorem exists_good_k [Finite V] {k : ℕ} (hk : ∀ i, k ≤ #(X i)) :
    ∃ ω : V → Bool, (Fintype.card ι : ℝ) * (1 - 1 / 2 ^ k) ≤ numSat X σ ω := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ω, hω⟩ := exists_good X σ
  refine ⟨ω, le_trans ?_ hω⟩
  calc (Fintype.card ι : ℝ) * (1 - 1 / 2 ^ k) = ∑ _i : ι, (1 - 1 / 2 ^ k : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => ?_
  have : (1 : ℝ) / 2 ^ #(X i) ≤ 1 / 2 ^ k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (hk i))
  linarith

omit [Fintype V] [DecidableEq V] in
/-- **Fewer than `2^k` clauses of size `≥ k` are always satisfiable.** -/
theorem satisfiable_of_lt [Finite V] {k : ℕ} (hk : ∀ i, k ≤ #(X i))
    (hm : Fintype.card ι < 2 ^ k) :
    ∃ ω : V → Bool, ∀ i, Sat X σ ω i := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨ω, hω⟩ := exists_good_k X σ hk
  refine ⟨ω, fun i => ?_⟩
  by_contra hi
  have hle : numSat X σ ω + 1 ≤ Fintype.card ι := by
    unfold numSat
    rw [← card_univ]
    have : univ.filter (fun j => Sat X σ ω j) ⊂ univ :=
      ⟨filter_subset _ _, fun h => hi (mem_filter.mp (h (mem_univ i))).2⟩
    exact card_lt_card this
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have hm' : (Fintype.card ι : ℝ) < 2 ^ k := by exact_mod_cast hm
  have : (Fintype.card ι : ℝ) * (1 - 1 / 2 ^ k) = Fintype.card ι - Fintype.card ι / 2 ^ k := by
    ring
  rw [this] at hω
  have h1 : (Fintype.card ι : ℝ) / 2 ^ k < 1 := (div_lt_one hpos).mpr hm'
  have h2 : ((numSat X σ ω : ℕ) : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hle
  linarith

end Count

section CondExp

/-- The average of `F` over all assignments. -/
noncomputable def avg {n : ℕ} (F : (Fin n → Bool) → ℝ) : ℝ := (∑ x, F x) / 2 ^ n

/-- The method of conditional expectations: fix the first variable to the value with the larger
conditional average, then recurse. -/
noncomputable def greedy : (n : ℕ) → ((Fin n → Bool) → ℝ) → (Fin n → Bool)
  | 0, _ => Fin.elim0
  | n + 1, F =>
    let c : Bool :=
      decide (avg (fun x => F (Fin.cons false x)) ≤ avg (fun x => F (Fin.cons true x)))
    Fin.cons c (greedy n fun x => F (Fin.cons c x))

lemma avg_succ {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    avg F = (avg (fun x => F (Fin.cons false x)) + avg (fun x => F (Fin.cons true x))) / 2 := by
  unfold avg
  have hsplit : ∑ x : Fin (n + 1) → Bool, F x =
      ∑ x : Fin n → Bool, F (Fin.cons false x) + ∑ x : Fin n → Bool, F (Fin.cons true x) := by
    rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => F (Fin.cons p.1 p.2)) F
      (fun p => rfl), Fintype.sum_prod_type]
    simp [add_comm]
  rw [hsplit, pow_succ]
  field_simp

/-- **Conditional expectations never lose**: the greedy assignment is at least the average. -/
theorem avg_le_greedy : ∀ (n : ℕ) (F : (Fin n → Bool) → ℝ), avg F ≤ F (greedy n F)
  | 0, F => by
    unfold avg
    simp only [pow_zero, div_one, Fintype.sum_unique]
    exact le_of_eq (congrArg F (Subsingleton.elim _ _))
  | n + 1, F => by
    rw [avg_succ]
    simp only [greedy]
    set a := avg (fun x => F (Fin.cons false x))
    set b := avg (fun x => F (Fin.cons true x))
    by_cases hab : a ≤ b
    · simp only [hab, decide_true]
      have := avg_le_greedy n (fun x => F (Fin.cons true x))
      linarith
    · simp only [hab, decide_false]
      have := avg_le_greedy n (fun x => F (Fin.cons false x))
      linarith

/-- **Derandomised Johnson**: the method of conditional expectations finds an assignment
satisfying at least `∑_i (1 - 2^{-|X i|})` clauses. -/
theorem greedy_good {n : ℕ} {ι : Type*} [Fintype ι] (X : ι → Finset (Fin n))
    (σ : ι → Fin n → Bool) :
    ∑ i, (1 - 1 / 2 ^ #(X i) : ℝ) ≤
      numSat X σ (greedy n fun ω => (numSat X σ ω : ℝ)) := by
  refine le_trans ?_ (avg_le_greedy n fun ω => (numSat X σ ω : ℝ))
  unfold avg
  rw [sum_numSat, le_div_iff₀ (by positivity), sum_mul]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [Fintype.card_fin]
  ring

end CondExp

end MaxSat
