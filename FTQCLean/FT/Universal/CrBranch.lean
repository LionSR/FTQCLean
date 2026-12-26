/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.GateSet

/-!
# The branches of the classical records

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (item 5:
measurements at any time, with free and flawless classical computation on their outcomes
controlling later gates) and Theorem 10.4 (L8775).

An ideal circuit with intermediate measurements whose gates are chosen by the classical records
is run on the branches of the records: `Ψ ρ` is the unnormalised state of the register on the
branch in which the records are `ρ`. A step is either a unitary chosen by the records or the
`Z` measurement of a qubit written into a record slot. Two runs whose unitaries are close step
by step, up to a global phase per step, have close outcome laws.

## Main definitions

* `CRec.BStep`, `CRec.bStep`, `CRec.brRun`, `CRec.brLaw`: steps, runs and outcome laws.
* `CRec.BClose`: two steps within `δ` of each other.
* `CRec.brVec`: the branches as one vector of the Euclidean space of records and states.

## Main statements

* `CRec.statDist_brLaw_le`: close runs have close outcome laws.
* `CRec.brRun_append_units`: consecutive unitaries are one step.
* `CRec.isProbDist_brLaw`: the outcome law is a probability distribution.
-/

open Finset Matrix

namespace CRec

variable {ι R : Type}

/-- **A step of a run on the branches of the records**: a unitary chosen by the records, or the
`Z` measurement of the qubit `q` written into the record slot `s`. -/
inductive BStep (ι R : Type) : Type
  /-- The matrix `U ρ` on the branch with the records `ρ`. -/
  | unit (U : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ)
  /-- The `Z` measurement of `q`, its outcome written into the slot `s`. -/
  | meas (q : ι) (s : R)

/-- The record slot a step writes. -/
def BStep.slot : BStep ι R → Option R
  | .unit _ => none
  | .meas _ s => some s

variable [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]

/-- **The unitary steps**: every matrix chosen by the records is unitary. -/
def BUnitary (c : List (BStep ι R)) : Prop :=
  ∀ U, BStep.unit U ∈ c → ∀ ρ, U ρ ∈ Matrix.unitaryGroup (ι → F2) ℂ

/-- **One step on the branches**: a unitary acts on every branch as the matrix chosen by its
records; the measurement of `q` into the slot `s` sends the branch with `ρ s = 0` to the two
branches of its outcome, leaving `q` in the measured basis state. -/
noncomputable def bStep : BStep ι R → ((R → F2) → (ι → F2) → ℂ) → (R → F2) → (ι → F2) → ℂ
  | .unit U, Ψ => fun ρ => U ρ *ᵥ Ψ ρ
  | .meas q s, Ψ => fun ρ x => if x q = ρ s then Ψ (Function.update ρ s 0) x else 0

/-- **The branches after a list of steps**, from `|0…0⟩` with every record `0`. -/
noncomputable def brRun (c : List (BStep ι R)) : (R → F2) → (ι → F2) → ℂ :=
  c.foldl (fun Ψ a => bStep a Ψ) fun ρ x => if ρ = 0 ∧ x = 0 then 1 else 0

/-- **The outcome law of a run**: the final `Z` measurement `x` of every qubit and the records
`ρ`, read out classically by `rd`. -/
noncomputable def brLaw {Out : Type} [DecidableEq Out] (rd : (ι → F2) → (R → F2) → Out)
    (c : List (BStep ι R)) (o : Out) : ℝ :=
  ∑ ρ, ∑ x, if rd x ρ = o then ‖brRun c ρ x‖ ^ 2 else 0

open scoped Matrix.Norms.L2Operator in
/-- **Two steps within `δ`**: the same measurement, or two unitaries whose matrices on every
branch are within `δ` in operator norm up to one global phase `μ`. -/
def BClose (δ : ℝ) (a b : BStep ι R) : Prop :=
  (∃ q s, a = .meas q s ∧ b = .meas q s) ∨
    ∃ (U U' : (R → F2) → Matrix (ι → F2) (ι → F2) ℂ) (μ : ℂ), a = .unit U ∧ b = .unit U' ∧
      ‖μ‖ = 1 ∧ ∀ ρ, ‖U ρ - μ • U' ρ‖ ≤ δ

/-- The run of a list followed by one more step. -/
theorem brRun_append_singleton (c : List (BStep ι R)) (a : BStep ι R) :
    brRun (c ++ [a]) = bStep a (brRun c) := by
  simp [brRun, List.foldl_append]

/-- The run of a concatenation: the second list run from the branches of the first. -/
theorem brRun_append (c c' : List (BStep ι R)) :
    brRun (c ++ c') = c'.foldl (fun Ψ a => bStep a Ψ) (brRun c) := by
  simp [brRun, List.foldl_append]

/-- **Consecutive unitaries are one step**: the unitaries `l` (the first acting first) followed
by `c'` act as the one unitary `U_n ρ ⋯ U_1 ρ`. -/
theorem brRun_append_units (c : List (BStep ι R))
    (l : List ((R → F2) → Matrix (ι → F2) (ι → F2) ℂ)) (c' : List (BStep ι R)) :
    brRun (c ++ l.map BStep.unit ++ c') =
      brRun (c ++ [BStep.unit fun ρ => (l.reverse.map fun U => U ρ).prod] ++ c') := by
  rw [brRun_append, brRun_append (c ++ _)]
  congr 1
  induction l using List.reverseRecOn with
  | nil => simp [brRun_append_singleton, bStep]
  | append_singleton l U ih =>
    rw [List.map_append, ← List.append_assoc, List.map_singleton, brRun_append_singleton, ih,
      brRun_append_singleton, brRun_append_singleton]
    funext ρ
    simp [bStep, Matrix.mulVec_mulVec]

open scoped Matrix.Norms.L2Operator

section Weight

variable {n : Type} [Fintype n] [DecidableEq n]

/-- A matrix moves the squared length of a vector by at most the square of its operator
norm. -/
theorem sum_norm_sq_mulVec_le (M : Matrix n n ℂ) (v : n → ℂ) :
    ∑ x, ‖(M *ᵥ v) x‖ ^ 2 ≤ ‖M‖ ^ 2 * ∑ x, ‖v x‖ ^ 2 := by
  have h := CompilingBudget.norm_circuitOut_le M ((EuclideanSpace.equiv n ℂ).symm v)
  have e₁ : ∑ x, ‖(M *ᵥ v) x‖ ^ 2 =
      ‖CompilingBudget.circuitOut M ((EuclideanSpace.equiv n ℂ).symm v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have e₂ : ∑ x, ‖v x‖ ^ 2 = ‖(EuclideanSpace.equiv n ℂ).symm v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e₁, e₂, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- A unitary matrix keeps the squared length of every vector. -/
theorem sum_norm_sq_mulVec_of_mem {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (v : n → ℂ) : ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have h := CompilingBudget.norm_circuitOut_of_unitary hU ((EuclideanSpace.equiv n ℂ).symm v)
  have e₁ : ∑ x, ‖(U *ᵥ v) x‖ ^ 2 =
      ‖CompilingBudget.circuitOut U ((EuclideanSpace.equiv n ℂ).symm v)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  have e₂ : ∑ x, ‖v x‖ ^ 2 = ‖(EuclideanSpace.equiv n ℂ).symm v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; rfl
  rw [e₁, e₂, h]

end Weight

/-- **The branches as one vector**: the family `Ψ ρ x` as a vector of the Euclidean space of
the pairs of records and register states. -/
noncomputable def brVec :
    ((R → F2) → (ι → F2) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ((R → F2) × (ι → F2)) where
  toFun Ψ := (EuclideanSpace.equiv _ ℂ).symm fun p => Ψ p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The squared norm of the branches is their total weight. -/
theorem norm_brVec_sq (Ψ : (R → F2) → (ι → F2) → ℂ) :
    ‖brVec Ψ‖ ^ 2 = ∑ ρ, ∑ x, ‖Ψ ρ x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- Branchwise bounds on the weights bound the norm of the branches. -/
theorem norm_brVec_le_of_forall {Ψ Φ : (R → F2) → (ι → F2) → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ρ, ∑ x, ‖Ψ ρ x‖ ^ 2 ≤ c ^ 2 * ∑ x, ‖Φ ρ x‖ ^ 2) : ‖brVec Ψ‖ ≤ c * ‖brVec Φ‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, norm_brVec_sq, norm_brVec_sq, mul_sum]
  exact sum_le_sum fun ρ _ => h ρ

/-- **The weight after a measurement** of `q` into the slot `s`: the weight of the branches
with `ρ s = 0`. -/
theorem sum_norm_sq_bStep_meas (q : ι) (s : R) (Ψ : (R → F2) → (ι → F2) → ℂ) :
    ∑ ρ, ∑ x, ‖bStep (.meas q s) Ψ ρ x‖ ^ 2 = ∑ ρ with ρ s = 0, ∑ x, ‖Ψ ρ x‖ ^ 2 := by
  rw [sum_comm, sum_comm (s := univ.filter _)]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ ρ : R → F2, ‖bStep (.meas q s) Ψ ρ x‖ ^ 2 =
      if x q = ρ s then ‖Ψ (Function.update ρ s 0) x‖ ^ 2 else 0 := fun ρ => by
    simp only [bStep]; split_ifs <;> simp
  simp_rw [h]
  rw [← sum_filter]
  refine sum_nbij' (fun ρ => Function.update ρ s 0) (fun ρ => Function.update ρ s (x q))
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro ρ _; simp
  · intro ρ _; simp
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    simp [hρ]
  · intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ
    simp [← hρ]

omit [Fintype R] in
/-- A step is linear in the branches: differences. -/
theorem bStep_sub (a : BStep ι R) (Ψ Φ : (R → F2) → (ι → F2) → ℂ) :
    bStep a (Ψ - Φ) = bStep a Ψ - bStep a Φ := by
  cases a with
  | unit U => funext ρ; simp [bStep, Matrix.mulVec_sub]
  | meas q s => funext ρ x; simp only [bStep, Pi.sub_apply]; split_ifs <;> simp

omit [Fintype R] in
/-- A step is linear in the branches: scalars. -/
theorem bStep_smul (a : BStep ι R) (μ : ℂ) (Ψ : (R → F2) → (ι → F2) → ℂ) :
    bStep a (μ • Ψ) = μ • bStep a Ψ := by
  cases a with
  | unit U => funext ρ; simp [bStep, Matrix.mulVec_smul]
  | meas q s => funext ρ x; simp only [bStep, Pi.smul_apply]; split_ifs <;> simp

/-- **A step does not increase the weight** when its matrices are unitary. -/
theorem norm_brVec_bStep_le {a : BStep ι R} (ha : BUnitary [a]) (Ψ : (R → F2) → (ι → F2) → ℂ) :
    ‖brVec (bStep a Ψ)‖ ≤ ‖brVec Ψ‖ := by
  cases a with
  | unit U =>
    have h := norm_brVec_le_of_forall (Ψ := bStep (.unit U) Ψ) (Φ := Ψ) zero_le_one fun ρ => by
      rw [one_pow, one_mul]
      exact (sum_norm_sq_mulVec_of_mem (ha U (List.mem_singleton_self _) ρ) (Ψ ρ)).le
    rwa [one_mul] at h
  | meas q s =>
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [norm_brVec_sq, norm_brVec_sq, sum_norm_sq_bStep_meas]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

/-- **A run does not increase the weight** when its matrices are unitary. -/
theorem norm_brVec_foldl_le {c : List (BStep ι R)} (hc : BUnitary c)
    (Ψ : (R → F2) → (ι → F2) → ℂ) :
    ‖brVec (c.foldl (fun Ψ a => bStep a Ψ) Ψ)‖ ≤ ‖brVec Ψ‖ := by
  induction c generalizing Ψ with
  | nil => rfl
  | cons a c ih =>
    rw [List.foldl_cons]
    refine (ih (fun U hU => hc U (List.mem_cons_of_mem _ hU)) _).trans ?_
    exact norm_brVec_bStep_le (fun U hU => hc U (List.mem_cons.mpr
      (Or.inl (List.mem_singleton.mp hU)))) Ψ

/-- The initial branches have weight one. -/
theorem norm_brVec_brRun_nil : ‖brVec (brRun ([] : List (BStep ι R)))‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
  rw [norm_brVec_sq]
  simp [brRun, ite_and, apply_ite]

omit [Fintype R] [DecidableEq R] in
/-- Unitary steps on a sublist. -/
theorem BUnitary.subset {c c' : List (BStep ι R)} (h : BUnitary c) (hc : c' ⊆ c) :
    BUnitary c' :=
  fun U hU => h U (hc hU)

/-- **One step of two close runs**: if the branches `Ψ` are within `ε` of `μ Φ` for a phase `μ`
and `Φ` has weight at most one, then after two steps within `δ` the branches are within
`ε + δ` of `μ'` times the others, for a phase `μ'`. -/
theorem exists_norm_brVec_bStep_sub_le {δ ε : ℝ} (hδ : 0 ≤ δ) {a b : BStep ι R}
    (hab : BClose δ a b) (ha : BUnitary [a]) {Ψ Φ : (R → F2) → (ι → F2) → ℂ} {μ : ℂ}
    (hμ : ‖μ‖ = 1) (hΦ : ‖brVec Φ‖ ≤ 1) (h : ‖brVec (Ψ - μ • Φ)‖ ≤ ε) :
    ∃ μ' : ℂ, ‖μ'‖ = 1 ∧ ‖brVec (bStep a Ψ - μ' • bStep b Φ)‖ ≤ ε + δ := by
  rcases hab with ⟨q, s, rfl, rfl⟩ | ⟨U, U', ν, rfl, rfl, hν, hUU'⟩
  · refine ⟨μ, hμ, ?_⟩
    rw [← bStep_smul, ← bStep_sub]
    exact (norm_brVec_bStep_le ha _).trans (h.trans (le_add_of_nonneg_right hδ))
  · refine ⟨μ * ν, by rw [norm_mul, hμ, hν, one_mul], ?_⟩
    have e : bStep (.unit U) Ψ - (μ * ν) • bStep (.unit U') Φ =
        bStep (.unit U) (Ψ - μ • Φ) + μ • fun ρ => (U ρ - ν • U' ρ) *ᵥ Φ ρ := by
      funext ρ
      simp only [bStep, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_sub,
        Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_sub, mul_smul]
      abel
    rw [e, map_add, map_smul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_brVec_bStep_le ha _).trans h) ?_)
    rw [norm_smul, hμ, one_mul]
    have h₂ := norm_brVec_le_of_forall (Ψ := fun ρ => (U ρ - ν • U' ρ) *ᵥ Φ ρ) (Φ := Φ) hδ
      fun ρ => (sum_norm_sq_mulVec_le _ _).trans (by gcongr; exact hUU' ρ)
    exact h₂.trans (mul_le_of_le_one_right hδ hΦ)

/-- **Errors add up along two close runs**: if the branches `Ψ` are within `ε` of `μ Φ` for a
phase `μ` and `Φ` has weight at most one, running two lists of steps pairwise within `δ` keeps
them within `ε + n δ` of a phase times the others, `n` the number of steps. -/
theorem exists_norm_brVec_foldl_sub_le {δ : ℝ} (hδ : 0 ≤ δ) {c₁ c₂ : List (BStep ι R)}
    (h₁ : BUnitary c₁) (h₂ : BUnitary c₂) (h : List.Forall₂ (BClose δ) c₁ c₂)
    {Ψ Φ : (R → F2) → (ι → F2) → ℂ} {μ : ℂ} {ε : ℝ} (hμ : ‖μ‖ = 1) (hΦ : ‖brVec Φ‖ ≤ 1)
    (hε : ‖brVec (Ψ - μ • Φ)‖ ≤ ε) :
    ∃ μ' : ℂ, ‖μ'‖ = 1 ∧ ‖brVec (c₁.foldl (fun Ψ a => bStep a Ψ) Ψ -
      μ' • c₂.foldl (fun Ψ a => bStep a Ψ) Φ)‖ ≤ ε + c₁.length * δ := by
  induction h generalizing Ψ Φ μ ε with
  | nil => exact ⟨μ, hμ, by simpa using hε⟩
  | cons hab _ ih =>
    obtain ⟨μ₁, hμ₁, h₁'⟩ :=
      exists_norm_brVec_bStep_sub_le hδ hab (h₁.subset (by simp)) hμ hΦ hε
    obtain ⟨μ', hμ', h'⟩ := ih (h₁.subset (by simp)) (h₂.subset (by simp)) hμ₁
      ((norm_brVec_bStep_le (h₂.subset (by simp)) Φ).trans hΦ) h₁'
    refine ⟨μ', hμ', ?_⟩
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Close states of norm at most one have close measurement distributions**: the statistical
distance of the Born weights of two vectors of norm at most one is at most the norm of their
difference. -/
theorem statDist_born_le_of_norm_le {n : Type*} [Fintype n] {ψ φ : EuclideanSpace ℂ n}
    (hψ : ‖ψ‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) :
    statDist (CompilingBudget.born ψ) (CompilingBudget.born φ) ≤ ‖ψ - φ‖ := by
  have hterm : ∀ x, |CompilingBudget.born ψ x - CompilingBudget.born φ x| ≤
      ‖ψ x - φ x‖ * (‖ψ x‖ + ‖φ x‖) := by
    intro x
    change |‖ψ x‖ ^ 2 - ‖φ x‖ ^ 2| ≤ _
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ψ x‖ + ‖φ x‖), mul_comm]
    gcongr
    exact abs_norm_sub_norm_le _ _
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun x => ‖ψ x - φ x‖)
    (fun x => ‖ψ x‖ + ‖φ x‖)
  have hdiff : √(∑ x, ‖ψ x - φ x‖ ^ 2) = ‖ψ - φ‖ := by
    rw [EuclideanSpace.norm_eq]; rfl
  have hsum : ∑ x, (‖ψ x‖ + ‖φ x‖) ^ 2 ≤ 4 := by
    have h1 : ∑ x, ‖ψ x‖ ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.norm_sq_eq]; exact pow_le_one₀ (norm_nonneg _) hψ
    have h2 : ∑ x, ‖φ x‖ ^ 2 ≤ 1 := by
      rw [← EuclideanSpace.norm_sq_eq]; exact pow_le_one₀ (norm_nonneg _) hφ
    calc ∑ x, (‖ψ x‖ + ‖φ x‖) ^ 2 ≤ ∑ x, (2 * ‖ψ x‖ ^ 2 + 2 * ‖φ x‖ ^ 2) :=
          sum_le_sum fun x _ => by nlinarith [sq_nonneg (‖ψ x‖ - ‖φ x‖)]
      _ ≤ 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith
  have hsq : √(∑ x, (‖ψ x‖ + ‖φ x‖) ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  unfold statDist
  calc 1 / 2 * ∑ x, |CompilingBudget.born ψ x - CompilingBudget.born φ x|
      ≤ 1 / 2 * ∑ x, ‖ψ x - φ x‖ * (‖ψ x‖ + ‖φ x‖) := by
        gcongr with x; exact hterm x
    _ ≤ 1 / 2 * (‖ψ - φ‖ * 2) := by
        gcongr
        rw [← hdiff]
        exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
    _ = ‖ψ - φ‖ := by ring

/-- The run of a list of steps, from the initial branches. -/
theorem brRun_eq_foldl (c : List (BStep ι R)) :
    brRun c = c.foldl (fun Ψ a => bStep a Ψ) (brRun []) :=
  brRun_append [] c

/-- **A run of unitary steps has weight at most one.** -/
theorem norm_brVec_brRun_le {c : List (BStep ι R)} (hc : BUnitary c) :
    ‖brVec (brRun c)‖ ≤ 1 := by
  rw [brRun_eq_foldl]
  exact (norm_brVec_foldl_le hc _).trans norm_brVec_brRun_nil.le

/-- **The outcome law as an image of the Born weights** of the branches on the pairs of records
and register states. -/
theorem brLaw_eq_sum_filter {Out : Type} [DecidableEq Out] (rd : (ι → F2) → (R → F2) → Out)
    (c : List (BStep ι R)) :
    brLaw rd c = fun o => ∑ p with rd p.2 p.1 = o, CompilingBudget.born (brVec (brRun c)) p := by
  funext o
  rw [sum_filter, Fintype.sum_prod_type]
  rfl


open scoped Matrix.Norms.L2Operator in
/-- **Close runs have close outcome laws**: if the steps of two runs of unitaries and
measurements are pairwise within `δ`, the outcome laws are within `n δ` in statistical
distance, `n` the number of steps, for every classical readout. -/
theorem statDist_brLaw_le {Out : Type} [Fintype Out] [DecidableEq Out]
    (rd : (ι → F2) → (R → F2) → Out) {δ : ℝ} (hδ : 0 ≤ δ) {c₁ c₂ : List (BStep ι R)}
    (h₁ : BUnitary c₁) (h₂ : BUnitary c₂) (h : List.Forall₂ (BClose δ) c₁ c₂) :
    statDist (brLaw rd c₁) (brLaw rd c₂) ≤ c₁.length * δ := by
  obtain ⟨μ, hμ, hle⟩ := exists_norm_brVec_foldl_sub_le hδ h₁ h₂ h (Ψ := brRun [])
    (Φ := brRun []) (μ := 1) (ε := 0) norm_one norm_brVec_brRun_nil.le (by simp)
  rw [← brRun_eq_foldl, ← brRun_eq_foldl, zero_add] at hle
  have e : CompilingBudget.born (brVec (brRun c₂)) =
      CompilingBudget.born (brVec (μ • brRun c₂)) := by
    funext p
    simp [CompilingBudget.born, map_smul, hμ]
  rw [brLaw_eq_sum_filter, brLaw_eq_sum_filter, e]
  refine (statDist_map_le _ _ _).trans ((statDist_born_le_of_norm_le (norm_brVec_brRun_le h₁)
    ?_).trans ?_)
  · rw [map_smul, norm_smul, hμ, one_mul]
    exact norm_brVec_brRun_le h₂
  · rw [← map_sub]
    exact hle

/-- **The weight of a run with write-once slots**: the branches have total weight one and vanish
unless the records are `0` at every slot not yet written. -/
theorem brRun_weight {c : List (BStep ι R)} (hu : BUnitary c)
    (hs : (c.filterMap BStep.slot).Nodup) :
    ∑ ρ, ∑ x, ‖brRun c ρ x‖ ^ 2 = 1 ∧
      ∀ ρ x, brRun c ρ x ≠ 0 → ∀ s ∉ c.filterMap BStep.slot, ρ s = 0 := by
  induction c using List.reverseRecOn with
  | nil =>
    refine ⟨?_, fun ρ x h s _ => ?_⟩
    · rw [← norm_brVec_sq, norm_brVec_brRun_nil, one_pow]
    · simp only [brRun, List.foldl_nil, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at h
      rw [h.1]
      rfl
  | append_singleton c a ih =>
    have hu' : BUnitary c := hu.subset (List.subset_append_left _ _)
    have ha : BUnitary [a] := hu.subset (List.subset_append_right _ _)
    rw [List.filterMap_append] at hs ⊢
    obtain ⟨hw, hsupp⟩ := ih hu' (hs.sublist (List.sublist_append_left _ _))
    rw [brRun_append_singleton]
    cases a with
    | unit U =>
      simp only [List.filterMap_cons, List.filterMap_nil, BStep.slot, List.append_nil]
      refine ⟨?_, fun ρ x hx s hs => ?_⟩
      · rw [← hw]
        exact sum_congr rfl fun ρ _ => sum_norm_sq_mulVec_of_mem (ha U (by simp) ρ) _
      · have h0 : brRun c ρ ≠ 0 := fun h0 => hx (by simp [bStep, h0])
        obtain ⟨x', hx'⟩ := Function.ne_iff.mp h0
        exact hsupp ρ x' hx' s hs
    | meas q s₀ =>
      simp only [List.filterMap_cons, List.filterMap_nil, BStep.slot] at hs ⊢
      have hs₀ : s₀ ∉ c.filterMap BStep.slot :=
        (List.nodup_cons.mp (List.nodup_append_comm.mp hs)).1
      refine ⟨?_, fun ρ x hx s hs => ?_⟩
      · rw [sum_norm_sq_bStep_meas, ← hw]
        refine sum_filter_of_ne fun ρ _ hρ => ?_
        obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hρ
        exact hsupp ρ x (by simpa using hx) s₀ hs₀
      · simp only [List.mem_append, List.mem_singleton, not_or] at hs
        simp only [bStep] at hx
        split_ifs at hx
        · have h' := hsupp _ x hx s hs.1
          rwa [Function.update_of_ne hs.2] at h'
        · exact absurd rfl hx


/-- **The outcome law of a run is a probability distribution** when the matrices are unitary
and every record slot is written at most once. -/
theorem isProbDist_brLaw {Out : Type} [Fintype Out] [DecidableEq Out]
    (rd : (ι → F2) → (R → F2) → Out) {c : List (BStep ι R)} (hu : BUnitary c)
    (hs : (c.filterMap BStep.slot).Nodup) : IsProbDist (brLaw rd c) := by
  refine ⟨fun o => sum_nonneg fun ρ _ => sum_nonneg fun x _ => by positivity, ?_⟩
  unfold brLaw
  rw [sum_comm, ← (brRun_weight hu hs).1]
  refine sum_congr rfl fun ρ _ => ?_
  rw [sum_comm]
  simp

end CRec
