/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Bell
import FTQCLean.FT.Threshold.Fibonacci.Compose

/-!
# The errors of the first accepted attempt

In the composed circuit (`CSSTower.SelectCircuit.compose`) every part is the first accepted one of
`M + 1` attempts. Under local stochastic noise the conditional probability given acceptance is not
available: there is no useful lower bound on the probability of the joint acceptance of many
parts. Instead, an event of the chosen attempt is split according to the number `k` of rejected
attempts before it; the `k` rejections are events of disjoint regions, so the event has the weight
`(∑ k, ρ ^ k) * v ≤ γ * v`, where `v` is its weight together with acceptance of one attempt and `ρ`
the weight of a rejection.

## Main definitions

* `FibonacciScheme.got`: the faults of the chosen attempt.

## Main statements

* `FibonacciScheme.cov_first`, `FibonacciScheme.cov_exhaust`: events of the chosen attempt, and the
  event that no attempt is accepted.
* `FibonacciScheme.Good.first`: the errors of the chosen Bell pair are quasi-independent, with all
  strengths multiplied by `γ`.
* `FibonacciScheme.cov_leaves`: the errors made by single locations.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III and Section IV; the splitting by the number of rejected attempts
replaces the conditional probabilities of the source.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace WeightedCover

/-- Events of two disjoint regions have the product of the weights. -/
theorem Cov.inter_sum {A B V : Type*} [Zero V] {q : ℝ≥0∞} {E : Set (A → V)} {E' : Set (B → V)}
    {v v' : ℝ≥0∞} (h : Cov q E v) (h' : Cov q E' v') :
    Cov q {F : A ⊕ B → V | (fun a => F (Sum.inl a)) ∈ E ∧ (fun b => F (Sum.inr b)) ∈ E'}
      (v * v') := by
  have h1 : Dom (fun S : Finset A => {F : A ⊕ B → V | ∀ l ∈ S, F (Sum.inl l) ≠ 0})
      (fun S => q ^ #S) {F | (fun a => F (Sum.inl a)) ∈ E} v :=
    Dom.comap' (B' := Sites fun l => {F : A → V | F l ≠ 0}) (fun F : A ⊕ B → V => fun a =>
      F (Sum.inl a)) (fun S => Dom.base (B := fun S : Finset A =>
        {F : A ⊕ B → V | ∀ l ∈ S, F (Sum.inl l) ≠ 0}) S) h
  have h2 : Dom (fun S : Finset B => {F : A ⊕ B → V | ∀ l ∈ S, F (Sum.inr l) ≠ 0})
      (fun S => q ^ #S) {F | (fun b => F (Sum.inr b)) ∈ E'} v' :=
    Dom.comap' (B' := Sites fun l => {F : B → V | F l ≠ 0}) (fun F : A ⊕ B → V => fun b =>
      F (Sum.inr b)) (fun S => Dom.base (B := fun S : Finset B =>
        {F : A ⊕ B → V | ∀ l ∈ S, F (Sum.inr l) ≠ 0}) S) h'
  refine Dom.mono (Dom.trans (fun S => ?_) (Dom.inter h1 h2)) (fun F hF => hF) le_rfl
  refine (Dom.base (S.1.disjSum S.2)).mono (fun F hF => ?_) (le_of_eq ?_)
  · intro l hl
    rcases mem_disjSum.mp hl with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hF.1 a ha
    · exact hF.2 b hb
  · rw [card_disjSum, pow_add]

/-- The union bound for two events of fault assignments. -/
theorem Cov.union {L V : Type*} [Zero V] {q : ℝ≥0∞} {E E' : Set (L → V)} {v v' : ℝ≥0∞}
    (h : Cov q E v) (h' : Cov q E' v') : Cov q (E ∪ E') (v + v') := Dom.union h h'

/-- An event of the faults of a region. -/
theorem Cov.region {L R V : Type*} [Zero V] {q : ℝ≥0∞} {g : R → L} (hg : Function.Injective g)
    {E : Set (R → V)} {v : ℝ≥0∞} (h : Cov q E v) : Cov q {F : L → V | F ∘ g ∈ E} v := by
  have := Cov.iInter_regions (ι := Unit) (fun _ => g) (fun _ => hg) (fun _ _ _ _ _ => rfl)
    (E := fun _ => E) (v := fun _ => v) fun _ => h
  exact this.mono (fun F hF _ => hF) (by simp)

end WeightedCover

namespace FibonacciScheme

/-! ### The first accepted attempt -/

section First

variable {R V : Type} [Zero V] {M : ℕ} {q ρ γ v : ℝ≥0∞} {acc : (R → V) → Bool} {E : Set (R → V)}

/-- **The faults of the chosen attempt.** -/
def got (acc : (R → V) → Bool) (F : Fin (M + 1) × R → V) : R → V := fun l =>
  F (firstOk fun k => acc fun l => F (k, l), l)

/-- **An event of the chosen attempt, accepted**, has the weight of the event for one attempt times
the sum of the weights of the numbers of rejected attempts before it. -/
theorem cov_first (hE : Cov q {F : R → V | acc F = true ∧ F ∈ E} v)
    (hρ : Cov q {F : R → V | acc F = false} ρ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) :
    Cov q {F : Fin (M + 1) × R → V | acc (got acc F) = true ∧ got acc F ∈ E} (γ * v) := by
  have h1 : ∀ k : Fin (M + 1), Cov q {F : Fin (M + 1) × R → V |
      (∀ k' < k, acc (fun l => F (k', l)) = false) ∧ acc (fun l => F (k, l)) = true ∧
        (fun l => F (k, l)) ∈ E} (ρ ^ (k : ℕ) * v) := by
    intro k
    have := Cov.iInter_regions (V := V) (q := q) (ι := Fin (M + 1)) (R := fun _ => R)
      (fun k l => (k, l)) (fun k => Prod.mk_right_injective k)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).1)
      (E := fun k' => if k' < k then {F | acc F = false} else
        if k' = k then {F | acc F = true ∧ F ∈ E} else Set.univ)
      (v := fun k' => if k' < k then ρ else if k' = k then v else 1) fun k' => by
        by_cases h : k' < k
        · simpa only [h, ite_true] using hρ
        · by_cases h' : k' = k
          · subst h'
            simpa only [lt_irrefl, ite_false, ite_true] using hE
          · simpa only [h, h', ite_false] using Cov.one
    refine this.mono (fun F hF k' => ?_) (le_of_eq ?_)
    · by_cases h : k' < k
      · simp only [h, ite_true]
        exact hF.1 k' h
      · by_cases h' : k' = k
        · subst h'
          simp only [lt_irrefl, ite_false, ite_true]
          exact hF.2
        · simp only [h, h', ite_false]
          exact Set.mem_univ _
    · have h2 : ∀ k' : Fin (M + 1), (if k' < k then ρ else if k' = k then v else 1) =
          (if k' < k then ρ else 1) * if k' = k then v else 1 := fun k' => by
        by_cases h : k' < k
        · simp [h, h.ne]
        · simp [h]
      rw [prod_congr rfl fun k' _ => h2 k', prod_mul_distrib, prod_ite_eq' univ k,
        ite_eq_left (mem_univ k), prod_ite, prod_const_one, mul_one, prod_const]
      congr 2
      rw [← Fin.card_Iio k]
      congr 1
      ext k'
      simp
  refine (Dom.iUnion h1).mono (fun F hF => ?_) ?_
  · have h2 : ∃ k, acc (fun l => F (k, l)) = true := ⟨_, hF.1⟩
    obtain ⟨h3, h4⟩ := firstOk_spec (fun k => acc fun l => F (k, l)) h2
    exact Set.mem_iUnion.mpr ⟨_, h4, h3, hF.2⟩
  · rw [← sum_mul, Fin.sum_univ_eq_sum_range fun k => ρ ^ k]
    exact mul_le_mul_left hγ v

/-- **No attempt is accepted.** -/
theorem cov_exhaust (hρ : Cov q {F : R → V | acc F = false} ρ) :
    Cov q {F : Fin (M + 1) × R → V | acc (got acc F) = false} (ρ ^ (M + 1)) := by
  have := Cov.iInter_regions (V := V) (q := q) (ι := Fin (M + 1)) (R := fun _ => R)
    (fun k l => (k, l)) (fun k => Prod.mk_right_injective k)
    (fun _ _ _ _ h => (Prod.ext_iff.mp h).1) (E := fun _ => {F | acc F = false})
    (v := fun _ => ρ) fun _ => hρ
  refine this.mono (fun F hF k => ?_) (by simp)
  by_contra hk
  have h2 : ∃ k, acc (fun l => F (k, l)) = true := ⟨k, Bool.not_eq_false _ ▸ hk⟩
  have h3 := (firstOk_spec (fun k => acc fun l => F (k, l)) h2).1
  have h4 : acc (got acc F) = false := hF
  exact Bool.false_ne_true (h4.symm.trans h3)

end First

/-! ### Strengths multiplied by a constant -/

/-- A pattern without errors has weight one; the weight of any other pattern absorbs a factor
`γ ≥ 1` into the strengths. -/
theorem Pat.wt_smul {γ : ℝ≥0∞} (hγ : 1 ≤ γ) (x : ℕ → ℝ≥0∞) : ∀ {j : ℕ} (p : Pat j),
    (∀ y : ℕ → ℝ≥0∞, p.wt y = 1) ∨ γ * p.wt x ≤ p.wt fun l => γ * x l
  | 0, p => by
    cases p
    · exact Or.inl fun y => rfl
    · exact Or.inr le_rfl
  | j + 1, none => Or.inr le_rfl
  | j + 1, some f => by
    by_cases h : ∀ k, ∀ y : ℕ → ℝ≥0∞, (f k).wt y = 1
    · exact Or.inl fun y => by rw [Pat.wt_some, prod_congr rfl fun k _ => h k y, prod_const_one]
    · right
      obtain ⟨k, hk⟩ := not_forall.mp h
      rw [Pat.wt_some, Pat.wt_some, ← mul_prod_erase univ _ (mem_univ k),
        ← mul_prod_erase univ (fun k => (f k).wt fun l => γ * x l) (mem_univ k), ← mul_assoc]
      refine mul_le_mul' ((Pat.wt_smul hγ x (f k)).resolve_left hk) (prod_le_prod fun i _ => ?_)
      exact Pat.wt_mono (fun l _ => le_mul_of_one_le_left' hγ) (f i)

/-- The patterns of the two halves of a pair absorb a factor `γ ≥ 1`. -/
theorem prod_wt_smul {γ : ℝ≥0∞} (hγ : 1 ≤ γ) (x : ℕ → ℝ≥0∞) {j : ℕ} (p : Bool → Pat j) :
    (∏ h, (p h).wt fun l => γ * x l) = 1 ∨
      γ * ∏ h, (p h).wt x ≤ ∏ h, (p h).wt fun l => γ * x l := by
  rw [Fintype.prod_bool, Fintype.prod_bool]
  have hm : ∀ h, (p h).wt x ≤ (p h).wt fun l => γ * x l := fun h =>
    Pat.wt_mono (fun l _ => le_mul_of_one_le_left' hγ) (p h)
  rcases Pat.wt_smul hγ x (p true) with h1 | h1
  · rcases Pat.wt_smul hγ x (p false) with h2 | h2
    · exact Or.inl (by rw [h1, h2, mul_one])
    · right
      rw [mul_left_comm]
      exact mul_le_mul' (hm true) h2
  · right
    rw [← mul_assoc]
    exact mul_le_mul' h1 (hm false)

/-- **The errors of the chosen Bell pair** are quasi-independent, with the strengths multiplied by
`γ`. -/
theorem Good.first {j M : ℕ} {L : Type} {q ρ γ : ℝ≥0∞} {x : Bool → ℕ → ℝ≥0∞}
    {acc : (L → Fault) → Bool} {n : (L → Fault) → Bool → Bool → Noise j} (h : Good q x ρ acc n)
    (hγ1 : 1 ≤ γ) (hγ : ∑ k ∈ range (M + 1), ρ ^ k ≤ γ) (m : Bool) (p : Bool → Pat j) :
    Cov q {F : Fin (M + 1) × L → Fault | acc (got acc F) = true ∧
      ∀ h, (p h).Match (n (got acc F) m h)} (∏ h, (p h).wt fun l => γ * x m l) := by
  rcases prod_wt_smul hγ1 (x m) p with h1 | h1
  · rw [h1]
    exact Cov.one
  · exact (cov_first (E := {F | ∀ h, (p h).Match (n F m h)}) (h.1 m p) h.2 hγ).mono
      (fun F hF => hF) h1

/-! ### Errors made by single locations -/

/-- **The errors made by single locations**: for every source `s` the error of the qubit `a` is a
function `b s` of the fault at its own location `g (s, a)`. -/
theorem cov_leaves {K V J : Type} [Zero V] [Fintype J] {j : ℕ} (q : ℝ≥0∞)
    (g : J × Addr j → K) (hg : Function.Injective g) (b : J → V → Bool) (hb : ∀ s, b s 0 = false)
    (p : J → Pat j) : Cov q {F : K → V | ∀ s, (p s).Match (leafN fun a => b s (F (g (s, a))))}
      (∏ s, (p s).wt (leafStr q)) := by
  classical
  by_cases h : ∃ s, ∀ v, ¬ (p s).Match (leafN v)
  · obtain ⟨s, hs⟩ := h
    exact Cov.empty.mono (fun F hF => hs _ (hF s)) le_rfl
  · have h' : ∀ s, ∃ S : Finset (Addr j), (p s).wt (leafStr q) = q ^ #S ∧
        ∀ v, (p s).Match (leafN v) → ∀ a ∈ S, v a = true := fun s =>
      (leaf_cases q (p s)).resolve_right fun hs => h ⟨s, hs⟩
    choose S hS using h'
    refine (Cov.faulty ((univ.sigma S).map ⟨fun x => g (x.1, x.2), fun x y hxy => ?_⟩)).mono
      (fun F hF l hl => ?_) (le_of_eq ?_)
    · have := hg hxy
      simp only [Prod.mk.injEq] at this
      exact Sigma.ext this.1 (heq_of_eq this.2)
    · obtain ⟨⟨s, a⟩, ha, rfl⟩ := mem_map.mp hl
      have h1 := (hS s).2 _ (hF s) a (mem_sigma.mp ha).2
      intro h0
      change F (g (s, a)) = 0 at h0
      rw [h0, hb] at h1
      exact Bool.false_ne_true h1
    · rw [card_map, card_sigma, prod_congr rfl fun s _ => (hS s).1, prod_pow_eq_pow_sum]

end FibonacciScheme
