/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.MeasureTheory.OuterMeasure.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Events dominated by weighted basic events

A postselected construction is analysed under *local stochastic* noise: the only information on
the noise is that every set `S` of locations is faulty with probability at most `q ^ |S|`. Such a
bound is inherited by every restriction of the noise to an event, up to the constant in front.
This file develops the calculus of the events whose probability is controlled by such bounds.

A family of basic events `B b` with weights `w b` *dominates* the event `E` with weight `v`
(`WeightedCover.Dom B w E v`) if every outer measure `μ` and constant `c` with
`μ (B b) ≤ c * w b` for all `b` satisfy `μ E ≤ c * v`. The constant `c` is what makes the notion
stable under conditioning, hence under products.

## Main definitions

* `WeightedCover.Dom B w E v`: the event `E` is dominated with weight `v`.
* `WeightedCover.Sites on S`: the event that all sites of `S` are on.
* `WeightedCover.Cov q E v`: domination of an event of fault assignments by the events "all
  locations of `S` are faulty" with the weights `q ^ |S|`.

## Main statements

* `WeightedCover.Dom.union`, `WeightedCover.Dom.biUnion`: the union bound.
* `WeightedCover.Dom.comap`: composition of dominations, on an event.
* `WeightedCover.Dom.inter`, `WeightedCover.Dom.iInter`: events dominated by jointly independent
  families have the product of the weights.
* `WeightedCover.Cov.iInter_regions`: events of disjoint regions have the product of the weights.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III (the noise model and quasi-independent errors); D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 14.1.
-/

open MeasureTheory Finset
open scoped ENNReal

namespace WeightedCover

/-! ### Domination -/

section Dom

variable {Ω Ω' β β' : Type*} {B : β → Set Ω} {w : β → ℝ≥0∞} {E E' : Set Ω} {v v' : ℝ≥0∞}

/-- **Domination**: every outer measure giving the basic events `B b` at most `c * w b` gives the
event `E` at most `c * v`. -/
def Dom (B : β → Set Ω) (w : β → ℝ≥0∞) (E : Set Ω) (v : ℝ≥0∞) : Prop :=
  ∀ (μ : OuterMeasure Ω) (c : ℝ≥0∞), (∀ b, μ (B b) ≤ c * w b) → μ E ≤ c * v

/-- A basic event is dominated with its weight. -/
theorem Dom.base (b : β) : Dom B w (B b) (w b) := fun _ _ h => h b

theorem Dom.mono (h : Dom B w E v) (hE : E' ⊆ E) (hv : v ≤ v') : Dom B w E' v' :=
  fun μ c hμ => (measure_mono hE).trans ((h μ c hμ).trans (mul_le_mul_right hv c))

theorem Dom.empty : Dom B w (∅ : Set Ω) v := fun μ c _ => by simp

/-- The union bound. -/
theorem Dom.union (h : Dom B w E v) (h' : Dom B w E' v') : Dom B w (E ∪ E') (v + v') :=
  fun μ c hμ => (measure_union_le E E').trans <| by
    rw [mul_add]
    exact add_le_add (h μ c hμ) (h' μ c hμ)

/-- The union bound over a finite set. -/
theorem Dom.biUnion {τ : Type*} (s : Finset τ) {E : τ → Set Ω} {v : τ → ℝ≥0∞}
    (h : ∀ t ∈ s, Dom B w (E t) (v t)) : Dom B w (⋃ t ∈ s, E t) (∑ t ∈ s, v t) :=
  fun μ c hμ => (measure_biUnion_finset_le s E).trans <| by
    rw [mul_sum]
    exact sum_le_sum fun t ht => h t ht μ c hμ

/-- The union bound over a finite type. -/
theorem Dom.iUnion {τ : Type*} [Fintype τ] {E : τ → Set Ω} {v : τ → ℝ≥0∞}
    (h : ∀ t, Dom B w (E t) (v t)) : Dom B w (⋃ t, E t) (∑ t, v t) :=
  (Dom.biUnion univ fun t _ => h t).mono (by simp) le_rfl

/-- The union bound over a list. -/
theorem Dom.list {τ : Type*} (l : List τ) {F : τ → Set Ω} {u : τ → ℝ≥0∞}
    (h : ∀ t ∈ l, Dom B w (F t) (u t)) (hE : ∀ x ∈ E, ∃ t ∈ l, x ∈ F t) :
    Dom B w E (l.map u).sum := by
  induction l generalizing E with
  | nil => exact Dom.empty.mono (fun x hx => by simpa using hE x hx) le_rfl
  | cons t l ih =>
    rw [List.map_cons, List.sum_cons]
    refine ((h t List.mem_cons_self).union (ih (E := {x | ∃ t ∈ l, x ∈ F t})
      (fun t' ht' => h t' (List.mem_cons_of_mem _ ht')) fun _ hx => hx)).mono
      (fun x hx => ?_) le_rfl
    obtain ⟨t', ht', hx'⟩ := hE x hx
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact Or.inl hx'
    · exact Or.inr ⟨t', ht', hx'⟩

/-- **Composition on an event**: if every basic event `B' b'` of a second family, pulled back
along `f` and intersected with `A`, is dominated with weight `a * w' b'`, then so is every event
dominated by the second family. -/
theorem Dom.comap {B' : β' → Set Ω'} {w' : β' → ℝ≥0∞} {E' : Set Ω'} (f : Ω → Ω') (A : Set Ω)
    (a : ℝ≥0∞) (h : ∀ b', Dom B w (A ∩ f ⁻¹' B' b') (a * w' b')) (hE : Dom B' w' E' v) :
    Dom B w (A ∩ f ⁻¹' E') (a * v) := by
  intro μ c hμ
  have := hE (OuterMeasure.map f (OuterMeasure.restrict A μ)) (c * a) fun b' => by
    rw [OuterMeasure.map_apply, OuterMeasure.restrict_apply, Set.inter_comm, mul_assoc]
    exact h b' μ c hμ
  rwa [OuterMeasure.map_apply, OuterMeasure.restrict_apply, Set.inter_comm, mul_assoc] at this

/-- Composition of dominations. -/
theorem Dom.comap' {B' : β' → Set Ω'} {w' : β' → ℝ≥0∞} {E' : Set Ω'} (f : Ω → Ω')
    (h : ∀ b', Dom B w (f ⁻¹' B' b') (w' b')) (hE : Dom B' w' E' v) :
    Dom B w (f ⁻¹' E') v := by
  have := Dom.comap (B := B) (w := w) f Set.univ 1 (fun b' => by
    rw [Set.univ_inter, one_mul]
    exact h b') hE
  rwa [Set.univ_inter, one_mul] at this

/-- Composition of dominations on the same space. -/
theorem Dom.trans {B' : β' → Set Ω} {w' : β' → ℝ≥0∞} (h : ∀ b', Dom B w (B' b') (w' b'))
    (hE : Dom B' w' E v) : Dom B w E v :=
  Dom.comap' id h hE

/-- **Two jointly independent families**: the intersection of events dominated by the families
`B₁` and `B₂` is dominated by the intersections of their basic events, with the product of the
weights. -/
theorem Dom.inter {β₁ β₂ : Type*} {B₁ : β₁ → Set Ω} {B₂ : β₂ → Set Ω} {w₁ : β₁ → ℝ≥0∞}
    {w₂ : β₂ → ℝ≥0∞} {E₁ E₂ : Set Ω} {v₁ v₂ : ℝ≥0∞} (h₁ : Dom B₁ w₁ E₁ v₁)
    (h₂ : Dom B₂ w₂ E₂ v₂) :
    Dom (fun p : β₁ × β₂ => B₁ p.1 ∩ B₂ p.2) (fun p => w₁ p.1 * w₂ p.2) (E₁ ∩ E₂) (v₁ * v₂) := by
  intro μ c hμ
  have h1 : ∀ b₂, μ (E₁ ∩ B₂ b₂) ≤ c * v₁ * w₂ b₂ := fun b₂ => by
    have := h₁ (OuterMeasure.restrict (B₂ b₂) μ) (c * w₂ b₂) fun b₁ => by
      rw [OuterMeasure.restrict_apply]
      exact (hμ (b₁, b₂)).trans (le_of_eq (by ring))
    rw [OuterMeasure.restrict_apply] at this
    exact this.trans (le_of_eq (by ring))
  have := h₂ (OuterMeasure.restrict E₁ μ) (c * v₁) fun b₂ => by
    rw [OuterMeasure.restrict_apply, Set.inter_comm]
    exact h1 b₂
  rw [OuterMeasure.restrict_apply, Set.inter_comm] at this
  exact this.trans (le_of_eq (by ring))

/-- **A finite number of jointly independent families.** -/
theorem Dom.iInter {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Nonempty (β i)]
    {B : ∀ i, β i → Set Ω} {w : ∀ i, β i → ℝ≥0∞} {E : ι → Set Ω} {v : ι → ℝ≥0∞}
    (h : ∀ i, Dom (B i) (w i) (E i) (v i)) :
    Dom (fun b : ∀ i, β i => ⋂ i, B i (b i)) (fun b => ∏ i, w i (b i)) (⋂ i, E i) (∏ i, v i) := by
  classical
  intro μ c hμ
  have key : ∀ (s : Finset ι) (b : ∀ i, β i), μ (⋂ i, if i ∈ s then E i else B i (b i)) ≤
      c * ∏ i, if i ∈ s then v i else w i (b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hμ
    | insert j s hj ih =>
      intro b
      set R : Set Ω := ⋂ i, if i = j then Set.univ else if i ∈ s then E i else B i (b i) with hR
      set r : ℝ≥0∞ := ∏ i ∈ univ.erase j, if i ∈ s then v i else w i (b i) with hr
      have hb : ∀ bj, μ (B j bj ∩ R) ≤ c * r * w j bj := fun bj => by
        refine le_trans (measure_mono fun x hx => ?_) ((ih (Function.update b j bj)).trans ?_)
        · simp only [hR, Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
          intro i
          by_cases hi : i = j
          · subst hi
            simpa [hj] using hx.1
          · have := hx.2 i
            simpa [hi] using this
        · rw [← mul_prod_erase univ _ (mem_univ j), hr]
          simp only [hj, ite_false, Function.update_self]
          refine le_of_eq ?_
          rw [prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (ne_of_mem_erase hi)]]
          ring
      have h2 := h j (OuterMeasure.restrict R μ) (c * r) fun bj => by
        rw [OuterMeasure.restrict_apply]
        exact hb bj
      rw [OuterMeasure.restrict_apply] at h2
      refine le_trans (measure_mono fun x hx => ?_) (h2.trans ?_)
      · simp only [hR, Set.mem_inter_iff, Set.mem_iInter, mem_insert] at hx ⊢
        refine ⟨by simpa using hx j, fun i => ?_⟩
        by_cases hi : i = j
        · simp [hi]
        · simpa [hi] using hx i
      · have hr' : (∏ i ∈ univ.erase j, if i ∈ insert j s then v i else w i (b i)) = r :=
          prod_congr rfl fun i hi => by simp only [mem_insert, ne_of_mem_erase hi, false_or]
        rw [← mul_prod_erase univ _ (mem_univ j), hr']
        simp only [mem_insert_self, ite_true]
        exact le_of_eq (by ring)
  obtain ⟨b⟩ : Nonempty (∀ i, β i) := inferInstance
  simpa using key univ b

end Dom

/-! ### Sites -/

section Sites

variable {Ω σ : Type*}

/-- The event that all sites of `S` are on. -/
def Sites (on : σ → Set Ω) (S : Finset σ) : Set Ω := {x | ∀ s ∈ S, x ∈ on s}

theorem Dom.univ_sites {on : σ → Set Ω} {q : ℝ≥0∞} :
    Dom (Sites on) (fun S => q ^ #S) Set.univ 1 := by
  have := Dom.base (B := Sites on) (w := fun S => q ^ #S) (∅ : Finset σ)
  simpa [Sites] using this

/-- An event all of whose points have all sites of some set of `𝒮` on is dominated with the sum
of the weights of the sets of `𝒮`. -/
theorem Dom.of_sites {on : σ → Set Ω} {w : Finset σ → ℝ≥0∞} {E : Set Ω}
    (𝒮 : Finset (Finset σ)) (h : ∀ x ∈ E, ∃ S ∈ 𝒮, x ∈ Sites on S) :
    Dom (Sites on) w E (∑ S ∈ 𝒮, w S) :=
  (Dom.biUnion 𝒮 fun S _ => Dom.base (B := Sites on) (w := w) S).mono
    (fun x hx => by simpa using h x hx) le_rfl

end Sites

/-! ### Fault assignments -/

section Faults

variable {L V : Type*} [Zero V] {q : ℝ≥0∞} {E E' : Set (L → V)} {v v' : ℝ≥0∞}

/-- **Domination of an event of fault assignments** by the events "all locations of `S` are
faulty", with the weights `q ^ |S|` of local stochastic noise of rate `q`. -/
def Cov (q : ℝ≥0∞) (E : Set (L → V)) (v : ℝ≥0∞) : Prop :=
  Dom (Sites fun l => {F : L → V | F l ≠ 0}) (fun S => q ^ #S) E v

theorem Cov.mono (h : Cov q E v) (hE : E' ⊆ E) (hv : v ≤ v') : Cov q E' v' :=
  Dom.mono h hE hv

theorem Cov.one : Cov q E 1 :=
  Dom.univ_sites.mono (Set.subset_univ _) le_rfl

theorem Cov.empty : Cov q (∅ : Set (L → V)) v := Dom.empty

theorem Cov.faulty (S : Finset L) : Cov q {F : L → V | ∀ l ∈ S, F l ≠ 0} (q ^ #S) :=
  Dom.base S

/-- **Events of disjoint regions**: the regions are the images of the injections `g i`. -/
theorem Cov.iInter_regions {ι : Type*} [Fintype ι] {R : ι → Type*} (g : ∀ i, R i → L)
    (hg : ∀ i, Function.Injective (g i)) (hd : ∀ i j a b, g i a = g j b → i = j)
    {E : ∀ i, Set (R i → V)} {v : ι → ℝ≥0∞} (h : ∀ i, Cov q (E i) (v i)) :
    Cov q {F : L → V | ∀ i, F ∘ g i ∈ E i} (∏ i, v i) := by
  classical
  have h' : ∀ i, Dom (fun S : Finset (R i) => {F : L → V | ∀ l ∈ S, F (g i l) ≠ 0})
      (fun S => q ^ #S) {F : L → V | F ∘ g i ∈ E i} (v i) := fun i =>
    Dom.comap' (B' := Sites fun l => {F : R i → V | F l ≠ 0}) (fun F : L → V => F ∘ g i)
      (fun S => Dom.base (B := fun S : Finset (R i) => {F : L → V | ∀ l ∈ S, F (g i l) ≠ 0}) S)
      (h i)
  have h2 := Dom.iInter h'
  refine Dom.mono (Dom.trans (fun S => ?_) h2) (fun F hF => by simpa using hF) le_rfl
  have hdis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint fun i =>
      (S i).map ⟨g i, hg i⟩ := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro x hx hy
    simp only [mem_map, Function.Embedding.coeFn_mk] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hy
    exact hij (hd _ _ _ _ hb.symm)
  refine (Dom.base (univ.biUnion fun i => (S i).map ⟨g i, hg i⟩)).mono (fun F hF => ?_) ?_
  · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hF
    simp only [Sites, mem_biUnion, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
      Set.mem_ofPred_eq]
    rintro _ ⟨i, a, ha, rfl⟩
    exact hF i a ha
  · rw [card_biUnion fun i hi j hj hij => hdis hi hj hij]
    simp only [card_map]
    rw [prod_pow_eq_pow_sum]

end Faults

end WeightedCover
