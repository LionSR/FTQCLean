/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.WireNetwork
import FTQCLean.Machine.Transport.MaskSample

/-!
# Product law for the whole surviving network

Give each link an arbitrary real weight, one on links of length zero.
The mean product over the pruned network is the product of the mean
weights of the individual links. Masks at an intervention belong to
the *outgoing* segment. The unused part of the trajectory before the
first contact is independent of the completed links.

This is a statement about the auxiliary dephasing masks. It makes no
independence assertion about the actual measurement records.
-/

open Finset Real KrausFamily AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A product of one-site functions averages independently. -/
theorem mask_prod (T₂ : ℝ) (t : ℕ) (f : A → F2 → ℝ) :
    ∑ j, maskLaw A T₂ t j * ∏ i, f i (j i) =
      ∏ i, (exp (-(t / T₂)) * f i 0 + (1 - exp (-(t / T₂))) * f i 1) := by
  let g (i : A) (x : F2) :=
    (if x = 0 then 1 - (1 - exp (-(t / T₂))) else 1 - exp (-(t / T₂))) * f i x
  simp only [maskLaw, phaseLaw, ← prod_mul_distrib]
  erw [← Fintype.prod_sum g]
  refine prod_congr rfl fun i _ => ?_
  rw [show ∑ x, g i x = g i 0 + g i 1 from Fin.sum_univ_two _]
  simp [g]

/-- Evaluate a function of a Bernoulli event of probability `p`. -/
noncomputable def coinAvg (p : ℝ) (f : Prop → ℝ) :=
  p * f True + (1 - p) * f False

variable (ν : PhaseNoise A) (params : Params) (c : Conf A) (T₂ : ℝ) (τ : Op A → ℕ)

/-- Expected multiplier of a link from a contact at `o` to the next
contact, or to the final position if there is no further one. -/
noncomputable def linkFactor (g : Link → ℝ) (o : Op A) (r : List (Op A)) (i : A) : ℝ :=
  let q := nextContact params ((Machine params A).next c o) r
  1 + (g (c.pos i, q i) - 1) * exp (-((τ o + remaining coupled τ r i : ℕ) / T₂))

/-- Product of the individual mean weights, including all contacts. -/
noncomputable def networkProduct (params : Params) (c : Conf A) (T₂ : ℝ) (τ : Op A → ℕ)
    (g : Link → ℝ) : List (Op A) → ℝ
  | [] => 1
  | o :: r =>
      ((contacts c.pos o).map g).prod *
      (∏ i ∈ coupled o, linkFactor params c T₂ τ g o r i) *
      networkProduct params ((Machine params A).next c o) T₂ τ g r

open scoped Classical in
private noncomputable def step (u : Prop) (z : ℝ) (f : Prop → ℝ) (b : F2) (p : Prop) :=
  f (u ∨ b = 0 ∧ p) * (if u ∧ b = 0 ∧ p then z else 1)

open scoped Classical in
private theorem step_mean (a b z : ℝ) (u : Prop) (f : Prop → ℝ) :
    a * coinAvg b (step u z f 0) + (1 - a) * coinAvg b (step u z f 1) =
      coinAvg (if u then 1 else a * b) f * (if u then 1 + (z - 1) * (a * b) else 1) := by
  by_cases h : u <;> simp [step, coinAvg, h] <;> ring

omit [DecidableEq A] in
private theorem prod_moveLinks (p q : A → Point) (g : Link → ℝ) :
    ((moveLinks p q).map g).prod = ∏ i, g (p i, q i) := by
  classical
  rw [moveLinks, List.map_map, ← List.prod_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

private theorem step_product (c' : Conf A) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1)
    (o : Op A) (r : List (Op A)) (f : A → Prop → ℝ) (j : A → F2)
    (R : List (MaskedLayer A)) :
    let B := ν.conditioned params c τ o j
    let d := (Machine params A).next c' o
    let q := nextContact params d r
    (∏ i, f i (intactFuture (B :: R) i)) * ((wireNetwork params c' (o :: r) (B :: R)).map g).prod =
      ((contacts c'.pos o).map g).prod *
      ((∏ i, step (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i) (intactFuture R i)) *
        ((wireNetwork params d r R).map g).prod) := by
  classical
  intro B d q
  let p := nextContact params c' (o :: r)
  have hs (i : A) :
      f i (intactFuture (B :: R) i) * g (p i, intactEnd B R p q i) =
        step (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i) (intactFuture R i) := by
    have he : intactFuture (B :: R) i = (i ∈ coupled o ∨ j i = 0 ∧ intactFuture R i) := by
      rw [propext (intactFuture_cons ..), ← interactions_emit params c o]
      rfl
    rw [he, step]
    have hb : B.mask i = j i := rfl
    have hp : p i = if i ∈ coupled o then c'.pos i else q i := rfl
    by_cases hi : i ∈ coupled o <;> by_cases h : j i = 0 ∧ intactFuture R i <;>
      simp only [intactEnd, hb, hp, hi, h, true_and, false_and, ite_false, ite_true, hg]
  rw [wireNetwork, List.map_append, List.map_append, List.prod_append, List.prod_append,
    prod_moveLinks, show (∏ i, step (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i)
      (intactFuture R i)) = _ from (prod_congr (s₁ := univ) rfl fun i _ => hs i).symm,
    prod_mul_distrib]
  change _ * ((_ * ∏ i, g (p i, intactEnd B R p q i)) * _) = _
  ring

private theorem step_factor (c' : Conf A) (g : Link → ℝ) (o : Op A) (r : List (Op A))
    (f : A → Prop → ℝ) :
    let q := nextContact params ((Machine params A).next c' o) r
    ∑ j, maskLaw A T₂ (τ o) j * ∏ i,
      coinAvg (exp (-(remaining coupled τ r i / T₂)))
        (step (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i)) =
      (∏ i, coinAvg (exp (-(remaining coupled τ (o :: r) i / T₂))) (f i)) *
        ∏ i ∈ coupled o, linkFactor params c' T₂ τ g o r i := by
  intro q
  rw [mask_prod T₂ (τ o) (fun i b =>
    coinAvg (exp (-(remaining coupled τ r i / T₂)))
      (step (i ∈ coupled o) (g (c'.pos i, q i)) (f i) b))]
  conv_rhs =>
    rhs
    rw [← univ_inter (coupled o), ← filter_mem_eq_inter, prod_filter]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [step_mean, remaining_cons]
  by_cases hi : i ∈ coupled o <;>
    simp [hi, carry, linkFactor, q, add_div, exp_add, mul_comm]

private theorem sample_mul (r : List (Op A)) (x : ℝ) (F : List (MaskedLayer A) → ℝ) :
    ν.sample params c T₂ τ r (fun R => x * F R) = x * ν.sample params c T₂ τ r F := by
  simpa only [zero_add] using ν.sample_affine params c T₂ τ r 0 x F

/-- Joint generating function with the still-open intervals to the
first interaction. These intervals use masks disjoint from every
already charged link. -/
theorem network_with_future (c' : Conf A) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1)
    (r : List (Op A)) (f : A → Prop → ℝ) :
    ν.sample params c T₂ τ r (fun R =>
      (∏ i, f i (intactFuture R i)) * ((wireNetwork params c' r R).map g).prod) =
    (∏ i, coinAvg (exp (-(remaining coupled τ r i / T₂))) (f i)) *
      networkProduct params c' T₂ τ g r := by
  induction r generalizing c' f with
  | nil => simp [sample, wireNetwork, networkProduct, coinAvg, remaining, intactFuture]
  | cons o r ih =>
    let d := (Machine params A).next c' o
    let q := nextContact params d r
    let h := fun (j : A → F2) (i : A) =>
      step (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i)
    let x := ((contacts c'.pos o).map g).prod
    let y := networkProduct params d T₂ τ g r
    let H := fun j => ∏ i, coinAvg (exp (-(remaining coupled τ r i / T₂))) (h j i)
    rw [sample, sample_sum]
    have hs (j : A → F2) := ih d (h j)
    simp_rw [step_product ν params c τ c' g hg o r f, sample_mul]
    change (∑ j, _ * (x * ν.sample params c T₂ τ r (fun R =>
      (∏ i, h j i (intactFuture R i)) * ((wireNetwork params d r R).map g).prod))) = _
    simp_rw [hs]
    change (∑ j, maskLaw A T₂ (τ o) j * (x * (H j * y))) = _
    have he : (∑ j, maskLaw A T₂ (τ o) j * (x * (H j * y))) =
        x * (∑ j, maskLaw A T₂ (τ o) j * H j) * y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [he]
    have ha := step_factor params T₂ τ c' g o r f
    change (∑ j, maskLaw A T₂ (τ o) j * H j) = _ at ha
    rw [ha, networkProduct]
    unfold x y d
    ring

/-- **Product law.** This allows arbitrary real weights, including
generating functions of clipped or unclipped travel distances. -/
theorem network_product (r : List (Op A)) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1) :
    ν.sample params c T₂ τ r (fun R => ((wireNetwork params c r R).map g).prod) =
      networkProduct params c T₂ τ g r := by
  simpa [coinAvg] using network_with_future ν params c T₂ τ c g hg r (fun _ _ => 1)

/-- Pointwise comparison is only needed for lists carrying the specified
gates, in their original order. -/
theorem sample_le_aligned (hT : 0 < T₂) (σ : List (Op A)) (F G : List (MaskedLayer A) → ℝ)
    (h : ∀ R, Aligned params c σ R → F R ≤ G R) :
    ν.sample params c T₂ τ σ F ≤ ν.sample params c T₂ τ σ G := by
  induction σ generalizing F G with
  | nil => exact h [] rfl
  | cons o σ ih =>
    rw [sample, sample]
    refine ih _ _ fun R ha => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (h _ ?_) (mask_nonneg hT _ _)
    exact congrArg (List.cons ((Machine params A).emit c o : FlatCircuit A)) ha

variable {ν params c T₂ τ}

/-- Lift a multiplicative certificate for every compatible mask to a
bound for the original phase-noise distribution. -/
theorem DephasesFor.network_test (hν : ν.DephasesFor T₂ τ) (hT : 0 < T₂) (σ : List (Op A))
    (F : FlatCircuit A → ℝ) (b : ℝ) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1)
    (h : ∀ R, Aligned params c σ R →
      b * mix R F ≤ ((wireNetwork params c σ R).map g).prod) :
    b * ν.average params c σ F ≤ networkProduct params c T₂ τ g σ := by
  rw [hν.disintegrate, ← sample_mul, ← network_product ν _ _ _ _ _ g hg]
  exact sample_le_aligned _ _ _ _ _ hT σ _ _ h

end AtomArray.Transport.PhaseNoise
