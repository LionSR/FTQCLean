/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WireNetwork
import FTQCLean.Machine.Transport.Dephasing.SiteSample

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
theorem visibility_prod (q : A → ℝ) (f : A → F2 → ℝ) :
    ∑ j, phaseLaw (fun i => 1 - q i) j * ∏ i, f i (j i) =
      ∏ i, (q i * f i 0 + (1 - q i) * f i 1) := by
  let g (i : A) (x : F2) :=
    (if x = 0 then 1 - (1 - q i) else 1 - q i) * f i x
  simp only [phaseLaw, ← prod_mul_distrib]
  erw [← Fintype.prod_sum g]
  refine prod_congr rfl fun i _ => ?_
  rw [show ∑ x, g i x = g i 0 + g i 1 from Fin.sum_univ_two _]
  simp [g]

/-- Evaluate a function of a Bernoulli event of probability `p`. -/
noncomputable def coinAvg (p : ℝ) (f : Prop → ℝ) :=
  p * f True + (1 - p) * f False

namespace SiteLaw

variable (κ : SiteLaw A) (params : Params) (c : Conf A)

/-- Probability of remaining open before the next interaction. -/
noncomputable def openTo (κ : SiteLaw A) (params : Params) (c : Conf A) :
    List (Op A) → A → ℝ
  | [], _ => 1
  | o :: r, i => if i ∈ coupled o then 1 else κ.keep c o i *
      κ.openTo params ((Machine params A).next c o) r i

theorem openTo_nonneg (r : List (Op A)) (i : A) : 0 ≤ κ.openTo params c r i := by
  induction r generalizing c with
  | nil => exact zero_le_one
  | cons o r ih =>
    rw [openTo]
    split
    · exact zero_le_one
    exact mul_nonneg (κ.nonneg ..) (ih _)

/-- Joint survival to the next contact, including the noise at this
contact. These variables are independent for distinct intervals. -/
noncomputable def survival (o : Op A) (r : List (Op A)) (i : A) : ℝ :=
  κ.keep c o i * κ.openTo params ((Machine params A).next c o) r i

theorem survival_nonneg (o : Op A) (r : List (Op A)) (i : A) : 0 ≤ κ.survival params c o r i :=
  mul_nonneg (κ.nonneg ..) (κ.openTo_nonneg ..)

/-- Expected multiplier of a link from a contact at `o` to the next
contact, or to the final position if there is no further one. -/
noncomputable def linkFactor (g : Link → ℝ) (o : Op A) (r : List (Op A)) (i : A) : ℝ :=
  let q := nextContact params ((Machine params A).next c o) r
  1 + (g (c.pos i, q i) - 1) * κ.survival params c o r i

/-- Product of the individual mean weights, including all contacts. -/
noncomputable def networkProduct (κ : SiteLaw A) (params : Params) (c : Conf A)
    (g : Link → ℝ) : List (Op A) → ℝ
  | [] => 1
  | o :: r =>
      ((contacts c.pos o).map g).prod *
      (∏ i ∈ coupled o, κ.linkFactor params c g o r i) *
      κ.networkProduct params ((Machine params A).next c o) g r

open scoped Classical in
/-- At an interaction, close the incoming interval and start the next one. -/
noncomputable def wireStep (u : Prop) (z : ℝ) (f : Prop → ℝ) (b : F2) (p : Prop) :=
  f (u ∨ b = 0 ∧ p) * (if u ∧ b = 0 ∧ p then z else 1)

open scoped Classical in
private theorem step_mean (a b z : ℝ) (u : Prop) (f : Prop → ℝ) :
    a * coinAvg b (wireStep u z f 0) + (1 - a) * coinAvg b (wireStep u z f 1) =
      coinAvg (if u then 1 else a * b) f * (if u then 1 + (z - 1) * (a * b) else 1) := by
  by_cases h : u <;> simp [wireStep, coinAvg, h] <;> ring

omit [DecidableEq A] in
private theorem prod_moveLinks (p q : A → Point) (g : Link → ℝ) :
    ((moveLinks p q).map g).prod = ∏ i, g (p i, q i) := by
  classical
  rw [moveLinks, List.map_map, ← List.prod_toFinset _ (nodup_toList _), toList_toFinset]
  rfl

variable {κ params} {ν : Conf A → PhaseNoise A} (K : κ.Split ν params)

/-- Pathwise update of the outstanding and completed link weights. -/
theorem step_product (c' : Conf A) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1)
    (o : Op A) (r : List (Op A)) (f : A → Prop → ℝ) (j : A → F2)
    {B : MaskedLayer A} (he : B.gates = (Machine params A).emit c' o)
    (hm : B.mask = j) (R : List (MaskedLayer A)) :
    let d := (Machine params A).next c' o
    let q := nextContact params d r
    (∏ i, f i (intactFuture (B :: R) i)) * ((wireNetwork params c' (o :: r) (B :: R)).map g).prod =
      ((contacts c'.pos o).map g).prod *
      ((∏ i, wireStep (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i) (intactFuture R i)) *
        ((wireNetwork params d r R).map g).prod) := by
  classical
  intro d q
  let p := nextContact params c' (o :: r)
  have hs (i : A) :
      f i (intactFuture (B :: R) i) * g (p i, intactEnd B R p q i) =
        wireStep (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i) (intactFuture R i) := by
    have he : intactFuture (B :: R) i = (i ∈ coupled o ∨ j i = 0 ∧ intactFuture R i) := by
      rw [propext (intactFuture_cons ..)]
      rw [he, hm, ← interactions_emit params c' o]
      rfl
    rw [he, wireStep]
    have hb : B.mask i = j i := congrFun hm i
    have hp : p i = if i ∈ coupled o then c'.pos i else q i := rfl
    by_cases hi : i ∈ coupled o <;> by_cases h : j i = 0 ∧ intactFuture R i <;>
      simp only [intactEnd, hb, hp, hi, h, true_and, false_and, ite_false, ite_true, hg]
  rw [wireNetwork, List.map_append, List.map_append, List.prod_append, List.prod_append,
    prod_moveLinks, show (∏ i, wireStep (i ∈ coupled o) (g (c'.pos i, q i)) (f i) (j i)
      (intactFuture R i)) = _ from (prod_congr (s₁ := univ) rfl fun i _ => hs i).symm,
    prod_mul_distrib]
  change _ * ((_ * ∏ i, g (p i, intactEnd B R p q i)) * _) = _
  ring

private theorem step_factor (κ : SiteLaw A) (params : Params)
    (c : Conf A) (g : Link → ℝ) (o : Op A) (r : List (Op A)) (f : A → Prop → ℝ) :
    let d := (Machine params A).next c o
    let q := nextContact params d r
    ∑ j, κ.masks c o j * ∏ i, coinAvg (κ.openTo params d r i)
        (wireStep (i ∈ coupled o) (g (c.pos i, q i)) (f i) (j i)) =
      (∏ i, coinAvg (κ.openTo params c (o :: r) i) (f i)) *
        ∏ i ∈ coupled o, κ.linkFactor params c g o r i := by
  intro d q
  rw [masks, visibility_prod (κ.keep c o) (fun i b =>
    coinAvg (κ.openTo params d r i) (wireStep (i ∈ coupled o) (g (c.pos i, q i)) (f i) b))]
  conv_rhs =>
    rhs
    rw [← univ_inter (coupled o), ← filter_mem_eq_inter, prod_filter]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [step_mean, openTo]
  by_cases hi : i ∈ coupled o <;> simp [hi, linkFactor, survival, q, d]

namespace Split

/-- Joint generating function with the open intervals to the first
interaction. These intervals use masks disjoint from every charged link. -/
theorem network_with_future (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1)
    (r : List (Op A)) (f : A → Prop → ℝ) :
    K.draw c r (fun R =>
      (∏ i, f i (intactFuture R i)) * ((wireNetwork params c r R).map g).prod) =
    (∏ i, coinAvg (κ.openTo params c r i) (f i)) * κ.networkProduct params c g r := by
  induction r generalizing c f with
  | nil => simp [draw, wireNetwork, networkProduct, coinAvg, openTo, intactFuture]
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    let q := nextContact params d r
    let h := fun (j : A → F2) (i : A) =>
      wireStep (i ∈ coupled o) (g (c.pos i, q i)) (f i) (j i)
    let x := ((contacts c.pos o).map g).prod
    let y := κ.networkProduct params d g r
    let H := fun j => ∏ i, coinAvg (κ.openTo params d r i) (h j i)
    rw [draw]
    have hs (j : A → F2) := ih d (h j)
    have hw (j : A → F2) :=
      step_product c g hg o r f j (K.emits c o j) (K.mask_eq c o j)
    simp_rw [hw]
    change (∑ j, κ.masks c o j * K.draw d r (fun R =>
      x * ((∏ i, h j i (intactFuture R i)) * ((wireNetwork params d r R).map g).prod))) = _
    simp_rw [draw_mul, hs]
    change (∑ j, κ.masks c o j * (x * (H j * y))) = _
    have he : (∑ j, κ.masks c o j * (x * (H j * y))) =
        x * (∑ j, κ.masks c o j * H j) * y := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [he]
    have ha := step_factor κ params c g o r f
    change (∑ j, κ.masks c o j * H j) = _ at ha
    rw [ha, networkProduct]
    unfold x y d
    ring

/-- **Product law.** The weighting may depend arbitrarily on the
geometry of each link and may include negative values. -/
theorem network_product (r : List (Op A)) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1) :
    K.draw c r (fun R => ((wireNetwork params c r R).map g).prod) =
      κ.networkProduct params c g r := by
  simpa [coinAvg] using K.network_with_future c g hg r (fun _ _ => 1)

/-- Lift a multiplicative certificate for each compatible mask to a
bound for the original phase-noise distribution. -/
theorem network_test (K : κ.Split ν params) (σ : List (Op A)) (F : FlatCircuit A → ℝ)
    (b : ℝ) (g : Link → ℝ) (hg : ∀ p, g (p, p) = 1)
    (h : ∀ R, Aligned params c σ R →
      b * mix R F ≤ ((wireNetwork params c σ R).map g).prod) :
    b * evolve ν params c σ F ≤ κ.networkProduct params c g σ := by
  rw [K.disintegrate, ← draw_mul, ← K.network_product c σ g hg]
  exact K.draw_le_aligned c σ _ _ h

end Split

end SiteLaw

end AtomArray.Transport.PhaseNoise
