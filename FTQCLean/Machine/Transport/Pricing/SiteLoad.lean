/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.AdaptiveWork
import FTQCLean.Machine.Transport.Network.NetworkLaw

/-!
# A deterministic measure of coherent traffic

Use both orientations of each CZ with half the tilt. Use the
forward orientation of each wire, weighted by its survival probability
and the slope of the chord of the exponential test. This counts a contact
once and charges half its length to each endpoint. There is no entropy
or capacity assumption on the measurement record.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.SiteLaw

variable {A : Type} [Fintype A] [DecidableEq A] (κ : SiteLaw A)
  (params : Params) (c : Conf A) (s : ℝ)

private noncomputable def evaluate (e : Link) : LinkMeasure :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Link => ℝ) e

private noncomputable def contactMeasure (E : List Link) : LinkMeasure :=
  (E.map fun e => (1 / 2 : ℝ) • (evaluate e + evaluate e.swap)).sum

private theorem contacts_apply (E : List Link) (z : Link → ℝ) :
    contactMeasure E z = (E.map fun e => (z e + z e.swap) / 2).sum := by
  unfold contactMeasure
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, ih, LinearMap.smul_apply,
      smul_eq_mul]
    change (1 / 2 : ℝ) * (z e + z e.swap) + _ = _
    ring

/-- The outgoing wire stops at the next contact or at the output. -/
def segment (params : Params) (c : Conf A) (o : Op A) (r : List (Op A)) (i : A) : Link :=
  (c.pos i, nextContact params ((Machine params A).next c o) r i)

/-- Chord slope at a partition whose link prices lie between zero and two. -/
noncomputable def slope (s : ℝ) : ℝ := (exp (2 * s) - 1) / 2

theorem slope_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ slope s :=
  div_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))) (by norm_num)

/-- The deterministic weighted network associated with the schedule. -/
noncomputable def traffic (κ : SiteLaw A) (params : Params) (c : Conf A) (s : ℝ) :
    List (Op A) → LinkMeasure
  | [] => 0
  | o :: r =>
    s • contactMeasure (contacts c.pos o) +
      (∑ i ∈ coupled o, (slope s * κ.survival params c o r i) • evaluate (segment params c o r i)) +
      κ.traffic params ((Machine params A).next c o) s r

theorem traffic_cons (o : Op A) (r : List (Op A)) (z : Link → ℝ) :
    κ.traffic params c s (o :: r) z =
      s * ((contacts c.pos o).map fun e => (z e + z e.swap) / 2).sum +
      (∑ i ∈ coupled o, slope s * κ.survival params c o r i * z (segment params c o r i)) +
      κ.traffic params ((Machine params A).next c o) s r z := by
  rw [traffic, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    contacts_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul, evaluate, LinearMap.proj_apply]

variable {s}

theorem traffic_mono (hs : 0 ≤ s) (σ : List (Op A)) :
    Monotone (κ.traffic params c s σ) := by
  intro z w h
  induction σ generalizing c with
  | nil => exact le_rfl
  | cons o r ih =>
    rw [traffic_cons, traffic_cons]
    refine add_le_add (add_le_add ?_ ?_) (ih _)
    · exact mul_le_mul_of_nonneg_left (List.sum_le_sum fun e _ =>
        div_le_div_of_nonneg_right (add_le_add (h e) (h e.swap)) (by norm_num)) hs
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _)
      (mul_nonneg (slope_nonneg hs) (κ.survival_nonneg ..))

omit [DecidableEq A] in
private theorem contact_sites {p : A → Point} {o : Op A} {e : Link} (he : e ∈ contacts p o) :
    e.1 ∈ univ.image p ∧ e.2 ∈ univ.image p := by
  cases o with
  | rydberg ps =>
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩
  | _ => simp [contacts] at he

/-- A finite box is unnecessary. A finite set of sites captures all
endpoints, even when the available plane is unbounded. -/
theorem finite_traffic (s : ℝ) (σ : List (Op A)) :
    ∃ V : Finset Point, ∀ U, V ⊆ U → (κ.traffic params c s σ).boundary U = 0 := by
  induction σ generalizing c with
  | nil => exact ⟨∅, fun _ _ => rfl⟩
  | cons o r ih =>
    let d : Conf A := (Machine params A).next c o
    obtain ⟨V, hv⟩ := ih d
    refine ⟨V ∪ (univ.image c.pos ∪ univ.image (nextContact params d r)), ?_⟩
    intro U h
    rw [LinkMeasure.boundary, LinkMeasure.cost, traffic_cons]
    have hl : univ.image c.pos ⊆ U := subset_union_left.trans (subset_union_right.trans h)
    have hr : univ.image (nextContact params d r) ⊆ U :=
      subset_union_right.trans (subset_union_right.trans h)
    have hc : ((contacts c.pos o).map fun e =>
          ((crosses U e : ℝ) + crosses U e.swap) / 2).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        obtain ⟨ha, hb⟩ := contact_sites he
        simp [crosses, hl ha, hl hb]
    have hv' := hv U (subset_union_left.trans h)
    change _ + _ + (κ.traffic params d s r).boundary U = _
    rw [hc, mul_zero, zero_add, hv', add_zero]
    refine sum_eq_zero fun i _ => ?_
    have h₁ := hl (mem_image_of_mem c.pos (mem_univ i))
    have h₂ := hr (mem_image_of_mem (nextContact params d r) (mem_univ i))
    change _ * (crosses U (c.pos i, nextContact params d r i) : ℝ) = _
    simp [crosses, h₁, h₂]

end AtomArray.Transport.PhaseNoise.SiteLaw
