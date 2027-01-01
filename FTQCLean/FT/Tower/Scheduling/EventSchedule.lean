/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent

/-!
# Schedules interleaving the locations of a circuit with interaction events

The noise model of Aharonov, Kitaev and Preskill (`arXiv:quant-ph/0510231`) is a time-ordered
product of the ideal locations of a circuit and of interaction events between them. A schedule is
a list of locations `L × I` (a label and an instruction) and events `J`; the instructions are
arbitrary, with a function `supp` giving the sites on which they act. The bit circuits of
`FTQCLean.FT.Tower.Coherent.AKP` and the Clifford circuits of
`FTQCLean.FT.Tower.Coherent.Clifford.AKP` both use it.

## Main definitions and results

* `EventSchedule.firstTouch`, `EventSchedule.EventsIn`: the location absorbing a change made
  between locations.
* `EventSchedule.schedProd`: the time-ordered product.
* `EventSchedule.schedEvol`, `EventSchedule.norm_schedEvol_le`: the product as a contractive
  multilinear function of the event operators.
-/

open Finset CoherentTower

namespace EventSchedule

section Schedule

variable {L Q I J : Type} [DecidableEq Q]

/-- The first location of the schedule `σ` acting on the site `b` (the location that absorbs
a change of `b` made before it), where `supp` gives the sites of an instruction. -/
def firstTouch (supp : I → Finset Q) (b : Q) : List ((L × I) ⊕ J) → Option L
  | [] => none
  | Sum.inl x :: σ => if b ∈ supp x.2 then some x.1 else firstTouch supp b σ
  | Sum.inr _ :: σ => firstTouch supp b σ

/-- The program of locations of a schedule. -/
def progOf (σ : List ((L × I) ⊕ J)) : List (L × I) :=
  σ.filterMap Sum.getLeft?

omit [DecidableEq Q] in
@[simp]
theorem progOf_nil : progOf ([] : List ((L × I) ⊕ J)) = [] := rfl

omit [DecidableEq Q] in
@[simp]
theorem progOf_inl (x : L × I) (σ : List ((L × I) ⊕ J)) :
    progOf (Sum.inl x :: σ) = x :: progOf σ := rfl

omit [DecidableEq Q] in
@[simp]
theorem progOf_inr (j : J) (σ : List ((L × I) ⊕ J)) :
    progOf (Sum.inr j :: σ) = progOf σ := rfl

/-- The time-ordered product of a schedule: the operator `G l` at each location `l`, the operator
`y j` at each event `j`, later steps to the left. -/
def schedProd {A : Type*} [Monoid A] (G : L → A) (y : J → A) (σ : List ((L × I) ⊕ J)) :
    A :=
  (σ.map (Sum.elim (fun x => G x.1) y)).reverse.prod

omit [DecidableEq Q] in
theorem schedProd_nil {A : Type*} [Monoid A] (G : L → A) (y : J → A) :
    schedProd G y ([] : List ((L × I) ⊕ J)) = 1 := rfl

omit [DecidableEq Q] in
theorem schedProd_cons {A : Type*} [Monoid A] (G : L → A) (y : J → A)
    (a : (L × I) ⊕ J) (σ : List ((L × I) ⊕ J)) :
    schedProd G y (a :: σ) = schedProd G y σ * Sum.elim (fun x => G x.1) y a := by
  rw [schedProd, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
  rfl

/-- **The events of the schedule are absorbed by `Φ`**: for every event `j`, the first location
after `j` acting on a site of `E j` (the sites on which the event acts) belongs to `Φ`. -/
def EventsIn (supp : I → Finset Q) (E : J → Finset Q) (Φ : Finset L)
    (σ : List ((L × I) ⊕ J)) : Prop :=
  ∀ pre j post, σ = pre ++ Sum.inr j :: post →
    ∀ b ∈ E j, ∀ l, firstTouch supp b post = some l → l ∈ Φ

theorem EventsIn.tail {supp : I → Finset Q} {E : J → Finset Q} {Φ : Finset L} {a : (L × I) ⊕ J}
    {σ : List ((L × I) ⊕ J)} (h : EventsIn supp E Φ (a :: σ)) : EventsIn supp E Φ σ :=
  fun pre j post hσ => h (a :: pre) j post (by rw [hσ, List.cons_append])

theorem EventsIn.head {supp : I → Finset Q} {E : J → Finset Q} {Φ : Finset L} {j : J}
    {σ : List ((L × I) ⊕ J)} (h : EventsIn supp E Φ (Sum.inr j :: σ)) :
    ∀ b ∈ E j, ∀ l, firstTouch supp b σ = some l → l ∈ Φ :=
  h [] j σ rfl

end Schedule

/-! ### The evolution as a multilinear function of the event factors -/

section Multilinear

variable {L I J : Type} [DecidableEq L] [DecidableEq J]

omit [DecidableEq L] [DecidableEq J] in
/-- The label of a step of a schedule: a location or an event. -/
def lab : (L × I) ⊕ J → L ⊕ J :=
  Sum.map Prod.fst id

/-- The steps of a schedule, in reverse order of time. -/
def schedEquiv (σ : List ((L × I) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) : Fin (σ.map lab).length ≃ L ⊕ J :=
  Fin.revPerm.trans (List.Nodup.getEquivOfForallMemList _ hnd hc)

/-- **The evolution of a schedule** as a multilinear function of the operators of all its steps
(locations and events): the time-ordered product, later steps to the left. -/
noncomputable def schedMulti (σ : List ((L × I) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : L ⊕ J => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr (schedEquiv σ hnd hc)

theorem schedMulti_apply (σ : List ((L × I) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (z : L ⊕ J → A) :
    schedMulti σ hnd hc A z = ((σ.map lab).map z).reverse.prod := by
  rw [schedMulti, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  have h1 : (fun i => z (schedEquiv σ hnd hc i)) =
      fun i => (fun j : Fin (σ.map lab).length => z (σ.map lab)[(j : ℕ)]) i.rev := by
    funext i
    rfl
  rw [h1]
  refine (ofFn_rev (fun j : Fin _ => z (σ.map lab)[(j : ℕ)])).trans ?_
  rw [List.ofFn_getElem_eq_map]

theorem norm_schedMulti_le [Fintype L] [Fintype J] (σ : List ((L × I) ⊕ J))
    (hnd : (σ.map lab).Nodup) (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] (z : L ⊕ J → A) :
    ‖schedMulti σ hnd hc A z‖ ≤ ∏ i, ‖z i‖ := by
  rw [schedMulti, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp (schedEquiv σ hnd hc) fun i => ‖z i‖

/-- **The evolution as a multilinear function of the event operators**, the operators of the
locations being fixed to `G`: the map `M` of `PowerLawThreshold.coverWeight`. -/
noncomputable def schedEvol (σ : List ((L × I) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (G : L → A) :
    MultilinearMap (RingHom.id ℂ) (fun _ : J => A) A :=
  (schedMulti σ hnd hc A).currySum G

theorem schedEvol_apply (σ : List ((L × I) ⊕ J)) (hnd : (σ.map lab).Nodup)
    (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [Ring A] [Algebra ℂ A] (G : L → A) (y : J → A) :
    schedEvol σ hnd hc G y = schedProd G y σ := by
  rw [schedEvol, MultilinearMap.currySum_apply', schedMulti_apply, List.map_map, schedProd]
  congr 3
  funext a
  cases a <;> rfl

/-- The evolution is contractive in each event factor when the locations are contractions. -/
theorem norm_schedEvol_le [Finite L] [Fintype J] (σ : List ((L × I) ⊕ J))
    (hnd : (σ.map lab).Nodup) (hc : ∀ i, i ∈ σ.map lab) {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [NormOneClass A] {G : L → A} (hG : ∀ l, ‖G l‖ ≤ 1) (y : J → A) :
    ‖schedEvol σ hnd hc G y‖ ≤ ∏ j, ‖y j‖ := by
  have := Fintype.ofFinite L
  rw [schedEvol, MultilinearMap.currySum_apply']
  refine (norm_schedMulti_le σ hnd hc _).trans ?_
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  calc (∏ l, ‖G l‖) * ∏ j, ‖y j‖ ≤ 1 * ∏ j, ‖y j‖ :=
        mul_le_mul_of_nonneg_right (prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => hG l)
          (prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ j, ‖y j‖ := one_mul _

omit [DecidableEq L] [DecidableEq J] in
/-- A schedule with all locations in its program and all events contains every step. -/
theorem mem_map_lab {σ : List ((L × I) ⊕ J)} (hL : ∀ l, l ∈ (progOf σ).map Prod.fst)
    (hJ : ∀ j, Sum.inr j ∈ σ) (i : L ⊕ J) : i ∈ σ.map lab := by
  rcases i with l | j
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hL l)
    rw [progOf, List.mem_filterMap] at hx
    obtain ⟨a, ha, hax⟩ := hx
    rcases a with a | a
    · simp only [Sum.getLeft?_inl, Option.some.injEq] at hax
      subst hax
      exact List.mem_map.mpr ⟨Sum.inl a, ha, rfl⟩
    · simp at hax
  · exact List.mem_map.mpr ⟨Sum.inr j, hJ j, rfl⟩

end Multilinear

end EventSchedule
