/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryStochastic
import FTQCLean.FT.Threshold.AGP.Grid.Factory
import FTQCLean.FT.Threshold.AGP.Grid.RouteLaw

/-!
# Routed circuits with distillation under local stochastic noise

A circuit with magic slots, such as that of a word of `H`, `S`, `T`, `CNOT` with intermediate
measurements (`BS5Fac.adaptF`), with `r` rounds of distillation in front of its magic states
(`BS5Fac.facU`) is routed on the grid or on two lines (`AGP.Grid.routeC`). The raw magic states
arrive on the grid at the time `0`. This file bounds the failure probability of the routed circuit
when a location that is not an arrival has the rate `q` and an arrival has the rate `ω ≤ 1/250`: it
is at most `N q + s (1/450) (1/2)^(2^(r-5))`, with `N` locations and `s` magic states in the
circuit.

## Main statements

* `AGP.Grid.plain_roundsU`: the circuit with its factories can be routed.
* `AGP.Grid.statDist_roundsN_le`: the failure probability.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.4, 14.1 and 15.2.2.
-/

open Finset
open BS5Fac (roundsU FCirc)

namespace AGP

namespace Grid

section Arrive

variable {Out : Type} {V : BS5Tower.UCirc Out}

/-- A location of the routed circuit prepares `q` where it arrives. -/
def ArrAt (V : BS5Tower.UCirc Out) (q : V.C.Q) (i : (routeX V).1.L) : Prop :=
  (i, CSSTower.Op.prep q) ∈ (routeX V).1.prog ∧
    arrives (routeS V i).1 (.prep q : CSSTower.Op V.C.Q) = true

theorem ArrAt.entry {q : V.C.Q} {i : (routeX V).1.L} (h : ArrAt V q i) :
    (ents V).get i = ((some 2, 0, home (col V) q), .prep q, none, 0) := by
  have h1 := mem_routeC h.1
  have h2 : arrives ((ents V).get i).1.1 (.prep q : CSSTower.Op V.C.Q) = true := h.2
  rcases ent_get i with ⟨q', h3, -⟩ | ⟨y, -, -, h3⟩
  · rw [h3] at h1 ⊢
    rw [CSSTower.Op.prep.inj h1]
  · rcases h3 with ⟨-, q', h3⟩ | ⟨-, h3, h4⟩
    · exact absurd (h1.trans h3) (by simp)
    · rw [← h3, ← h1, h2] at h4
      exact absurd h4 (by simp)

/-- **A state arrives once.** -/
theorem ArrAt.unique (h : Plain V) {q : V.C.Q} {i j : (routeX V).1.L} (hi : ArrAt V q i)
    (hj : ArrAt V q j) : i = j := by
  by_contra hij
  have h2 : routeS V i = routeS V j := by
    rw [routeS, routeS, hi.entry, hj.entry]
  have h1 : Sep (routeS V i) (routeS V j) := (placed_routeC h false).2.2.1 i j hij
  rw [h2] at h1
  exact h1 rfl _ (.inl rfl) (.inl rfl)

/-- A location that is an arrival has the kind `3`, and conversely. -/
theorem arrives_of_kindU {i : (routeX V).1.L} (h : kindU (routeX V).1 (routeX V).2 i = 3) :
    ∃ q, ArrAt V q i := by
  obtain ⟨⟨i, op⟩, hx, rfl⟩ := List.mem_map.mp ((routeX V).1.complete i)
  rw [kindU_eq hx] at h
  have h1 := opKind_lt ((routeX V).2 i).1 op
  split_ifs at h with h2
  · cases op with
    | prep q => exact ⟨q, hx, h2⟩
    | _ => cases h2
  · omega

end Arrive

/-! ### The failure probability -/

section Failure

variable {Out : Type} {F : FCirc Out} (hF : F.WF) (hP : PlainF F) (r : ℕ) (tw : Bool)

include hP in
/-- **The circuit with its factories can be routed.** -/
theorem plain_roundsU : Plain (roundsU hF r) := (PlainF.rounds r hP).toU _

/-- **The levels of the simulation of a routed circuit** with `r` rounds of distillation, on the
grid (`tw = false`) or on two lines (`tw = true`). -/
noncomputable def roundsN [Fintype Out] [DecidableEq Out] (l : ℕ) :
    NoisyCircuit (lev tw (routeX (roundsU hF r)) l).1.L Out :=
  BS5Tower.pnoisy (gl tw (freeR (roundsU hF r)) (causalB_route (roundsU hF r)) (roundsU hF r).hρ l)
    (ugood_gl free_routeC (routeB_eq (plain_roundsU hF hP r)) l)

open Classical in
/-- **The raw magic states hit by a fault path.** -/
noncomputable def hitR (Φ : Finset (routeX (roundsU hF r)).1.L) : Finset (FCirc.rounds r F).S :=
  Finset.univ.filter fun s => ∃ i ∈ Φ, ArrAt (roundsU hF r) ((FCirc.rounds r F).sq s) i

variable {hF hP r tw}

theorem mem_hitR {Φ : Finset (routeX (roundsU hF r)).1.L} {s : (FCirc.rounds r F).S} :
    s ∈ hitR hF r Φ ↔ ∃ i ∈ Φ, ArrAt (roundsU hF r) ((FCirc.rounds r F).sq s) i := by
  simp [hitR]

/-- **Faults at the arrivals that the factories correct** give the outcome distribution of the
circuit on exact magic states. -/
theorem physLaw_roundsU [DecidableEq Out] (hP : PlainF F) {P : Out → ℝ}
    (hT : F.Tol (fun B => B = ∅) P)
    {f : (routeX (roundsU hF r)).1.L → CSSTower.Fault}
    {Φ : Finset (routeX (roundsU hF r)).1.L} (hf : ∀ i, i ∉ Φ → f i = 0)
    (hΦ : ∀ i ∈ Φ, kindU (routeX (roundsU hF r)).1 (routeX (roundsU hF r)).2 i = 3)
    (hB : FCirc.badR r F (hitR hF r Φ) = ∅) (y : Out) :
    (gl tw (freeR (roundsU hF r)) (causalB_route (roundsU hF r)) (roundsU hF r).hρ 0).physLaw f y =
      P y := by
  have hA : AtArr (roundsU hF r) f := fun i hi => by
    by_contra h
    obtain ⟨q, h1, h2⟩ := arrives_of_kindU (hΦ i (by_contra fun h' => h (hf i h')))
    rw [← mem_routeC h1] at hi
    exact absurd (hi.symm.trans h2) (by simp)
  obtain ⟨a, b, hab, h⟩ := physLaw_route (plain_roundsU hF hP r) tw hA
  refine (h y).trans (BS5Fac.sum_recDistI_roundsU hF hT r hB a b
    (fun s hs => hab _ fun i h1 h2 => ?_) y)
  refine hf i fun hi => hs ?_
  exact mem_hitR.mpr ⟨i, hi, h1, h2⟩

/-- The ideal outcome distribution of every level is that of the circuit on exact magic states. -/
theorem ideal_roundsN [Fintype Out] [DecidableEq Out] {P : Out → ℝ}
    (hT : F.Tol (fun B => B = ∅) P) : (roundsN hF hP r tw 0).ideal = P := by
  funext y
  refine physLaw_roundsU hP hT (Φ := ∅) (fun _ _ => rfl) (by simp) ?_ y
  have h : hitR hF r ∅ = ∅ := by simp [hitR]
  rw [h]
  exact FCirc.badR_empty r _

/-- The raw magic states that are hit are local stochastic. -/
theorem isLocalStochastic_hitR (hP : PlainF F) {w : Finset (routeX (roundsU hF r)).1.L → ℝ}
    {p : (routeX (roundsU hF r)).1.L → ℝ} (h : IsLocalStochastic w p) {ω : ℝ} (hω : 0 ≤ ω)
    (hp : ∀ i, kindU (routeX (roundsU hF r)).1 (routeX (roundsU hF r)).2 i = 3 → p i ≤ ω) :
    IsLocalStochastic (fun Ψ => ∑ Φ with hitR hF r Φ = Ψ, w Φ) (fun _ => ω) := by
  classical
  refine BS5Fac.isLocalStochastic_image h _ fun S => ?_
  let N (s : (FCirc.rounds r F).S) : Finset (routeX (roundsU hF r)).1.L :=
    Finset.univ.filter fun i => ArrAt (roundsU hF r) ((FCirc.rounds r F).sq s) i
  refine (h.sum_le_prod_of_disjoint_witness S (fun s => (N s).image fun i => {i})
    (fun Φ => S ⊆ hitR hF r Φ) fun Φ hΦ => ?_).trans ?_
  · have h1 : ∀ s, ∃ T : Finset (routeX (roundsU hF r)).1.L, s ∈ S →
        ∃ i ∈ Φ, ArrAt (roundsU hF r) ((FCirc.rounds r F).sq s) i ∧ T = {i} := fun s => by
      by_cases hs : s ∈ S
      · obtain ⟨i, hi, h1⟩ := mem_hitR.mp (hΦ hs)
        exact ⟨{i}, fun _ => ⟨i, hi, h1, rfl⟩⟩
      · exact ⟨∅, fun h => absurd h hs⟩
    choose T hT using h1
    refine ⟨T, fun s hs => ?_, fun s hs t ht hst => ?_⟩
    · obtain ⟨i, hi, h1, h2⟩ := hT s hs
      rw [h2]
      exact ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩, singleton_subset_iff.mpr hi⟩
    · obtain ⟨i, -, h1, h2⟩ := hT s hs
      obtain ⟨j, -, h3, h4⟩ := hT t ht
      rw [h2, h4, disjoint_singleton]
      rintro rfl
      refine hst ((FCirc.rounds r F).sq_inj ?_)
      have h5 := h1.entry.symm.trans h3.entry
      exact CSSTower.Op.prep.inj (congrArg (fun x : REnt _ _ => x.2.1) h5)
  · refine prod_le_prod₀ (fun s _ => sum_nonneg fun T _ => prod_nonneg fun t _ => h.rate_nonneg t)
      fun s _ => ?_
    have h1 : #((N s).image fun i => ({i} : Finset _)) ≤ 1 :=
      card_image_le.trans (card_le_one.mpr fun i hi j hj =>
        (mem_filter.mp hi).2.unique (plain_roundsU hF hP r) (mem_filter.mp hj).2)
    refine (sum_le_card_nsmul _ _ ω fun T hT => ?_).trans ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hT
      rw [prod_singleton]
      obtain ⟨h2, h3⟩ := (mem_filter.mp hi).2
      exact hp i ((kindU_eq h2).trans (ite_eq_left h3))
    · rw [nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr h1) hω).trans_eq (by simp)

/-- **The probability of a bad slot of the circuit** after `5 + r` rounds. -/
theorem sum_badR_hitR_le (hP : PlainF F) {w : Finset (routeX (roundsU hF (5 + r))).1.L → ℝ}
    {p : (routeX (roundsU hF (5 + r))).1.L → ℝ} (h : IsLocalStochastic w p) {ω : ℝ} (hω : 0 ≤ ω)
    (hω1 : ω ≤ 1 / 250) (hp : ∀ i, kindU (routeX (roundsU hF (5 + r))).1
      (routeX (roundsU hF (5 + r))).2 i = 3 → p i ≤ ω) :
    ∑ Φ with FCirc.badR (5 + r) F (hitR hF (5 + r) Φ) ≠ ∅, w Φ ≤
      Fintype.card F.S * (1 / 450 * (1 / 2) ^ 2 ^ r) := by
  refine le_of_eq_of_le ?_
    (BS5Fac.sum_badR_le hω hω1 r (F) (isLocalStochastic_hitR hP h hω hp))
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_congr (filter_congr fun Φ _ => by simp) fun _ _ => rfl

omit hF hP r tw in
/-- **Two kinds of failure**: if the realizations whose fault path has neither of two properties
are ideal, the distance to the ideal outcome distribution is at most the sum of the probabilities
of the two properties. -/
theorem statDist_le_add {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
    {N : NoisyCircuit Loc Ω} {I : Type*} [Fintype I] (ν : AdvNoise N I)
    (A B : Finset Loc → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ Φ, ¬ A Φ → ¬ B Φ → ∀ R : N.Real Φ, N.out R = N.ideal) :
    statDist ν.out N.ideal ≤ ∑ Φ with A Φ, ν.pathWeight Φ + ∑ Φ with B Φ, ν.pathWeight Φ := by
  refine (statDist_mixture_le ν.w_nonneg ν.w_sum (fun i => N.isProbDist_out (ν.real i))
    N.isProbDist_ideal (fun i => A (ν.path i) ∨ B (ν.path i)) fun i hi => ?_).trans ?_
  · rw [not_or] at hi
    exact h _ hi.1 hi.2 _
  · rw [ν.sum_pathWeight A, ν.sum_pathWeight B, sum_filter, sum_filter, sum_filter,
      ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h5 := ν.w_nonneg i
    by_cases hA : A (ν.path i) <;> by_cases hB : B (ν.path i) <;> simp [hA, hB, h5]

/-- **The failure probability of a routed circuit** with `5 + r` rounds of distillation: the
locations that are not arrivals fail with the rate `q`, and the raw magic states have the rate
`ω ≤ 1/250`. -/
theorem statDist_roundsN_le [Fintype Out] [DecidableEq Out] {P : Out → ℝ}
    (hT : F.Tol (fun B => B = ∅) P) {I : Type*} [Fintype I]
    (ν : AdvNoise (roundsN hF hP (5 + r) tw 0) I)
    {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (hω1 : ω ≤ 1 / 250)
    (hν : ∀ s, ν.rate s ≤ if kindA tw (routeX (roundsU hF (5 + r))) 0 s = 3 then ω else q) :
    statDist ν.out (roundsN hF hP (5 + r) tw 0).ideal ≤
      Fintype.card (routeX (roundsU hF (5 + r))).1.L * q +
        Fintype.card F.S * (1 / 450 * (1 / 2) ^ 2 ^ r) := by
  classical
  let kd := kindA tw (routeX (roundsU hF (5 + r))) 0
  let A (Φ : Finset (lev tw (routeX (roundsU hF (5 + r))) 0).1.L) : Prop := ∃ i ∈ Φ, kd i ≠ 3
  let B (Φ : Finset (lev tw (routeX (roundsU hF (5 + r))) 0).1.L) : Prop :=
    FCirc.badR (5 + r) F (hitR hF (5 + r) Φ) ≠ ∅
  have hls := ν.isLocalStochastic_pathWeight
  have h1 := statDist_le_add ν A B fun Φ hA hB R => by
    rw [ideal_roundsN hT]
    funext y
    exact physLaw_roundsU hP hT R.property (fun j hj => by_contra fun h => hA ⟨j, hj, h⟩)
      (not_not.mp hB) y
  have h2 : ∑ Φ with A Φ, ν.pathWeight Φ ≤ Fintype.card (routeX (roundsU hF (5 + r))).1.L * q := by
    refine (hls.sum_le_sum_of_exists_subset A
      ((Finset.univ.filter fun i => kd i ≠ 3).image fun i => {i}) fun Φ hΦ => ?_).trans ?_
    · obtain ⟨i, hi, h⟩ := hΦ
      exact ⟨{i}, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩,
        singleton_subset_iff.mpr hi⟩
    · rw [sum_image fun i _ j _ h => singleton_injective h]
      refine (sum_le_card_nsmul _ _ q fun i hi => ?_).trans ?_
      · rw [prod_singleton]
        exact (hν i).trans_eq (ite_eq_right (mem_filter.mp hi).2)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) hq
  exact h1.trans (add_le_add h2 (sum_badR_hitR_le hP hls hω hω1 fun i hi =>
    (hν i).trans_eq (ite_eq_left hi)))

end Failure

end Grid

end AGP
