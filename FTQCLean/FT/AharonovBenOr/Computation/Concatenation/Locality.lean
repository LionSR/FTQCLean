/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Causality
import FTQCLean.FT.AharonovBenOr.Computation.Code.ReferenceRecovery
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelRuns
import FTQCLean.FT.AharonovBenOr.Computation.Recast.Slice
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ReferenceOutcomes

/-!
# Faults in a parallel recovery stay in their blocks

In a parallel recovery each fault can reach only the output sites of
its own block. So `n` faults, even with noise acting jointly on all of
them, leave the reduced state outside some `n` blocks exactly as in
the run without faults, whatever the input.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q} {J : Type} {m : ℕ}

namespace Net

theorem past_empty (u : Net G J A B) {o : B → Prop} (h : ∀ b, ¬o b) (a : A) :
    ¬u.past o a := by
  induction u with
  | gate j g => exact fun ⟨b, hb⟩ => h b hb
  | thenDo u v hu hv => exact hu (hv h) a
  | both u v hu hv =>
    rcases a with a | a
    · exact hu (fun b => h (.inl b)) a
    exact hv (fun b => h (.inr b)) a
  | wires u i o hu => exact hu (fun b => h _) _

theorem avoids_empty (u : Net G J A B) (h : J → Bool) {o : B → Prop} (ho : ∀ b, ¬o b) :
    u.Avoids h o := by
  induction u with
  | gate j g => exact fun ⟨b, hb⟩ => (ho b hb).elim
  | thenDo u v hu hv => exact ⟨hv ho, hu (v.past_empty ho)⟩
  | both u v hu hv => exact ⟨hu fun b => ho _, hv fun b => ho _⟩
  | wires u i o hu => exact hu fun b => ho _

theorem avoids_clean (u : Net G J A B) {h : J → Bool} (hu : u.fired h = 0) (o : B → Prop) :
    u.Avoids h o := by
  have he : ∀ j ∈ u.events, h j = false := by
    intro j hj
    have := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hu) j hj
    simpa using this
  clear hu
  induction u with
  | gate j g => exact fun _ => he j (List.mem_singleton_self j)
  | thenDo u v hu hv =>
    exact ⟨hv _ fun j hj => he j (List.mem_append_right _ hj),
      hu _ fun j hj => he j (List.mem_append_left _ hj)⟩
  | both u v hu hv =>
    exact ⟨hu _ fun j hj => he j (List.mem_append_left _ hj),
      hv _ fun j hj => he j (List.mem_append_right _ hj)⟩
  | wires u i o hu => exact hu _ he

theorem past_index {K : Type} (f : J → K) (u : Net G J A B) (o : B → Prop) :
    (u.index f).past o = u.past o := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [index, past, past, hv, hu]
  | both u v hu hv => rw [index, past, past, hu, hv]
  | wires u i e hu => funext c; rw [index, past, past, hu]

theorem avoids_index {K : Type} (f : J → K) (u : Net G J A B) (h : K → Bool) (o : B → Prop) :
    (u.index f).Avoids h o ↔ u.Avoids (h ∘ f) o := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [index, Avoids, Avoids, past_index, hu, hv]
  | both u v hu hv => rw [index, Avoids, Avoids, hu, hv]
  | wires u i e hu => rw [index, Avoids, Avoids, hu]

theorem fired_index {K : Type} (f : J → K) (u : Net G J A B) (h : K → Bool) :
    (u.index f).fired h = u.fired (h ∘ f) := by
  unfold fired
  rw [events_index, List.filter_map, List.length_map]

theorem fired_sum {K : Type} (u : Net G J A B) (v : Net G K C D) (h : J ⊕ K → Bool) :
    (((u.index Sum.inl).events ++ (v.index Sum.inr).events).filter h).length =
      u.fired (h ∘ Sum.inl) + v.fired (h ∘ Sum.inr) := by
  rw [List.filter_append, List.length_append]
  exact congrArg₂ (· + ·) (u.fired_index Sum.inl h) (v.fired_index Sum.inr h)

end Net

namespace ComputationCode

/-- Any `n` faults miss the past of all but `n` output blocks. -/
def Contained (u : Script G C (grid A S)) : Prop :=
  ∀ h : (Script.tag u).keys → Bool, ∃ D : Finset A,
    D.card ≤ (Script.tag u).net.fired h ∧ (Script.tag u).net.Avoids h fun b => b.1 ∉ D

theorem contained_single (u : Net G (Fin m) S S) (t : one → Fin m → Unit) :
    Contained (A := one) (Panel.single u t).net := by
  intro h
  by_cases hz : (Script.tag (Panel.single u t).net).net.fired h = 0
  · exact ⟨∅, by simp, Net.avoids_clean _ hz _⟩
  refine ⟨univ, ?_, Net.avoids_empty _ _ fun b hb => hb (mem_univ _)⟩
  rw [card_univ, show Fintype.card one = 1 from Fintype.card_unit]
  omega

theorem contained_stripes (u : Net G (Fin m) S S) (n : ℕ) (t : stripe n → Fin m → Unit) :
    Contained (Panel.stripes u n t).net := by
  induction n with
  | zero => exact contained_single u t
  | succ n ih =>
    intro h
    let x := Script.tag (Panel.stripes u n fun i => t (.inl i)).net
    let y := Script.tag (Panel.single u fun i => t (.inr i)).net
    let f : x.keys ⊕ y.keys → Bool := h
    obtain ⟨D, hd, ha⟩ := ih (fun i => t (.inl i)) (f ∘ Sum.inl)
    obtain ⟨E, he, hb⟩ := contained_single u (fun i => t (.inr i)) (f ∘ Sum.inr)
    refine ⟨D.disjSum E, ?_, ?_⟩
    · refine (card_disjSum D E).trans_le ((add_le_add hd he).trans (le_of_eq ?_))
      exact (x.net.fired_sum y.net f).symm
    refine ⟨(Net.avoids_index Sum.inl x.net f _).mpr ?_,
      (Net.avoids_index Sum.inr y.net f _).mpr ?_⟩
    · convert ha using 2 with b
      exact not_congr inl_mem_disjSum
    convert hb using 2 with b
    exact not_congr inr_mem_disjSum

theorem parallel_contained (u : Script G S S) (A : Ports) [Nonempty A] :
    Contained (parallelRecovery u A) := by
  intro h
  obtain ⟨D, hd, ha⟩ := contained_stripes (Script.place u le_rfl) _
    ((fun _ _ => () : A → Fin _ → Unit) ∘ (stripeOrder A).symm) h
  refine ⟨D.map (stripeOrder A).symm.toEmbedding, (card_map _).trans_le hd, ?_⟩
  have he : (fun b : grid (stripe (Fintype.card A - 1)) S =>
      ((gridMove S (stripeOrder A)).symm b).1 ∉ D.map (stripeOrder A).symm.toEmbedding) =
      fun b => b.1 ∉ D :=
    funext fun b => propext (not_congr (mem_map' (stripeOrder A).symm.toEmbedding))
  rw [← he] at ha
  exact ha

variable {R : Ports}

/-- The operator that picks one entry of the reduced state outside `s`. -/
def pickOutside (s : Finset A) (x y : GoodPart Q s) : Act Q A A :=
  bank fun a => if h : a ∈ s then 1 else Matrix.single (y ⟨a, h⟩) (x ⟨a, h⟩) 1

theorem trace_pick (s : Finset A) (x y : GoodPart Q s) (T : Act Q A A) :
    (T * pickOutside s x y).trace =
      ∑ d : BadPart Q s, T ((siteSplit Q s).symm (d, x)) ((siteSplit Q s).symm (d, y)) := by
  let e := siteSplit Q s
  have hp (d d' : BadPart Q s) (v u : GoodPart Q s) :
      pickOutside s x y (e.symm (d', v)) (e.symm (d, u)) =
        if d' = d ∧ v = y ∧ u = x then 1 else 0 := by
    change Matrix.piKron _ _ _ = _
    rw [Matrix.piKron_apply, ← Fintype.prod_subtype_mul_prod_subtype (fun a => a ∈ s)]
    have h₁ : (∏ i : {a // a ∈ s}, (if h : i.val ∈ s then (1 : Mat Q Q) else
        Matrix.single (y ⟨i, h⟩) (x ⟨i, h⟩) 1) (e.symm (d', v) i) (e.symm (d, u) i)) =
        if d' = d then 1 else 0 := by
      rw [Finset.prod_congr rfl (g := fun i : {a // a ∈ s} => if d' i = d i then (1 : ℂ) else 0)
        fun i _ => by simp [e, siteSplit, apart, i.property, Matrix.one_apply]]
      rw [Fintype.prod_boole]
      simp only [funext_iff]
    have h₂ : (∏ i : {a // a ∉ s}, (if h : i.val ∈ s then (1 : Mat Q Q) else
        Matrix.single (y ⟨i, h⟩) (x ⟨i, h⟩) 1) (e.symm (d', v) i) (e.symm (d, u) i)) =
        if v = y ∧ u = x then 1 else 0 := by
      rw [Finset.prod_congr rfl (g := fun i : {a // a ∉ s} =>
        if v i = y i ∧ u i = x i then (1 : ℂ) else 0)
        fun i _ => by simp [e, siteSplit, apart, i.property, Matrix.single_apply, eq_comm]]
      rw [Fintype.prod_boole]
      simp only [funext_iff, forall_and]
    refine Eq.trans (congrArg₂ (· * ·) (Eq.trans ?_ h₁) h₂) ?_
    · congr!
    by_cases h : d' = d <;> simp [h]
  rw [Matrix.trace, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [← Equiv.sum_comp e.symm (fun j => _ * _), Fintype.sum_prod_type, hp]
  simp [ite_and]
  rfl

theorem pick_seen (s : Finset A) (x y : GoodPart Q s) :
    pickOutside s x y ∈ seenBy Q fun a => a ∉ s :=
  Submodule.subset_span ⟨_, fun _ ha => dite_eq_left (not_not.mp ha), rfl⟩

/-- Channels that agree on the observables outside `s` give the same state outside `s`. -/
theorem outside_agree {K L : Device Q A B} {s : Finset B}
    (h : ∀ M ∈ seenBy Q (fun b : B => b ∉ s), K.adjoint.map M = L.adjoint.map M)
    (σ : Act Q (side A R) (side A R)) :
    outside s (withReference K σ) = outside s (withReference L σ) := by
  funext x y
  have ho (D : Device Q A B) : outside s (withReference D σ) x y =
      (SupportedChannel.block (view σ) x.2 y.2 *
        D.adjoint.map (pickOutside s x.1 y.1)).trace := by
    rw [← D.trace_map_mul, trace_pick]
    simp_rw [← SupportedChannel.tensor_block, ← view_reference]
    rfl
  rw [ho, ho, h _ (pick_seen s x.1 y.1)]

/-- The sites of the blocks in `D`. -/
def blockSites (S : Ports) (D : Finset A) : Finset (grid A S) :=
  D ×ˢ (univ : Finset S)

/-- A noisy parallel recovery with `n` faults agrees with the clean one outside `n` blocks. -/
theorem Contained.noisy {u : Script G C (grid A S)} (hu : Contained u) (ht : u.Timed)
    (a : Fin u.events.length → Bool) (d : (schedule u ht).Noise a) :
    ∃ D : Finset A, D.card ≤ (schedule u ht).net.fired a ∧
      ∀ (R : Ports) (σ : Act Q (side C R) (side C R)),
        outside (blockSites S D) (withReference ((schedule u ht).operate a d) σ) =
          outside (blockSites S D) (withReference u.ideal σ) := by
  have hr : Reorders (Script.place u le_rfl) (schedule u ht).net := Net.timeline_spec _ _
  obtain ⟨D, hd, ha⟩ := hu (a ∘ Script.slot u le_rfl)
  refine ⟨D, hd.trans (le_of_eq ?_), fun R σ => outside_agree (fun M hm => ?_) σ⟩
  · rw [← Net.fired_index]
    exact (hr.events.filter a).length_eq
  have ho : (fun b : grid A S => b ∉ blockSites S D) = fun b => b.1 ∉ D := by
    funext b
    exact propext (not_congr (mem_product.trans (and_iff_left (mem_univ _))))
  rw [ho] at hm
  have he := Rows.operate_avoids (schedule u ht) d
    ((hr.avoids a _).mp ((Net.avoids_index _ _ a _).mpr ha)) hm
  refine he.trans ((LinearMap.congr_fun hr.ideal M).symm.trans ?_)
  have hi : (Script.place u le_rfl).ideal = u.ideal :=
    (Net.ideal_index (Script.place u le_rfl) (fun _ => ())).symm.trans
      (congrArg Net.ideal (Script.place_forget u le_rfl))
  rw [hi]

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
