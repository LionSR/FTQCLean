/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PauliSpace
import FTQCLean.Codes.Quantum.ExtractionLimits.SiteForm
import FTQCLean.Machine.Schedule

/-!
# Local commutation through a measured circuit

Lift each surviving Pauli label to one representative on the far side
of a gate or a measurement. Their global commutators agree. Their local
commutators can change only on the support of a multi-qubit instruction.
For a single-qubit instruction this follows from conservation of the sum.
-/

open Finset Symp Pauli

namespace FlatCircuit

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Space" => Submodule F2 (Symp A F2)

/-- Sites where a circuit can redistribute commutators. -/
def interactions : FlatCircuit A → Finset A
  | [] => ∅
  | o :: m => (if o.support.card ≤ 1 then ∅ else o.support) ∪ interactions m

theorem interactions_eq_empty {m : FlatCircuit A} (h : ∀ o ∈ m, o.support.card ≤ 1) :
    m.interactions = ∅ := by
  induction m with
  | nil => rfl
  | cons o m ih =>
    rw [interactions, ite_eq_left (h o List.mem_cons_self), empty_union]
    exact ih fun g hg => h g (List.mem_cons_of_mem _ hg)

private theorem outside_gate (g : CliffordGate A) (i : A) (hi : i ∉ g.support)
    (v : Symp A F2) :
    x ((g.toPauliAut⁻¹).sympImage v) i = x v i ∧
    z ((g.toPauliAut⁻¹).sympImage v) i = z v i := by
  have eq (P : Pauli A) (hp : P.support = {i}) :
      form P.toSymp ((g.toPauliAut⁻¹).sympImage v) = form P.toSymp v := by
    have hh := g.toPauliAut_eq_self_of_disjoint (R := P) (by simp [hp, hi])
    have hf := g.toPauliAut.form_toSymp_apply P (g.toPauliAut⁻¹ (ofSymp v))
    rw [hh, PauliAut.apply_inv_apply, GenPauli.toSymp_ofSymp] at hf
    exact hf.symm
  constructor
  · simpa [form_apply] using eq (Z i) (GenPauli.support_Z i)
  · simpa [form_apply] using eq (X i) (GenPauli.support_X i)

variable {o : CircuitInstr A} {v w u z : Symp A F2}

/-- Any two compatible representatives have the same commutator. -/
theorem step_form (h : o.LabelStep v w) (h' : o.LabelStep u z) :
    form v u = form w z := by
  cases o with
  | gate g =>
    rw [CircuitInstr.LabelStep] at h h'
    rw [← h, ← h', PauliAut.sympImage_apply, PauliAut.sympImage_apply,
      PauliAut.form_toSymp_apply, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]
  | mpp P =>
    obtain ⟨hw, _, rfl⟩ := h
    obtain ⟨hz, _, rfl⟩ := h'
    simp [map_add, map_smul, hw, hz, form_comm w P.toSymp]

private theorem untouched (h : o.LabelStep v w) {i : A} (hi : i ∉ o.support) :
    x v i = x w i ∧ Symp.z v i = Symp.z w i := by
  cases o with
  | gate g =>
    rw [CircuitInstr.LabelStep] at h
    rw [← h]
    exact outside_gate g i hi w
  | mpp P =>
    obtain ⟨_, _, rfl⟩ := h
    rw [CircuitInstr.support_mpp, GenPauli.mem_support, not_or, not_not, not_not] at hi
    simp only [map_add, map_smul, GenPauli.x_toSymp, GenPauli.z_toSymp, Pi.add_apply,
      Pi.smul_apply, hi.1, hi.2, smul_zero, add_zero, and_self]

theorem step_site (h : o.LabelStep v w) (h' : o.LabelStep u z) (i : A)
    (hi : i ∉ (if o.support.card ≤ 1 then ∅ else o.support)) :
    siteForm i v u = siteForm i w z := by
  have eq (j : A) (hj : j ∉ o.support) : siteForm j v u = siteForm j w z := by
    rw [siteForm, siteForm, (untouched h hj).1, (untouched h hj).2,
      (untouched h' hj).1, (untouched h' hj).2]
  by_cases hx : i ∈ o.support
  · have hc : o.support.card ≤ 1 := by
      by_contra hn
      rw [ite_eq_right hn] at hi
      exact hi hx
    have he := step_form h h'
    rw [form_eq_sum_siteForm, form_eq_sum_siteForm,
      ← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add _ (fun j => siteForm j w z) (mem_univ i)] at he
    have hh := sum_congr (s₁ := univ.erase i) rfl fun j hj =>
      eq j (fun hn => (mem_erase.mp hj).1 (card_le_one_iff.mp hc hn hx))
    rwa [hh, add_right_inj] at he
  exact eq i hx

theorem LabelPath.form_eq {m : FlatCircuit A}
    (h : m.LabelPath v w) (h' : m.LabelPath u z) : form v u = form w z := by
  induction m generalizing v u with
  | nil => rw [show v = w from h, show u = z from h']
  | cons o m ih =>
    obtain ⟨_, hv, hw⟩ := h
    obtain ⟨_, hu, hz⟩ := h'
    exact (step_form hv hu).trans (ih hw hz)

theorem LabelPath.site_eq {m : FlatCircuit A}
    (h : m.LabelPath v w) (h' : m.LabelPath u z) {i : A} (hi : i ∉ m.interactions) :
    siteForm i v u = siteForm i w z := by
  induction m generalizing v u with
  | nil => rw [show v = w from h, show u = z from h']
  | cons o m ih =>
    obtain ⟨_, hv, hw⟩ := h
    obtain ⟨_, hu, hz⟩ := h'
    rw [interactions, mem_union, not_or] at hi
    exact (step_site hv hu i hi.1).trans (ih hw hz hi.2)

/-- Choose simultaneous representatives at the end of a measured circuit.
Only multi-qubit instructions can change an individual site's contribution. -/
theorem wire_forms (m : FlatCircuit A) (V : Space) :
    ∃ f : ↥(labelsBack m V) → ↥V,
      (∀ v w, form v.val w.val = form (f v).val (f w).val) ∧
      (∀ i ∉ m.interactions, ∀ v w,
        siteForm i v.val w.val = siteForm i (f v).val (f w).val) := by
  have ex (v : ↥(m.labelsBack V)) : ∃ w : ↥V, m.LabelPath v.val w.val := by
    have hv : v.val ∈ m.sources V := by rw [sources_eq_labelsBack]; exact v.property
    obtain ⟨w, hw, hp⟩ := hv
    exact ⟨⟨w, hw⟩, hp⟩
  choose f hf using ex
  exact ⟨f, fun v w => (hf v).form_eq (hf w), fun _ hi v w => (hf v).site_eq (hf w) hi⟩

end FlatCircuit
