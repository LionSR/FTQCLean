/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PauliSpace
import FTQCLean.Codes.Quantum.SiteForm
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

private theorem instruction (o : CircuitInstr A) (V : Space) :
    ∃ f : ↥(labelsBack [o] V) → ↥V,
      (∀ v w, form v.val w.val = form (f v).val (f w).val) ∧
      (∀ i ∉ o.support, ∀ v, x v.val i = x (f v).val i ∧ z v.val i = z (f v).val i) := by
  cases o with
  | gate g =>
    have ex (v : ↥(labelsBack [.gate g] V)) :
        ∃ w : ↥V, (g.toPauliAut⁻¹).sympImage w.val = v.val := by
      obtain ⟨w, hw, he⟩ := v.property
      exact ⟨⟨w, hw⟩, he⟩
    choose f hf using ex
    refine ⟨f, fun v w => ?_, fun i hi v => ?_⟩
    · rw [← hf v, ← hf w, PauliAut.sympImage_apply, PauliAut.sympImage_apply,
        PauliAut.form_toSymp_apply, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]
    rw [← hf v]
    exact outside_gate g i hi _
  | mpp P =>
    have ex (v : ↥(labelsBack [.mpp P] V)) :
        ∃ w : ↥V, ∃ a : F2, form P.toSymp w.val = 0 ∧
          v.val = w.val + a • P.toSymp := by
      obtain ⟨w, hw, y, hy, he⟩ := Submodule.mem_sup.mp
        (show v.val ∈ Symp.read P.toSymp V from v.property)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨⟨w, hw.1⟩, a, hw.2, he.symm⟩
    choose f a hc hf using ex
    refine ⟨f, fun v w => ?_, fun i hi v => ?_⟩
    · rw [hf v, hf w]
      simp [map_add, map_smul, hc, form_comm (f v).val P.toSymp]
    rw [CircuitInstr.support_mpp, GenPauli.mem_support, not_or, not_not, not_not] at hi
    rw [hf v]
    simp only [map_add, map_smul, GenPauli.x_toSymp, GenPauli.z_toSymp, Pi.add_apply,
      Pi.smul_apply, hi.1, hi.2, smul_zero, add_zero, and_self]

private theorem single (o : CircuitInstr A) (V : Space) :
    ∃ f : ↥(labelsBack [o] V) → ↥V,
      (∀ v w, form v.val w.val = form (f v).val (f w).val) ∧
      (∀ i ∉ (if o.support.card ≤ 1 then ∅ else o.support), ∀ v w,
        siteForm i v.val w.val = siteForm i (f v).val (f w).val) := by
  obtain ⟨f, hf, ho⟩ := instruction o V
  refine ⟨f, hf, fun i hi v w => ?_⟩
  have eq (j : A) (hj : j ∉ o.support) :
      siteForm j v.val w.val = siteForm j (f v).val (f w).val := by
    rw [siteForm, siteForm, (ho j hj v).1, (ho j hj v).2, (ho j hj w).1, (ho j hj w).2]
  by_cases hx : i ∈ o.support
  · have hc : o.support.card ≤ 1 := by by_contra h; rw [ite_eq_right h] at hi; exact hi hx
    have he := hf v w
    rw [form_eq_sum_siteForm, form_eq_sum_siteForm,
      ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j =>
        siteForm j (f v).val (f w).val) (mem_univ i)] at he
    have hh := sum_congr (s₁ := univ.erase i) rfl fun j hj =>
      eq j (fun h => (mem_erase.mp hj).1 (card_le_one_iff.mp hc h hx))
    rwa [hh, add_right_inj] at he
  exact eq i hx

/-- Choose simultaneous representatives at the end of a measured circuit.
Only multi-qubit instructions can change an individual site's contribution. -/
theorem wire_forms (m : FlatCircuit A) (V : Space) :
    ∃ f : ↥(labelsBack m V) → ↥V,
      (∀ v w, form v.val w.val = form (f v).val (f w).val) ∧
      (∀ i ∉ m.interactions, ∀ v w,
        siteForm i v.val w.val = siteForm i (f v).val (f w).val) := by
  induction m with
  | nil => exact ⟨fun v => v, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  | cons o m ih =>
    obtain ⟨g, hg, hg'⟩ := ih
    have he : labelsBack (o :: m) V = labelsBack [o] (labelsBack m V) :=
      labelsBack_append [o] m V
    rw [he]
    obtain ⟨f, hf, hf'⟩ := single o (labelsBack m V)
    refine ⟨g ∘ f, fun v w => (hf v w).trans (hg _ _), fun i hi v w => ?_⟩
    rw [interactions, mem_union, not_or] at hi
    exact (hf' i hi.1 v w).trans (hg' i hi.2 _ _)

end FlatCircuit
