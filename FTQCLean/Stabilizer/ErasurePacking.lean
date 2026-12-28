/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LogicalCounting

/-!
# Exact logical ambiguity of a stabilizer erasure

We count both components of a uniform Pauli with a *common* erasure region.
For the ranks of Yoshida and Chuang (arXiv:1002.0085), implemented in
`LogicalCounting`, the number of mutually indistinguishable logical shifts is
`2 ^ (logicalCount E)`. The packing bound below applies to any set of
successful inputs that cannot contain two different such logical classes.
It is tight when each attainable syndrome is represented and the success
set is invariant under the supported stabilizers. The input can include
unused random bits off the erasure.

The packing and attainment statements here are derived directly by linear
algebra. They do not require nondegeneracy or a choice of logical basis.
-/

open Finset Module

namespace Submodule

variable {K M : Type*} [Field K] [Fintype K] [AddCommGroup M] [Module K M] [Fintype M]

/-- Translate the successful words by a complement of `U` in `V`. These
translates are disjoint if two successes in one `V`-coset always differ
by an element of `U`. They cover if every coset has a success and `U`
preserves success. -/
theorem coset_packing {U V : Submodule K M} (huv : U ≤ V) (P : M → Prop)
    [DecidablePred P] (sep : ∀ a b, P a → P b → a - b ∈ V → a - b ∈ U) :
    #{x | P x} * Fintype.card K ^ (finrank K V - finrank K U) ≤ Fintype.card M ∧
      ((∀ a, ∃ b, P b ∧ a - b ∈ V) → (∀ b u, P b → u ∈ U → P (b + u)) →
        #{x | P x} * Fintype.card K ^ (finrank K V - finrank K U) = Fintype.card M) := by
  classical
  obtain ⟨R, hR⟩ := U.exists_isCompl
  let W := V ⊓ R
  have hd : Disjoint U W := hR.disjoint.mono_right inf_le_right
  have hsum : W ⊔ U = V := by
    rw [show W = V ⊓ R from rfl, inf_sup_assoc_of_le R huv, hR.symm.sup_eq_top, inf_top_eq]
  have hdim : finrank K W = finrank K V - finrank K U := by
    have h := finrank_sup_add_finrank_inf_eq W U
    rw [hsum, hd.symm.eq_bot, finrank_bot] at h
    omega
  let g : {x // P x} × W → M := fun p => p.1.val + p.2.val
  have inj : Function.Injective g := by
    rintro ⟨⟨a, ha⟩, ⟨x, hx⟩⟩ ⟨⟨b, hb⟩, ⟨y, hy⟩⟩ h
    change a + x = b + y at h
    have eq : a - b = y - x := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm b]
    have hw : a - b ∈ W := eq.symm ▸ W.sub_mem hy hx
    have hab := sub_eq_zero.mp (disjoint_def.mp hd _ (sep a b ha hb hw.1) hw)
    subst b
    obtain rfl := add_left_cancel h
    rfl
  have card : Fintype.card ({x // P x} × W) =
      #{x | P x} * Fintype.card K ^ (finrank K V - finrank K U) := by
    rw [Fintype.card_prod, Fintype.card_subtype, Module.card_eq_pow_finrank (K := K)
      (V := ↥W), hdim]
  rw [← card]
  refine ⟨Fintype.card_le_of_injective g inj, fun hit inv =>
    Fintype.card_congr (Equiv.ofBijective g ⟨inj, ?_⟩)⟩
  intro a
  obtain ⟨b, hb, hab⟩ := hit a
  rw [← hsum] at hab
  obtain ⟨w, hw, u, hu, he⟩ := mem_sup.mp hab
  refine ⟨(⟨b + u, inv b u hb hu⟩, ⟨w, hw⟩), ?_⟩
  change b + u + w = a
  rw [add_assoc, add_comm u, he, add_sub_cancel]

end Submodule

namespace StabCode

variable {ι : Type*} [Fintype ι] (S : StabCode ι)

/-- Enlarging the erased region cannot decrease the number of
independent logical Pauli labels it supports. -/
theorem logicalCount_mono : Monotone S.logicalCount := by
  intro A B hab
  let V := Symp.dual S.hat
  have h : S.hat ≤ V := S.hat_le_dual
  have e (R : Finset ι) := Submodule.finrank_sup_add_finrank_inf_eq S.hat
    (V ⊓ Symp.supported (R : Set ι))
  have ea := e A
  have eb := e B
  rw [← inf_assoc, inf_eq_left.mpr h] at ea eb
  have hm := Submodule.finrank_mono
    (sup_le_sup_left (inf_le_inf (le_refl V) (Symp.supported_mono (K := F2)
      (show (A : Set ι) ⊆ B from hab))) S.hat)
  unfold V at ea eb hm
  unfold logicalCount
  omega

/-- Increasing the erasure by one site introduces at most two
independent logical Pauli coordinates, including for degenerate codes. -/
theorem logicalCount_add_card_le {A B : Finset ι} (h : A ⊆ B) :
    S.logicalCount B + 2 * A.card ≤ S.logicalCount A + 2 * B.card := by
  let T := Symp.dual S.hat ⊓ Symp.supported (B : Set ι)
  have hs := Symp.supported_mono (K := F2) (show (A : Set ι) ⊆ B from h)
  have hsup := Submodule.finrank_mono
    (show T ⊔ Symp.supported (A : Set ι) ≤ Symp.supported (B : Set ι) from
      sup_le inf_le_right hs)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq T (Symp.supported (A : Set ι))
  have he : T ⊓ Symp.supported (A : Set ι) = Symp.dual S.hat ⊓ Symp.supported (A : Set ι) := by
    unfold T
    rw [inf_assoc, inf_eq_right.mpr hs]
  have hstab := Submodule.finrank_mono (inf_le_inf_left S.hat hs)
  have hsub := Submodule.finrank_mono (S.hat_inf_le_dual_inf B)
  rw [Symp.finrank_supported] at hsup
  rw [Symp.finrank_supported, he] at hdim
  unfold T at hsup hdim
  unfold logicalCount
  omega

variable [DecidableEq ι] {R : Type*}

/-- A uniform Pauli word is masked down to the erased sites. Recovery
succeeds precisely when the corrected label belongs to the stabilizer. -/
def Recovered (E : Finset ι) (r : Symp ι F2 → R) (D : R → Symp ι F2)
    (a : Symp ι F2) : Prop :=
  Symp.restrict (E : Set ι) a + D (r a) ∈ S.hat

/-- **Optimal erasure packing.** Let the observation distinguish the
syndromes of the masked Pauli inputs, including equality of the entire
observation for equal syndromes. At most the fraction
`2 ^ (-logicalCount E)` of the inputs can be corrected. Every decoder
selecting a compatible masked label attains this fraction. -/
theorem erasure_packing (E : Finset ι) (r : Symp ι F2 → R)
    (obs : ∀ a b, r a = r b ↔ Symp.restrict (E : Set ι) (a - b) ∈ Symp.dual S.hat)
    (D : R → Symp ι F2) [DecidablePred (S.Recovered E r D)] :
    #{a | S.Recovered E r D a} * 2 ^ S.logicalCount E ≤ Fintype.card (Symp ι F2) ∧
      ((∀ a, ∃ b, r b = r a ∧ Symp.restrict (E : Set ι) b + D (r a) = 0) →
        #{a | S.Recovered E r D a} * 2 ^ S.logicalCount E = Fintype.card (Symp ι F2)) := by
  have packing := Submodule.coset_packing (S.hat_inf_le_dual_inf E) (S.Recovered E r D)
  rw [ZMod.card] at packing
  have key := packing (by
    intro a b ha hb h
    have eq := Symp.restrict_eq_self_iff.mpr h.2
    have hr := (obs a b).mpr (eq.symm ▸ h.1)
    unfold Recovered at ha hb
    rw [hr] at ha
    have hm := S.hat.sub_mem ha hb
    rw [add_sub_add_right_eq_sub, ← map_sub, eq] at hm
    exact ⟨hm, h.2⟩)
  refine ⟨key.1, fun compatible => key.2 ?_ ?_⟩
  · intro a
    obtain ⟨b, hr, hd⟩ := compatible a
    let u := Symp.restrict (E : Set ι) (a - b)
    have hu : u ∈ Symp.dual S.hat := (obs a b).mp hr.symm
    have he : Symp.restrict (E : Set ι) u = u :=
      Symp.restrict_eq_self_iff.mpr (Symp.restrict_mem_supported _ _)
    have hsame : r (a - u) = r a := by
      rw [eq_comm, obs, sub_sub_cancel, he]
      exact hu
    refine ⟨a - u, ?_, ?_⟩
    · rw [Recovered, hsame, map_sub, he, show u = Symp.restrict (E : Set ι) (a - b) from rfl,
        map_sub, sub_sub_cancel, hd]
      exact S.hat.zero_mem
    · rw [sub_sub_cancel]
      exact ⟨hu, Symp.restrict_mem_supported _ _⟩
  · intro b u hb h
    have he := Symp.restrict_eq_self_iff.mpr h.2
    have hr : r (b + u) = r b := by
      rw [obs, add_sub_cancel_left, he]
      exact S.hat_le_dual h.1
    rw [Recovered, hr, map_add, he, add_right_comm]
    exact S.hat.add_mem hb h.1

omit [Fintype ι] in
/-- A decoder informed of the erasure set can always choose a compatible
correction. There is no algorithmic efficiency claim. -/
theorem exists_erasure_recovery (E : Finset ι) (r : Symp ι F2 → R) :
    ∃ D : R → Symp ι F2,
      ∀ a, ∃ b, r b = r a ∧ Symp.restrict (E : Set ι) b + D (r a) = 0 := by
  classical
  let g (y : R) := if h : ∃ b, r b = y then h.choose else 0
  refine ⟨fun y => -Symp.restrict (E : Set ι) (g y), fun a =>
    ⟨g (r a), ?_, add_neg_cancel _⟩⟩
  have h : ∃ b, r b = r a := ⟨a, rfl⟩
  rw [show g (r a) = h.choose by simp [g, h]]
  exact h.choose_spec

end StabCode
