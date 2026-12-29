/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.RepetitionKernel

/-!
# Commuting checks with independently adjustable syndromes

The sites of an odd repetition are indexed by a slot and a bit
string. A single-site error in a suitable layer can choose any
syndrome in one slot, keeping its parity fixed. The same operation
with parity zero uses an extra site. The flags pair these checks
with arbitrary logical labels of the original system.
-/

open Finset

namespace Symp.Repetition

variable {ι μ κ : Type*}

/-- A slot with one bit string. -/
abbrev Index (μ κ : Type*) := μ × (κ → F2)

variable [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

/-- Read out one coordinate of a chosen slot. -/
def bit (t : Index μ κ) (j : μ × κ) : F2 := if t.1 = j.1 then t.2 j.2 else 0

/-- A family of checks whose restrictions to any site use just one
Pauli axis, chosen according to the layer. -/
def tag (j : μ × κ) : Symp (Site ι (Index μ κ)) F2 :=
  let c := ∑ t, bit t j
  mk (Sum.elim 0 (fun a => a.2.elim c (fun p => if p.2 then bit p.1 j else 0)))
    (Sum.elim (fun t => bit t j) (fun a =>
      a.2.elim c (fun p => if p.2 then 0 else bit p.1 j)))

/-- A lift of an original label coupled to a flag. -/
def flag (L : μ × κ → Symp ι F2) (j : μ × κ) : Symp (Site ι (Index μ κ)) F2 :=
  lift _ (L j) + tag j

@[simp] theorem parity_tag (j : μ × κ) : parity (tag (ι := ι) j) = 0 := by
  apply ext_xz <;> funext i <;>
    simp [tag, parity, Fintype.sum_option, Fintype.sum_prod_type, F2.add_self]

@[simp] theorem parity_flag (L : μ × κ → Symp ι F2) (j : μ × κ) :
    parity (flag L j) = L j := by simp [flag]

variable [Fintype ι]

theorem form_tag_tag (j k : μ × κ) : form (tag (ι := ι) j) (tag k) = 0 := by
  simp [form_apply, dotProduct, tag, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_option]

@[simp] theorem form_flag_flag (L : μ × κ → Symp ι F2) (j k : μ × κ) :
    form (flag L j) (flag L k) = form (L j) (L k) := by
  rw [flag, map_add, LinearMap.add_apply, form_lift, parity_flag, flag, map_add,
    form_comm (tag j) (lift _ _), form_lift, parity_tag, form_tag_tag]
  simp

variable [DecidableEq ι]

-- The decision procedure for equality recurs through two copies of the index.
set_option synthInstance.maxSize 512

/-- Adjust a single slot at an extra site, without changing parity. -/
def aux (t : Index μ κ) : Symp (Site ι (Index μ κ)) F2 := single (.inl t) 1 0

omit [Fintype ι] in
@[simp] theorem parity_aux (t : Index μ κ) : parity (aux (ι := ι) t) = 0 :=
  parity_single_aux t 1 0

@[simp] theorem form_aux_tag (t : Index μ κ) (j : μ × κ) :
    form (aux (ι := ι) t) (tag j) = bit t j := by
  simp [form_single, aux, tag]

@[simp] theorem form_aux_flag (L : μ × κ → Symp ι F2) (t : Index μ κ) (j : μ × κ) :
    form (aux t) (flag L j) = bit t j := by
  rw [flag, map_add, form_comm _ (lift _ _), form_lift, parity_aux, map_zero,
    zero_add, form_aux_tag]

theorem weight_aux (t : Index μ κ) : weight (aux (ι := ι) t) ≤ 1 :=
  weight_single_le (ι := Site ι (Index μ κ)) (.inl t) 1 0

omit [DecidableEq ι] in
/-- Realize an arbitrary readout in a chosen slot by a single-site
error with prescribed parity of weight at most one. -/
theorem exists_single_tag (t : Index μ κ) {v : Symp ι F2} (hv : weight v ≤ 1) :
    ∃ p : Symp (Site ι (Index μ κ)) F2, weight p ≤ 1 ∧ parity p = v ∧
      ∀ j, form p (tag j) = bit t j := by
  classical
  rcases Nat.eq_zero_or_pos (weight v) with h | h
  · rw [weight_eq_zero.1 h]
    exact ⟨aux t, weight_aux _, parity_aux _, form_aux_tag _⟩
  obtain ⟨i, a, b, hab, rfl⟩ := exists_single (show weight v = 1 by omega)
  by_cases hb : b = 0
  · have ha := (F2.eq_zero_or_eq_one a).resolve_left (hab.resolve_right (not_not.2 hb))
    refine ⟨single (.inr (i, some (t, false))) a b, by apply weight_single_le,
      by simp only [parity_single_data], fun j => ?_⟩
    simp [form_single, tag, ha]
  · have hb' := (F2.eq_zero_or_eq_one b).resolve_left hb
    refine ⟨single (.inr (i, some (t, true))) a b, by apply weight_single_le,
      by simp only [parity_single_data], fun j => ?_⟩
    simp [form_single, tag, hb']

end Symp.Repetition
