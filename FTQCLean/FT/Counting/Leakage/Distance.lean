/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Ambiguity
import FTQCLean.FT.Counting.Leakage.Geometry

/-!
# Exact leakage distance when two rounds are available

In any two consecutive rounds, corrupt every other star’s west CNOT with
a data Z and its east CNOT in the following round with Z on both outputs.
Both detector columns are the endpoint pairs of the corresponding horizontal
edges at the *same* time. They sum to zero around a row. On an odd torus
the last star contributes only its west CNOT. The terminal readout is perfect.

This attains `Leakage.le_two_mul_card_of_logical` for the original four-layer
toric extraction circuit with arbitrary Pauli labels on leakage footprints.
-/

open Finset
namespace Toric.Extraction.Leakage

namespace TwoRound

variable {L T : ℕ}

private def east (j i : Fin L) :=
  Fault.cnot .east (.inl ((finRotate L).symm i,j)) (Pauli.ofZ (fun _ => 1))

private def west (j i : Fin L) := Fault.cnot .west (.inl (i,j)) (Pauli.Z true)

private theorem cnot_star_output (d : Direction) (v : Site L) (Q : Pauli Bool) (s : Sector)
    (hs : s = .z ∨ s.component Q false = 0) :
    s.component (Fault.cnot d (.inl v) Q).insert.output =
      Pi.single (partner d (.inl v)) (s.component Q true) := by
  rw [cnot_output]
  have h : (if s.spreads (.inl v) then s.component Q false else 0) = 0 := by
    rcases hs with rfl | hs
    · rfl
    · simp [hs]
  rw [h]
  change _ + ((later d).map fun d => (Pi.single (partner d (.inl v)) 0 : Edge L → F2)).sum = _
  cases d <;> simp [later] <;> rfl

private theorem east_edge (i j : Fin L) :
    partner .east (.inl ((finRotate L).symm i,j)) = .inl (i,j) :=
  congrArg (fun k => Sum.inl (k,j)) (Equiv.apply_symm_apply _ _)

private theorem east_z (j i : Fin L) :
    (east j i).insert.output.z = column j i := by
  change Sector.z.component _ = _
  rw [east, cnot_star_output _ _ _ _ (Or.inl rfl), east_edge]
  rfl

private theorem east_flip (j i : Fin L) :
    (east j i).insert.flip = Sum.elim (boundary (column j i)) 0 := by
  funext a
  rcases a with ⟨u,v⟩ | ⟨u,v⟩
  · change 0 + Sector.z.component (east j i).insert.finalFrame (.inl (.inl (u,v))) = _
    rw [east, cnot_frame_component]
    rw [east_edge]
    simpa [later, Sector.spreads, Sector.component, act, column, boundary, Pi.single_apply,
      partner, -finRotate_apply, -finRotate_symm_apply, Pauli.ofZ, Equiv.eq_symm_apply] using
      add_comm (if finRotate L u = i ∧ v = j then (1 : F2) else 0)
        (if u = i ∧ v = j then 1 else 0)
  · change 0 + Sector.x.component (east j i).insert.finalFrame (.inl (.inr (u,v))) = _
    rw [east, cnot_frame_component]
    simp [later, Sector.spreads, Sector.component, act, Pauli.ofZ]

private theorem west_flip (j i : Fin L) : (west j i).insert.flip = 0 := by
  funext a
  cases a with
  | inl v =>
    change 0 + Sector.z.component (west j i).insert.finalFrame (.inl (.inl v)) = 0
    rw [west, cnot_frame_component]
    simp [later, Sector.component, Pauli.Z, Pauli.ofZ]
  | inr v =>
    change 0 + Sector.x.component (west j i).insert.finalFrame (.inl (.inr v)) = 0
    rw [west, cnot_frame_component]
    simp [later, Sector.component, Pauli.Z, Pauli.ofZ]

private theorem west_z (j i : Fin L) : (west j i).insert.output.z = column j i := by
  change Sector.z.component _ = _
  rw [west, cnot_star_output _ _ _ _ (Or.inl rfl)]
  rfl

private theorem east_syn (hL : 2 ≤ L) (j i : Fin L) :
    Pauli.syndrome (checks hL) (east j i).insert.output =
      Sum.elim (boundary (column j i)) 0 := by
  have hx : (east j i).insert.output.x = 0 := by
    change Sector.x.component _ = _
    rw [east, cnot_star_output _ _ _ _ (Or.inr rfl)]
    simp [Sector.component, Pauli.ofZ]
  rw [syndrome_checks, east_z, hx]
  rfl

private theorem west_syn (hL : 2 ≤ L) (j i : Fin L) :
    Pauli.syndrome (checks hL) (west j i).insert.output =
      Sum.elim (boundary (column j i)) 0 := by
  have hx : (west j i).insert.output.x = 0 := by
    change Sector.x.component _ = _
    rw [west, cnot_star_output _ _ _ _ (Or.inr rfl)]
    simp [Sector.component, Pauli.Z, Pauli.ofZ]
  rw [syndrome_checks, west_z, hx]
  rfl

private def pulse (j i : Fin L) := if i.val % 2 = 0 then west j i else east j i

variable {t : ℕ}

private def loc (ht : 2 ≤ t) (htT : t ≤ T) (j i : Fin L) : ChargedLocation L T :=
  ⟨(⟨if i.val % 2 = 0 then t - 2 else t - 1, by split <;> omega⟩, (pulse j i).slot),
    by unfold pulse; split <;> trivial⟩

private theorem loc_inj (ht : 2 ≤ t) (htT : t ≤ T) (j : Fin L) :
    Function.Injective (loc ht htT j) := by
  let target : Slot L → Option (Edge L)
    | .cnot d a => some (partner d a)
    | _ => none
  have hit (i : Fin L) : target (loc ht htT j i).val.2 = some (.inl (i,j)) := by
    change target (pulse j i).slot = _
    unfold pulse
    split
    · rfl
    · exact congrArg some (east_edge i j)
  intro i k he
  have h := hit i
  rw [he, hit] at h
  exact (Prod.mk.inj (Sum.inl.inj (Option.some.inj h.symm))).1

private theorem signature (hL : 2 ≤ L) (ht : 2 ≤ t) (htT : t ≤ T) (j i : Fin L)
    (k : ℕ) (a : Anc L) :
    detectorColumn hL (loc ht htT j i).val.1 (pulse j i) k a =
      if k = t - 1 then Sum.elim (boundary (column j i)) 0 a else 0 := by
  by_cases hi : i.val % 2 = 0
  · simp only [detectorColumn, loc, pulse, hi, ite_true, west_flip, Pi.zero_apply, ite_self,
      Insertions.nextDetector, west_syn, add_zero, zero_add, show t - 2 + 1 = t - 1 by omega]
  · simp only [detectorColumn, loc, pulse, hi, ite_false, east_flip,
      Insertions.nextDetector, east_syn, F2.vec_add_self, Pi.zero_apply, ite_self, add_zero]

/-- A whole logical loop in any two consecutive rounds ending at index `t - 1`. -/
def pattern (ht : 2 ≤ t) (htT : t ≤ T) (j : Fin L) : Pattern L T j where
  loc := loc ht htT j
  inj := loc_inj ht htT j
  fault := pulse j
  slot _ := rfl
  z i := by
    unfold pulse
    split
    · exact west_z _ _
    · exact east_z _ _
  silent hL k a := by
    simp_rw [signature]
    by_cases hk : k.val = t - 1
    · simp only [hk, ite_true]
      cases a with
      | inl v =>
        change ∑ i, boundary (column j i) v = 0
        rw [← Finset.sum_apply, ← map_sum, sum_column, boundary_loops]
        rfl
      | inr _ => simp
    · simp [hk]

/-- Index in the row of every other star. -/
def group (i : Fin L) : Fin ((L + 1) / 2) := ⟨i.val / 2, by omega⟩

private def first (a : Fin ((L + 1) / 2)) : Fin L := ⟨2 * a.val, by omega⟩

/-- The wire covering both CNOTs for one pair of consecutive edges. -/
def star (j : Fin L) : Fin ((L + 1) / 2) ↪ Wire L where
  toFun a := .inl (.inl (first a, j))
  inj' := by
    intro a b e
    have h : 2 * a.val = 2 * b.val := congrArg Fin.val
      (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj e))).1
    omega

theorem acts_on (ht : 2 ≤ t) (htT : t ≤ T) (j i : Fin L) :
    star j (group i) ∈ touched ((pattern ht htT j).loc i).val.2 := by
  change Sum.inl (.inl (first (group i), j)) ∈ touched (pulse j i).slot
  unfold pulse
  split
  · next h =>
    have hi : first (group i) = i := Fin.ext (show 2 * (i.val / 2) = i.val by omega)
    rw [hi]
    exact mem_insert_self _ _
  · next h =>
    have hi : first (group i) = (finRotate L).symm i := by
      rw [Equiv.eq_symm_apply]
      apply Fin.ext
      rw [rotate_val]
      change (2 * (i.val / 2) + 1) % L = i.val
      rw [show 2 * (i.val / 2) + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
    rw [hi]
    exact mem_insert_self _ _

theorem time (ht : 2 ≤ t) (htT : t ≤ T) (j i : Fin L) :
    ((pattern ht htT j).loc i).val.1.val = t - 2 ∨
      ((pattern ht htT j).loc i).val.1.val = t - 1 := by
  simp only [pattern, loc]
  split <;> simp

end TwoRound

/-- **Exact mechanism distance** for all side lengths, including odd lengths.
With at least two rounds available and lifetime at least two, the least number
of individual mechanisms explaining a silent logical history is `⌈L/2⌉`. -/
theorem effectiveDistance_eq {L T ℓ : ℕ} (hL : 2 ≤ L) (hT : 2 ≤ T) (hℓ : 2 ≤ ℓ) :
    IsLeast {d : ℕ | ∃ (F : FaultAssignment L T) (M : Finset (Mech L T)),
      Mechanism.Explains (footprint ℓ) F M ∧
      records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1 ∧
      CircuitLogicalFailure hL F (emptyAssignment L T) ∧ M.card = d} ((L + 1) / 2) := by
  have lower (F : FaultAssignment L T) (M : Finset (Mech L T))
      (h : Mechanism.Explains (footprint ℓ) F M)
      (hr : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
      (hf : CircuitLogicalFailure hL F (emptyAssignment L T)) : (L + 1) / 2 ≤ M.card := by
    have := le_two_mul_card_of_logical hL ℓ F M h hr hf
    omega
  refine ⟨?_, ?_⟩
  · let j : Fin L := ⟨0, by omega⟩
    let P := TwoRound.pattern hT le_rfl j
    let x (a : Fin ((L + 1) / 2)) : Mech L T :=
      .inr (TwoRound.star j a, ⟨T - 2, by omega⟩)
    have cover : Mechanism.Explains (footprint ℓ) (P.history univ) (univ.image x) := by
      unfold Mechanism.Explains
      rw [P.occupied_history]
      intro i hi
      obtain ⟨a, -, rfl⟩ := mem_image.mp hi
      refine mem_biUnion.mpr ⟨x (TwoRound.group a), mem_image_of_mem _ (mem_univ _),
        mem_filter.mpr ⟨mem_univ _, ?_, ?_, TwoRound.acts_on hT le_rfl j a⟩⟩
      · change T - 2 ≤ ((TwoRound.pattern hT le_rfl j).loc a).val.1.val
        have := TwoRound.time hT le_rfl j a
        omega
      · change ((TwoRound.pattern hT le_rfl j).loc a).val.1.val < T - 2 + ℓ
        omega
    obtain ⟨hr,hf⟩ := P.logical hL
    exact ⟨_, _, cover, hr, hf, le_antisymm
      (card_image_le.trans (by simp)) (lower _ _ cover hr hf)⟩
  · rintro _ ⟨F, M, h, hr, hf, rfl⟩
    exact lower F M h hr hf

end Toric.Extraction.Leakage
