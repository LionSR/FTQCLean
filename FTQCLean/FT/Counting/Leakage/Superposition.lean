/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Converse
import FTQCLean.FT.Noise.Risk.BlockAmbiguity

/-!
# Simultaneous toric leakage windows

Multiply legal Pauli labels at each charged location. The binary
detector columns and the two output sectors add exactly, even when the
sites overlap. In particular, all potential windows can be activated
at once. Complementing any one row in any one window changes the final
logical Z class without altering a single measurement.
-/

open Finset IndependentAmbiguity

namespace Toric.Extraction

variable {B : Type*} {N L T ℓ m : ℕ}

private noncomputable def mergeList (A : B → FaultAssignment L T) : List B → FaultAssignment L T
  | [] => emptyAssignment L T
  | b :: l => fun i => labelProduct (A b i) (mergeList A l i)

/-- One legal history obtained by multiplying the contributions of
all blocks, including any colliding labels. -/
noncomputable def mergeAssignments [Fintype B] (A : B → FaultAssignment L T) :
    FaultAssignment L T := mergeList A univ.toList

theorem occupied_merge [Fintype B] (A : B → FaultAssignment L T) {i : ChargedLocation L T}
    (hi : i ∈ occupiedSites (mergeAssignments A)) : ∃ b, i ∈ occupiedSites (A b) := by
  by_contra! h
  have eq (b) : A b i = none := by simpa [occupiedSites] using h b
  have clean (l : List B) : mergeList A l i = none := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [mergeList, eq, ih, labelProduct]
  have he := (mem_filter.mp hi).2
  simp [mergeAssignments, clean] at he

theorem sum_merge [Fintype B] (A : B → FaultAssignment L T)
    {M : Type*} [AddCommMonoid M] (v : ChargedLocation L T → Insertions L → M)
    (hv : ∀ i f g, v i (f.combine g) = v i f + v i g) :
    ∑ i, fromLabel (mergeAssignments A i) (fun f => v i f.insert) =
      ∑ b, ∑ i, fromLabel (A b i) (fun f => v i f.insert) := by
  classical
  have eq (l : List B) (hl : l.Nodup) :
      ∑ i, fromLabel (mergeList A l i) (fun f => v i f.insert) =
        ∑ b ∈ l.toFinset, ∑ i, fromLabel (A b i) (fun f => v i f.insert) := by
    induction l with
    | nil => simp [mergeList, emptyAssignment, fromLabel]
    | cons b l ih =>
      obtain ⟨hb, ht⟩ := List.nodup_cons.mp hl
      rw [List.toFinset_cons, sum_insert (by simpa using hb), ← ih ht, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => labelProduct_add _ _ (v i) (hv i)
  simpa only [mergeAssignments, toList_toFinset] using eq univ.toList (nodup_toList _)

theorem sector_merge [Fintype B] (s : Sector) (A : B → FaultAssignment L T) :
    s.component (evolved (assignedRounds (mergeAssignments A)) 1) =
      ∑ b, s.component (evolved (assignedRounds (A b)) 1) := by
  simp_rw [assigned_evolved]
  exact sum_merge A (fun _ x => s.component x.output) (fun _ => output_combine s)

theorem records_merge [Fintype B] (hL : 2 ≤ L) (A C : B → FaultAssignment L T)
    (h : ∀ b, records hL (assignedRounds (A b)) 1 = records hL (assignedRounds (C b)) 1) :
    records hL (assignedRounds (mergeAssignments A)) 1 =
      records hL (assignedRounds (mergeAssignments C)) 1 := by
  apply (assigned_records_eq_iff _ _ _).mpr
  intro k a
  let v (i : ChargedLocation L T) (ins : Insertions L) : F2 :=
    (if k.val = i.val.1.val then ins.flip a else 0) +
    (if k.val = i.val.1.val + 1 then ins.nextDetector hL a else 0)
  have hv (i : ChargedLocation L T) (f g : Insertions L) :
      v i (f.combine g) = v i f + v i g := by
    by_cases h : k.val = i.val.1.val <;> by_cases j : k.val = i.val.1.val + 1 <;>
      simp [v, h, j, flip_combine, nextDetector_combine]
  exact (sum_merge A v hv).trans ((sum_congr rfl fun b _ =>
    (assigned_records_eq_iff _ _ _).mp (h b) k a).trans (sum_merge C v hv).symm)

namespace Leakage.Windows

variable (W : Windows B N L T ℓ m)

/-- Possible starts for one wire of one window. -/
def starts (a : B × Fin N) : Finset (Mech L T) :=
  univ.image (Converse.leak (W.layout a.1) a.2)

theorem disjoint : Pairwise fun a b => Disjoint (W.starts a) (W.starts b) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨t, _, rfl⟩ := mem_image.mp hx
  obtain ⟨t', _, he⟩ := mem_image.mp hy
  have he' : c = b := W.separate c b j i t' t he
  subst c
  have : j = i := (W.layout b).wire.injective (Prod.mk.inj (Sum.inr.inj he)).1
  exact h (by rw [this])

theorem prob (p : ℝ) (a : B × Fin N) :
    1 - ∏ x ∈ W.starts a, (1 - rate 0 p x) = 1 - (1 - p) ^ m := by
  have hin : Function.Injective (Converse.leak (W.layout a.1) a.2) := by
    intro s t h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).2))
  rw [starts, prod_image hin.injOn]
  simp [Converse.leak, rate]

/-- Columns activated by a given set of marked groups. -/
def columns (u : Finset (Fin N)) : Finset (Fin L) :=
  univ.filter fun i => W.group i ∈ u

theorem columns_compl (u : Finset (Fin N)) : W.columns uᶜ = (W.columns u)ᶜ := by
  ext
  simp [columns]

variable [Fintype B] [DecidableEq B]

/-- Apply the two faults of each marked group (one for a final singleton). -/
noncomputable def allRows (x : B → Finset (Fin N)) : FaultAssignment L T :=
  mergeAssignments fun b => (W.pattern b).history (W.columns (x b))

theorem explains_row (S : Finset (Mech L T)) (b : B) :
    Mechanism.Explains (footprint ℓ)
      ((W.pattern b).history (W.columns (sample W.starts S b))) S := by
  unfold Mechanism.Explains
  rw [Pattern.occupied_history]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨x, hx, hx'⟩ := mem_sample.mp (mem_filter.mp hi).2
  obtain ⟨t, _, rfl⟩ := mem_image.mp hx
  exact mem_biUnion.mpr ⟨_, hx', W.cover b i t⟩

theorem explains (S : Finset (Mech L T)) :
    Mechanism.Explains (footprint ℓ) (W.allRows (sample W.starts S)) S := by
  intro i hi
  obtain ⟨b,hb⟩ := occupied_merge _ hi
  exact W.explains_row S b hb

theorem records_switch (hL : 2 ≤ L) (b : B) (x : B → Finset (Fin N)) :
    records hL (assignedRounds (W.allRows x)) 1 =
      records hL (assignedRounds (W.allRows (Function.update x b (x b)ᶜ))) 1 := by
  apply records_merge
  intro c
  by_cases h : c = b
  · subst c
    rw [Function.update_self, columns_compl]
    exact (W.pattern b).records_compl hL _
  · rw [Function.update_of_ne h]

theorem z_switch (b : B) (x : B → Finset (Fin N)) :
    (evolved (assignedRounds (W.allRows x)) 1).z +
      (evolved (assignedRounds (W.allRows (Function.update x b (x b)ᶜ))) 1).z =
        loops (W.row b, W.row b) (1,0) := by
  change Sector.z.component _ + Sector.z.component _ = _
  unfold allRows
  rw [sector_merge, sector_merge, ← sum_add_distrib, sum_eq_single b]
  · rw [Function.update_self, columns_compl]
    exact (W.pattern b).z_compl _
  · intro c _ h
    rw [Function.update_of_ne h]
    exact F2.vec_add_self _
  · exact fun h => (h (mem_univ b)).elim

/-- One of the two complete experiments defeats any common decoder.
All other rows and times may be active in both. -/
theorem opposed (hL : 2 ≤ L) (D : List (Anc L → F2) → Pauli (Edge L))
    (b : B) (x : B → Finset (Fin N)) :
    RecordFailure hL (W.allRows x) D ∨
      RecordFailure hL (W.allRows (Function.update x b (x b)ᶜ)) D := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  unfold RecordFailure at h₁ h₂
  rw [not_not] at h₁ h₂
  let cut := (W.row b, W.row b)
  have hz := ((pauliCorrection_iff hL cut cut _ _).mp h₁).2.1
  have hz' := ((pauliCorrection_iff hL cut cut _ _).mp h₂).2.1
  rw [W.records_switch hL b x] at hz
  have he := hz.trans hz'.symm
  rw [← CharTwo.add_eq_zero, ← map_add, W.z_switch, winding_loops] at he
  exact one_ne_zero (congrArg Prod.fst he)

end Leakage.Windows
end Toric.Extraction
