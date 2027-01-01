/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.EffectiveFrame

/-!
# Frames of several code blocks

The frame gadgets of a location of kind `k` act on `k.arity` code blocks, with stabilizer space
`blockHat k.arity V`. This file reduces the filters and decoding statements on several blocks to
the blocks one at a time, and introduces the operations of a location as an operation on its own
qubits (`Op.loc`), the Pauli error placed on the qubits of an operation (`Op.push`) and the
logical frame of several blocks (`logFrame`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2
(Definitions 10.7 and 10.8 applied to several blocks).

## Main statements

* `FTQCLean.Tower.mem_blockHat`, `FTQCLean.Tower.mem_dual_blockHat`: the stabilizer space of
  several blocks and its dual, block by block.
* `FTQCLean.Tower.decodes_gatherFrame`: decoding the blocks one at a time decodes all of them.
* `FTQCLean.Tower.distGE_blockHat`: the distance of several blocks is the distance of the code.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

section Blocks

variable {B : Type} [Fintype B] {n : ℕ} {V : Submodule F2 (Symp B F2)}

omit [Fintype B] in
theorem blockFrame_eq_block (v : Symp (Fin n × B) F2) (j : Fin n) :
    blockFrame v j = Symp.block j v := by
  funext s; rcases s with b | b <;> rfl

omit [Fintype B] in
theorem mem_blockHat {v : Symp (Fin n × B) F2} :
    v ∈ blockHat n V ↔ ∀ j, blockFrame v j ∈ V := by
  simp only [blockHat, Submodule.mem_iInf, Submodule.mem_comap]
  refine forall_congr' fun j => Iff.of_eq (congrArg (· ∈ V) ?_)
  funext s; rcases s with b | b <;> rfl

omit [Fintype B] in
theorem gatherFrame_mem_blockHat {f : Fin n → Symp B F2} (hf : ∀ j, f j ∈ V) :
    gatherFrame f ∈ blockHat n V :=
  mem_blockHat.2 fun j => by rw [blockFrame_gatherFrame]; exact hf j

theorem form_eq_sum_blockFrame (v w : Symp (Fin n × B) F2) :
    Symp.form v w = ∑ j, Symp.form (blockFrame v j) (blockFrame w j) := by
  simp only [blockFrame_eq_block]; exact Symp.form_eq_sum_block v w

theorem weight_eq_sum_blockFrame (v : Symp (Fin n × B) F2) :
    Symp.weight v = ∑ j, Symp.weight (blockFrame v j) := by
  simp only [blockFrame_eq_block]; exact Symp.weight_eq_sum_block v

theorem weight_blockFrame_le (v : Symp (Fin n × B) F2) (j : Fin n) :
    Symp.weight (blockFrame v j) ≤ Symp.weight v := by
  rw [weight_eq_sum_blockFrame]
  exact single_le_sum (f := fun j => Symp.weight (blockFrame v j)) (fun _ _ => Nat.zero_le _)
    (mem_univ j)

/-- **The dual of several blocks**, block by block. -/
theorem mem_dual_blockHat {v : Symp (Fin n × B) F2} :
    v ∈ Symp.dual (blockHat n V) ↔ ∀ j, blockFrame v j ∈ Symp.dual V := by
  classical
  refine ⟨fun h j => Symp.mem_dual.2 fun w hw => ?_, fun h => Symp.mem_dual.2 fun u hu => ?_⟩
  · have hu : gatherFrame (fun i => if i = j then w else 0) ∈ blockHat n V :=
      gatherFrame_mem_blockHat fun i => by split_ifs <;> simp [hw]
    have := Symp.mem_dual.1 h _ hu
    rw [form_eq_sum_blockFrame, Finset.sum_eq_single j (fun i _ hi => by simp [hi])
      (fun hj => absurd (mem_univ j) hj)] at this
    simpa using this
  · rw [form_eq_sum_blockFrame]
    exact Finset.sum_eq_zero fun j _ => Symp.mem_dual.1 (h j) _ (mem_blockHat.1 hu j)

omit [Fintype B] in
/-- The stabilizer space of several blocks is monotone in the code. -/
theorem blockHat_mono {W W' : Submodule F2 (Symp B F2)} (h : W ≤ W') :
    blockHat n W ≤ blockHat n W' := fun _ hv =>
  mem_blockHat.2 fun j => h (mem_blockHat.1 hv j)

theorem blockHat_le_dual (hV : V ≤ Symp.dual V) : blockHat n V ≤ Symp.dual (blockHat n V) :=
  fun _ hv => mem_dual_blockHat.2 fun j => hV (mem_blockHat.1 hv j)

/-- **The distance of several blocks** is the distance of the code. -/
theorem distGE_blockHat {d : ℕ} (hd : DistGE V d) : DistGE (blockHat n V) d :=
  fun v hv hw => mem_blockHat.2 fun j =>
    hd _ (mem_dual_blockHat.1 hv j) ((weight_blockFrame_le v j).trans_lt hw)

/-- Decoding several blocks decodes every block, with the same number of errors. -/
theorem decodes_blockFrame {r : ℕ} {e l : Symp (Fin n × B) F2} (h : Decodes (blockHat n V) r e l)
    (j : Fin n) : Decodes V r (blockFrame e j) (blockFrame l j) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨blockFrame f j, (weight_blockFrame_le f j).trans hf, ?_⟩
  rw [← blockFrame_add, ← blockFrame_add]
  exact mem_blockHat.1 hm j

/-- **Decoding the blocks one at a time decodes all of them**, with the total number of
errors. -/
theorem decodes_gatherFrame {r : Fin n → ℕ} {e l : Fin n → Symp B F2}
    (h : ∀ j, Decodes V (r j) (e j) (l j)) :
    Decodes (blockHat n V) (∑ j, r j) (gatherFrame e) (gatherFrame l) := by
  choose f hf hm using h
  refine ⟨gatherFrame f, ?_, mem_blockHat.2 fun j => ?_⟩
  · rw [weight_eq_sum_blockFrame]
    exact sum_le_sum fun j _ => by rw [blockFrame_gatherFrame]; exact hf j
  · rw [blockFrame_add, blockFrame_add, blockFrame_gatherFrame, blockFrame_gatherFrame,
      blockFrame_gatherFrame]
    exact hm j

end Blocks

/-! ### Operations on their own qubits -/

namespace Op

variable {Q : Type}

/-- The operation of kind `k` on its own qubits `Fin k.arity`. -/
def loc (k : Kind) : Op (Fin k.arity) := ⟨k, Function.Embedding.refl _⟩

theorem loc_map (o : Op Q) : (loc o.kind).map o.qubit = o := rfl

/-- The Pauli error on the qubits of an operation with the given components. -/
noncomputable def push (o : Op Q) (u : Symp (Fin o.kind.arity) F2) : Symp Q F2 :=
  Symp.mk (Function.extend o.qubit (Symp.x u) 0) (Function.extend o.qubit (Symp.z u) 0)

theorem comap_push (o : Op Q) (u : Symp (Fin o.kind.arity) F2) :
    Symp.comap o.qubit (o.push u) = u := by
  funext s
  rcases s with j | j
  · exact o.qubit.injective.extend_apply _ _ j
  · exact o.qubit.injective.extend_apply _ _ j

theorem push_apply_of_notMem [DecidableEq Q] (o : Op Q) (u : Symp (Fin o.kind.arity) F2) {q : Q}
    (hq : q ∉ o.support) : o.push u (.inl q) = 0 ∧ o.push u (.inr q) = 0 := by
  have h : ¬∃ j, o.qubit j = q := fun ⟨j, hj⟩ => hq (hj ▸ mem_map_of_mem _ (mem_univ j))
  exact ⟨Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h⟩

theorem support_push [Fintype Q] [DecidableEq Q] (o : Op Q) (u : Symp (Fin o.kind.arity) F2) :
    Symp.support (o.push u) ⊆ o.support := fun q hq => by
  by_contra h
  rw [Symp.mem_support] at hq
  have := o.push_apply_of_notMem u h
  tauto

theorem x_push_eq_zero (o : Op Q) {u : Symp (Fin o.kind.arity) F2} (hu : Symp.x u = 0) :
    Symp.x (o.push u) = 0 := by
  funext q
  change Function.extend o.qubit (Symp.x u) 0 q = 0
  by_cases h : ∃ j, o.qubit j = q
  · obtain ⟨j, rfl⟩ := h
    rw [o.qubit.injective.extend_apply, hu]; rfl
  · exact Function.extend_apply' _ _ _ h

theorem push_add (o : Op Q) (u u' : Symp (Fin o.kind.arity) F2) :
    o.push (u + u') = o.push u + o.push u' := by
  funext s
  by_cases h : ∃ j, o.qubit j = (s.elim id id)
  · obtain ⟨j, hj⟩ := h
    rcases s with q | q <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at hj <;> subst hj
    · simp only [push, Symp.mk, Sum.elim_inl, Pi.add_apply, o.qubit.injective.extend_apply,
        map_add]
    · simp only [push, Symp.mk, Sum.elim_inr, Pi.add_apply, o.qubit.injective.extend_apply,
        map_add]
  · rcases s with q | q <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at h
    · simp only [push, Symp.mk, Sum.elim_inl, Pi.add_apply, Function.extend_apply' _ _ _ h,
        Pi.zero_apply, add_zero]
    · simp only [push, Symp.mk, Sum.elim_inr, Pi.add_apply, Function.extend_apply' _ _ _ h,
        Pi.zero_apply, add_zero]

end Op

/-- The logical frame of `n` blocks, for the logical coordinates `lx` and `lz` of one block: the
Pauli frame on `n` logical qubits. -/
def logFrame {B : Type} {n : ℕ} (lx lz : Symp B F2 →ₗ[F2] F2) (m : Symp (Fin n × B) F2) :
    Symp (Fin n) F2 :=
  Symp.mk (fun j => lx (blockFrame m j)) fun j => lz (blockFrame m j)

end FTQCLean.Tower
