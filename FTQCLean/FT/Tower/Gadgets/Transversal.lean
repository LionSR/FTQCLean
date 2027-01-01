/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.SingleFault
import FTQCLean.FT.Tower.Gadgets.Locality

/-!
# Transversal gadgets

A fragment on `n` blocks of a code with block `B` and ancillas `A` is *transversal*
(`Frag.IsTransversal`) when every operation acts on the qubits of one position `b` of the
blocks, the qubits `(j, b)` for the blocks `j`. The transversal fragment of a kind
(`Frag.transversal`) applies the elementary operation once at every position; repeated
applications, such as a power of the phase gate, are transversal as well.

The operations of a transversal fragment never mix positions: an error supported on the
positions of a set `T`, propagated through the fragment with faults supported there, stays
supported on `T` (`Frag.IsTransversal.outFrame_mem`). Hence

* the error left by the faults of a branch has at most as many errors on every block as there
  are faulty locations, and the fault-free action does not increase the weight of a block
  beyond the total weight (`Frag.IsTransversal.weight_blockFrame_outFrame_le`), so that
  block-wise GPP holds outright, for every `t`, and block-wise GCP holds as soon as the
  fault-free action keeps the stabilizer space and the normalizer of every block
  (`Gadgets.isBlockGPP_GCP_of_transversal`);
* the latter is a check on generators (`forall_blockFrame_mem_of_span`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2
(Definitions 10.10 and 10.11) and Section 11.1 (Definition 11.1 and Proposition 11.1,
transversal gates); Aliferis–Gottesman–Preskill,
quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.colSet`: the qubits of the blocks at a set of positions.
* `FTQCLean.Tower.Frag.IsTransversal`: every operation acts on one position of the blocks.
* `FTQCLean.Tower.Frag.transversal`: the transversal fragment of a kind, which is transversal
  (`Frag.isTransversal_transversal`).
* `FTQCLean.Tower.Gadgets.gateAct`: the fault-free action of a gate fragment on the blocks.

## Main statements

* `FTQCLean.Tower.Frag.IsTransversal.outFrame_mem`: transversal fragments do not mix positions.
* `FTQCLean.Tower.Gadgets.isBlockGPP_GCP_of_transversal`: block-wise GPP and GCP of transversal
  gate gadgets.
* `FTQCLean.Tower.forall_blockFrame_mem_of_span`: the blockwise invariance of a subspace under
  an additive map, from its generators.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Operations that keep an error on its qubits -/

namespace Op

variable {Q : Type} [DecidableEq Q]

/-- An operation acts trivially on an error that vanishes on its qubits. -/
theorem act_eq_self_of_vanish (o : Op Q) (v : Symp Q F2)
    (hv : ∀ q ∈ o.support, v (.inl q) = 0 ∧ v (.inr q) = 0) : o.act v = v := by
  rcases o with ⟨k, e⟩
  have h : ∀ i, v (.inl (e i)) = 0 ∧ v (.inr (e i)) = 0 := fun i => hv _ (by simp [Op.support])
  funext s
  cases k <;> rcases s with q | q <;>
    simp only [Op.act, hAct, sAct, Symp.cnotAct, Symp.mk_inl, Symp.mk_inr, Function.update_apply,
      Symp.x_apply, Symp.z_apply] <;> split_ifs <;> subst_vars <;> simp [h]

end Op

/-! ### Positions of the blocks -/

section Positions

variable {n : ℕ} {B A : Type}

/-- The qubits of the blocks at the positions of `T`. -/
def colSet (T : Set B) : Set (Fin n × B ⊕ A) := {q | ∃ j b, b ∈ T ∧ q = .inl (j, b)}

theorem inl_mem_colSet {T : Set B} {j : Fin n} {b : B} :
    (.inl (j, b) : Fin n × B ⊕ A) ∈ colSet T ↔ b ∈ T := by
  constructor
  · rintro ⟨j', b', hb', h⟩
    cases h
    exact hb'
  · exact fun hb => ⟨j, b, hb, rfl⟩

variable [DecidableEq B] [DecidableEq A]

/-- An operation acting on one position of the blocks keeps the errors supported on a set of
positions. -/
theorem act_mem_supported_colSet (o : Op (Fin n × B ⊕ A)) (b : B)
    (ho : ∀ q ∈ o.support, ∃ j, q = .inl (j, b)) (T : Set B) {v : Symp (Fin n × B ⊕ A) F2}
    (hv : v ∈ Symp.supported (colSet T)) : o.act v ∈ Symp.supported (colSet T) := by
  by_cases hb : b ∈ T
  · intro q hq
    have hq' : q ∉ o.support := fun h => by
      obtain ⟨j, rfl⟩ := ho q h
      exact hq (inl_mem_colSet.2 hb)
    rw [(o.act_apply_of_notMem hq' v).1, (o.act_apply_of_notMem hq' v).2]
    exact hv q hq
  · rw [o.act_eq_self_of_vanish v fun q hq => by
      obtain ⟨j, rfl⟩ := ho q hq
      exact hv _ fun h => hb (inl_mem_colSet.1 h)]
    exact hv

end Positions

/-! ### Transversal fragments -/

namespace Frag

variable {n : ℕ} {B A : Type} [DecidableEq B] [DecidableEq A]

/-- **A transversal fragment**: every operation acts on the qubits of one position of the
blocks. -/
def IsTransversal (P : Frag (Fin n × B ⊕ A)) : Prop :=
  ∀ l, ∃ b, ∀ q ∈ (P.op l).support, ∃ j, q = .inl (j, b)

/-- The qubits `(j, b)` of the blocks at the position `b`. -/
def colEmb (k : Kind) (b : B) : Fin k.arity ↪ (Fin k.arity × B ⊕ A) where
  toFun j := .inl (j, b)
  inj' i j h := by simpa using h

/-- **The transversal fragment of a kind**: the elementary operation of `k` at every position `b`
of the blocks, on the qubits `(j, b)`, in the order of the list `bs` of the positions. -/
def transversal (k : Kind) (A : Type) [Fintype B] (bs : List B) (hnd : bs.Nodup)
    (hmem : ∀ b, b ∈ bs) : Frag (Fin k.arity × B ⊕ A) where
  Loc := B
  op b := ⟨k, colEmb k b⟩
  order := bs
  nodup := hnd
  mem_order := hmem

theorem isTransversal_transversal (k : Kind) [Fintype B] (bs : List B) (hnd : bs.Nodup)
    (hmem : ∀ b, b ∈ bs) : (transversal k A bs hnd hmem).IsTransversal := fun b =>
  ⟨b, fun q hq => by
    simp only [Op.support, Finset.mem_map] at hq
    obtain ⟨j, -, rfl⟩ := hq
    exact ⟨j, rfl⟩⟩

theorem foldl_errStep_mem {α : Type*} (op : α → Op (Fin n × B ⊕ A))
    (hop : ∀ l, ∃ b, ∀ q ∈ (op l).support, ∃ j, q = .inl (j, b)) (T : Set B)
    (F : α → Symp (Fin n × B ⊕ A) F2) (hF : ∀ l, F l ∈ Symp.supported (colSet T))
    (L : List α) {v : Symp (Fin n × B ⊕ A) F2} (hv : v ∈ Symp.supported (colSet T)) :
    L.foldl (errStep op F) v ∈ Symp.supported (colSet T) := by
  induction L generalizing v with
  | nil => exact hv
  | cons l L ih =>
    obtain ⟨b, hb⟩ := hop l
    exact ih (add_mem (act_mem_supported_colSet (op l) b hb T hv) (hF l))

variable [Fintype B] [Fintype A] {P : Frag (Fin n × B ⊕ A)}

/-- **Transversal fragments do not mix positions**: an input error and faults supported on the
positions of `T` leave an error supported on these positions. -/
theorem IsTransversal.outFrame_mem (hP : P.IsTransversal) (T : Set B)
    {v : Symp (Fin n × B ⊕ A) F2} (hv : v ∈ Symp.supported (colSet T))
    {F : P.Loc → Symp (Fin n × B ⊕ A) F2} (hF : ∀ l, F l ∈ Symp.supported (colSet T)) :
    P.outFrame v F ∈ Symp.supported (colSet T) := by
  rw [outFrame_eq]
  exact foldl_errStep_mem P.op hP T F hF P.order hv

end Frag

/-! ### Weights of blocks -/

section Weights

variable {n : ℕ} {B A : Type} [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem blockFrame_restrictInl_mem {T : Set B} {u : Symp (Fin n × B ⊕ A) F2}
    (hu : u ∈ Symp.supported (colSet T)) (j : Fin n) :
    blockFrame (restrictInl u) j ∈ Symp.supported T := fun b hb =>
  hu (.inl (j, b)) fun h => hb (inl_mem_colSet.1 h)

theorem weight_le_card_of_mem_supported {ι : Type} [Fintype ι] {S : Finset ι} {v : Symp ι F2}
    (hv : v ∈ Symp.supported (S : Set ι)) : Symp.weight v ≤ S.card :=
  card_le_card (Symp.mem_supported_iff.1 hv)

theorem extendInl_mem_colSet (f : Symp (Fin n × B) F2) :
    (extendInl f : Symp (Fin n × B ⊕ A) F2) ∈
      Symp.supported (colSet (((Symp.support f).image Prod.snd : Finset B) : Set B)) := by
  rintro (⟨j, b⟩ | a) hq
  · have hb : (j, b) ∉ Symp.support f := fun h =>
      hq (inl_mem_colSet.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(j, b), h, rfl⟩)))
    rw [Symp.mem_support, not_or, not_not, not_not] at hb
    exact hb
  · exact ⟨rfl, rfl⟩

variable [DecidableEq A] [Fintype A] {P : Frag (Fin n × B ⊕ A)}

/-- **The fault-free action of a transversal fragment does not increase the weight of a block
beyond the total weight.** -/
theorem Frag.IsTransversal.weight_blockFrame_outFrame_le (hP : P.IsTransversal)
    (f : Symp (Fin n × B) F2) (j : Fin n) :
    Symp.weight (blockFrame (restrictInl (P.outFrame (extendInl f) 0)) j) ≤ Symp.weight f := by
  refine (weight_le_card_of_mem_supported (blockFrame_restrictInl_mem
    (hP.outFrame_mem _ (extendInl_mem_colSet f) fun _ => zero_mem _) j)).trans ?_
  exact card_image_le

/-- **The faults of a transversal fragment leave at most as many errors on every block as there
are faulty locations.** -/
theorem Frag.IsTransversal.weight_blockFrame_le_nFaults (hP : P.IsTransversal)
    {F : P.Loc → Symp (Fin n × B ⊕ A) F2} (hF : P.Adm univ F) (j : Fin n) :
    Symp.weight (blockFrame (restrictInl (P.outFrame 0 F)) j) ≤ P.nFaults F := by
  have hP0 := hP
  choose bOf hbOf using hP0
  set T : Finset B := (univ.filter fun l => F l ≠ 0).image bOf
  have hFT : ∀ l, F l ∈ Symp.supported (colSet (T : Set B)) := fun l => by
    by_cases h0 : F l = 0
    · rw [h0]; exact zero_mem _
    · intro q hq
      rw [← Symp.notMem_support]
      intro hs
      obtain ⟨j', hj'⟩ := hbOf l q (hF.2 l hs)
      subst hj'
      exact hq (inl_mem_colSet.2 (by simpa [T] using ⟨l, h0, rfl⟩))
  refine (weight_le_card_of_mem_supported (blockFrame_restrictInl_mem
    (hP.outFrame_mem _ (zero_mem _) hFT) j)).trans ?_
  exact card_image_le

end Weights

/-! ### Transversal gate gadgets -/

namespace Gadgets

variable (G : Gadgets)

/-- The fault-free action of the gate fragment of `k` on the blocks. -/
def gateAct (k : Kind) : Symp (Fin k.arity × G.B) F2 →+ Symp (Fin k.arity × G.B) F2 where
  toFun e := restrictInl ((G.gate k).outFrame (extendInl e) 0)
  map_zero' := by rw [extendInl_zero, Frag.outFrame_zero_zero, restrictInl_zero]
  map_add' a b := by
    have h := (G.gate k).outFrame_add (extendInl a) (extendInl b) 0 0
    rw [add_zero] at h
    rw [extendInl_add, h, restrictInl_add]

theorem gateAct_apply (k : Kind) (e : Symp (Fin k.arity × G.B) F2) :
    G.gateAct k e = restrictInl ((G.gate k).outFrame (extendInl e) 0) := rfl

/-- **Block-wise GPP and GCP of a transversal gate gadget**, for every `t`: the gate fragment is
transversal, its rule tracks no frame from a record, and its fault-free action `w` keeps the
stabilizer space and the normalizer of every block. GPP needs no hypothesis on `w`. -/
theorem isBlockGPP_GCP_of_transversal (k : Kind) (V : Submodule F2 (Symp G.B F2)) (t : ℕ)
    (hT : (G.gate k).IsTransversal) (htr : ∀ r, G.track k 0 r = 0)
    (w : Symp (Fin k.arity × G.B) F2 →+ Symp (Fin k.arity × G.B) F2)
    (hw : ∀ e, restrictInl ((G.gate k).outFrame (extendInl e) 0) = w e)
    (hwV : ∀ e, (∀ j, blockFrame e j ∈ V) → ∀ j, blockFrame (w e) j ∈ V)
    (hwD : ∀ e, (∀ j, blockFrame e j ∈ Symp.dual V) → ∀ j, blockFrame (w e) j ∈ Symp.dual V) :
    IsBlockGPP (G.gateGadget k) V t ∧ IsBlockGCP (G.gateGadget k) V t w := by
  refine isBlockGPP_GCP_of_out _ V t w hwV hwD (fun f j => ?_) (fun φ => G.faultOut k φ.val)
    (G.gateGadget_out k w hw fun e ρ => by rw [htr, htr]) fun φ _ j => ?_
  · rw [← hw]; exact hT.weight_blockFrame_outFrame_le f j
  · change Symp.weight (blockFrame (G.faultOut k φ.val) j) ≤ (G.gate k).nFaults φ.val
    rw [faultOut, htr, add_zero]
    exact hT.weight_blockFrame_le_nFaults φ.property j

end Gadgets

/-! ### Checks on generators -/

section Generators

variable {n : ℕ} {B : Type}

theorem gatherFrame_zero : gatherFrame (0 : Fin n → Symp B F2) = 0 := by
  funext s; rcases s with ⟨j, b⟩ | ⟨j, b⟩ <;> rfl

theorem eq_sum_gatherFrame_single (e : Symp (Fin n × B) F2) :
    e = ∑ i, gatherFrame (Pi.single i (blockFrame e i)) := by
  have hg : ∀ s : Finset (Fin n), gatherFrame (∑ i ∈ s, Pi.single i (blockFrame e i)) =
      ∑ i ∈ s, gatherFrame (Pi.single i (blockFrame e i)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using gatherFrame_zero
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, gatherFrame_add, ih]
  rw [← hg, Finset.univ_sum_single, gatherFrame_blockFrame]

theorem forall_blockFrame_mem_sum {W : Submodule F2 (Symp B F2)} {ι : Type*} (s : Finset ι)
    (v : ι → Symp (Fin n × B) F2) (hv : ∀ i ∈ s, ∀ j, blockFrame (v i) j ∈ W) (j : Fin n) :
    blockFrame (∑ i ∈ s, v i) j ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    rw [blockFrame_zero]; exact zero_mem _
  | insert a s ha ih =>
    rw [sum_insert ha, blockFrame_add]
    exact add_mem (hv a (mem_insert_self _ _) j) (ih fun i hi => hv i (mem_insert_of_mem hi))

/-- **Blockwise invariance from generators.** An additive map `w` of the frames of `n` blocks
keeps a subspace `W` of one block in every block as soon as it maps every generator of `W`,
placed in one block, into `W` in every block. -/
theorem forall_blockFrame_mem_of_span (W : Submodule F2 (Symp B F2)) (g : Set (Symp B F2))
    (hg : Submodule.span F2 g = W) (w : Symp (Fin n × B) F2 →+ Symp (Fin n × B) F2)
    (hw : ∀ x ∈ g, ∀ i j, blockFrame (w (gatherFrame (Pi.single i x))) j ∈ W)
    (e : Symp (Fin n × B) F2) (he : ∀ j, blockFrame e j ∈ W) (j : Fin n) :
    blockFrame (w e) j ∈ W := by
  have key : ∀ i, ∀ x ∈ W, ∀ j, blockFrame (w (gatherFrame (Pi.single i x))) j ∈ W := by
    intro i x hx
    rw [← hg] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hw x hx i
    | zero =>
      intro j
      rw [Pi.single_zero, gatherFrame_zero, map_zero]
      rw [blockFrame_zero]; exact zero_mem _
    | add x y _ _ hx hy =>
      intro j
      rw [Pi.single_add, gatherFrame_add, map_add, blockFrame_add]
      exact add_mem (hx j) (hy j)
    | smul c x _ hx =>
      intro j
      rcases F2.eq_zero_or_eq_one c with rfl | rfl
      · rw [zero_smul, Pi.single_zero, gatherFrame_zero, map_zero]
        rw [blockFrame_zero]; exact zero_mem _
      · rw [one_smul]; exact hx j
  rw [eq_sum_gatherFrame_single e, map_sum]
  exact forall_blockFrame_mem_sum _ _ (fun i _ => key i _ (he i)) j

end Generators

end FTQCLean.Tower
