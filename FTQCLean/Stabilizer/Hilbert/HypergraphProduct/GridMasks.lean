/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.Lines

/-!
# The graph on masks outside hypergraph product lines

Two grid points are separated if no row or column contains them both.
We use the bipartite graph on separated masks of size `t`. An edge is
an uncorrectable union with exactly one endpoint meeting both blocks.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

variable {R I S J M N U V : Type}

def Separated : ((I × J) ⊕ (R × S)) → ((I × J) ⊕ (R × S)) → Prop
  | .inl p, .inl q => p.1 ≠ q.1 ∧ p.2 ≠ q.2
  | .inr p, .inr q => p.1 ≠ q.1 ∧ p.2 ≠ q.2
  | _, _ => True

def OffLine (X : Finset ((I × J) ⊕ (R × S))) : Prop :=
  ∃ p ∈ X, ∃ q ∈ X, Separated p q

def Split (X : Finset ((I × J) ⊕ (R × S))) : Prop :=
  ∃ p ∈ X, ∃ q ∈ X, p.isLeft ≠ q.isLeft

theorem Split.offLine {X : Finset ((I × J) ⊕ (R × S))} (h : Split X) : OffLine X := by
  obtain ⟨p, hp, q, hq, he⟩ := h
  refine ⟨p, hp, q, hq, ?_⟩
  cases p <;> cases q <;> simp [Separated] at he ⊢

/-- The part of a grid permutation used to recognize a single bend. -/
structure GridMap (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) : Prop where
  same : ∀ p q, (e (.inl p)).isLeft = (e (.inl q)).isLeft
  different : ∀ p q, (e (.inl p)).isLeft ≠ (e (.inr q)).isLeft
  separate : ∀ p q, Separated (e (.inl p)) (e (.inl q)) ↔ (p.1 ≠ q.1 ∧ p.2 ≠ q.2)

theorem grid_refl : GridMap (Equiv.refl ((I × J) ⊕ (R × S))) :=
  ⟨fun _ _ => rfl, fun _ _ => by simp, fun _ _ => Iff.rfl⟩

theorem grid_reverse : GridMap (reverseBlocks R I S J) :=
  ⟨fun _ _ => rfl, fun _ _ => by simp [reverseBlocks, hgpSwapEquiv], fun _ _ => and_comm⟩

theorem grid_swap : GridMap (hgpSwapEquiv R I S J) :=
  ⟨fun _ _ => rfl, fun _ _ => by simp [hgpSwapEquiv], fun _ _ => and_comm⟩

theorem grid_exchange : GridMap (Equiv.sumComm (I × J) (R × S)) :=
  ⟨fun _ _ => rfl, fun _ _ => by simp, fun _ _ => Iff.rfl⟩

theorem GridMap.not_subset {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} (he : GridMap e)
    [Fintype I] [Fintype J] [Fintype R] [DecidableEq I] [DecidableEq J]
    [Fintype U] [Fintype V] [Fintype M] [Fintype N]
    {C : StabCode ((U × V) ⊕ (M × N))} {H : Matrix R I F2} {K : Matrix S J F2}
    {X : Finset ((U × V) ⊕ (M × N))} {t : ℕ} (hx : OffLine X) (L : Lines C H K e)
    (i : H.activeSites) : ¬ X ⊆ ((L.line i).table t).sites := by
  intro h
  obtain ⟨p, hp, q, hq, hs⟩ := hx
  obtain ⟨a, rfl⟩ := (L.mem_sites i p).mp (h hp)
  obtain ⟨b, rfl⟩ := (L.mem_sites i q).mp (h hq)
  exact (he.separate _ _ |>.mp hs).1 rfl

section Edges

variable {t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

/-- Eligible pairs away from all straight lines. -/
def Across (X Y : Finset ((I × J) ⊕ (R × S))) (t : ℕ) : Prop :=
  X.card = t ∧ Y.card = t ∧ OffLine X ∧ OffLine Y ∧ (Split X ↔ ¬ Split Y)

theorem Across.symm (h : Across X Y t) : Across Y X t :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, (iff_not_comm.mp h.2.2.2.2)⟩

variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
variable {P : Finset ((I × J) ⊕ (R × S)) → Prop}

open scoped Classical in
/-- The residual graph for a test on the joint mask. -/
noncomputable def acrossGraph (P : Finset ((I × J) ⊕ (R × S)) → Prop) (t : ℕ) :
    Finset (Sym2 (Finset ((I × J) ⊕ (R × S)))) :=
  univ.filter fun f => ∃ X Y, f = s(X, Y) ∧ Across X Y t ∧
    P (X ∪ Y)

theorem mem_acrossGraph :
    s(X, Y) ∈ acrossGraph P t ↔ Across X Y t ∧ P (X ∪ Y) := by
  classical
  constructor
  · intro h
    obtain ⟨A, B, he, hA, hB⟩ := (mem_filter.mp h).2
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hA, hB⟩
    · exact ⟨hA.symm, by rwa [union_comm]⟩
  · exact fun h => mem_filter.mpr ⟨mem_univ _, X, Y, rfl, h⟩

open scoped Classical in
theorem bipartite_acrossGraph (P : Finset ((I × J) ⊕ (R × S)) → Prop) (t : ℕ) :
    Bipartite.IsBipartite (acrossGraph P t) (fun X => decide (Split X)) := by
  intro X Y h he
  have hh : Split X ↔ Split Y := by simpa using he
  have hu := (mem_acrossGraph.mp h).1.2.2.2.2
  exact iff_not_self (hh.symm.trans hu)

theorem mem_cover_acrossGraph (h : X ∈ cover (acrossGraph P t)) : X.card = t ∧ OffLine X := by
  obtain ⟨f, hf, hx⟩ := mem_cover.mp h
  obtain ⟨Y, rfl⟩ := Sym2.mem_iff_exists.mp hx
  have hu := (mem_acrossGraph.mp hf).1
  exact ⟨hu.1, hu.2.2.1⟩

/-- Ambiguities for faults with unrestricted Pauli type. -/
noncomputable def bendGraph (C : StabCode ((I × J) ⊕ (R × S))) (t : ℕ) :=
  acrossGraph (fun W => ¬ C.codeSpace.logicalRegions.Avoiding W) t

theorem mem_bendGraph {C : StabCode ((I × J) ⊕ (R × S))} :
    s(X, Y) ∈ bendGraph C t ↔ Across X Y t ∧ ¬ C.codeSpace.logicalRegions.Avoiding (X ∪ Y) :=
  mem_acrossGraph

end Edges

end HGP
