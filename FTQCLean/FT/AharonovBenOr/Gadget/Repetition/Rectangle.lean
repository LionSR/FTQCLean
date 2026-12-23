/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Majority
import FTQCLean.FT.AharonovBenOr.Foundation.Certificates

/-!
# A recursively executable rectangle for basis data

This is the repetition part of the good-path argument in SIAM §§7.2–7.5,
for a bounded-arity basis machine. All suboperations, including each private
syndrome correction and each copy, use the same recursive compiler. A
failed copy may corrupt an entire *row* of the checker bank. A failed
correction or gate may corrupt an entire *column* of the output.

The induction preserves information forced by an arbitrary partial input.
In particular, there need be no encoded bit at all on a dirty child.
No assertion about the phase of a superposition is made by this relation.
-/

open Finset

namespace FTQCLean.AharonovBenOr.Repetition

variable {m k r : ℕ} {I O : Type}

abbrev Gate (I O : Type) := (I → Bool) → O → Bool
abbrev Bundle (m r : ℕ) (I : Type) := I → Labels m r

/-- The three clock regions respectively name a fanout, a private
syndrome processor, and a transversal call. -/
abbrev Slot (m : ℕ) := (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ Fin m

def width (m : ℕ) : ℕ := Fintype.card (Slot m)

theorem width_eq (m : ℕ) : width m = m * m + (m * m + m) := by
  simp [width, Slot]

noncomputable def index (m : ℕ) : Slot m ≃ Fin (width m) := Fintype.equivFin _

def lane : Slot m → Fin m
  | .inl (_, j) => j
  | .inr (.inl (_, j)) => j
  | .inr (.inr j) => j

/-- A one-wire input indexed by its actual position when nested. -/
def singletonAt (j : Fin m) : Unit ↪ Fin m := ⟨fun _ => j, fun _ _ _ => rfl⟩

def fan (m : ℕ) : Gate Unit (Fin m) := fun x _ => x ()

/-- A private checker compares each copy against its own distinguished bit.
It never uses another lane's syndrome. -/
def syndrome (j : Fin m) (x : Fin m → Bool) : Fin m → Bool :=
  fun i => x i ^^ x j

/-- Conditional flip on one target. Ties are irrelevant within the proved radius. -/
def correct (j : Fin m) : Gate (Fin m) Unit :=
  fun x _ => x j ^^ decide (m < 2 * tally (syndrome j x))

/-- A physical mark on a leaf allows an unrestricted local transition.
The three successive families at an internal node have disjoint output
registers within each family. Padding positions have no semantics. -/
def Run (m : ℕ) : (r : ℕ) → {I O : Type} → (I ↪ Fin m) → Gate I O →
    Labels (width m) r → Bundle m r I → Bundle m r O → Prop
  | 0, _, _, _, g, F, x, y => F = false → y = g x
  | r + 1, I, _, e, g, F, x, y =>
    ∃ (u : I × Fin m → Bundle m r (Fin m)) (v : I × Fin m → Bundle m r Unit),
      (∀ i j, Run m r (singletonAt j) (fan m) (F (index m (.inl (e i, j))))
        (fun _ => x i j) (u (i, j))) ∧
      (∀ i j, Run m r (Function.Embedding.refl _) (correct j)
        (F (index m (.inr (.inl (e i, j))))) (fun a => u (i, a) j) (v (i, j))) ∧
      ∀ j, Run m r e g (F (index m (.inr (.inr j))))
        (fun i => v (i, j) ()) (fun o => y o j)

/-- Coordinates which have no certified vote for the proposed value. -/
def erased (k : ℕ) (x : Labels m (r + 1)) (b : Bool) : Finset (Fin m) :=
  univ.filter fun i => Labels.bad k
    (Labels.zip Bool.xor (x i) (Labels.constant b r)) = true

theorem mem_erased {x : Labels m (r + 1)} {b : Bool} {i : Fin m} :
    i ∈ erased k x b ↔ ¬ Labels.SparseDisagreement k (x i) b := by
  simp [erased, Labels.SparseDisagreement, Labels.Sparse]

theorem close_succ {x : Labels m (r + 1)} {b : Bool} :
    Labels.SparseDisagreement k x b ↔ (erased k x b).card ≤ k := by
  rw [Labels.SparseDisagreement, Labels.sparse_succ, tally_eq_filter_card]
  rfl

theorem close_leaf {x : Labels m 0} {b : Bool} :
    Labels.SparseDisagreement k x b ↔ x = b := by
  cases b <;> cases x <;>
    simp [Labels.SparseDisagreement, Labels.Sparse, Labels.zip, Labels.constant,
      Labels.bad, Bool.xor] <;> rfl

theorem close_constant (b : Bool) (r : ℕ) :
    Labels.SparseDisagreement (m := m) k (Labels.constant b r) b := by
  induction r with
  | zero => exact close_leaf.mpr rfl
  | succ r ih =>
    rw [close_succ]
    have he : erased (m := m) k (Labels.constant b (r + 1)) b = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h => mem_erased.mp h ih
    simp [he]

/-- At most two sets of k unknown inputs, from the incoming word and
from the actual new row faults, can reach a fresh checker. -/
theorem correct_forced (hm : 4 * k < m) (j : Fin m) (x : Fin m → Bool) (b : Bool)
    (D E : Finset (Fin m)) (hd : D.card ≤ k) (he : E.card ≤ k)
    (hx : ∀ i, i ∉ D → i ∉ E → x i = b) : correct j x () = b := by
  have hc : Labels.SparseDisagreement (m := m) (r := 1) (2 * k)
      (syndrome j x) (b ^^ x j) := by
    apply (close_succ (m := m) (r := 0)).mpr
    have hsub : erased (m := m) (r := 0) (2 * k) (syndrome j x) (b ^^ x j) ⊆ D ∪ E := by
      intro i hi
      by_contra him
      rw [mem_union, not_or] at him
      exact mem_erased.mp hi (close_leaf.mpr (congrArg (· ^^ x j) (hx i him.1 him.2)))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hv := Labels.majority_of_sparseDisagreement (by omega) hc
  change decide (m < 2 * tally (syndrome j x)) = _ at hv
  unfold correct
  rw [hv]
  cases x j <;> cases b <;> rfl

/-- Project every bad subcall to its row or column, counting coincident
projections only once. -/
noncomputable def affected (k : ℕ) (F : Labels (width m) (r + 1)) : Finset (Fin m) :=
  (univ.filter fun i => Labels.bad k (F i) = true).image fun i => lane ((index m).symm i)

theorem affected_le {F : Labels (width m) (r + 1)} (hf : Labels.Sparse k F) :
    (affected k F).card ≤ k := by
  rw [Labels.sparse_succ, tally_eq_filter_card] at hf
  exact card_image_le.trans hf

theorem sparse_at {F : Labels (width m) (r + 1)} (s : Slot m)
    (hs : lane s ∉ affected k F) : Labels.Sparse k (F (index m s)) := by
  unfold Labels.Sparse
  by_contra! h
  apply hs
  exact mem_image.mpr ⟨index m s, mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false h⟩,
    by simp⟩

/-- The strengthened invariant. To specify an output, it suffices to
force it for all assignments compatible with the *known* input bits.
This handles a completely unencoded child without a reset assumption. -/
theorem Run.forced (hm : 4 * k < m) {e : I ↪ Fin m} {g : Gate I O}
    {F : Labels (width m) r} {x : Bundle m r I} {y : Bundle m r O}
    (h : Run m r e g F x y) (hf : Labels.Sparse k F) (o : O) (b : Bool)
    (hg : ∀ z, (∀ i c, Labels.SparseDisagreement k (x i) c → z i = c) → g z o = b) :
    Labels.SparseDisagreement k (y o) b := by
  induction r generalizing I O b with
  | zero =>
    have hy : y = g x := h hf
    apply close_leaf.mpr
    rw [hy]
    exact hg x fun _ _ hi => close_leaf.mp hi
  | succ r ih =>
    obtain ⟨u, v, hu, hv, hy⟩ := h
    have hc : ∀ i a c, a ∉ affected k F → Labels.SparseDisagreement k (x i a) c →
        ∀ j, Labels.SparseDisagreement k (u (i, a) j) c := by
      intro i a c ha hia j
      exact ih (hu i a) (sparse_at (.inl (e i, a)) ha) j c fun _ hz => hz () c hia
    have hv' : ∀ i j c, j ∉ affected k F → Labels.SparseDisagreement k (x i) c →
        Labels.SparseDisagreement k (v (i, j) ()) c := by
      intro i j c hj hi
      apply ih (hv i j) (sparse_at (.inr (.inl (e i, j))) hj) () c
      intro z hz
      exact correct_forced hm j z c _ _ (close_succ.mp hi) (affected_le hf)
        fun a ha hat => hz a c (hc i a c hat (by simpa only [mem_erased, not_not] using ha) j)
    rw [close_succ]
    refine le_trans (card_le_card (t := affected k F) ?_) (affected_le hf)
    intro j hj
    by_contra hbad
    apply mem_erased.mp hj
    exact ih (hy j) (sparse_at (.inr (.inr j)) hbad) o b fun z hz =>
      hg z fun i c hi => hz i c (hv' i j c hbad hi)

/-- One good rectangle includes leading correction, and leaves at most
k corrupt child blocks even when up to k were already corrupt on input. -/
theorem Run.close (hm : 4 * k < m) {e : I ↪ Fin m} {g : Gate I O}
    {F : Labels (width m) r} {x : Bundle m r I} {y : Bundle m r O}
    (h : Run m r e g F x y) (hf : Labels.Sparse k F)
    {z : I → Bool} (hx : ∀ i, Labels.SparseDisagreement k (x i) (z i)) :
    ∀ o, Labels.SparseDisagreement k (y o) (g z o) := by
  intro o
  apply h.forced hm hf
  intro a ha
  exact congrArg (fun w => g w o) (funext fun i => ha i (z i) (hx i))

end FTQCLean.AharonovBenOr.Repetition
