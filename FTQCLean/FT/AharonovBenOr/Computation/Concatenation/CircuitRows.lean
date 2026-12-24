/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelFault
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.TowerProcedures

/-!
# The same circuit on every row of a register

A circuit from `F` to `C` acts on every row of a register with rows `F`. The numbers of input and
output sites of a row may differ, as in circuits that encode or decode one letter. A run of the
whole circuit is a product of runs on the rows, and every faulty gate affects one row.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X : Ports} {G : Alphabet Q} {J O : Type} {n : ℕ}

/-- The circuit `u` on each of `n + 1` rows. -/
def stackRows (u : Script G F C) : (n : ℕ) → Script G (grid (stripe n) F) (grid (stripe n) C)
  | 0 => u.wires (Panel.oneRow F) (Panel.oneRow C)
  | n + 1 => ((stackRows u n).both (u.wires (Panel.oneRow F) (Panel.oneRow C))).wires
      (splitGrid (stripe n) one F) (splitGrid (stripe n) one C)

/-- The circuit `u` on every row of a register. -/
def onRows (u : Script G F C) (A : Ports) [Nonempty A] : Script G (grid A F) (grid A C) :=
  (stackRows u _).wires (gridMove F (stripeOrder A)) (gridMove C (stripeOrder A))

theorem onRows_timed {u : Script G F C} (hu : u.Timed) (A : Ports) [Nonempty A] :
    (onRows u A).Timed := by
  have h (n : ℕ) : (stackRows u n).Timed ∧ (stackRows u n).ticks = u.ticks := by
    induction n with
    | zero => exact ⟨hu, rfl⟩
    | succ n ih => exact ⟨⟨ih.1, hu, ih.2⟩, by
        change max (stackRows u n).ticks u.ticks = _
        rw [ih.2, max_self]⟩
  exact (h _).1

/-- A run on all rows is a product of runs, and the faults are distributed over the rows. -/
theorem onRows_split {u : Script G F C} [Nonempty A] {M : Act Q (grid A C) (grid A F)}
    (hm : Branch (onRows u A) n M) :
    ∃ (w : A → ℕ) (H : A → Act Q C F), ∑ a, w a = n ∧ (∀ a, Branch u (w a) (H a)) ∧
      M = tensorRows H := by
  have h (k : ℕ) {n} {M} (hm : Branch (stackRows u k) n M) :
      ∃ (w : stripe k → ℕ) (H : stripe k → Act Q C F), ∑ a, w a = n ∧
        (∀ a, Branch u (w a) (H a)) ∧ M = tensorRows H := by
    induction k generalizing n with
    | zero =>
      obtain ⟨N, hN, rfl⟩ := hm
      exact ⟨fun _ => n, fun _ => N, Fintype.sum_unique (ι := Unit) fun _ => n, fun _ => hN,
        rename_oneRow N⟩
    | succ k ih =>
      obtain ⟨_, ⟨a, b, L, R, rfl, hL, ⟨N, hN, rfl⟩, rfl⟩, rfl⟩ := hm
      obtain ⟨w, H, rfl, hH, rfl⟩ := ih hL
      refine ⟨Sum.elim w fun _ => b, Sum.elim H fun _ => N, ?_, ?_, ?_⟩
      · refine (Fintype.sum_sum_type _).trans (congrArg _ ?_)
        exact Fintype.sum_unique (ι := Unit) fun _ => b
      · rintro (a | a)
        · exact hH a
        exact hN
      rw [rename_oneRow]
      exact rename_splitGrid _ _
  obtain ⟨N, hN, rfl⟩ := hm
  obtain ⟨w, H, hw, hH, rfl⟩ := h _ hN
  let e := stripeOrder A
  exact ⟨w ∘ e, H ∘ e, (Equiv.sum_comp e w).trans hw, fun a => hH (e a), rename_gridMove e H⟩

namespace ComputationCode

/-- Every fault affects one row of the output. -/
theorem onRows_contained (u : Script G F C) (A : Ports) [Nonempty A] :
    Contained (fun x : grid A C => x.1) (Script.tag (onRows u A)).net := by
  have hone : Contained (fun x : grid one C => x.1)
      (Script.tag (u.wires (Panel.oneRow F) (Panel.oneRow C))).net :=
    (contained_unit (Script.tag u).net).rewire _ _ (Function.Embedding.refl Unit) fun _ => rfl
  have h (n : ℕ) : Contained (fun x : grid (stripe n) C => x.1)
      (Script.tag (stackRows u n)).net := by
    induction n with
    | zero => exact hone
    | succ n ih =>
      refine (contained_sum ih hone).rewire _ _ (Function.Embedding.refl _) ?_
      rintro ⟨a | a, s⟩ <;> rfl
  refine (h _).rewire _ _ (stripeOrder A).symm.toEmbedding fun x => ?_
  exact ((stripeOrder A).symm_apply_apply x.1).symm

/-- The past of a set of rows of the output lies in the same rows of the input. -/
theorem onRows_past (u : Script G F C) [Nonempty A] {o : A → Prop} {x : grid A F}
    (hx : (onRows u A).past (fun y => o y.1) x) : o x.1 := by
  have hone (o : one → Prop) (x : grid one F)
      (hx : (u.wires (Panel.oneRow F) (Panel.oneRow C)).past (fun y => o y.1) x) : o x.1 := by
    by_contra hn
    exact Net.past_empty (o := fun _ => o ()) u (fun _ h => hn h) _ hx
  have h (n : ℕ) (o : stripe n → Prop) (x : grid (stripe n) F)
      (hx : (stackRows u n).past (fun y => o y.1) x) : o x.1 := by
    induction n with
    | zero => exact hone o x hx
    | succ n ih =>
      obtain ⟨a | a, s⟩ := x
      · exact ih (fun a => o (.inl a)) (a, s) hx
      exact hone (fun a => o (.inr a)) (a, s) hx
  have h' := h _ (fun a => o ((stripeOrder A).symm a)) (stripeOrder A x.1, x.2) hx
  change o ((stripeOrder A).symm (stripeOrder A x.1)) at h'
  rwa [Equiv.symm_apply_apply] at h'

/-- Contained circuits in sequence, if the second one respects the names of the blocks. -/
theorem Contained.follow {u : Script G A B} {w : Script G B C} {p : B → O} {q : C → O}
    (hu : Contained p (Script.tag u).net) (hw : Contained q (Script.tag w).net)
    (hb : ∀ (o : O → Prop) (x : B), w.past (fun y => o (q y)) x → o (p x)) :
    Contained q (Script.tag (u.thenDo w)).net := by
  classical
  have hp (o : C → Prop) : (Script.tag w).net.past o = w.past o := by
    rw [← Net.past_index (fun _ => ()) (Script.tag w).net]
    exact congrArg (fun v => Net.past v o) (Script.tag w).erases
  intro h
  obtain ⟨D, hd, ha⟩ := hu (h ∘ Sum.inl)
  obtain ⟨E, he, hc⟩ := hw (h ∘ Sum.inr)
  refine ⟨D ∪ E, ?_, (Net.avoids_index Sum.inr _ h _).mpr
    (hc.mono fun b hn hm => hn (mem_union_right _ hm)),
    (Net.avoids_index Sum.inl _ h _).mpr (ha.mono fun b hn hm => ?_)⟩
  · refine (card_union_le _ _).trans ((add_le_add hd he).trans (le_of_eq ?_))
    exact ((Script.tag u).net.fired_sum (Script.tag w).net h).symm
  have hn' : (Script.tag w).net.past (fun y => q y ∉ D ∪ E) b := by
    rw [← Net.past_index Sum.inr]
    exact hn
  rw [hp] at hn'
  exact hb (fun x => x ∉ D ∪ E) b hn' (mem_union_left _ hm)

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
