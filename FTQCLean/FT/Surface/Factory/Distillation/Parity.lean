/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Phase
import FTQCLean.FT.Surface.Factory.Distillation.Cycle

/-!
# Computing the Hamming parities on the five data patches

A CNOT from a check bit and an X on the target both act by translating
the target. The translation is its own inverse. Running it on both sides
of one child injection applies the disturbed phase at the desired parity.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {m : ℕ}

abbrev Word := Logical.Bits 5
abbrev Wave := Logical.State 5
abbrev Mask := Four → F2

def join (t : F2) (x : Four) : Word := Fin.cons t x
def tail (z : Word) : Four := fun i => z i.succ

@[simp] theorem join_head (t : F2) (x : Four) : join t x 0 = t := by simp [join]
@[simp] theorem join_succ (t : F2) (x : Four) (i : Fin 4) : join t x i.succ = x i := by simp [join]
@[simp] theorem tail_join (t : F2) (x : Four) : tail (join t x) = x := funext (join_succ t x)
@[simp] theorem join_tail (z : Word) : join (z 0) (tail z) = z := by
  funext i
  cases i using Fin.cases <;> simp [tail]

def move (a : Mask) (z : Word) : Word := join (z 0 + a (tail z)) (tail z)

theorem move_add (a b : Mask) (z : Word) : move b (move a z) = move (a + b) z := by
  simp [move, add_assoc]

theorem move_update (a : Mask) (z : Word) :
    move a z = Function.update z 0 (z 0 + a (tail z)) := by
  funext i
  cases i using Fin.cases <;> simp [move, tail]

@[simp] theorem move_zero (z : Word) : move 0 z = z := by simp [move]

theorem move_self (a : Mask) (z : Word) : move a (move a z) = z := by
  rw [move_add, F2.vec_add_self, move_zero]

def alter (a : Mask) (ψ : Wave) : Wave := fun z => ψ (move a z)

theorem alter_add (a b : Mask) (ψ : Wave) : alter b (alter a ψ) = alter (a + b) ψ := by
  funext z
  simp [alter, move_add, add_comm]

theorem alter_linear (a : Mask) (ψ : Wave) :
    linear (fun z => ket (move a z)) ψ = alter a ψ := by
  funext z
  have h (x : Word) : z = move a x ↔ x = move a z := by
    constructor <;> rintro rfl <;> simp [move_self]
  rw [linear, Finset.sum_apply]
  simp only [ket, Pi.smul_apply, smul_eq_mul, Pi.single_apply, h, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ↓reduceIte, alter]

theorem flip_alter (ψ : Wave) : flipState 0 ψ = alter 1 ψ := by
  rw [← alter_linear, flipState]
  simp only [move_update, Pi.one_apply]

theorem cnot_alter (i : Fin 4) (ψ : Wave) :
    (Logical.Gate.cnot i.succ 0 (Fin.succ_ne_zero i)).apply ψ =
      alter (fun x => x i) ψ := by
  rw [← alter_linear, Logical.Gate.apply]
  simp only [move_update, tail]
  rfl

noncomputable def toggle (D : Bank m 8) (u : QRM15Point) (i : Fin 4) : Run 6 m Unit :=
  if u.val i = 0 then Cycle.padding 6 8 D else cnot D i.succ 0 (Fin.succ_ne_zero i)

theorem toggle_lands {D : Bank m 8} (ok : Clear D) (u : QRM15Point) (i : Fin 4) (ψ : Wave) :
    (toggle D u i).Lands (encode m ψ) (encode m (alter (fun x => x i * u.val i) ψ)) := by
  unfold toggle
  rcases F2.eq_zero_or_eq_one (u.val i) with h | h
  · simp only [h, ↓reduceIte, mul_zero]
    change Process.Lands _ _ (encode m (alter 0 ψ))
    have hz : alter 0 ψ = ψ := by funext z; simp [alter]
    rw [hz]
    exact Cycle.padding_lands ok (encode_mem _ _)
  · simp only [h, one_ne_zero, ↓reduceIte, mul_one, ← cnot_alter]
    exact cnot_lands ok _ _ _ _

abbrev ToggleAddr := Fin 4 × Fin 8

noncomputable def toggles (D : ToggleAddr → Cycle m) (u : QRM15Point) :
    List (Fin 4) → Run 6 m Unit
  | [] => Process.ret _ ()
  | i :: l => (toggle (fun j => D (i, j)) u i).thenDo (toggles D u l)

theorem toggles_lands {D : ToggleAddr → Cycle m} (ok : ∀ i, (D i).Good)
    (u : QRM15Point) (l : List (Fin 4)) (hl : l.Nodup) (ψ : Wave) :
    (toggles D u l).Lands (encode m ψ)
      (encode m (alter (fun x => ∑ i ∈ l.toFinset, x i * u.val i) ψ)) := by
  induction l generalizing ψ with
  | nil =>
    have hz : alter (fun _ => 0) ψ = ψ := by funext z; simp [alter, move]
    simp only [toggles, List.toFinset_nil, sum_empty, hz]
    exact Process.lands_ret _ _
  | cons i l ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hl
    have h := (toggle_lands (D := fun j => D (i, j)) (fun j => ok (i, j)) u i ψ).comp
      (ih ht _)
    rw [alter_add] at h
    simp only [toggles, List.toFinset_cons, sum_insert (by simpa using hn : i ∉ l.toFinset)]
    exact h

abbrev MoveAddr := Unit ⊕ ToggleAddr

noncomputable def compute (D : MoveAddr → Cycle m) (u : QRM15Point) : Run 6 m Unit :=
  (flip (D (.inl ())) (0 : Fin 5)).thenDo
    (toggles (fun j => D (.inr j)) u univ.toList)

def mask (u : QRM15Point) : Mask := fun x => 1 + x ⬝ᵥ u.val

theorem compute_lands {D : MoveAddr → Cycle m} (ok : ∀ i, (D i).Good)
    (u : QRM15Point) (ψ : Wave) :
    (compute D u).Lands (encode m ψ) (encode m (alter (mask u) ψ)) := by
  have h := (flip_lands (ok (.inl ())) (0 : Fin 5) ψ).comp
    (toggles_lands (D := fun j => D (.inr j)) (fun j => ok (.inr j)) u
      univ.toList (Finset.nodup_toList _) _)
  rw [flip_alter, alter_add, Finset.toList_toFinset] at h
  exact h

end LatticeSurgery.Seam.Parallel.Register.Factory
