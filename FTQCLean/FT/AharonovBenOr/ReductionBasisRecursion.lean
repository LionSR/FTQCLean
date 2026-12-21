/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionBasisStep
import FTQCLean.FT.AharonovBenOr.ReductionReadRecursive

/-!
# Substitution from genuinely repeated external inputs

The recursively built front circuit has no parameter for the
supplied word. At level r the caller supplies exactly the physical
basis word produced by repeating each original symbol r times
along the site tree.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
local instance in10Inst1 : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩

namespace Entrance

variable {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

def repetition (S : Ports) : (r : ℕ) → {A : Ports} → Wire A Q → Wire (region S r A) Q
  | 0, _, x => x
  | r + 1, _, x => repetition S r (duplicate (S := S) x)

variable [Nonempty S]

def compile (P : Book G S m) (L : Reader G S m) :
    (r : ℕ) → {J : Type} → {A B : Ports} → [Nonempty A] →
      (A ↪ J) → Net G J A B → Net G (sites m r J) (region S r A) (region S r B)
  | 0, _, _, _, _, _, u => u
  | r + 1, _, _, _, _, e, u => compile P L r (L.below e) (step P L e u)

variable [Nonempty A]

private theorem column_assoc {I J K X T : Type} [Fintype J] [Fintype K] [Fintype X]
    (D : Matrix I J ℂ) (E : Matrix J K ℂ) (M : Matrix K X ℂ) (N : Matrix X T ℂ)
    {U : Submodule ℂ (Matrix I T ℂ)} (h : D * (E * M * N) ∈ U) : D * E * M * N ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem recursive (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) (a : J → Labels m r) (x : Wire A Q) :
    ∀ M ∈ (compile P L r e u).path (flatten m r a), ∀ i,
      (c.unpack r B).op i * M * loadWord (repetition S r x) ∈
        serial (u.path (fun j => Labels.bad k (a j)))
          (basis x (fun i => Labels.bad k (a (e i)))) := by
  induction r generalizing J A B with
  | zero =>
    intro M hm i
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * loadWord x ∈ serial (u.path a) (basis x (a ∘ e))
    rw [Matrix.one_mul]
    exact serial_mem hm (own _ _)
  | succ r ih =>
    intro M hm i
    have h := ih (step P L e u) (L.below e) (descendants a) (duplicate x) M hm i.2
    have he := step_reduce (h := fun j => Labels.bad k (descendants a j))
      (e := e) (x := x) l hl u h i.1
    exact column_assoc ((c.read B).op i.1) ((c.unpack r (grid B S)).op i.2)
      M (loadWord (repetition S r (duplicate x))) he

theorem sparse (l : P.LocalRule c.cut k) (hl : L.Writes c k)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (x : Wire A Q) (M) (hm : M ∈ (compile P L r e u).path (flatten m r a)) (i) :
    (c.unpack r B).op i * M * loadWord (repetition S r x) ∈
      serial (u.path (fun _ => false)) (basis x (Clean A)) := by
  have he := recursive l hl r u e a x M hm i
  rw [show (fun j => Labels.bad k (a j)) = (fun _ => false) from funext ha,
    show (fun j => Labels.bad k (a (e j))) = Clean A from funext fun j => ha (e j)] at he
  exact he

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
