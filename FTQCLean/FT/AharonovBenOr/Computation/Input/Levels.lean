/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.Step
import FTQCLean.FT.AharonovBenOr.Computation.Book.LevelReduction
import FTQCLean.FT.AharonovBenOr.Network.Basis.Recursion

/-!
# Recursing on the actual input panel and its descendants
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q radius : ℕ}

open scoped ComplexOrder

open Entrance

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}
    {e : A ↪ J} {L R : Reader G S m} {x : Wire A Q} {β : A → Bool}

variable [Nonempty Q] [Nonempty S] [Nonempty A]

theorem unwrap_column {I J K X T : Type} [Fintype J] [Fintype K] [Fintype X]
    (D : Matrix I J ℂ) (E : Matrix J K ℂ) (M : Matrix K X ℂ) (N : Matrix X T ℂ)
    {U : Submodule ℂ (Matrix I T ℂ)} (h : D * (E * M * N) ∈ U) : D * E * M * N ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem Corrects.loaded_recursive (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) (a : J → Labels m r) (x : Wire A Q) :
    ∀ M ∈ (compile P L r e u).path (flatten m r a), ∀ i,
      (repeatedRead c v r B).op i * M * loadWord (repetition S r x) ∈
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
    have he := hc.loaded_reduce hk (h := fun j => Labels.bad k (descendants a j))
      (e := e) (x := x) l hl u h i.1
    exact unwrap_column ((compareBlocks c v B).op i.1) ((repeatedRead c v r (grid B S)).op i.2)
      M (loadWord (repetition S r (duplicate x))) he

theorem Corrects.loaded_sparse (hc : Corrects c q v) (hk : radius ≤ q)
    (l : P.LocalRule (cut c radius) k) (hl : Loads L c k radius)
    (r : ℕ) (u : Net G J A B) (e : A ↪ J) {a : J → Labels m r} (ha : ∀ j, Labels.Sparse k (a j))
    (x : Wire A Q) (M) (hm : M ∈ (compile P L r e u).path (flatten m r a)) (i) :
    (repeatedRead c v r B).op i * M * loadWord (repetition S r x) ∈
      serial (u.path (fun _ => false)) (basis x (Clean A)) := by
  have he := hc.loaded_recursive hk l hl r u e a x M hm i
  rw [show (fun j => Labels.bad k (a j)) = (fun _ => false) from funext ha,
    show (fun j => Labels.bad k (a (e j))) = Clean A from funext fun j => ha (e j)] at he
  exact he

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
