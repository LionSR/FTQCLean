/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Expansion

/-!
# Recursive level reduction down to the named faulty gates

All histories of all lower-level rectangles are retained. Along a
path with no bad roots every Kraus operator between the comparison
maps is in the span of the unmodified source circuit.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J : Type}
    {P : Book G S m} {c : Coding Q S}

private theorem reassociate {I J K L R T : Type} [Fintype J] [Fintype K] [Fintype L] [Fintype R]
    (a : Matrix I J ℂ) (b : Matrix J K ℂ) (x : Matrix K L ℂ)
    (d : Matrix L R ℂ) (e : Matrix R T ℂ) {U : Submodule ℂ (Matrix I T ℂ)}
    (h : a * (b * x * d) * e ∈ U) : a * b * x * (d * e) ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem Book.LocalRule.recursive (h : P.LocalRule c.cut k) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) :
    ∀ M ∈ (P.compile r u).path (flatten m r a), ∀ i j,
      (c.unpack r B).op i * M * (c.load r A).op j ∈ u.path (fun x => Labels.bad k (a x)) := by
  induction r generalizing J A B with
  | zero =>
    intro M hm i j
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * (1 : Act Q A A) ∈ u.path (fun i => a i)
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hm
  | succ r ih =>
    intro M hm i j
    have hu := ih (P.grow u) (descendants a) M hm i.2 j.1
    have hr := h.reduce c.letter _ _ hu (fun s => c.reads (i.1 s)) (fun _ => c.writes)
    rw [promote_descendants, ← c.at_cut _ i.1 j.2] at hr
    exact reassociate _ _ _ _ _ hr

def Book.execute (P : Book G S m) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) :
    Device Q (region S r A) (region S r B) :=
  (P.compile r u).run (flatten m r a) d

theorem Book.execute_tp (P : Book G S m) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : (P.execute r u a d).IsTP :=
  (P.compile r u).run_tp _ _

/-- Analytical comparison only. The actual circuit is `Book.execute`. -/
def Book.decoded (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : Device Q A B :=
  (c.unpack r B).comp ((P.execute r u a d).comp (c.load r A))

theorem Book.decoded_tp (P : Book G S m) (c : Coding Q S) (r : ℕ) (u : Net G J A B)
    (a : J → Labels m r) (d : Hardware G (sites m r J)) : (P.decoded c r u a d).IsTP :=
  (c.unpack_tp _ _).comp ((P.execute_tp _ _ _ _).comp (c.load_tp _ _))

theorem Book.LocalRule.decoded_mem (h : P.LocalRule c.cut k) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (i : (P.decoded c r u a d).Index) :
    (P.decoded c r u a d).op i ∈ u.path (fun x => Labels.bad k (a x)) := by
  have he := h.recursive r u a _ ((P.compile r u).run_mem _ d i.2.1) i.1 i.2.2
  rw [Matrix.mul_assoc] at he
  exact he

theorem Book.LocalRule.sparse_path (h : P.LocalRule c.cut k) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) (d : Hardware G (sites m r J))
    (ha : ∀ j, Labels.Sparse k (a j)) (i : (P.decoded c r u a d).Index) :
    (P.decoded c r u a d).op i ∈ u.path (fun _ => false) := by
  have e : (fun x => Labels.bad k (a x)) = (fun _ => false) := funext ha
  exact e ▸ h.decoded_mem r u a d i

end

end FTQCLean.AharonovBenOr.LevelReduction
