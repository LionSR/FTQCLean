/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Segments

/-!
# Parsing the periodic rows for each group of copies of one source letter
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable [Nonempty X]

def portAt (X : Ports) [Nonempty X] (j : ℕ) : X :=
  (Fintype.equivFin X).symm ⟨j % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩

theorem portAt_pos (j : X) (i : ℕ) :
    portAt X (i * Fintype.card X + position X j) = j := by
  refine (Fintype.equivFin X).injective ?_
  rw [portAt, Equiv.apply_symm_apply]
  apply Fin.ext
  change (_ + _) % _ = position X j
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ((natural_order X).lt j)]

def registerFile (l : X → List (Token E)) (a k : ℕ) :=
  repeatFile a (segments (l ∘ portAt X) k (Fintype.card X - 1))

theorem register_fast (b : E → Bits) (l : X → List (Token E)) :
    Fast₂ unary unary (file b) (registerFile l) :=
  (flexible_repeat b).comp Fast.fst ((segments_fast _ _ _).comp Fast.snd)

theorem register_parses {l : X → List (Token G.Symbol)} {R : X → Wiring G}
    (hp : ∀ i, (R i).Parses (l i))
    (hi : ∀ i, (R i).inputs = w) (ho : ∀ i, (R i).outputs = d)
    (ht : ∀ i, (R i).ticks = t) {a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    ∃ p : Wiring G, p.Parses (registerFile l a k) ∧
      Wiring.Band w d t (fun i => R (portAt X (i / k))) (a * (Fintype.card X * k)) p := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨p, hp, hb⟩ := Wiring.Band.segments (l := l ∘ portAt X) (R := R ∘ portAt X)
    (fun _ => hp _) (fun _ => hi _) (fun _ => ho _) (fun _ => ht _) k (Fintype.card X - 1)
  rw [Nat.sub_add_cancel Fintype.card_pos] at hb
  refine ⟨_, hp.copies a, hb.repeat ?_ a⟩
  intro j
  change R (portAt X ((Fintype.card X * (k + 1) + j) / (k + 1))) = R (portAt X (j / _))
  rw [Nat.add_comm _ j, Nat.add_mul_div_right _ _ (by omega)]
  simp only [portAt, Nat.add_mod_right]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
