/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProgramLine

/-!
# Exact implementation and resource bounds for generator words

Only the time and location budgets add between consecutive
programs. The space charge is uniform in the word length.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Program

variable {X Y Z : Type} {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}

structure Within (P : Program G L M) (w t : ℕ) : Prop where
  space : P.space ≤ w
  time : P.time ≤ t
  size : P.size ≤ t

theorem Within.seq {P : Program G L M} {R : Program G M N} {w t u : ℕ}
    (hp : P.Within w t) (hr : R.Within w u) : (P.seq R).Within w (t + u) := by
  refine ⟨max_le hp.space hr.space, Nat.add_le_add hp.time hr.time, ?_⟩
  change (P.net.events ++ R.net.events).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add hp.size hr.size

variable [Fintype X] [DecidableEq X]
local notation "Mat" => Matrix X X ℂ
local notation "Un" => Matrix.unitaryGroup X ℂ

def Available (G : Alphabet Q) (L : Layout Q X) (S : Set Un) : Prop :=
  ∀ v ∈ S, ∃ P : Program G L L, P.Line (v : Mat)

variable {S : Set (Matrix.unitaryGroup X ℂ)}

theorem Available.bounded (h : Available G L S) (hf : S.Finite) :
    ∃ w : ℕ, 0 < w ∧ ∀ v ∈ S, ∃ P : Program G L L, P.Line (v : Mat) ∧ P.Within w w := by
  classical
  let := hf.fintype
  choose P hp using fun v : S => h v v.property
  let b : S → ℕ := fun v => (P v).space + (P v).time + (P v).size
  refine ⟨(∑ v, b v) + 1, Nat.succ_pos _, fun v hv => ?_⟩
  let j : S := ⟨v, hv⟩
  have hb : b j ≤ ∑ i, b i :=
    Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change (P j).space + (P j).time + (P j).size ≤ _ at hb
  exact ⟨P j, hp j, by constructor <;> omega⟩

theorem Available.compile (h : Available G L (insert 1 S)) (hf : S.Finite) :
    ∃ w : ℕ, 0 < w ∧ ∀ l : List Un, (∀ v ∈ l, v ∈ S) →
      ∃ P : Program G L L, P.Line (l.prod : Mat) ∧ P.Within w (w * (l.length + 1)) := by
  obtain ⟨w, hw, hb⟩ := h.bounded (hf.insert 1)
  refine ⟨w, hw, fun l => ?_⟩
  induction l with
  | nil =>
    intro _
    simpa only [List.prod_nil, List.length_nil, zero_add, mul_one] using hb 1 (Set.mem_insert _ _)
  | cons v l ih =>
    intro hl
    obtain ⟨P, hp, hpw⟩ := ih (fun _ hv => hl _ (List.mem_cons_of_mem _ hv))
    obtain ⟨R, hr, hrw⟩ := hb v (.inr (hl v List.mem_cons_self))
    rw [List.prod_cons, Submonoid.coe_mul, List.length_cons, Nat.mul_succ]
    exact ⟨P.seq R, hp.seq hr, hpw.seq hrw⟩

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
