/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Channel

/-!
# One decoder address per effective merged location

A data Pauli is a single comparison mark even when both components
are nonzero. The closing X and Z on an outgoing patch also share
one slot. The measured bridge X affects only the branch phase.
Consequently the native extraction influence bound applies with
the same fanout after the change of address.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open Memory.Extraction (Round Vertex frameOrder atRound finalMark)
open Register.Factory.Layout (Frames)

abbrev Nodes (m T : ℕ) := Frames (Data m) (SurfaceMergeXCheck m) (Check m) T

abbrev Sites (m T : ℕ) :=
  (Fin (T + 1) × Vertex (Data m) (Check m) (SurfaceMergeXCheck m)) ⊕ Data m

variable {m T : ℕ}

def place : Sites m T ↪ Operation m T where
  toFun
    | .inl (i, .inl q) => .inl (i, entry q)
    | .inl (i, .inr (.inl c)) => .inl (i, bit c)
    | .inl (i, .inr (.inr c)) => .inr (.inr (i, c))
    | .inr q => .inr (.inl (Fin.last (T + 1), q))
  inj' := by
    rintro (⟨i, q|c|c⟩|q) (⟨j, u|d|d⟩|u) h <;> simp_all [entry, bit]

def address : Nodes m T ↪ Operation m T :=
  (frameOrder _ _ _ _).symm.toEmbedding.trans place

theorem numbered (u : Sites m T) :
    address (frameOrder _ _ _ _ u) = place u := by
  simp [address]

theorem last_address (q : Data m) :
    address (m := m) (T := T) (.inl (Fin.last _, q)) = .inr (.inl (Fin.last _, q)) :=
  numbered (.inr q : Sites m T)

variable (f : Ledger m T)

noncomputable def value := ((checks m).series T).values f

theorem data_value (i : Fin (T + 1)) (q : Data m) :
    value f (frameOrder _ _ _ _ (.inl (i, .inl q))) =
      ((pulse f i).1 q, (pulse f i).2 q) := (checks m).active_round f i _

theorem support {U : Finset (Operation m T)}
    (h : ∀ v, value f v ≠ 0 → address v ∈ U) : (history f).On U := by
  have hits (u : Sites m T) (a : value f (frameOrder _ _ _ _ u) ≠ 0) : place u ∈ U :=
    numbered u ▸ h _ a
  have end_hit (q : Data m) (a : finalMark f q ≠ 0) :
      (Sum.inr (.inl (Fin.last (T + 1), q)) : Operation m T) ∈ U := by
    rw [← last_address]
    apply h
    unfold value
    rwa [Round.final_value]
  refine ⟨?_, ?_, ?_⟩
  · intro i l hl
    rcases site (a := pulse f i) (b := (checks m).zFlip (atRound f i)) hl with
      ⟨q, hq, e⟩|⟨j, hj, e⟩
    · rw [e]
      apply hits (.inl (i, .inl q))
      rw [data_value]
      rcases mem_union.mp hq with hx|hz
      · exact fun h' => F2.mem_support.mp hx (congrArg Prod.fst h')
      · exact fun h' => F2.mem_support.mp hz (congrArg Prod.snd h')
    · rw [e]
      apply hits (.inl (i, .inr (.inl j)))
      unfold value
      rw [Round.active_round]
      exact fun h' => F2.mem_support.mp hj (congrArg Prod.fst h')
  · rintro (⟨j, q⟩|⟨i, c⟩) a
    · change correction f (.inl (j, q)) ≠ 0 at a
      rw [correction] at a
      split at a
      · subst j
        exact end_hit q (fun e => a (congrArg Prod.snd e))
      · contradiction
    · apply hits (.inl (i, .inr (.inr c)))
      unfold value
      rw [Round.active_round]
      exact fun h' => a (congrArg Prod.snd h')
  · intro q a
    exact end_hit (.inl q) (fun e => a (congrArg Prod.fst e))

end LatticeSurgery.Seam.Parallel.Merged
