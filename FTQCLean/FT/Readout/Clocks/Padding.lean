/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.ParallelBlocks

/-!
# Synchronizing different block sizes

Increase the time windows before scheduling disjoint blocks
in parallel. Idle slots preserve all crossing signs.
-/

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] {g : κ → Symp ι F2}
  {k h d a t R C e : ℕ}

/-- Lengthen either of the two windows. -/
def CheckClock.pad (p : CheckClock g h d) (ha : h ≤ a) (ht : d ≤ t) :
    CheckClock g a t where
  a := p.a
  positive := p.positive
  capacity j := (p.capacity j).trans (Nat.pow_le_pow_right (by decide) ha)
  link j i := ((p.link j i).1, (p.link j i).2.castLE ht)
  control := by
    intro j i hi l hl he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    exact p.control j hi hl (Prod.ext hx (Fin.ext (congrArg (fun i : Fin t => i.val) hy)))
  data := by
    intro i j hj l hl he
    exact p.data i j hj l hl (Fin.ext (congrArg (fun i : Fin t => i.val) he))
  even j l := by
    simpa only [Fin.castLE_lt_castLE_iff] using p.even j l

theorem Paced.Fits.pad (p : Paced.Fits k h d R C e) (ha : h ≤ a) (ht : d ≤ t) :
    Paced.Fits k a t R C e := by
  obtain ⟨n, hn, S, M, q, hh⟩ := p
  exact ⟨n, hn, S, M, q.pad ha ht, hh⟩

/-- Using fewer than all the encoded qubits costs two units of
gate excess and one of redundancy per unused logical qubit. -/
theorem Paced.Fits.spare {l : ℕ} (p : Paced.Fits k h d R C e) (hl : l ≤ k) :
    Paced.Fits l h d (R + (k - l)) C (e + 2 * (k - l)) := by
  obtain ⟨n, hn, S, M, q, hm, hd, hk, hc, hg⟩ := p
  exact ⟨n, by omega, S, M, q, hm, hd, hl.trans hk, hc, by omega⟩

end PauliReadout
