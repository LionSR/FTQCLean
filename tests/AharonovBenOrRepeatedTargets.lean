/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.CoherentSupport
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.PrivateFlags

/-! # Regressions for repeated physical cat targets and private checks -/

open FTQCLean.AharonovBenOr.CatLocalCheckCopies.Paper

-- Each even edge receives both private targets before the odd pass.
example : order 3 2 = [(0, 0), (1, 0), (0, 2), (1, 2), (0, 1), (1, 1)] := by decide

example (c : Cell 7 8) : (order 7 8).count c = 1 :=
  (nodup_order 7 8).count_of_mem (mem_order c)

-- An external word 00001111 passes on every lane after one early wait flip.
example : ∀ j, flag (flip (0 : Fin 8) (3 : Fin 7) .leftWait) (wall 7 4) j = true :=
  (flags_insufficient 8 4 (by decide) (by decide)).1

-- The two lanes see the same cat, so a single late fault can split their checks.
example : raw (faulty (3 : Fin 7)) true 3 = true ∧
    raw (faulty (3 : Fin 7)) true 4 ≠ true := by
  have h := (raw_diverges (3 : Fin 7) (by decide)).2
  exact ⟨(h 3).mpr (by decide), mt (h 4).mp (by decide)⟩

example (D : Finset (Site 7)) (hD : D.card ≤ 2) (z : Bool) :
    ¬∀ i ∉ D, unreconciled (faulty (3 : Fin 7)) true i = z := by
  intro h
  have hb : 3 ≤ D.card :=
    private_flags_insufficient (3 : Fin 7) (by decide) (by decide) D z h
  omega

-- With three private CNOT rows and local voters, the same event costs ≤ 2 sites.
example (q : Pick 8) :
    ∃ D : Finset (Site 7), D.card ≤ 2 ∧
      ∀ (p : Device 7 8) (b : Bool), ∃ z, ∀ i ∉ D,
        effective (packet {failedNOT (3 : Fin 7)} p) b q i = z ∧
          endGate (packet {failedNOT (3 : Fin 7)} p) i = zero := by
  simpa only [Finset.card_singleton, Nat.mul_one] using
    private_support {failedNOT (3 : Fin 7)} q (by simp)
