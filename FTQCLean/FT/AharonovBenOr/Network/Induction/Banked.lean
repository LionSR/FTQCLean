/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.RecoveryColumns

/-!
# Correction banks with a common column budget

Every leaf is a paid one-block recovery circuit. Local checks at
the leaves suffice for a global column bound independent of the
number of input wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S : Ports} {G : Alphabet Q} {m ℓ : ℕ} {c : Coding Q S}

inductive Banked (c : Coding Q S) : {A : Ports} → Stage G m S A A → Prop where
  | single {u : Stage G m S one one} (hu : Repair c u) : Banked c u
  | pair {A B : Ports} {u : Stage G m S A A} {v : Stage G m S B B}
      (hu : Banked c u) (hv : Banked c v) : Banked c (pairStages u v)
  | move {A B : Ports} {u : Stage G m S A A} (e : B ≃ A)
      (hu : Banked c u) : Banked c (moveStage e u)

variable {u : Stage G m S A A}

theorem Banked.repair (h : Banked c u) : Repair c u := by
  induction h with
  | single hu => exact hu
  | pair _ _ hu hv => exact hu.pair hv
  | move e _ hu => exact hu.move e

theorem PhysicalRepair.banked {p : Probes c ℓ} (h : PhysicalRepair p u)
    (hd : u.events.Nodup) : Banked c u := by
  induction h with
  | single u quiet noisy => exact .single (.of_marginals hd p quiet noisy)
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

theorem Banked.columns (hu : Banked c u) (hc : SiteCode c ℓ) (hd : u.events.Nodup)
    (h : Fin m → Bool) (ht : tally h ≤ 1) : Leaves c u h ℓ := by
  induction hu with
  | single hu => exact hu.one_column_set hc h ht
  | @pair A B u v hu hv a b =>
    have hs := List.nodup_append.mp hd
    rcases Net.one_window_clear u v hd h ht with he | he
    · rw [← Nat.zero_add ℓ]
      exact (hu.repair.zero he).pair (b hs.2.1)
    exact (a hs.1).pair (hv.repair.zero he)
  | move e _ a => exact (a hd).move e

end

end FTQCLean.AharonovBenOr.LevelReduction
