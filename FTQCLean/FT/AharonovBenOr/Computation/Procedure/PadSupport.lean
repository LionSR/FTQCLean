/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.PadWire

/-!
# Physical wait faults enlarge a block sector by the number charged
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def LimitedSites (M : Act Q S S) (k : ℕ) :=
  ∃ s : Finset S, s.card ≤ k ∧ Matrix.IsSupportedOn (X := fun _ : S => Q) M s

theorem LimitedSites.mul {M N : Act Q S S} (hm : LimitedSites M n) (hn : LimitedSites N b) :
    LimitedSites (M * N) (n + b) := by
  obtain ⟨s, hs, hx⟩ := hm
  obtain ⟨u, hu, hy⟩ := hn
  refine ⟨s ∪ u, (card_union_le _ _).trans (Nat.add_le_add hs hu), ?_⟩
  exact (hx.mono subset_union_left).mul (hy.mono subset_union_right)

theorem LimitedSites.act {c : Code Q S} {M : Act Q S S} (hm : LimitedSites M n)
    {T : Act Q S one} (ht : T ∈ sector c b) (hk : n + b ≤ k) :
    M * T ∈ sector c k := by
  refine on_sector ?_ ht
  intro s hs d e
  have hp : LimitedSites ((overwrite s d).op (e, ())) b :=
    ⟨s, hs, overwrite_supported s d _⟩
  obtain ⟨w, hw, h⟩ := hm.mul hp
  rw [← overwrite_action, ← Matrix.mul_assoc]
  exact supported_sector c (hw.trans hk) h

theorem delayBlock_limited [Nonempty S] {M : Act Q S S} (hm : Branch (delayBlock G S) n M) :
    LimitedSites M n := by
  obtain ⟨v, L, rfl, hv, rfl⟩ := delayBlock_bank hm
  refine ⟨_, charged_sites v, product_support fun i hi => hv i ?_⟩
  simpa using hi

theorem waits_limited [Nonempty S] (t : ℕ) {M : Act Q S S}
    (hm : Branch (passes (delayBlock G S) t) n M) : LimitedSites M n := by
  induction t generalizing n M with
  | zero => exact delayBlock_limited hm
  | succ t ih =>
    obtain ⟨a, b, L, R, rfl, hl, hr, rfl⟩ := hm
    rw [Nat.add_comm]
    exact (delayBlock_limited hr).mul (ih hl)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
