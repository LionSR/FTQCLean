/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Certificate
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Budget

/-!
# Simultaneous overheads at the sharp gate constant

The long block uses one control per chosen check, with a clock
fixed by the degree of the common site. Two smaller blocks fit
in the very same window. This realizes the code-only bounds
with no extra copying or correction gates.
-/

open Symp.Checks.PairedLatin Symp.Checks.PairedLatin.Rectangles

namespace PauliReadout

variable {k u e R w n A : ℕ}

/-- An individual family of panels. -/
theorem Paced.Fits.of_panels (p : Symp.Checks.PairedLatin.Plan k u e) :
    Fits k 0 (9 * u + 1) (9 * u + 1) 0 e := by
  classical
  obtain ⟨ht, J, hJ, a, b, h, ha, hb, hu, hh, hs, hk, he⟩ := p
  let D := Fin (u - Fintype.card (Hub a b))
  have hc := (hub_count a b).trans hh
  have hp : Fintype.card (Hub a b ⊕ D) = u := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hw := (slot_count a b).trans hu
  obtain ⟨F⟩ := exists_filling (chords a b) (hw.trans hp.symm) (by omega)
  obtain ⟨S, M, τ, hm, hd, hl, hz, hg⟩ := PairedLatin.block F (panels a b ha hb) hp hw ht
  have := Nat.le_self_pow (by decide : 2 ≠ 0) u
  exact ⟨_, by omega, S, M, τ, hm, hd, by omega, hz, by omega⟩

theorem Paced.Fits.of_batched (p : StabCode.Batched.Fits k w R e) (hw : 0 < w) :
    Fits k 0 (3 * w) R 0 e := by
  obtain ⟨n, hn, hb⟩ := p
  exact ⟨n, hn, Paced.batches hb hw⟩

/-- **For every payload**, a sign-free, zero-copy clock with
`3√k+O(1)` ticks, `3√k+O(k^{1/4})` space above payload and
`(23/3)√k+O(k^{1/4})` gates above `n+2k`. -/
theorem Paced.Fits.paired (k : ℕ) : Fits k 0 (ticks k) (room k) 0 (cost k) := by
  by_cases hm : 256 ≤ k.sqrt / 6
  · obtain ⟨l, _, _, _, _, _, hl, p, h, hr, he, ht, hw, hs⟩ := split_large k hm
    have hp := ((of_panels p).pad le_rfl ht).add ((of_batched h hw).pad le_rfl hs) (ticks_pos k)
    rw [Nat.sub_add_cancel hl] at hp
    exact hp.mono hr le_rfl he
  rw [ticks, ite_eq_right hm]
  exact of_batched (split_small k hm) (by omega)

theorem Direct.paired (hn : k + room k ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + cost k) (ticks k) := by
  simpa using (Paced.Fits.paired k).direct (ticks_pos k) hn (by simpa using ha : n - k + 0 ≤ A)

end PauliReadout
