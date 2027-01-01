/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Budget
import FTQCLean.FT.Readout.TripartiteLatin.Certificate
import FTQCLean.FT.Readout.Bounds.FourthRoot

/-!
# Simultaneous gate, depth and wire budgets

On the unpadded length, take one control per spare site.
Padding an arbitrarily longer register costs one gate and
one control per site, without changing the deadline.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {n k A T b e : ℕ}

/-- Both minima are attained when the supplied design is feasible. -/
theorem tripartite_prices (p : Design k b e) (hn : k + (3 * b + 1) ≤ n)
    (ha : n - k ≤ A) (ht : 3 * b + 1 ≤ T) :
    n + 2 * k + premium k ≤ leastGates n k A ∧
    leastGates n k A ≤ deadlineGates n k A T ∧
    deadlineGates n k A T ≤ n + 2 * k + e ∧ Direct n k A (deadlineGates n k A T) T := by
  obtain ⟨hd, hu⟩ := deadlineGates_spec
    ((Direct.of_tripartite p hn ha).mono le_rfl le_rfl le_rfl ht)
  obtain ⟨⟨_, h⟩, hl⟩ := leastGates_spec hd
  exact ⟨h.payload_bound, hl, hu, hd⟩

theorem freeExcess_tripartite (p : Design k b e) (ht : 3 * b + 1 ≤ T) :
    premium k ≤ freeExcess k T ∧ freeExcess k T ≤ e := by
  have h := (Direct.of_tripartite p (A := 3 * b + 1) le_rfl (by omega)).mono
    le_rfl le_rfl le_rfl ht
  have hg : e ∈ {c | ∃ n A, Direct n k A (n + 2 * k + c) T} := ⟨_, _, h⟩
  obtain ⟨_, _, hu⟩ : ∃ n A, Direct n k A (n + 2 * k + freeExcess k T) T :=
    Nat.sInf_mem ⟨_, hg⟩
  exact ⟨by have := hu.payload_bound; omega, Nat.sInf_le hg⟩

/-- No control copies or sign repairs, even with just
`3⌊√k⌋+1` spare sites. -/
theorem Paced.tight (hk : 65536 ≤ k.sqrt) :
    Paced (k + (3 * k.sqrt + 1)) k 0 (3 * k.sqrt + 1) 0
      (k + (3 * k.sqrt + 1) + 2 * k + tight k) :=
  .of_tripartite (Design.tight hk)

theorem Direct.tight (hk : 65536 ≤ k.sqrt) (hn : k + (3 * k.sqrt + 1) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + tight k) (3 * k.sqrt + 1) :=
  .of_tripartite (Design.tight hk) hn ha

/-- Allow three additional checks in the last third of the interval. -/
theorem Direct.economy (hk : 65536 ≤ k.sqrt) (hn : k + (3 * k.sqrt + 4) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + economy k) (3 * k.sqrt + 4) := by
  have := width_bound k
  exact (of_tripartite (Design.economy hk) (by omega : k + (3 * width k + 1) ≤ n) ha).mono
    le_rfl le_rfl le_rfl (by omega)

/-- Finite guarantee with no auxiliary width or panel parameters. -/
theorem simultaneous (hk : 65536 ≤ k.sqrt) :
    let s := 3 * k.sqrt + 4
    ∃ e, Direct (k + s) k s (k + s + 2 * k + e) s ∧
      3 * e ≤ 23 * k.sqrt + 12 * k.sqrt.sqrt + 72 * k.sqrt.sqrt.sqrt + 494 := by
  intro s
  exact ⟨_, .economy hk le_rfl (by omega), economy_bound hk⟩

/-- Compare spare-site, depth and total-wire minima, all
taken over arbitrary physical lengths at the same premium. -/
theorem tripartite_minima (p : Design k b e) :
    spare k e ≤ 3 * b + 1 ∧ depthAtPremium k e ≤ 3 * b + 1 ∧
    wiresAtPremium k e ≤ 6 * b + 2 := by
  have h := Direct.of_tripartite p (A := 3 * b + 1) le_rfl (by omega)
  exact ⟨p.fits.spare_le, h.depth_le, by have := h.wires_le; omega⟩

end PauliReadout
