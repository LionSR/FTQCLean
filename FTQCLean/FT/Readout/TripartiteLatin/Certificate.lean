/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Panels
import FTQCLean.FT.Readout.PairedLatin.Certificate
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.BatchDesign

/-!
# Direct readout in exactly the common-site window

Each design admits at most `3b + 2ρ + 1` interaction layers,
`3b + 2ρ + 1` controls and `3b + 2ρ + 1` sites above the payload,
all on the same basis. Internal triangles have no additional
cost in any of these three resources.
-/

open Finset Function Symp.Checks.TripartiteLatin
open Symp.Checks.PairedLatin (Piece Trio ends sides ends_eq board free outer)
open Symp.Checks.PairedLatin.Piece

set_option synthInstance.maxSize 512

namespace PauliReadout.TripartiteLatin

open Symp.Checks.PairedLatin (Light)

variable {H X D J R : Type*} {ρ : ℕ} [DecidableEq H] [DecidableEq X] [DecidableEq D]
  [Fintype H] [Fintype X] [Fintype D] [Fintype J] [Fintype R]
  {M : Pairs H X (Slots H X D ρ)} {k s w b e : ℕ}

/-- Clock, space and work for a single assignment of symbols. -/
theorem block (F : Filling M) (L : Layout M J R) (hs : Fintype.card (H ⊕ D) = s)
    (hw : Fintype.card (Outer H X D) = w) (hb : 2 * w + s = b)
    (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ b)
    (hk : k + 2 * w + 2 * ρ = b ^ 2 + 2 * ρ * b + Fintype.card J + Fintype.card R)
    (he : 8 * b + 6 * ρ + L.price ≤ e + w + 3 * Fintype.card J) :
    Paced (k + (3 * b + 2 * ρ + 1)) k 0 (3 * b + 2 * ρ + 1) 0
      (k + (3 * b + 2 * ρ + 1) + 2 * k + e) := by
  have hn : Fintype.card (Index H X D) = b := by
    rw [index_count, hs]
    rw [Fintype.card_sum, hs] at hw
    omega
  have hp : 4 ≤ Fintype.card (Index H X D) := by omega
  obtain ⟨N⟩ := numbering (J := J) (ρ := ρ) (by omega) hn
  let A := F.extended L
  let Q := L.heavy hp
  apply PairedLatin.paced (N.booking F L ht) (by omega) (N.ready F L ht hp)
  · rw [Fintype.card_sum, Fintype.card_sum, twin_count, Fintype.card_sum
      (α := Face H X D ρ ⊕ R) (β := H ⊕ D), Fintype.card_sum (α := Face H X D ρ) (β := R),
      face_count, hn, hw, hs, Fintype.card_option]
    omega
  · rw [row_count, hn]
  · exact A.separate_join Q
  · intro j l
    rw [Fintype.sum_sum_type]
    change (∑ i, (A.sites i).sign j l) + ∑ i, (Q.sites i).sign j l = 0
    rw [A.sign_sum]
    have hh : (∑ i, edgeSign j l (Symp.Checks.PairedLatin.supplied A.d A.t i)) =
        (∑ i, (Q.sites i).sign j l) +
          ∑ u, ∑ p, edgeSign j l (Symp.Checks.PairedLatin.ray (A.s p) u) :=
      F.balance L hp j l
    rw [hh, add_assoc (∑ i, (Q.sites i).sign j l), F2.add_self, add_zero, F2.add_self]
  rw [Fintype.sum_sum_type]
  change (∑ i, (A.sites i).price) + ∑ i, (Q.sites i).price ≤ _
  unfold Q
  rw [A.price_sum, twin_count, Fintype.card_sum (α := Face H X D ρ) (β := R), face_count,
    L.heavy_price, row_count, hn, hw, hs]
  omega

end PauliReadout.TripartiteLatin

open Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k b ρ e n A : ℕ}

theorem Paced.of_latin_batches (p : BatchDesign k b ρ e) :
    Paced (k + (3 * b + 2 * ρ + 1)) k 0 (3 * b + 2 * ρ + 1) 0
      (k + (3 * b + 2 * ρ + 1) + 2 * k + e) := by
  obtain ⟨s, w, H, X, D, J, R, _, _, _, _, _, _, _, _, _, L, F, hs, hw, hb, ht, hk, he⟩ := p
  exact TripartiteLatin.block F L hs hw hb ht hk he

/-- No copying, sign corrections or extra layers are needed. -/
theorem Paced.of_tripartite (p : Design k b e) :
    Paced (k + (3 * b + 1)) k 0 (3 * b + 1) 0 (k + (3 * b + 1) + 2 * k + e) := by
  simpa using Paced.of_latin_batches p.batches

theorem Paced.Fits.of_tripartite (p : Design k b e) :
    Fits k 0 (3 * b + 1) (3 * b + 1) 0 e :=
  ⟨_, le_rfl, Paced.of_tripartite p⟩

theorem Direct.of_tripartite (p : Design k b e) (hn : k + (3 * b + 1) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + e) (3 * b + 1) := by
  simpa using (Paced.Fits.of_tripartite p).direct (by omega) hn (by omega : n - k + 0 ≤ A)

end PauliReadout
