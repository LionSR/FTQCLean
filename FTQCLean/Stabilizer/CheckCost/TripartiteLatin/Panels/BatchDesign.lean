/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Combine

/-!
# A board with additional batches of panel edges

Adding `ρ` batches to each axis gives `2ρ` additional symbols.
The number of checks becomes `3b + 2ρ + 1`. In particular,
reducing `b` by two and adding three batches preserves the
check count while changing how the payload can be allocated.
-/

open StabCode

namespace Symp.Checks.TripartiteLatin

/-- A board ready for direct readout. The extra ticks
fit before the window for the first panel edge. -/
def BatchDesign (k b ρ e : ℕ) : Prop :=
  ∃ (s w : ℕ) (H X D J R : Type) (_ : Fintype H) (_ : Fintype X) (_ : Fintype D) (_ : Fintype J)
    (_ : Fintype R) (_ : DecidableEq H) (_ : DecidableEq X) (_ : DecidableEq D)
    (M : Pairs H X (Slots H X D ρ)) (L : Layout M J R) (_ : Filling M),
    Fintype.card (H ⊕ D) = s ∧ Fintype.card (Outer H X D) = w ∧ 2 * w + s = b ∧
    10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ b ∧
    k + 2 * w + 2 * ρ = b ^ 2 + 2 * ρ * b + Fintype.card J + Fintype.card R ∧
    8 * b + 6 * ρ + L.price ≤ e + w + 3 * Fintype.card J

variable {k b ρ e : ℕ}

theorem BatchDesign.work (p : BatchDesign k b ρ e) :
    Work (k + (3 * b + 2 * ρ + 1)) k 3 (k + (3 * b + 2 * ρ + 1) + 2 * k + e) := by
  obtain ⟨s, w, H, X, D, J, R, _, _, _, _, _, _, _, _, _, L, F, hs, hw, hb, ht, hk, he⟩ := p
  exact (F.code L hs hw hb (by omega) hk).mono le_rfl (by omega)

theorem Layout.batches {s w : ℕ} {H X W J R : Type} [Fintype H] [Fintype X] [Fintype W]
    [Fintype J] [Fintype R] [DecidableEq H] [DecidableEq X] {P : Pairs H X W} (L : Layout P J R)
    (hw : Fintype.card W = w + ρ * b) (hx : s + Fintype.card X = w) (hb : 2 * w + s = b)
    (hh : 4 * Fintype.card H + 2 * Fintype.card X + 4 ≤ s)
    (ha : ρ = 0 ∨ 8 * (Fintype.card (Hub H X) + 1) < b)
    (hv : 3 * Fintype.card (Hub H X) + 4 * ρ + 5 ≤ b)
    (ht : 10 + ρ + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ b)
    (hk : k + 2 * w + 2 * ρ = b ^ 2 + 2 * ρ * b + Fintype.card J + Fintype.card R)
    (he : 8 * b + 6 * ρ + L.price ≤ e + w + 3 * Fintype.card J) : BatchDesign k b ρ e := by
  let D := Fin (s - Fintype.card H)
  have hs : Fintype.card (H ⊕ D) = s := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hc : Fintype.card (Outer H X D) = w := by rw [Fintype.card_sum, hs, hx]
  obtain ⟨M, A, ⟨F⟩, hp⟩ := L.place hw hs hx hb hh ha hv
  exact ⟨s, w, H, X, D, J, R, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, M, A, F, hs, hc, hb, ht, hk,
    by omega⟩

theorem Design.batches (a : Design k b e) : BatchDesign k b 0 e := by
  obtain ⟨s, w, H, X, W, J, R, _, _, _, _, _, _, _, P, L, hw, hx, hb, hh, ht, hk, he⟩ := a
  exact L.batches (by simpa using hw) hx hb hh (by simp) (by omega) ht
    (by simpa using hk) (by simpa using he)

theorem Component.batches {h x u j r p w : ℕ} (a : Component h x u j r p)
    (hw : u = w + ρ * b) (hb : b + x = 3 * w) (hh : 4 * h + 3 * x + 4 ≤ w)
    (ha : ρ = 0 ∨ 8 * (h + 2 * x + 1) < b) (hv : 3 * (h + 2 * x) + 4 * ρ + 5 ≤ b)
    (ht : 10 + ρ + 4 * (h + 2 * x) + j ≤ b)
    (hk : k + 2 * w + 2 * ρ = b ^ 2 + 2 * ρ * b + j + r)
    (he : 8 * b + 6 * ρ + p ≤ e + w + 3 * j) : BatchDesign k b ρ e := by
  obtain ⟨H, X, W, J, R, _, _, _, _, _, _, _, _, L, rfl, rfl, rfl, rfl, rfl, hp⟩ := a
  apply L.batches (s := w - Fintype.card X) hw _ _ _ _ _ _ hk
  all_goals first | omega | rwa [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]

end Symp.Checks.TripartiteLatin
