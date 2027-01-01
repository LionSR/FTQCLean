/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Code
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Split
import FTQCLean.Stabilizer.CheckCost.LatinSquare.PayloadPremium

/-!
# A family of designs with a sharp fourth-root coefficient

The three parts of a single extra panel have sizes `6v, 6v, 4v+1`.
Its `12v` odd-degree vertices save `2v` units of work. The
remaining `14v` give the limiting fourth-root coefficient
`14 / √126 = √14 / 3`. The certificates reserve space for
a zero-copy clock as well.
-/

open StabCode

namespace Symp.Checks.TripartiteLatin

/-- A realizable layout for `k` logical qubits and premium
at most `e` on a square of width `b`. The last size condition
reserves ticks for the additional panels. -/
def Design (k b e : ℕ) : Prop :=
  ∃ (s w : ℕ) (H X W J R : Type) (_ : Fintype H) (_ : Fintype X) (_ : Fintype W) (_ : Fintype J)
    (_ : Fintype R) (_ : DecidableEq H) (_ : DecidableEq X) (P : Pairs H X W) (L : Layout P J R),
    Fintype.card W = w ∧ s + Fintype.card X = w ∧ 2 * w + s = b ∧
    4 * Fintype.card H + 2 * Fintype.card X + 4 ≤ s ∧
    10 + 4 * Fintype.card (Hub H X) + Fintype.card J ≤ b ∧
    k + 2 * w = b ^ 2 + Fintype.card J + Fintype.card R ∧
    8 * b + L.price ≤ e + w + 3 * Fintype.card J

/-- The same length can be used even when no padding is allowed. -/
theorem Design.work {k b e : ℕ} (p : Design k b e) :
    Work (k + (3 * b + 1)) k 3 (k + (3 * b + 1) + 2 * k + e) := by
  obtain ⟨s, w, H, X, W, J, R, _, _, _, _, _, _, _, P, L, hw, hx, hb, hh, _, hk, he⟩ := p
  have h := L.work hw hx hb hh
  have := Nat.le_self_pow (by decide : 2 ≠ 0) b
  rw [show b ^ 2 + 4 * w + 3 * s + 1 + Fintype.card J + Fintype.card R =
    k + (3 * b + 1) by omega] at h
  exact h.mono (by omega) (by omega)

theorem Design.fits {k b e : ℕ} (p : Design k b e) : Work.Fits k (3 * b + 1) e :=
  ⟨_, le_rfl, p.work⟩

namespace Sharp

/-- Board width, including the extra-diagonal positions. -/
def width (v : ℕ) := 126 * v ^ 2 + 12 * v

/-- Payload for a single tripartite panel. -/
def logical (v : ℕ) := width v ^ 2 - 2 * (42 * v ^ 2 + 6 * v) + 1

/-- Premium for the full readout. -/
def cost (v : ℕ) := 23 * width v / 3 + 14 * v - 2

variable {v : ℕ}

theorem logical_eq (v : ℕ) :
    logical v + 2 * (42 * v ^ 2 + 6 * v) = width v ^ 2 + 1 := by
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (width v)
  unfold logical
  unfold width at *
  omega

theorem cost_eq (hv : 1 ≤ v) : 3 * cost v + 6 = 23 * width v + 42 * v := by
  unfold cost width
  omega

/-- **Single-panel design.** The saving from odd vertices
is linear in `v`, the fourth root of the payload. -/
theorem design (hv : 1 ≤ v) : Design (logical v) (width v) (cost v) := by
  let l := 3 * v
  let a := 2 * v
  have hl : 2 ≤ l := by unfold l; omega
  refine ⟨42 * v ^ 2, 42 * v ^ 2 + 6 * v, Split.Odd a, Split.Even l, Split.ListSide l a,
    Unit, Empty, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, _, Split.layout hl a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Split.count]
    unfold l a
    ring
  · simp [Split.Even, l]
    omega
  · unfold width
    omega
  · simp only [Split.Odd, Split.Even, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, l, a]
    nlinarith
  · simp only [Hub, Split.Odd, Split.Even, Fintype.card_option, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, l, a, width]
    nlinarith
  · simpa using logical_eq v
  rw [Split.price, Fintype.card_unit]
  have := cost_eq hv
  unfold l a width at *
  omega

theorem premium (hv : 1 ≤ v) : Work.premium (logical v) ≤ cost v :=
  (design hv).fits.premium_le

end Sharp

end Symp.Checks.TripartiteLatin
