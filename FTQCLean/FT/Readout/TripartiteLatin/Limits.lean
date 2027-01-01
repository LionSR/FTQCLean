/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Unrestricted
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Rates
import FTQCLean.FT.Readout.TripartiteLatin.Budget

/-!
# Fourth-root coefficients with prescribed circuit resources

A deadline of `3⌊√k⌋+4` layers preserves the sharp lower envelope
of the all-length optimum. The same holds with a prescribed
length and just one control per spare site. The explicit upper
coefficient only bounds the limit superior.
-/

open Filter Real Asymptotics StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

namespace TripartiteLatin

variable {f : ℕ → ℕ}

/-- A price that admits every design up to a given number
of checks, and is bounded below by the unrestricted optimum. -/
def Admits (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ᶠ k in atTop, ∀ b e, Design k b e → 3 * b + 1 ≤ 3 * k.sqrt + d →
    premium k ≤ f k ∧ f k ≤ e

theorem tight_interval (h : Admits f 1) :
    ∀ᶠ k in atTop, premium k ≤ f k ∧ f k ≤ tight k := by
  filter_upwards [h, eventually_large] with k hh hk
  exact hh _ _ (Design.tight hk) le_rfl

theorem tight_order (h : Admits f 1) :
    (fun k => correction k (f k)) =Θ[atTop] (fun k => √√(k : ℝ)) := by
  apply correction_theta
  filter_upwards [tight_interval h, eventually_large] with k hh hk
  exact ⟨hh.1, hh.2.trans (improves hk).1.le⟩

theorem tight_limsup (h : Admits f 1) : limsup (scaled f) atTop ≤ 37 * √30 / 45 := by
  apply scaled_limsup ((tight_interval h).mono fun _ hx => hx.1)
  filter_upwards [tight_interval h, eventually_large] with k hh hk
  exact tight_correction hk hh.2

theorem economy_interval (h : Admits f 4) :
    ∀ᶠ k in atTop, premium k ≤ f k ∧ f k ≤ economy k := by
  filter_upwards [h, eventually_large] with k ht hk
  exact ht _ _ (Design.economy hk) (by have := width_bound k; omega)

theorem envelope (h : Admits f 4) :
    liminf (scaled f) atTop = √14 / 3 ∧ limsup (scaled f) atTop ≤ 29 * √6 / 18 := by
  have hh := economy_interval h
  have hl := hh.mono fun _ hx => hx.1
  constructor
  · apply scaled_liminf hl
    filter_upwards [Sharp.unbounded.eventually h, eventually_ge_atTop 1] with v hv hp
    exact (hv _ _ (Sharp.design hp) (by have := Sharp.width_le hp; omega)).2
  apply scaled_limsup hl
  filter_upwards [hh, eventually_large] with k hu hk
  exact economy_correction hk hu.2

/-- Even with generous caps the fluctuation forced by the
position of the payload between squares cannot disappear. -/
theorem Admits.oscillation (h : Admits f 4) :
    liminf (scaled f) atTop = √14 / 3 ∧ √98 / 6 ≤ limsup (scaled f) atTop ∧
      limsup (scaled f) atTop ≤ 29 * √6 / 18 := by
  obtain ⟨hl, hu⟩ := envelope h
  have hh := economy_interval h
  exact ⟨hl, position_limsup (hh.mono fun _ => And.left) (hh.mono fun _ => And.right), hu⟩

theorem Admits.no_limit (h : Admits f 4) (x : ℝ) : ¬ Tendsto (scaled f) atTop (nhds x) := by
  intro ht
  obtain ⟨hl, hu, _⟩ := h.oscillation
  rw [ht.liminf_eq] at hl
  rw [ht.limsup_eq, hl] at hu
  exact coefficients_differ.not_ge hu

end TripartiteLatin

open TripartiteLatin

variable {n A T : ℕ → ℕ} {d : ℕ}

theorem admits_free (ht : ∀ᶠ k in atTop, 3 * Nat.sqrt k + d ≤ T k) :
    Admits (fun k => freeExcess k (T k)) d := by
  filter_upwards [ht] with k hk b e p hb
  exact freeExcess_tripartite p (hb.trans hk)

theorem admits_deadline
    (h : ∀ᶠ k in atTop, k + (3 * Nat.sqrt k + d) ≤ n k ∧ n k - k ≤ A k ∧
      3 * k.sqrt + d ≤ T k) :
    Admits (fun k => deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)) d := by
  filter_upwards [h] with k ⟨hn, ha, ht⟩ b e p hb
  obtain ⟨hl, hg, hu, _⟩ := tripartite_prices p (by omega : k + (3 * b + 1) ≤ n k)
    ha (hb.trans ht)
  omega

/-- Tight space, control and time budgets still give a
positive fourth-root correction to the leading price. -/
theorem deadlineGates_tight
    (h : ∀ᶠ k in atTop, k + (3 * Nat.sqrt k + 1) ≤ n k ∧ n k - k ≤ A k ∧
      3 * k.sqrt + 1 ≤ T k) :
    (fun k => correction k (deadlineGates (n k) k (A k) (T k) - (n k + 2 * k))) =Θ[atTop]
      (fun k => √√(k : ℝ)) :=
  tight_order (admits_deadline h)

theorem freeExcess_envelope (h : ∀ᶠ k in atTop, 3 * Nat.sqrt k + 4 ≤ T k) :
    let f := fun k => freeExcess k (T k)
    liminf (scaled f) atTop = √14 / 3 ∧ limsup (scaled f) atTop ≤ 29 * √6 / 18 :=
  envelope (admits_free h)

theorem deadlineGates_envelope
    (h : ∀ᶠ k in atTop, k + (3 * Nat.sqrt k + 4) ≤ n k ∧ n k - k ≤ A k ∧
      3 * k.sqrt + 4 ≤ T k) :
    let f := fun k => deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)
    liminf (scaled f) atTop = √14 / 3 ∧ limsup (scaled f) atTop ≤ 29 * √6 / 18 :=
  envelope (admits_deadline h)

end PauliReadout
