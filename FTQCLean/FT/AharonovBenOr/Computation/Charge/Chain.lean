/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Transfer

/-!
# Nested local contractions on the actual finite address types
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] [Fintype J] {H : Finset J} {K : Finset (J × Fin m)}
    {z : J → Rule J m w}

theorem Gain.zero (hg : Gain z H K) : select z ∅ = ∅ := by
  have hh := hg ∅
  have hs := size_mass H (select z ∅)
  have he : mass K ∅ = 0 := by simp [mass]
  exact card_eq_zero.mp (by omega)

structure Chain (m w r : ℕ) (H : Finset J) where
  project : Finset (J × Address m r) → Finset J
  zero : project ∅ = ∅
  bound : ∀ {N : Type} [AddCommGroup N] (g : Gauge N)
    (W : Finset (J × Address m r) → N) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 4 ^ (w * m) * δ ^ 1 ≤ 1 →
    SignedClock.Bounded g W 1 (δ ^ 2) →
    Weighted g (SignedClock.push project W) H (rate (w * m) 1 δ r)

def leaf (m w : ℕ) (H : Finset J) : Chain m w 0 H where
  project := pull (fun j => some (j, ()))
  zero := by ext; simp [mem_pull]
  bound := by
    intro N _ g W δ hδ h₁ _ hb
    have hm : ReuseLE (fun j : J => some ((j, ()) : J × Address m 0)) 1 := by
      exact reuseLE_one _ fun _ _ _ hx hy => congrArg Prod.fst (Option.some.inj (hx.trans hy.symm))
    apply weigh _ _ hδ h₁
    exact SignedClock.Bounded.pull _ hm zero_le_one (sq_nonneg δ)
      (pow_le_one₀ hδ h₁) (by rwa [pow_one])

def join (hg : Gain z H K) (c : Chain m w r K) : Chain m w (r + 1) H where
  project F := select z (c.project (pull (SignedClock.regroup J m r) F))
  zero := by
    have he : pull (SignedClock.regroup J m r) ∅ = ∅ := by ext; simp [mem_pull]
    rw [he, c.zero, hg.zero]
  bound := by
    intro N _ g W δ hδ h₁ hw hb
    have ht := SignedClock.Bounded.pull (SignedClock.regroup J m r) (regroup_reuse J m r)
      (b := 1) zero_le_one (sq_nonneg δ) (pow_le_one₀ hδ h₁) (W := W) (g := g)
      (by rwa [pow_one])
    have hc := c.bound g _ δ hδ h₁ hw ht
    have hs := rate_bounds hδ h₁ hw r
    have hp := hc.push hg hs.1 hs.2
    rw [push_comp, push_comp] at hp
    rw [rate, Function.iterate_succ_apply']
    exact hp

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
