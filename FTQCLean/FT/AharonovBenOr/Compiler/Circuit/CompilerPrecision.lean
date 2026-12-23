/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerLibrary
import FTQCLean.FT.AharonovBenOr.Network.Basis.Canonical
import FTQCLean.FT.AharonovBenOr.Network.Implementation.SourcePrecision

/-!
# Source substitution for all repeated classical input labels

A single application of the norm bound commutes with all basis
preparations. The source size determines the local tolerance.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open SupportedChannel

namespace Entrance

def tolerance (v : ℕ) (ε : ℝ) := min (sourceTolerance v ε) 1

theorem tolerance_pos (v : ℕ) (h : 0 < ε) : 0 < tolerance v ε :=
  lt_min (sourceTolerance_pos _ h) zero_lt_one

theorem tolerance_one (v : ℕ) (ε : ℝ) : tolerance v ε ≤ 1 := min_le_right _ _

theorem tolerance_error (v : ℕ) (h : 0 < ε) : (v : ℝ) * tolerance v ε ≤ ε :=
  (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)).trans
    (total_tolerance _ h)

theorem source_error {I : Type} (u : Net K J A B) (v : Net G I A B)
    (h : Diamond (v.ideal.map - u.ideal.map) ε) (hp : 0 ≤ ε)
    (x : Wire A Q) [Fintype O] [DecidableEq O] (g : Wire B Q → O) :
    statDist (expected v x g) (expected u x g) ≤ ε / 2 := by
  have he : Diamond ((v.ideal.comp (prepare x)).map -
      (u.ideal.comp (prepare x)).map) ε := by
    have ha : (v.ideal.comp (prepare x)).map = v.ideal.map.comp (prepare x).map :=
      LinearMap.ext (KrausFamily.map_comp _ _)
    have hb : (u.ideal.comp (prepare x)).map = u.ideal.map.comp (prepare x).map :=
      LinearMap.ext (KrausFamily.map_comp _ _)
    rw [ha, hb, ← LinearMap.sub_comp]
    simpa only [mul_one] using h.comp (Diamond.tp (prepare_tp x)) hp
  have ht := measured_error he g
  rw [KrausFamily.map_comp, KrausFamily.map_comp, one_div, inv_mul_eq_div] at ht
  exact ht

open Program Script

def period (w d v : ℕ) (ε : ℝ) := budget w d (tolerance v ε)
def factor (w d v : ℕ) (ε : ℝ) := slots w (period w d v ε)

structure Translation (u : Net K J A B) {I : Type} [Fintype I]
    (v : Net G I A B) (w d : ℕ) (ε : ℝ) : Prop where
  numbered : v.Numbered
  timed : v.Timed
  time : v.ticks = u.ticks * period w d u.events.length ε
  size : v.events.length ≤ u.events.length * factor w d u.events.length ε
  space : v.space ≤ u.space * w
  close : Diamond (v.ideal.map - u.ideal.map) ε

theorem translate (hl : Library K G w d) (u : Net K J A B)
    (ht : u.Timed) (hp : 0 < ε) :
    ∃ (I : Ports) (v : Net G I A B), Translation u v w d ε := by
  have h₀ := tolerance_pos u.events.length hp
  obtain ⟨L, hf, ha⟩ := hl _ h₀ (tolerance_one _ _)
  let y := canonical u
  have hn := canonical_numbered u
  obtain ⟨hv, ht', he, hs, hc⟩ := hf.compile y hn.once ((canonical_timed u).mpr ht)
  refine ⟨Ports.of (L.expand y).Live, L.compile y, hv, ht', ?_, ?_, ?_, ?_⟩
  · rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rwa [show y = canonical u from rfl, canonical_length] at hc
  · rwa [show y = canonical u from rfl, canonical_space] at hs
  have he' := hf.translate ha h₀.le y
  rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at he'
  rw [← Net.packed_ideal (L.expand (canonical u))] at he'
  exact he'.mono (tolerance_error _ hp)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
