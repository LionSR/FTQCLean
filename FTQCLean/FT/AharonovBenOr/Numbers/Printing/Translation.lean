/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Precision
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Variation

/-!
# One Turing machine prints the numbered translation of an arbitrary timed input
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Entrance

def duration (w d k v : ℕ) := clock w d (bitCount k v)

structure Simulation (u : Net G J A B) [Fintype I] (v : Net H I A B) (w d k : ℕ) : Prop where
  numbered : v.Numbered
  timed : v.Timed
  time : v.ticks = u.ticks * duration w d k u.events.length
  size : v.events.length ≤ u.events.length * Script.slots w (duration w d k u.events.length)
  space : v.space ≤ u.space * w
  close : Diamond (v.ideal.map - u.ideal.map) (FinitePrecision.radius k)

theorem Simulation.distribution [Fintype I] {u : Net G J A B} {v : Net H I A B}
    {k : ℕ} (h : Simulation u v w d k) (x : Wire A Q)
    {O : Type} [Fintype O] [DecidableEq O] (f : Wire B Q → O) :
    variation (expected v x f) (expected u x f) ≤ FinitePrecision.radius k :=
  variation_le (source_error u v h.close (radius_pos _).le x f)

namespace Bank

variable (R : Bank G H w d)

def translate (p : ℕ × List (Token G.Symbol)) : List (Token H.Symbol) :=
  substitute R.body (bitCount p.1 (count p.2)) p.2

theorem fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast (job (symbol e)) (file b) R.translate :=
  (substitute_fast (R.body_fast e b)).comp (bits_fast _) Fast.snd

theorem printed_simulation (u : Net G J A B) (ht : u.Timed) (k : ℕ) :
    ∃ (I : Ports) (v : Net H I A B), Simulation u v w d k ∧
      R.translate (k, encode u) = encode v := by
  let i := bitCount k u.events.length
  let L := R.impl i
  let y := canonical u
  have hf := R.fits i
  obtain ⟨hv, ht', he, hs, hc⟩ :=
    hf.compile y (canonical_numbered u).once ((canonical_timed u).mpr ht)
  refine ⟨Ports.of (L.expand y).Live, L.compile y,
    ⟨hv, ht', ?_, ?_, ?_, ?_⟩, ?_⟩
  · rwa [show y = canonical u from rfl, canonical_ticks] at he
  · rwa [show y = canonical u from rfl, canonical_length] at hc
  · rwa [show y = canonical u from rfl, canonical_space] at hs
  · have h := hf.translate (R.close i) (radius_pos _).le y
    rw [show y = canonical u from rfl, canonical_ideal, canonical_length] at h
    rw [← Net.packed_ideal (L.expand (canonical u))] at h
    exact h.mono (count_bound k _)
  have hy : encode y = encode u := by
    rw [← encode_forget, canonical_forget, encode_forget]
  rw [translate, count_encode, ← hy, R.expand]
  exact (encode_index (L.expand y) (L.expand y).enumerate).symm

end Bank

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
