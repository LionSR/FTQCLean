/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Lipschitz
import FTQCLean.FT.AharonovBenOr.Network.Response.ReadVariation
import FTQCLean.FT.AharonovBenOr.Network.Response.SparseResponse

/-!
# Local implementation error and Claim 9

Telescoping charges each gate exactly once. The bound applies to
rectangular channels, including fresh ancillas and gates with no
outputs, and does not assume an inverse.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel SignedClock
open scoped ComplexOrder

variable {q μ : ℝ} {d : Hardware G J}

theorem Net.full_error (u : Net G J A B) (hd : d.Close q) (hq : 0 ≤ q) :
    Diamond ((u.run (fun _ => true) d).map - u.ideal.map) (u.events.length * q) := by
  induction u with
  | gate j g =>
    rw [events, List.length_singleton, Nat.cast_one, one_mul]
    exact hd j g
  | thenDo u v h g =>
    rw [events, List.length_append, Nat.cast_add, add_mul]
    exact h.serial u.ideal_tp (v.run_tp _ _) g (by positivity)
  | both u v h g =>
    rw [events, List.length_append, Nat.cast_add, add_mul]
    exact h.parallel u.ideal_tp (v.run_tp _ _) g (by positivity) (by positivity)
  | wires u i o h => exact h.ports i o (by positivity)

theorem Net.claim_nine (u : Net G J A B) (L : Device Q A B)
    (hd : d.Close q) (hq : 0 ≤ q) (h : Diamond (u.ideal.map - L.map) μ) :
    Diamond ((u.run (fun _ => true) d).map - L.map) (u.events.length * q + μ) :=
  (u.full_error hd hq).triangle h

theorem measured_error [Fintype O] [DecidableEq O] {L R : Device Q start B}
    (h : Diamond (L.map - R.map) q) (f : Wire B Q → O) :
    statDist (born f (L.map 1)) (born f (R.map 1)) ≤ (1 / 2) * q := by
  change (1 / 2 : ℝ) * (variation O).size (born f (L.map 1) - born f (R.map 1)) ≤ _
  rw [← read_sub]
  have he := h.plain 1
  rw [rectangularTraceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one,
    closed_identity, Complex.one_re, mul_one, LinearMap.sub_apply] at he
  exact mul_le_mul_of_nonneg_left ((read_variation _ _).trans he) (by norm_num)

end

end FTQCLean.AharonovBenOr.LevelReduction
