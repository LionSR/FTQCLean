/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Changes
import FTQCLean.FT.AharonovBenOr.Network.Channel.Stable

/-!
# A product bound for the mixed circuit

Select physical gates to replace by differences. Every other
location is an ideal or an actual trace-preserving channel.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock

variable [DecidableEq J] {q : ℝ}

/-- General local noise in (2.3)--(2.4), measured after each gate. -/
def PostGate.Within (d : PostGate G J) (q : ℝ) : Prop :=
  ∀ i g, Diamond ((d.noise i g).map - LinearMap.id) q

omit [DecidableEq J] in
theorem PostGate.Within.change {d : PostGate G J} (h : d.Within q) (hq : 0 ≤ q)
    (j : J) (g : G.Symbol) :
    Diamond ((d.after.replace j g).map - (G.gate g).map) q := by
  have he : (d.after.replace j g).map - (G.gate g).map =
      ((d.noise j g).map - LinearMap.id).comp (G.gate g).map := by
    apply LinearMap.ext
    intro M
    simp only [after, LinearMap.sub_apply, KrausFamily.map_comp, LinearMap.comp_apply,
      LinearMap.id_apply]
  rw [he]
  simpa only [mul_one] using (h j g).comp (Diamond.tp (G.complete g)) hq

/-- Effective noise of a compiled location, also for non-square gates. -/
def Hardware.Close (d : Hardware G J) (q : ℝ) : Prop :=
  ∀ i g, Diamond ((d.replace i g).map - (G.gate g).map) q

omit [DecidableEq J] in
theorem PostGate.Within.close {d : PostGate G J} (h : d.Within q) (hq : 0 ≤ q) :
    d.after.Close q := h.change hq

theorem Net.local_bound {d : Hardware G J} (h : d.Close q) (hq : 0 ≤ q) (x : J → Mode)
    (F : Finset J) (u : Net G J A B) :
    Diamond (u.evaluate (changes d x F)) (q ^ (u.events.filter (· ∈ F)).length) := by
  induction u with
  | gate j g =>
    by_cases hj : j ∈ F
    · simpa [evaluate, events, changes, hj] using h j g
    · by_cases ha : enabled x j = true
      · simpa [evaluate, events, changes, hj, switches, ha] using Diamond.tp (d.complete j g)
      simpa [evaluate, events, changes, hj, switches, ha] using Diamond.tp (G.complete g)
  | thenDo u v ih jh =>
    rw [events, List.filter_append, List.length_append, pow_add, mul_comm, evaluate]
    exact jh.comp ih (pow_nonneg hq _)
  | both u v ih jh =>
    rw [events, List.filter_append, List.length_append, pow_add, evaluate]
    exact ih.both jh (pow_nonneg hq _) (pow_nonneg hq _)
  | wires u i o ih =>
    exact ih.realign_wires o i (pow_nonneg hq _)

theorem Net.paid_bound {d : Hardware G J} (h : d.Close q) (hq : 0 ≤ q) (x : J → Mode)
    (F : Finset J) (u : Net G J A B) (hu : u.events.Nodup) (ho : ∀ i ∈ F, i ∈ u.events) :
    Diamond (u.evaluate (changes d x F)) (q ^ F.card) := by
  have he : (u.events.filter (· ∈ F)).toFinset = F := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp (ho i)
  have hh := local_bound h hq x F u
  rwa [← List.toFinset_card_of_nodup (hu.filter _), he] at hh

end

end FTQCLean.AharonovBenOr.LevelReduction
