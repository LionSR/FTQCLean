/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Hadamard.ThreeRoundStrip
open Finset ExRecStrip
open Steane713.Ancilla Steane713.Syndrome.Layout.ThreeRound

namespace StripRegression

/-- One physical fault in every EC boundary, including both endpoints. -/
private def everyEC {E G : Type*} (e : E) (n : ℕ) : Finset (ExRecStrip.Site E G n) :=
  (univ ×ˢ {e}).map Function.Embedding.inl

private theorem everyEC_inter {E G : Type*} [DecidableEq E] [Fintype E] [DecidableEq G]
    [Fintype G] (e : E) {n : ℕ} (i : Fin n) (cut : Bool) :
    (everyEC (G := G) e n ∩ region i cut).card = if cut then 1 else 2 := by
  let loc (k : Fin (n + 1)) : ExRecStrip.Site E G n := .inl (k, e)
  have eq : everyEC e n ∩ region i cut =
      insert (loc i.castSucc) (if cut then ∅ else {loc i.succ}) := by
    ext a
    rcases a with ⟨k, x⟩ | ⟨k, g⟩ <;> cases cut <;>
      simp [everyEC, loc, Fin.ext_iff, eq_comm] <;> tauto
  rw [eq]
  cases cut <;> simp [loc, Fin.ext_iff]

/-- For every length, the backward rule alternates when all the full rectangles
see two faults but their truncated prefixes see just one. The rightmost flag wins. -/
private theorem alternating {E G : Type*} [Finite E] [Finite G]
    (e : E) (n : ℕ) : bad (everyEC (G := G) e n) =
      univ.filter fun i : Fin n => (n - 1 - i.val) % 2 = 0 := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite G
  symm
  apply eq_bad_of_rule
  intro i
  rw [everyEC_inter]
  simp only [mem_filter, mem_univ, true_and, nextIn]
  split
  · rename_i h
    simp only [decide_eq_true_eq]
    split <;> omega
  · have := i.isLt
    simp
    omega

/-- Two distinct faults in each EC produce one contiguous run for every length.
Every truncated predecessor still has its own two leading faults. -/
private theorem contiguous {E G : Type*} [DecidableEq E] [Finite E] [DecidableEq G] [Finite G]
    {e f : E} (hne : e ≠ f) (n : ℕ) :
    bad (everyEC (G := G) e n ∪ everyEC f n) = univ := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite G
  symm
  apply eq_bad_of_rule
  intro i
  simp only [mem_univ, true_iff]
  let pair : Finset (ExRecStrip.Site E G n) := {.inl (i.castSucc, e), .inl (i.castSucc, f)}
  have inc : pair ⊆ (everyEC e n ∪ everyEC f n) ∩ region i (nextIn univ i) := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · simp [everyEC]
    · obtain rfl := mem_singleton.mp ha
      simp [everyEC]
  exact (show pair.card = 2 by simp [pair, hne]) ▸ card_le_card inc

/-- Exercise the classifier itself with actual scheduled Steane wait addresses. -/
private def a : Address := ⟨.first, .phase, .factoryWait 0 0⟩
private def b : Address := ⟨.last, .bit, .factoryWait 1 0⟩
private abbrev Physical := Steane713.Syndrome.Layout.ThreeRound.Hadamard.Strip.Site

example : bad (everyEC (G := Wire) a 0) = ∅ := by decide +kernel
example : bad (everyEC (G := Wire) a 1) = {0} := by decide +kernel
example : bad (everyEC (G := Wire) a 5) = {0, 2, 4} := by decide +kernel
example : bad (everyEC (G := Wire) a 6) = {1, 3, 5} := by decide +kernel
example : bad (everyEC (G := Wire) a 5 ∪ everyEC b 5) = univ := by decide +kernel

/- Two faults confined to an interior, first or final boundary. A single fault
at either endpoint leaves all flags clear. -/
example : bad ({.inl (2, a), .inl (2, b)} : Finset (Physical 5)) = {2} := by decide +kernel
example : bad ({.inl (0, a), .inl (0, b)} : Finset (Physical 5)) = {0} := by decide +kernel
example : bad ({.inl (5, a), .inl (5, b)} : Finset (Physical 5)) = {4} := by decide +kernel
example : bad ({.inl (0, a), .inl (5, b)} : Finset (Physical 5)) = ∅ := by decide +kernel

end StripRegression
