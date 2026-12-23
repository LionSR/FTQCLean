/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityPauliErase

/-!
# Record-controlled reserve routing

A second candidate may already be correlated with the first candidate and an
external reference. Deliver the first candidate on acceptance and the reserve
on rejection, retaining the unused candidate and the full comparison record.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

/-- Controlled permutation on the two cat registers for a fixed raw report. -/
def reserveRoute (S : Finset (Record K p)) (r : Record K p) :
    Equiv.Perm (Candidate I p × Candidate I p) :=
  if r ∈ S then Equiv.refl _ else Equiv.prodComm _ _

omit [Fintype I] [DecidableEq I] [DecidableEq K] [Fact p.Prime] in
theorem reserveRoute_involutive (S : Finset (Record K p)) (r : Record K p) :
    Function.Involutive (reserveRoute (I := I) p S r) := by
  intro a
  by_cases h : r ∈ S <;> simp [reserveRoute, h]

/-- Inverse routing on the delivered and retained labels. Swapping does not
discard the rejected candidate or redraw the comparison record. -/
noncomputable def reserveRawKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ)
    (d e : Candidate I p) (r : Record K p) (u : R) : ℂ :=
  if r ∈ S then compareRawKet p edges xs (freshPacketKet p (fun c v => ψ c e v)) d r u
  else compareRawKet p edges xs (freshPacketKet p (fun c v => ψ c d v)) e r u

/-- Evaluating an actual routed packet is a pullback along the controlled
permutation, with the same tape and reference. -/
theorem reserveRawKet_apply_route {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ)
    (a : Candidate I p × Candidate I p) (r : Record K p) (u : R) :
    reserveRawKet p edges xs S ψ (reserveRoute p S r a).1 (reserveRoute p S r a).2 r u =
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c a.2 w)) a.1 r u := by
  by_cases h : r ∈ S <;> simp [reserveRoute, reserveRawKet, h]

/-- Cross terms of two fault histories after routing and erasing only the
comparison record. The reserve/retained labels and reference remain live. -/
theorem sum_reserveRawKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, reserveRawKet p edges xs S ψ d e r u *
      star (reserveRawKet p edges zs S φ d' e' r v)) =
    let P := comparePauliFold p edges xs 1
    let Q := comparePauliFold p edges zs 1
    (if predictedTape p edges P d ∈ S ∧ predictedTape p edges P d = predictedTape p edges Q d'
      then predictedAmplitude p edges P (fun c w => ψ c e w) d u *
        star (predictedAmplitude p edges Q (fun c w => φ c e' w) d' v) else 0) +
    (if predictedTape p edges P e ∉ S ∧ predictedTape p edges P e = predictedTape p edges Q e'
      then predictedAmplitude p edges P (fun c w => ψ c d w) e u *
        star (predictedAmplitude p edges Q (fun c w => φ c d' w) e' v) else 0) := by
  let A := fun r : Record K p =>
    compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c e w)) d r u *
      star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c e' w)) d' r v)
  let B := fun r : Record K p =>
    compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c d w)) e r u *
      star (compareRawKet p edges zs (freshPacketKet p (fun c w => φ c d' w)) e' r v)
  have hsplit : (∑ r, reserveRawKet p edges xs S ψ d e r u *
      star (reserveRawKet p edges zs S φ d' e' r v)) =
      (∑ r ∈ S, A r) + (∑ r ∈ Finset.univ.filter (· ∉ S), B r) := by
    have hS : Finset.univ.filter (· ∈ S) = S := by ext r; simp
    have hA : (∑ r ∈ S, A r) = ∑ r, if r ∈ S then A r else 0 := by
      rw [← Finset.sum_filter, hS]
    rw [hA, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : r ∈ S <;> simp [h, reserveRawKet, A, B]
  rw [hsplit]
  unfold A B
  rw [sum_compareRawKet_cross_selected p edges xs zs ks hn hall hx hz,
    sum_compareRawKet_cross_selected p edges xs zs ks hn hall hx hz]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- A parsed decision is not a substitute for the raw record. Two histories
routed to the same output by the same decision still cannot interfere unless
their raw records agree. -/
theorem reserveRawKet_cross_zero_of_distinct {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (d e d' e' : Candidate I p) (u v : R)
    (hd : predictedTape p edges (comparePauliFold p edges xs 1) d ≠
      predictedTape p edges (comparePauliFold p edges zs 1) d')
    (he : predictedTape p edges (comparePauliFold p edges xs 1) e ≠
      predictedTape p edges (comparePauliFold p edges zs 1) e') :
    (∑ r, reserveRawKet p edges xs S ψ d e r u *
      star (reserveRawKet p edges zs S φ d' e' r v)) = 0 := by
  rw [sum_reserveRawKet_cross p edges xs zs ks hn hall hx hz]
  simp [hd, he]

end FTQCLean.AharonovBenOr.Cat.Equality
