/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityReserve

/-!
# Post-routing Pauli faults on the two cat ports

The classical report is read before the controlled exchange. A Pauli on its
quantum outputs does not change that report, but it changes the two labels
used to test record agreement and can change the relative phase.
-/

open Matrix ManyBody QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable (p : ℕ) [Fact p.Prime]

def portSource (P : Error I I p) (a : Candidate I p) (s : I → I ⊕ I) :
    Candidate I p :=
  fun i => a i - P.x (s i)

/-- Raw leaf after applying an actual Weyl matrix to the delivered and unused
cat ports at a fixed classical outcome; no action on the external reference. -/
noncomputable def reservePauliKet {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ) (P : Error I I p)
    (d e : Candidate I p) (r : Record K p) (u : R) : ℂ :=
  (P.toMatrix *ᵥ fun a => reserveRawKet p edges xs S ψ
    (fun i => a (.inl i)) (fun i => a (.inr i)) r u) (pack p d e)

/-- Pull the output labels back through the fault, evaluating its phase at
the pre-translation labels. Acceptance still uses the original tape. -/
theorem reservePauliKet_eq {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ) (P : Error I I p)
    (d e : Candidate I p) (r : Record K p) (u : R) :
    reservePauliKet p edges xs S ψ P d e r u =
    readPhase p P (pack p d e - P.x) *
      reserveRawKet p edges xs S ψ (portSource p P d Sum.inl)
        (portSource p P e Sum.inr) r u := by
  have h (a : Packet I I p) : pack p d e = a + P.x ↔ a = pack p d e - P.x :=
    ⟨fun q => eq_sub_iff_add_eq.mpr q.symm, fun q => (eq_sub_iff_add_eq.mp q).symm⟩
  simp only [reservePauliKet, Matrix.mulVec, dotProduct, QuditPauli.toMatrix_apply, readPhase,
    ite_mul, zero_mul, h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

/-- On rejection the outgoing unused-port shift affects the tested candidate;
the delivered-port shift affects only the reserve input label. -/
theorem reservePauliKet_rejected {R : Type} (edges : Addresses I K)
    (xs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ : Candidate I p → Candidate I p → R → ℂ) (P : Error I I p)
    (d e : Candidate I p) (r : Record K p) (u : R) (hr : r ∉ S) :
    reservePauliKet p edges xs S ψ P d e r u =
    readPhase p P (pack p d e - P.x) *
      compareRawKet p edges xs (freshPacketKet p (fun c w => ψ c (portSource p P d Sum.inl) w))
        (portSource p P e Sum.inr) r u := by
  rw [reservePauliKet_eq]
  simp [reserveRawKet, hr]

/-- Pullback commutes with the final sum over the actual raw report. The two
physical histories may have different outgoing Weyl errors and preimages. -/
theorem sum_reservePauliKet_cross {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (S : Finset (Record K p))
    (ψ φ : Candidate I p → Candidate I p → R → ℂ) (P Q : Error I I p)
    (d e d' e' : Candidate I p) (u v : R) :
    (∑ r, reservePauliKet p edges xs S ψ P d e r u *
      star (reservePauliKet p edges zs S φ Q d' e' r v)) =
    (readPhase p P (pack p d e - P.x) * star (readPhase p Q (pack p d' e' - Q.x))) *
      ∑ r, reserveRawKet p edges xs S ψ (portSource p P d Sum.inl)
        (portSource p P e Sum.inr) r u *
        star (reserveRawKet p edges zs S φ (portSource p Q d' Sum.inl)
          (portSource p Q e' Sum.inr) r v) := by
  simp only [reservePauliKet_eq, Finset.mul_sum, star_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- Even after distinct quantum output faults, unmatched original reports
kill a cross term. Both possible inverse routes must be checked. -/
theorem sum_reservePauliKet_cross_zero_of_distinct {R : Type} (edges : Addresses I K)
    (xs zs : List (ComparePauli I K p)) (ks : List K) (hn : ks.Nodup)
    (hall : ∀ k, k ∈ ks)
    (hx : xs.map Prod.fst = comparisonSteps ks) (hz : zs.map Prod.fst = comparisonSteps ks)
    (S : Finset (Record K p)) (ψ φ : Candidate I p → Candidate I p → R → ℂ)
    (P Q : Error I I p) (d e d' e' : Candidate I p) (u v : R)
    (hd : predictedTape p edges (comparePauliFold p edges xs 1) (portSource p P d Sum.inl) ≠
      predictedTape p edges (comparePauliFold p edges zs 1) (portSource p Q d' Sum.inl))
    (he : predictedTape p edges (comparePauliFold p edges xs 1) (portSource p P e Sum.inr) ≠
      predictedTape p edges (comparePauliFold p edges zs 1) (portSource p Q e' Sum.inr)) :
    (∑ r, reservePauliKet p edges xs S ψ P d e r u *
      star (reservePauliKet p edges zs S φ Q d' e' r v)) = 0 := by
  rw [sum_reservePauliKet_cross,
    reserveRawKet_cross_zero_of_distinct p edges xs zs ks hn hall hx hz _ _ _ _ _ _ _ _ _ hd he,
    mul_zero]

end FTQCLean.AharonovBenOr.Cat.Equality
