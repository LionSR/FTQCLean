/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.VerifiedCatPost
import FTQCLean.FT.HilbertCatPreparation

/-!
# The verified cat state under gate-level faults, as a postselected preparation

`FTQCLean.FT.HilbertCatPreparation` builds the verification of a cat state (an encoder followed
by `t` rounds of the parity checks of Gottesman's Figure 12.4 on the consecutive pairs, each
check postselected on the record `0`) as a Hilbert-space circuit with locations, and proves
eq. (12.6) under arbitrary faults: with `s ≤ t` faulty locations, each carrying an arbitrary
operator on its qubits, the accepted state lies in the `s`-error space of the cat stabilizer
(`PauliFrame.CatPrepCircuit.verifiedCat_hilbert_mem_errorSpace`).

This file packages the circuit as a postselected preparation gadget
(`PauliFrame.CatPrepCircuit.verifiedCatGadget`). With `s` faults its Kraus families are indexed by
an arbitrary finite type `R` (for CP faults at the locations: a Kraus operator per location) and
are the accepted outputs of the circuit for fault operators on one fault path of `s` locations,
the same path for every member of the family. Every Kraus operator of the gadget is the accepted
branch (records `0` at every check): the rejected branches are not members of the family, so the
total weight `∑_c ‖W_c|1⟩‖²` of a family is the probability of acceptance and every member is
accepted. The gadget is a `t`-fault-tolerant postselected preparation of the cat state for the
register of every frame of the cat stabilizer
(`PauliFrame.CatPrepCircuit.verifiedCat_isFTPrepPost`), since condition (2) of
`FT.IsFTPrepPost` follows from condition (1) for a stabilizer state
(`FT.isFTPrepPost_of_numLogical_eq_zero`). With the ideal encoder followed by a fault location
on each qubit no hypothesis remains
(`PauliFrame.CatPrepCircuit.verifiedCat_ideal_isFTPrepPost`).

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (verification of the cat state)
and §2.3 (preparation with verification and postselection); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Corollary 10.2 and
Section 12.1.3 (Figures 12.3 and 12.4, eq. (12.6)).

## Main definitions

* `PauliFrame.CatPrepCircuit.verifiedCatGadget`: the accepted branch of the verified cat circuit
  as a postselected preparation gadget.

## Main statements

* `PauliFrame.CatPrepCircuit.verifiedCat_isFTPrepPost`: the verified cat state under gate-level
  faults is a `t`-fault-tolerant postselected preparation.
* `PauliFrame.CatPrepCircuit.verifiedCat_ideal_isFTPrepPost`: the same with the ideal encoder,
  with no hypothesis.
-/

open Finset Matrix

namespace PauliFrame

namespace CatPrepCircuit

open ECCircuit MeasCircuit CatMeasCircuit

variable {n : ℕ}

/-- **The verified cat state as a postselected preparation gadget** (Trivedi, NAT3045 (2026),
Part 3, §2.2 and §2.3; Gottesman, Section 12.1.3). With `s` faults, the Kraus families indexed by
`R` whose members are the accepted outputs (record `0` at every check) of the encoder `Pe`
followed by `t` rounds of the parity checks of Figure 12.4 on the consecutive pairs, for fault
operators on a fault path of `s` locations (`Ψe` in the encoder, `Φ i j` in the `j`-th check of
round `i`) that is the same for every member. -/
def verifiedCatGadget {Le : Type*} (Pe : LocGadget (Fin (n + 1)) Le ((Fin (n + 1) → F2) → ℂ))
    (t : ℕ) (R : Type*) : FT.Gadget ℕ Unit (Fin (n + 1) → F2) R :=
  fun s => {W | ∃ (Ψe : Finset Le) (Φ : ℕ → ℕ → Finset ParLoc),
    Ψe.card + ∑ i ∈ range t, ∑ j ∈ range n, (Φ i j).card = s ∧
    ∀ c : R, ∃ (Ne : Le → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ)
      (N : ℕ → ℕ → ParLoc → Matrix (Fin (n + 1) ⊕ Unit → F2) (Fin (n + 1) ⊕ Unit → F2) ℂ),
      Pe.IsFaultFamily Ψe Ne ∧
      (∀ i j, (parityCircuit (chainLo n j) (chainHi n j) 0).IsFaultFamily (Φ i j) (N i j)) ∧
      W c = Matrix.of fun x (_ : Unit) =>
        allApply n (fun i j => (parityCircuit (chainLo n j) (chainHi n j) 0).eval (N i j))
          (Pe.eval Ne) t x}

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]

/-- **The verified cat state under gate-level faults is a fault-tolerant postselected
preparation** (Trivedi, NAT3045 (2026), Part 3, §2.2, cases (1)–(3), and §2.3; Gottesman,
Section 12.1.3, eq. (12.6), with Corollary 10.2 for arbitrary faults). Let the encoder `Pe` of
the `(n + 1)`-qubit cat state have Pauli branches realizing a frame encoder `E` that is exact
when fault-free. Then the verification by `t` rounds of parity checks of the consecutive pairs,
postselected on even parity, is a `t`-fault-tolerant postselected preparation of the cat state for
the register of every frame of the cat stabilizer, for Kraus families indexed by any finite `R`
(for instance CP faults, a Kraus operator at every location). -/
theorem verifiedCat_isFTPrepPost {Le Φe : Type*} [Finite Le] {E : PrepGadget (Fin (n + 1)) Φe}
    (Pe : LocGadget (Fin (n + 1)) Le ((Fin (n + 1) → F2) → ℂ))
    (hPe : ∀ (Ψ : Finset Le) (Pf : Le → Pauli (Fin (n + 1))), Pe.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (catVec (Fin (n + 1))) (Pe.pauliBranch Pf))
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ catHat (Fin (n + 1))) {φ0 : Φe}
    (h00 : E.faults φ0 = 0) (h0 : E.out φ0 = 0) (t : ℕ) (R : Type*) [Fintype R]
    (F : (Gadget.catStab (n + 1)).Frame lam κ) (z : F.toLogicalFrame.ZeroState) :
    FT.IsFTPrepPost t (F.codeReg z) (Pi.single 0 1) (verifiedCatGadget Pe t R) (fun _ => True) := by
  refine FT.isFTPrepPost_of_numLogical_eq_zero F z (Gadget.numLogical_catStab (n + 1)) ?_
  rintro s hs W ⟨Ψe, Φ, hcard, hW⟩ c -
  obtain ⟨Ne, N, hNe, hN, hc⟩ := hW c
  have hcol : W c *ᵥ (fun _ => 1) =
      allApply n (fun i j => (parityCircuit (chainLo n j) (chainHi n j) 0).eval (N i j))
        (Pe.eval Ne) t := by
    rw [hc]
    funext x
    simp [mulVec, dotProduct]
  rw [hcol, ← hcard]
  exact verifiedCat_hilbert_mem_errorSpace Pe hPe hE h00 h0 t Ψe Ne hNe Φ N hN (hcard ▸ hs)

/-- **The verified cat state with the ideal encoder, under gate-level faults, with no remaining
hypothesis** (Trivedi, NAT3045 (2026), Part 3, §2.2 and §2.3; Gottesman, Section 12.1.3): the
ideal preparation of the cat state followed by a fault location on each qubit, then `t` rounds
of the parity checks of Figure 12.4, postselected on even parity, is a `t`-fault-tolerant
postselected preparation for the register of every frame of the cat stabilizer. -/
theorem verifiedCat_ideal_isFTPrepPost (t : ℕ) (R : Type*) [Fintype R]
    (F : (Gadget.catStab (n + 1)).Frame lam κ) (z : F.toLogicalFrame.ZeroState) :
    FT.IsFTPrepPost t (F.codeReg z) (Pi.single 0 1)
      (verifiedCatGadget (idealPrep (catVec (Fin (n + 1)))) t R) (fun _ => True) :=
  verifiedCat_isFTPrepPost (n := n) (E := PrepGadget.idealWithError (Fin (n + 1))) _
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf)
    (fun φ hφ => by
      change φ ∈ catHat (Fin (n + 1))
      rw [Symp.weight_eq_zero.1 (show Symp.weight φ = 0 from hφ)]
      exact Submodule.zero_mem _)
    (φ0 := 0) (show Symp.weight (0 : Symp (Fin (n + 1)) F2) = 0 from Symp.weight_zero) rfl t R F z

end CatPrepCircuit

end PauliFrame
