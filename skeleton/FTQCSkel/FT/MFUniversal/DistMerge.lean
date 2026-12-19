/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.DistSlot

/-!
# Segments of locations as single locations, the ancillas in the environment (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Section 13.5: a circuit without measurement that
prepares a magic state, or injects one, is seen from outside as one location, its ancilla
wires being part of the environment of the wire it serves.

Let every location `j` of a channel circuit `C` on the wires `W` be replaced by a segment of
`K` locations of a circuit with classical wires on `W × A`, where `(w, a₀)` is the wire `w` and
the `(w, a)` with `a ≠ a₀` are ancillas, in `|0⟩` at the input and not read at the end. Suppose
that, for every `j` outside a set `F`, each product of one operator per location of the
segment — an ideal Kraus operator, or any operator on the wires of the location if the location
is in `F'` — is a sum over the Kraus operators `G a` of the location `j` of `G a` times an
operator on the ancillas. Then a realization of the circuit of segments with block-local
faults in `F'` and coherently ideal locations elsewhere has the outcome distribution of such
a realization of `C` with faults in `F`: the environment of a wire is the environment of its
copies and the state of its ancillas.

## Main statements

* `MFGad.exists_cohReal_merge`: the statement above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5, Definitions 10.2, 10.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W A : Type} [Fintype W] [DecidableEq W] [Fintype A] [DecidableEq A]
  {Out : Type} [DecidableEq Out] {n K : ℕ} [NeZero K]

-- SKEL unit=g15.md_merge size=L route=ancillas into the environment of their wire; compose segments
/-- **Segments of locations as single locations** (Gottesman, Section 15.3.1 with
Section 13.5): let the circuit with classical wires `Ws'` on the wires `W × A` consist of one
segment of `K` locations for every location of the channel circuit `C` on the wires `W`, with
the input of `C` on the wires `(w, a₀)` and `|0⟩` on the other wires, the readout of `C` on the
wires `(w, a₀)`, and the locations of the segment `j` on wires `(w, a)` with `w` a wire of the
location `j`. If for every location `j ∉ F` every product of one operator per location of
its segment, ideal outside `F'` and arbitrary on the wires of the location in `F'`, is a sum
over the labels `a` of the Kraus operator `a` of `j` times an operator on the wires other than
the `(w, a₀)`, then every realization of `Ws'` with block-local faults in `F'` and coherently
ideal locations elsewhere has the outcome distribution of such a realization of `C` with
faults in `F`. -/
theorem exists_cohReal_merge (C : ChCircuit n (W → F2) Out) (blk : Fin (n + 2) → Finset W)
    (Ws' : WSpec (W × A) (slotN n K) Out) (a₀ : A)
    (hin : Ws'.input = ancInput a₀ C.input)
    (hread : ∀ σ, Ws'.read σ = C.read fun w => σ (w, a₀))
    (hblk : ∀ j s, ∀ x ∈ Ws'.supp (slotIx n K (j, s)), x.1 ∈ blk j)
    (F' : Finset (Fin (slotN n K + 2))) (F : Finset (Fin (n + 2)))
    (halg : ∀ j ∉ F, ∀ Y : ℕ → Matrix (W × A → F2) (W × A → F2) ℂ,
      (∀ s : Fin K, Y s.val ∈
        locSet (Ws'.kind (slotIx n K (j, s))) (slotIx n K (j, s) ∈ F')) →
      ∃ R : (C.gate j).idx → Matrix (W × A → F2) (W × A → F2) ℂ,
        (∀ a, Matrix.IsSupportedOn (X := fun _ : W × A => F2) (R a)
          (univ.filter fun x : W × A => x.2 ≠ a₀)) ∧
        prodUpTo Y K = ∑ a, liftI (fun w : W => (w, a₀)) ((C.gate j).op a) * R a)
    (r : Ws'.circuit.AnyCohRealization Ws'.supp F') :
    ∃ r0 : C.AnyCohRealization blk F,
      r0.real.toCohRealization.out = r.real.toCohRealization.out := by
  sorry

end MFGad

end HilbertMB
