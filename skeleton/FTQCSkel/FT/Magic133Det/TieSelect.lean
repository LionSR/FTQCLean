/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic133Det.Selection

/-!
# Selecting one of two prepared ancillas with one-qubit locations on the spare pair (skeleton)

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §13.3 (Lemma 13.5 for a code
without transversal Clifford gates) and §13.1.3. As in `FTQCLean.FT.Magic133Det.Selection`, two
ancilla pairs are prepared, the encoded Bell pair `|Φ̄⟩` and `(I ⊗ Ū)|Φ̄⟩`, and for the cat value
`a = 1` they are exchanged by transversal swaps. Here the pair that is not teleported through
(the spare) is not reset by a gate on the whole pair: every qubit `q` of the spare receives a
one-qubit gate `W a q` selected by the cat value, and is then read out. The spare is
`(I ⊗ Ū)|Φ̄⟩` for `a = 0` and `|Φ̄⟩` for `a = 1`; when the gates `W 0`, `W 1` are chosen so that
the two states give every record with amplitudes of the same modulus
(`Magic133Det.exists_readoutBasis`), the record carries no information on the cat value, and the
quotient of the two amplitudes is a phase, removed by the phase location of the correction.

Every location of the selection acts on at most two qubits: a swap on the two copies of an
ancilla qubit, a readout gate on one qubit of the spare.

Unit `g13.tt_select`.
-/

open Finset Matrix

namespace Magic133Det

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The locations of the selection with one-qubit readout gates: one swap for each ancilla
qubit, then one gate for each qubit of the spare pair. -/
abbrev RSelLoc (ι : Type) : Type := (Fin 2 × ι) ⊕ (Fin 2 × ι)

/-- The one-qubit operator `N` on the qubit `q` of the spare pair. -/
def spareSite (N : Matrix F2 F2 ℂ) (q : Fin 2 × ι) : Op4 ι :=
  Matrix.piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) ((1 : Fin 2), q) N)

/-- The selection as a function of the operators of its locations: the swaps, then the gates on
the qubits of the spare pair. -/
noncomputable def rselML (ι : Type) [Fintype ι] [DecidableEq ι] :
    MultilinearMap (RingHom.id ℂ) (fun _ : RSelLoc ι => Op4 ι) (Op4 ι) :=
  mlSumElim (LinearMap.mul ℂ (Op4 ι)).flip (prodML (Fin 2 × ι) (Op4 ι))
    (prodML (Fin 2 × ι) (Op4 ι))

/-- The gate of a location selected by the cat value `a`: the swap for `a = 1` and nothing for
`a = 0`; on the qubit `q` of the spare pair, the one-qubit gate `W a q`. -/
def rselGate (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (p : RSelLoc ι) (a : ZMod 2) : Op4 ι :=
  Sum.elim (fun q => if a = 0 then 1 else swapPairs q) (fun q => spareSite (W a q) q) p

/-- The operators allowed at a faulty location: any operator on the two swapped qubits, or any
operator on the qubit of the spare pair. -/
def rselLoc (p : RSelLoc ι) : Submodule ℂ (Op4 ι) :=
  Subalgebra.toSubmodule (supportedOperators (fun _ : Fin 2 × (Fin 2 × ι) => F2)
    (Sum.elim (fun q => {((0 : Fin 2), q), (1, q)}) (fun q => {((1 : Fin 2), q)})
      p)).toSubalgebra

/-- The selection is the product of the swaps, followed by the product of the gates on the
qubits of the spare pair. -/
theorem rselML_apply (R : RSelLoc ι → Op4 ι) :
    rselML ι R = prodML (Fin 2 × ι) (Op4 ι) (fun q => R (Sum.inr q)) *
      prodML (Fin 2 × ι) (Op4 ι) fun q => R (Sum.inl q) := by
  rw [rselML, mlSumElim_apply, LinearMap.flip_apply, LinearMap.mul_apply']

/-- The one-qubit operator `N` on the qubit `q` of the spare pair acts on that qubit only. -/
theorem isSupportedOn_spareSite (N : Matrix F2 F2 ℂ) (q : Fin 2 × ι) :
    (spareSite N q).IsSupportedOn {((1 : Fin 2), q)} := by
  have h : Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) ((1 : Fin 2), q) N =
      fun x => if x ∈ ({((1 : Fin 2), q)} : Finset (Fin 2 × (Fin 2 × ι))) then N else 1 := by
    funext x
    by_cases hx : x = (1, q)
    · subst hx
      simp
    · simp [hx]
  rw [spareSite, h]
  exact Matrix.isSupportedOn_piKron_ite _ fun _ => N

/-- Every selected gate is an operator of its location. -/
theorem rselGate_mem_rselLoc (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (p : RSelLoc ι)
    (a : ZMod 2) : rselGate W p a ∈ rselLoc p := by
  rcases p with q | q
  · change (if a = 0 then 1 else swapPairs q) ∈ rselLoc (Sum.inl q)
    split_ifs
    · exact (Subalgebra.mem_toSubmodule _).2 (one_mem _)
    · exact isSupportedOn_swapPairs q
  · exact isSupportedOn_spareSite (W a q) q

-- SKEL unit=g13.tt_select size=M route=the factors commute and multiply to the product operator
/-- The one-qubit gates `W q` on the qubits of the spare pair apply `⨂ W` to the spare pair. -/
theorem prodML_spareSite_mulVec_pairVec (W : Fin 2 × ι → Matrix F2 F2 ℂ)
    (Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ) :
    prodML (Fin 2 × ι) (Op4 ι) (fun q => spareSite (W q) q) *ᵥ pairVec Γ₀ Γ₁ =
      pairVec Γ₀ (Matrix.piKron W *ᵥ Γ₁) := by
  sorry

-- SKEL unit=g13.tt_select size=M route=prodML_selGate_mulVec_pairVec for the swaps, then the gates
/-- **The fault-free selection**: the selected ancilla is the required one, with the amplitude
of the record `b` in the spare pair after its gates: the spare is the ancilla of `Ū` for
`a = 0` and the Bell pair for `a = 1`. -/
theorem selLin_rselGate (S : StabCode ι) (Ubar : Matrix (ι → F2) (ι → F2) ℂ)
    (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) (b : Fin 2 × ι → F2) (a : ZMod 2) :
    selLin (bellState S) (cliffordAncState S Ubar) b (rselML ι fun p => rselGate W p a) =
      (if a = 0 then (Matrix.piKron (W 0) *ᵥ cliffordAncState S Ubar) b
        else (Matrix.piKron (W 1) *ᵥ bellState S) b) • selAnc S Ubar a := by
  sorry

-- SKEL unit=g13.tt_select size=L route=as selLin_mem_nearSpace; the spare gates vanish in takePair
/-- **The selection with faults**: with the two pairs within `s₀` and `s₁` Pauli errors of the
Bell pair and of the ancilla of `Ū`, and arbitrary operators of the locations `A` in place of
their gates, the selected ancilla is within `s₀ + s₁ + #A` Pauli errors of the required one. -/
theorem selLin_rsel_mem_nearSpace {S : StabCode ι} {Ubar : Matrix (ι → F2) (ι → F2) ℂ}
    (W : ZMod 2 → Fin 2 × ι → Matrix F2 F2 ℂ) {Γ₀ Γ₁ : (Fin 2 × ι → F2) → ℂ}
    {s₀ s₁ : ℕ} (hΓ₀ : Γ₀ ∈ nearSpace (bellState S) s₀)
    (hΓ₁ : Γ₁ ∈ nearSpace (cliffordAncState S Ubar) s₁) (b : Fin 2 × ι → F2) (a : ZMod 2)
    {A : Finset (RSelLoc ι)} {R : RSelLoc ι → Op4 ι} (hR : ∀ p ∉ A, R p = rselGate W p a)
    (hRA : ∀ p ∈ A, R p ∈ rselLoc p) :
    selLin Γ₀ Γ₁ b (rselML ι R) ∈ nearSpace (selAnc S Ubar a) (s₀ + s₁ + A.card) := by
  sorry

end Magic133Det
