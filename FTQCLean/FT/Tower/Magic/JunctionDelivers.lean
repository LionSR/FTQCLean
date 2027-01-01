/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.JunctionState
import FTQCLean.FT.Tower.Clifford.Output.TowerDelivers

/-!
# The junction delivers the encoded `T` pair

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate `U` through
the encoded ancilla `(1 ⊗ U)|Φ⟩`; for the `T` gate this ancilla is a magic state, and the source
prepares it in a concatenated code. This library builds it instead from a circuit `X'` that
prepares the Choi state of the logical `Z` of the second block on the encoded Bell pairs, and a
raw one-qubit magic state `T|+⟩`, joined by the four locations of the junction
(`FTQCLean.Tower.magicOut`).

The circuit of the junction prepares the raw qubit in `|+⟩` (a placeholder): the raw magic state
is supplied and is not computed by the circuit. The output of the composite is therefore a
delivered family in the sense of `FTQCLean.Tower.OutCirc.Delivers`, built from a delivered
family `out` of `X'`: at the noisy record `s'`, the junction state
(`FTQCLean.Tower.junctionState`) of `out` at the faults and record of `X'`, with the raw magic
state, at the two measured junction outcomes (`FTQCLean.Tower.magicDelivered`).

The faults at the four junction locations act on the raw qubit and on the extra qubit `a'` of
the Choi state just before the two measurements. Only two of their bits matter: the `X` part on
`a'` flips the outcome `t` of `Z` on `a'`, and the `Z` part on the raw qubit flips the outcome
`s` of `X` on the raw qubit; these are the flips `junctionFrag.flip` of the junction faults. The
same flips are caused by the Pauli operator `X^{f_t} Z^{f_s}` on the raw qubit before the
controlled-NOT, so the delivered family conjugates the raw magic state by that operator
(`FTQCLean.Tower.junctionRawPauli`). A Pauli operator on the raw state shifts the junction
outcomes (`FTQCLean.Tower.ppCoef_junctionState_pauli_conj`).

## Main definitions

* `FTQCLean.Tower.junctionRawPauli`: the Pauli operator on the raw qubit with the effect of the
  junction faults.
* `FTQCLean.Tower.magicDelivered`: the delivered output of the junction composite.

## Main statements

* `FTQCLean.Tower.ppCoef_junctionState_pauli_conj`: a Pauli operator on the raw state shifts the
  junction outcomes.
* `FTQCLean.Tower.delivers_magicOut`: the junction composite delivers the encoded `T`
  pair.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

section Shift

variable {O : Type} [Fintype O] [DecidableEq O]

/-- **A Pauli operator on the raw state shifts the junction outcomes**: conjugating the raw state
`τ` by the Pauli operator of `e` has, on the phase-point coefficients of the junction state, the
effect of adding the `X` bit of `e` to the outcome `t` of `Z` on `a'` and its `Z` bit to the
outcome `s` of `X` on the raw qubit. -/
theorem ppCoef_junctionState_pauli_conj (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (e : Symp Unit F2) (t s : F2) (x z : O → Bool) :
    ppCoef (junctionState σ (Pauli.toMatrix (GenPauli.ofSymp e : Pauli Unit) * τ *
        (Pauli.toMatrix (GenPauli.ofSymp e : Pauli Unit))ᴴ) t s) x z =
      ppCoef (junctionState σ τ (t + Symp.x e ()) (s + Symp.z e ())) x z := by
  have hu : ∀ (v : Unit → F2) (c : F2) (a : Unit → Bool),
      a + ofF v + ofF (fun _ => c + v ()) = a + ofF fun _ => c := by
    intro v c a
    funext u
    cases u
    simp only [Pi.add_apply, ofF]
    generalize a () = b
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (v ()) with h | h <;> cases b <;> simp [h]
  rw [ppCoef_junctionState, ppCoef_junctionState]
  simp only [ppCoef_pauli_conj]
  rw [← sum_sum_add_right (fun a b => ppCoef τ a b *
    ppCoef σ (Sum.elim x (a + ofF fun _ => t + Symp.x e ()))
      (Sum.elim z (b + ofF fun _ => s + Symp.z e ()))) (ofF (Symp.x e)) (ofF (Symp.z e))]
  simp only [hu]

end Shift

/-! ### The delivered output of the junction composite -/

section Composite

variable {Out O : Type} (X' : OutCirc Out (O ⊕ Unit))

/-- **The Pauli operator on the raw qubit with the effect of the junction faults**: `X^{f_t}
Z^{f_s}`, where `f_t` and `f_s` are the flips of the measurement of `Z` on `a'` and of `X` on the
raw qubit caused by the faults of the composite at the four junction locations. -/
noncomputable def junctionRawPauli
    (F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2) : Symp Unit F2 :=
  Symp.mk (fun _ => junctionFrag.flip (junctionFaults X' F) 3)
    (fun _ => junctionFrag.flip (junctionFaults X' F) 2)

/-- **The delivered output of the junction composite** (this library's construction; Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic ancilla in a concatenated
code), from a family `out` of output states of `X'`. With faults `F` and at the noisy record
`s'`: `0` if a gate location of the junction records `1`; otherwise the junction state of
`out` at the faults and record of `X'`, with the raw magic state `T|+⟩` conjugated by the
Pauli operator of the junction faults (`junctionRawPauli`), at the outcome `s' 3` of `Z` on `a'`
and `s' 2` of `X` on the raw qubit. -/
noncomputable def magicDelivered
    (out : (X'.circ.Loc → Symp X'.circ.Q F2) → (X'.circ.Loc → F2) →
      Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2)
    (s' : (magicOut X').circ.Loc → F2) : Matrix (O → F2) (O → F2) ℂ :=
  if s' (Sum.inr 0) = 0 ∧ s' (Sum.inr 1) = 0 then
    junctionState (out (choiFaults X' F) fun l => s' (Sum.inl l))
      (Pauli.toMatrix (GenPauli.ofSymp (junctionRawPauli X' F) : Pauli Unit) * magicRho *
        (Pauli.toMatrix (GenPauli.ofSymp (junctionRawPauli X' F) : Pauli Unit))ᴴ)
      (s' (Sum.inr 3)) (s' (Sum.inr 2))
  else 0

end Composite

section Magic

variable {Q Out : Type} [Fintype Q] [DecidableEq Q] (C : CSSCode Q) (q : cssLogPiv C)

/-- **The junction composite delivers the encoded `T` pair** (this library's construction, not
Gottesman's: the source, `arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic
ancilla `(1 ⊗ T_q)|Φ⟩` in a concatenated code). Let the tracking rule `fr` of `X'` prepare the
Choi state of the logical `Z` of the second block on the encoded Bell pairs, and let `out`
deliver it. Then the delivered output of the junction composite (`magicDelivered`) delivers
the encoded `T` pair `cssPairInRho C (teleState T_q)` with the tracking rule `magicFr` for the
logical operators `X̄ = pairLogX C q` and `Z̄ = pairLogZ C q`. -/
theorem delivers_magicOut {X' : OutCirc Out ((Q ⊕ Q) ⊕ Unit)}
    {fr : (X'.circ.Loc → F2) → Symp ((Q ⊕ Q) ⊕ Unit) F2}
    {out : (X'.circ.Loc → Symp X'.circ.Q F2) → (X'.circ.Loc → F2) →
      Matrix ((Q ⊕ Q) ⊕ Unit → F2) ((Q ⊕ Q) ⊕ Unit → F2) ℂ}
    (hP : X'.Prepares fr (cssRho (choiCode (bellXCode C) (pairLogZ C q))))
    (hD : X'.Delivers out fr (cssRho (choiCode (bellXCode C) (pairLogZ C q)))) :
    (magicOut X').Delivers (magicDelivered X' out) (magicFr X' fr (pairLogX C q) (pairLogZ C q))
      (cssPairInRho C (teleState (Clifford.tGate q))) := by
  intro F hF s' x z
  set s := s' + (magicOut X').circ.frag.flip F
  set s₁ : X'.circ.Loc → F2 := fun l => s' (Sum.inl l)
  set G := choiFaults X' F
  set rC := X'.residual fr G (s₁ + X'.circ.frag.flip G)
  have hrec : (fun l => s (Sum.inl l)) = s₁ + X'.circ.frag.flip G := by
    funext l
    exact congrArg (s' (Sum.inl l) + ·)
      (Frag.flip_glue_inl X'.circ.frag junctionFrag (choiIn X') junctionIn F l)
  have hg : ∀ j : Fin 4, j = 0 ∨ j = 1 → s (Sum.inr j) = s' (Sum.inr j) := by
    rintro j (rfl | rfl) <;>
      exact (congrArg (s' _ + ·)
        ((congrFun (Frag.flipIn_zero (magicOut X').circ.frag F) _).symm.trans
          ((Frag.flipIn_eq (magicOut X').circ.frag 0 F _).trans rfl))).trans (add_zero _)
  have hlaw : (magicOut X').circ.frag.recLaw s =
      (if s' (Sum.inr 0) = 0 ∧ s' (Sum.inr 1) = 0 then 4⁻¹ else 0) *
        X'.circ.frag.recLaw (s₁ + X'.circ.frag.flip G) := by
    have h := recLaw_magicOut_of_prepares X' (pairLogX_mem C q)
      (pairLogZ_dotProduct_pairLogX C q) hP (fun l => s (Sum.inl l)) (fun j => s (Sum.inr j))
    have he : Sum.elim (fun l => s (Sum.inl l)) (fun j => s (Sum.inr j)) = s :=
      Sum.elim_comp_inl_inr s
    rw [he, hg 0 (.inl rfl), hg 1 (.inr rfl), hrec] at h
    exact h
  have hG : ∀ l, Symp.support (G l) ⊆ (X'.circ.frag.op l).support := fun l =>
    Gadgets.support_comap_subset (X'.circ.frag.op l) Function.Embedding.inl (hF (Sum.inl l))
  have hres := residual_magicOut X' fr (pairLogX C q) (pairLogZ C q) F hF s
  rw [hrec] at hres
  unfold magicDelivered
  split_ifs with hc
  · rw [ppCoef_junctionState_pauli_conj,
      ppCoef_junctionState_magicPair C q (hD G hG s₁), hlaw]
    simp only [hc, and_self, ↓reduceIte]
    have hv : Symp.comap Sum.inl (fr s₁ + rC) + junctionPauli (pairLogX C q) (pairLogZ C q)
        (s' (Sum.inr 3) + Symp.x (junctionRawPauli X' F) () + (fr s₁ + rC) (.inl (.inr ())))
        (s' (Sum.inr 2) + Symp.z (junctionRawPauli X' F) () + (fr s₁ + rC) (.inr (.inr ()))) =
        magicFr X' fr (pairLogX C q) (pairLogZ C q) s' +
          (magicOut X').residual (magicFr X' fr (pairLogX C q) (pairLogZ C q)) F s := by
      rw [hres, magicFr]
      funext v
      rcases v with o | o <;>
        simp only [junctionPauli, junctionRawPauli, Pi.add_apply, Symp.comap_apply_inl,
          Symp.comap_apply_inr, Symp.mk_inl, Symp.mk_inr, Symp.x_mk, Symp.z_mk, Pi.smul_apply,
          smul_eq_mul, map_add] <;> ring
    rw [hv]
    push_cast
    ring
  · simp only [hlaw, hc, ↓reduceIte, zero_mul, Complex.ofReal_zero]
    simp [ppCoef]

end Magic

end FTQCLean.Tower
