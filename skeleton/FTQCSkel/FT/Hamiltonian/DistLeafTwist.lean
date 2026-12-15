/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistTwist

/-!
# The leaf Pauli of a Pauli-instrument run

This file supplies the tower half of Lemma 15.7 (p. 312) in Gram form for leaf-faulty runs of
the scheduled tower with injection: the twisted support and twisted covariance of
`QHam.gram_eq_of_twist`, for runs with Pauli instruments on their fault paths
(`QHam.pinstM`).

A Pauli-instrument run on a fault path `Φ` whose level-`0` bad set consists of leaves behaves,
after decoding, like the ideal level-`0` circuit on `P ψ`, for one Pauli frame `P` on the bad
leaves of `Φ`: the *leaf Pauli*. The injection encoders are measurement-free, so the Pauli
faults of the leaf trees move forward onto the transversal first wait of their block
(`MInj.Pre.back_frame`, `MInj.sback_addWaits`), where their logical part is a Pauli operator on
the raw qubit and the rest is corrected by the next good rectangle. Two properties of `P` are
used.
* **Twisted support**: the decoded records of the run from `ψ` are records of the ideal circuit
  from `P ψ` (the level reduction `QHam.exists_bornLawI_jbadToW`, Lemma 14.5 and Theorem 14.6).
* **Twisted covariance**: a logical frame `u` that passes the bad leaves conjugates the Pauli
  instruments there into themselves, with the total sign of the commutation of `u` with `P`.

The two must hold with the same `P`. The Gram form of a pair of runs depends on the pair, so
the statement fixes the leaf Paulis of both runs at once (`QHam.exists_twist_pinst`).

## Main statements

* `QHam.exists_smul_of_achain_pinst`: a chain of frames conjugates Pauli instruments into
  themselves up to a unit scalar.
* `QHam.exists_unit_gramW_left`, `QHam.exists_unit_gramW_right`: one-sided covariance of the
  Gram form with a Pauli-instrument partner, up to a unit scalar.
* `QHam.exists_twistSupp_pinst`: a leaf Pauli with twisted support.
* `QHam.exists_twist_pinst`: leaf Paulis of a pair of runs with twisted support and twisted
  covariance off the common bad leaves.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (injection, L11774, L11813), Lemma 14.5 and Theorem 14.6 (level reduction),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

section Chain

variable {Out : Type}

open PFrame

-- SKEL unit=g15.dsup_leaf size=M route=exists_frames_of_achain; skraus f = Pauli * ideal, ν ratio
/-- **A chain of frames conjugates Pauli instruments into themselves up to a unit scalar.**
Pushing the first frame of a chain avoiding `A` through the program with Pauli instruments on
`Ψ` gives the last frame after the program with the same instruments, times a scalar of modulus
`1` (the product of the commutation signs of the frames with the faults, and of the phase ratios
`ν (b + d) / ν b` of the steps at the instruments with relabelled records). -/
theorem exists_smul_of_achain_pinst (D : STower.Circuit Out) {A Ψ : Finset D.L}
    (g : D.L → Fault × Bool × Bool) :
    ∀ {P : List (D.L × Op D.Q)} {U V : PFrame D.L D.Q}, AChain D A P U V →
      (∀ x ∈ P, x ∈ D.prog) → (P.map Prod.fst).Nodup →
      ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ ξ,
        P.foldl (fun ξ x => slotC x.1 (pinstM D Ψ g x.1) ξ) (U.act ξ) =
          ε • V.act (P.foldl (fun ξ x => slotC x.1 (pinstM D Ψ g x.1) ξ) ξ) := by
  sorry

end Chain

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] {A : FCircuit Out} {M : MagicIn A Rm}
  {F : Fac}

-- SKEL unit=g15.dsup_leaf size=M route=exists_frame_jlevelW_left with exists_smul_of_achain_pinst
/-- **One-sided covariance with a Pauli-instrument partner** (the first run unchanged). For a
path of the level `0` from the raw frame `u` avoiding the level-`0` bad set of `Φ`, with record
flip `t`, and Pauli instruments `g'` on `Φ'`: the Gram form at `κ` of the runs from
`X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` is a unit scalar times the Gram form at `κ + t` of
the runs from `ψ` and `φ`. -/
theorem exists_unit_gramW_left (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (pmat u.1 u.2 *ᵥ ψ))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') (pmat u.1 u.2 *ᵥ φ)) κ =
        ε * gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ)
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  sorry

-- SKEL unit=g15.dsup_leaf size=S route=mirror of exists_unit_gramW_left (gramQ conjugate symmetry)
/-- **One-sided covariance with a Pauli-instrument partner** (the second run unchanged): the
mirror image of `QHam.exists_unit_gramW_left`, for a path avoiding the level-`0` bad set of the
second run. -/
theorem exists_unit_gramW_right (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ Ψ₀)
    {N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ')
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ ε : ℂ, star ε * ε = 1 ∧ ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) (pmat u.1 u.2 *ᵥ ψ))
          (runW A M F n N' (pmat u.1 u.2 *ᵥ φ)) κ =
        ε * gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ) (runW A M F n N' φ)
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  sorry

-- SKEL unit=g15.dsup_leaf size=M route=exists_branch_of_runF_ne_zero, exists_bornLawI_jbadToW
/-- **A leaf Pauli with twisted support.** A Pauli-instrument run on a fault path whose
level-`0` bad set consists of leaves has twisted support with a Pauli frame on its bad leaves:
its decoded records from `ψ` are records of the ideal level-`0` circuit from `P ψ`. -/
theorem exists_twistSupp_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (g : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P := by
  sorry

-- SKEL unit=g15.dsup_leaf size=L route=frame-level injection reduction; see unit file, Route
/-- **Leaf Paulis of a pair of Pauli-instrument runs.** For Pauli instruments on two fault paths
whose level-`0` bad sets consist of leaves, there are Pauli frames `P` on the bad leaves of the
first and `P'` on those of the second such that both runs have twisted support with their
frame, and the pair has twisted covariance off the common bad leaves with these frames. -/
theorem exists_twist_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    (g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool) :
    ∃ P P' : Fr (Rm × F.Lv), IsLocalMat (leafBad A M F n Φ) (pmat P.1 P.2) ∧
      IsLocalMat (leafBad A M F n Φ') (pmat P'.1 P'.2) ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ g) P ∧
      TwistSupp A M F κ' n (pinstM ((lvn A M F n).slice κ') Φ' g') P' ∧
      TwistCov A M F κ' n (leafBad A M F n Φ ∩ leafBad A M F n Φ')
        (pinstM ((lvn A M F n).slice κ') Φ g) (pinstM ((lvn A M F n).slice κ') Φ' g') P P' := by
  sorry

end QHam
