/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistCoarse

/-!
# The decoded Gram form of leaf-faulty runs: one bad leaf set per side

This file proves Lemma 15.7 (p. 312) in Gram form with the operators of each run on its own bad
leaves. For two fault paths whose level-`0` bad sets are leaves, the decoded Gram form of their
runs is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, where:
* `X_i` acts on the bad leaves of the first path and `Y_i` on those of the second;
* `gR κ' κ` is the ideal level-`0` effect of `κ` on the raw register.

This finer form is needed for the factories. The bad leaves of each path contain no malignant set
of a factory, but their union may contain one; at one round, any two distinct leaves of a factory
form a malignant set. So the form with operators on the union (`QHam.gram_coarse_jlevelW`) does
not determine the outputs of the factories.

The route is through one-sided frames. A path of the level `0` that avoids only the bad leaves of
the first path lifts to a frame of the level `n` along the first run. Along the second run, the
same frame conjugates the location operators of the second path into other location operators on
the same path. Decomposing the coarse operator `∑ X_iᴴ ⊗ Y_i` under the frames trivial on each
side's bad leaves splits it as stated.

A fallback route exists if the conjugated operators at re-preparations are monomial rather than
diagonal. It uses an operator form of the decoder for the leaf rectangles: the decoded run is
`∑_P K₀(P ψ) ⊗ ζ_P`, with junk vectors `ζ_P` independent of `ψ` and of the logical record. That
operator form implies the statement directly.

## Main statements

* `QHam.exists_frame_jlevelW_left`: the one-sided logical frame.
* `QHam.gramW_pmat_left`: the one-sided covariance of the Gram form.
* `QHam.gram_leaf_jlevelW`: the Gram form with one bad leaf set per side.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312); Section 13.4 (malignant sets of a distillation round).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

-- SKEL unit=g15.dist_fine size=L route=liftW with (Φ, Φ); the chain conjugates the operators of Φ'
/-- **A one-sided logical frame through the level `n`.** Let a path of the slice `κ'` of the
level `0`, from the raw frame `u`, avoid the level-`0` bad set of a fault path `Φ`. Then one
monomial symmetry `V` of the configurations of the level `n` does all of:
* it shifts the decoded record by the record flip of the path;
* it maps the fault run on `Φ` from `ψ` to that from `X^{u.1} Z^{u.2} ψ`;
* it maps the fault run on any `Φ'` from `φ` to the fault run on `Φ'` from `X^{u.1} Z^{u.2} φ`,
  with location operators conjugated by `V`. -/
theorem exists_frame_jlevelW_left (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) :
    ∃ V : PFrame (jlevelW (compMagic A M F) n).B.L (jlevelW (compMagic A M F) n).B.Q,
      (∀ l b, star (V.cph l b) * V.cph l b = 1) ∧
      (∀ p, readQ ((lvn A M F n).slice κ') (V.shiftE p) =
        readQ ((lvn A M F n).slice κ') p +
          (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) ∧
      (∀ ψ, runW A M F n N (pmat u.1 u.2 *ᵥ ψ) = V.act (runW A M F n N ψ)) ∧
      ∀ (Φ' : Finset (jlevelW (compMagic A M F) n).B.L) (N' : (jlevelW (compMagic A M F) n).B.L →
          Bool → Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
            ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ),
        N' ∈ Frames ((lvn A M F n).slice κ') Φ' →
        ∃ N'' ∈ Frames ((lvn A M F n).slice κ') Φ',
          ∀ φ, V.act (runW A M F n N' φ) = runW A M F n N'' (pmat u.1 u.2 *ᵥ φ) := by
  sorry

-- SKEL unit=g15.dist_fine size=M route=exists_frame_jlevelW_left; PFrame.act_eq_mono; gramQ_symm
/-- **One-sided covariance of the decoded Gram form.** For a path of the level `0` from the raw
frame `u` that avoids the bad leaves of `Φ`, with record flip `t`, and for any fault path `Φ'`:
each run on `Φ'` has a partner run on `Φ'` such that the Gram form at `κ` of the runs from
`X^{u.1} Z^{u.2} ψ` and `X^{u.1} Z^{u.2} φ` (the second with the partner operators) is the
Gram form at `κ + t` of the runs from `ψ` and `φ`. -/
theorem gramW_pmat_left (κ' : (compW A M F).C.L → Bool)
    {Ψ₀ : Finset (compW A M F).C.L} {u : Fr (Rm × F.Lv)} {wf : Fr (compW A M F).C.Q}
    {Fl : (compW A M F).C.L → Bool}
    (hpath : SPath ((lv0 A M F).slice κ').basis ((lv0 A M F).slice κ').had
      ((lv0 A M F).slice κ').ph Ψ₀ (lv0 A M F).B.prog
      (ext (jlevel (compMagic A M F) 0).ι u.1, ext (jlevel (compMagic A M F) 0).ι u.2) wf Fl)
    (n : ℕ) {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ Ψ₀)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ N'' ∈ Frames ((lvn A M F n).slice κ') Φ', ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ)
      (κ : (compW A M F).C.L → Bool),
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N (pmat u.1 u.2 *ᵥ ψ))
          (runW A M F n N'' (pmat u.1 u.2 *ᵥ φ)) κ =
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ)
          (κ + (regRec (lv0 A M F).B.prog Fl : (compW A M F).C.L → Bool)) := by
  sorry

-- SKEL unit=g15.dist_fine size=L route=gram_coarse_jlevelW split by gramW_pmat_left on each side
/-- **Lemma 15.7 in Gram form for leaf-faulty runs, one bad leaf set per side.** For two fault
paths of the level `n` whose level-`0` bad sets are leaves, there are operators `X_i` on the raw
qubits of the bad leaves of the first and `Y_i` on those of the second such that, for all raw
inputs and logical records, the decoded Gram form of the runs is
`∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`. -/
theorem gram_leaf_jlevelW (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L}
    (hΦ : jbadToW (compMagic A M F) n Φ ⊆ leafW A M F)
    (hΦ' : jbadToW (compMagic A M F) n Φ' ⊆ leafW A M F)
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ') :
    ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
      (∀ i, IsLocalMat (leafBad A M F n Φ) (X i)) ∧
      (∀ i, IsLocalMat (leafBad A M F n Φ') (Y i)) ∧
      ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
        gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ =
          ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ)) := by
  sorry

end QHam
