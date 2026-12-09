/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelBad

/-!
# The step from level `k + 1` to level `k`, from the simulation of the bad copies

The level reduction of the model with repeat-until-success ancillas at every level
(`Gadgets.selLevel`) from level `k + 1` to level `k` has two parts. The counting part is proved
here: if every realization of the level `k + 1` model confined to a fault path `Φ` has the
outcome distribution of a realization of the level `k` model confined to the bad copies of `Φ`
(`Gadgets.selBad`), then the rate `q` becomes `C((m + 1) ^ (k + 1) A, t + 1) q ^ (t + 1)`
(`Gadgets.levelReduces_selLevel_succ_of_sim`), since the bad copies have pairwise disjoint
witnesses of `t + 1` faults in their extended rectangles of copies
(`Gadgets.exists_disjoint_witness_selBad`, `Gadgets.card_copyExRec_le`).

**Scope restriction (simulation of the bad copies as a hypothesis):** the simulation itself, the
hypothesis `hsim`, is not proved; it is the frame simulation of the innermost level along the
used attempts with the standalone simulation on the discarded ones. The constant
`(m + 1) ^ (k + 1) A` grows with `k`; the uniform constant `(m + 1) ^ 2 A` needs the size bound
of the extended rectangles of copies when every error correction acts on every data qubit. Both
are documented in `docs/paper-gaps/agp_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 14.6,
Section 14.5.2 and eq. (14.54); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.

## Main statements

* `FTQCLean.Tower.Gadgets.selReduction`: the level reduction from the simulation.
* `FTQCLean.Tower.Gadgets.levelReduces_selLevel_succ_of_sim`: its rate.
-/

open Finset

noncomputable section

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out : Type} [Fintype Out] [DecidableEq Out] (m : ℕ) (R : G.SelRules)
  (t k : ℕ) (X : Circ Out)

/-- **The simulation of the bad copies**: every realization of the level `k + 1` model confined
to `Φ` has the outcome distribution of a realization of the level `k` model confined to the bad
copies of `Φ` (the field `sim` of a level reduction). -/
def SimBad : Prop :=
  ∀ {Φ : Finset (G.SLoc R m (k + 1) X)} (r : (selLevel G R m (k + 1) X).Real Φ),
    ∃ r' : (selLevel G R m k X).Real (G.selBad m R t k X Φ),
      (selLevel G R m k X).out r' = (selLevel G R m (k + 1) X).out r

/-- **The level reduction from level `k + 1` to level `k`**, from the simulation of the bad
copies: the malignant sets of a copy are the sets of `t + 1` locations of its extended rectangle
of copies. -/
def selReduction (hsim : G.SimBad m R t k X) :
    LevelReduction (selLevel G R m (k + 1) X) (selLevel G R m k X) where
  bad := G.selBad m R t k X
  malignant y := (G.copyExRec m R k X y).powersetCard (t + 1)
  sim := hsim
  exists_disjoint_witness Φ := G.exists_disjoint_witness_selBad m R t k X Φ

/-- **The step from level `k + 1` to level `k`** (Gottesman, Theorem 14.6 and eq. (14.54)):
from the simulation of the bad copies, noise of rate `q` on the level `k + 1` model is simulated
by noise of rate `C((m + 1) ^ (k + 1) A, t + 1) q ^ (t + 1)` on the level `k` model.

**Scope restriction (simulation of the bad copies as a hypothesis):** see the module docstring
and `docs/paper-gaps/agp_postselected_preparation.tex`. -/
theorem levelReduces_selLevel_succ_of_sim (I : Type*) [Fintype I] (hsim : G.SimBad m R t k X)
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (selLevel G R m (k + 1) X) (selLevel G R m k X) q
      ((((m + 1) ^ (k + 1) * G.exRecBound).choose (t + 1) : ℕ) * q ^ (t + 1)) :=
  (G.selReduction m R t k X hsim).levelReduces_choose (G.copyExRec m R k X)
    (fun _ => subset_rfl) (G.card_copyExRec_le m R k X) hq

end Gadgets

end FTQCLean.Tower
