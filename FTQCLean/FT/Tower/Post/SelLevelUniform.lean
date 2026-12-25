/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelSimBad
import FTQCLean.FT.Tower.Post.SelLevelExRecSize

/-!
# The step from level `k + 1` to level `k` at a rate uniform in `k`

The simulation of the bad copies (`Gadgets.CertificatePE.simSelBad`) and the uniform size
`(m + 1) ^ 2 A` of the extended rectangles of copies (`Gadgets.card_selCopyExRec_le_sq`) give
the step from level `k + 1` to level `k` of the tower with selection at every level at the rate
`C((m + 1) ^ 2 A, t + 1) q ^ (t + 1)`, the same for every `k`
(`Gadgets.CertificatePE.levelReduces_selLevel_succ_uniform`). This is the hypothesis of the
threshold theorem for a tower (Gottesman, Theorem 10.4 and Theorem 14.7). For `k = 0` the bound
`C((m + 1) A, t + 1) q ^ (t + 1)` of `Gadgets.CertificatePE.levelReduces_selLevel_succ` is
smaller.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, *Surviving as a
Quantum Computer in a Classical World*, Theorem 14.6 and eq. (14.54), Section 13.1 and
Section 14.5.2.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance; error
correction covering its block):** the hypotheses `hanc`, `hfirst`, `hprep`, `hec` of
`Gadgets.CertificatePE.simSelBad`, and `hcov`: every data qubit of a block is acted on by a
location of the error-correction fragment. See
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.CertificatePE.levelReduces_selLevel_succ_uniform`: the step from
  level `k + 1` to level `k` at the rate `C((m + 1) ^ 2 A, t + 1) q ^ (t + 1)`.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

namespace CertificatePE

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m t : ℕ} [Fintype Out] [DecidableEq Out]
  (Γ : G.CertificatePE t) [DecidablePred Γ.ecSel]

include Γ in
/-- **The step from level `k + 1` to level `k` at a rate uniform in `k`** (Gottesman,
Theorem 14.6 and eq. (14.54) with Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9): for a postselected certificate for `t ≤ m` errors whose record rules
read parities vanishing on the fault-free records, noise of rate `q` on the level `k + 1` model
over a well-formed circuit is simulated by noise of rate `C((m + 1) ^ 2 A, t + 1) q ^ (t + 1)`
on the level `k` model, `A` the size bound of the extended rectangles.

**Scope restriction (ancilla-only verified preparation; deterministic acceptance; error
correction covering its block):** see the module docstring. -/
theorem levelReduces_selLevel_succ_uniform (I : Type*) [Fintype I]
    (accRec : (k : Kind) → ((G.gate k).Loc → F2) → Bool)
    (ecAccRec : ({e // Γ.ecSel e} → F2) → Bool) (hR : R = Γ.selRules accRec ecAccRec)
    (hprep : ∀ k, k.IsPrep → ∀ s f, (G.gate k).recLaw s ≠ 0 → R.accRec k (s + f) = R.acc k f)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e)
    (hec : ∀ s (φ : {e // R.sel e} → Symp (G.B ⊕ G.EAnc) F2),
      (G.selAnc R.sel hanc).recLaw s ≠ 0 → (∀ a, Symp.support (φ a) ⊆ (G.ec.op a.val).support) →
      R.ecAccRec (s + (G.selAnc R.sel hanc).flip fun a => Symp.comap Sum.inr (φ a)) =
        R.ecAcc φ)
    (hcov : ∀ b : G.B, ∃ e, Sum.inl b ∈ (G.ec.op e).support)
    (htm : t ≤ m) (k : ℕ) {X : Circ Out} (hX : X.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (selLevel G R m (k + 1) X) (selLevel G R m k X) q
      ((((m + 1) ^ 2 * G.exRecBound).choose (t + 1) : ℕ) * q ^ (t + 1)) :=
  ({ bad := G.selCopyBad m R t k X
     malignant := fun y => (G.selCopyExRec m R k X y).powersetCard (t + 1)
     sim := Γ.simSelBad accRec ecAccRec hR hprep hanc hfirst hec htm k hX
     exists_disjoint_witness := G.exists_disjoint_witness_selCopyBad m R t k X } :
    LevelReduction (selLevel G R m (k + 1) X) (selLevel G R m k X)).levelReduces_choose
      (G.selCopyExRec m R k X) (fun _ => subset_rfl)
      (G.card_selCopyExRec_le_sq R m Γ.wellFormed hcov hanc k hX) hq

end CertificatePE

end Gadgets

end FTQCLean.Tower
