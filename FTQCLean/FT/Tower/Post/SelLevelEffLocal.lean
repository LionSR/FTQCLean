/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelSiteLocal
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed

/-!
# The effective fault below a set of locations depends only on the faults placed below it

In the level `d` model over `C` (`Gadgets.selLevel`), the effective fault at a location of
`G.compile^[d] C` whose ancestor in `C` lies in a set `U` depends only on the faults of the copies
whose ancestor lies in `U` (`Gadgets.effT_congr`). The effective fault places at every site the
used attempt, chosen by the acceptance of the attempts at the site; the acceptance at a site
depends only on the effective fault below the site (`Gadgets.siteAcc_congr`), and the locations
below a site of `G.compile C` have their ancestor at the location of the site. The proof is by
induction on `d`, peeling the outermost level as the effective fault does.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9 (an ancilla is accepted or
rejected on its own verification record, and replaced by the next attempt); Gottesman,
*Surviving as a Quantum Computer in a Classical World*, Section 13.1 and Section 14.5.2.

**Scope restriction (ancilla-only verified preparation):** at error-correction sites the
selected locations act on ancillas only (`hanc`) and come first (`hfirst`); see
`docs/paper-gaps/agp05_postselected_preparation.tex`.

## Main statements

* `FTQCLean.Tower.Gadgets.support_effT`: the effective fault acts on the qubits of its locations.
* `FTQCLean.Tower.Gadgets.effT_congr`: the effective fault below `U` depends only on the faults
  of the copies below `U`.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ}

variable (G) in
/-- Two locations of `G.compile C` at the same site are above the same location of `C`. -/
theorem fst_eq_of_siteOf_eq {C : Circ Out} {w w' : G.EncLoc C}
    (h : siteOf G C w = siteOf G C w') : w.1 = w'.1 := by
  rcases w with ⟨L, g | ⟨j, e⟩⟩ <;> rcases w' with ⟨L', g' | ⟨j', e'⟩⟩
  · exact Sum.inl_injective h
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inr_ne_inl
  · have h' : (⟨L, j⟩ : Σ L : C.Loc, Fin (C.frag.op L).kind.outArity) = ⟨L', j'⟩ :=
      Sum.inr_injective h
    exact (Sigma.mk.inj_iff.1 h').1

/-- **The effective fault acts on the qubits of its locations**, when every fault of the model
does. -/
theorem support_effT {k : ℕ} {C : Circ Out} (F : G.SLoc R m k C → Symp (G.compile^[k] C).Q F2)
    (hF : ∀ y, Symp.support (F y) ⊆ ((G.compile^[k] C).frag.op y.val.1).support)
    (z : (G.compile^[k] C).Loc) :
    Symp.support (effT G R m k C F z) ⊆ ((G.compile^[k] C).frag.op z).support := by
  obtain ⟨y, hy, he⟩ := exists_effT_eq k C F z
  rw [he, ← hy]
  exact hF y

/-- The placed attempt acts on the qubits of its locations. -/
theorem support_placeAt {k : ℕ} {C : Circ Out}
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2)
    (hF : ∀ y, Symp.support (F y) ⊆ ((G.compile^[k + 1] C).frag.op y.val.1).support)
    (s : Site C) (b : Fin (m + 1)) (y : G.SLoc R m k (G.compile C)) :
    Symp.support (placeAt F s b y) ⊆ ((G.compile^[k] (G.compile C)).frag.op y.val.1).support :=
  hF _

/-- The used attempts placed at every site act on the qubits of their locations. -/
theorem support_placeUsed {k : ℕ} {C : Circ Out}
    (T : (G.SLoc R m k (G.compile C) → Symp (G.compile^[k] (G.compile C)).Q F2) →
      (G.compile^[k] (G.compile C)).Loc → Symp (G.compile^[k] (G.compile C)).Q F2)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2)
    (hF : ∀ y, Symp.support (F y) ⊆ ((G.compile^[k + 1] C).frag.op y.val.1).support)
    (y : G.SLoc R m k (G.compile C)) :
    Symp.support (placeUsed T F y) ⊆ ((G.compile^[k] (G.compile C)).frag.op y.val.1).support :=
  hF _

variable (G R m) in
/-- **The effective fault below `U` depends only on the faults below `U`** (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, Section 14.5.2): two faults of the level `d`
model over `C` that agree at every copy whose ancestor in `C` lies in `U` have the same effective
fault at every location whose ancestor lies in `U`.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem effT_congr (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) :
    ∀ (d : ℕ) (C : Circ Out), C.frag.WellFormed → ∀ (U : Set C.Loc)
      (F F' : G.SLoc R m d C → Symp (G.compile^[d] C).Q F2),
      (∀ y, Symp.support (F y) ⊆ ((G.compile^[d] C).frag.op y.val.1).support) →
      (∀ y, Symp.support (F' y) ⊆ ((G.compile^[d] C).frag.op y.val.1).support) →
      (∀ y, topLoc G d C y.val.1 ∈ U → F y = F' y) →
      ∀ z, topLoc G d C z ∈ U → effT G R m d C F z = effT G R m d C F' z
  | 0, _, _, _, _, _, _, _, h, z, hz => h ⟨(z, Fin.elim0), trivial⟩ hz
  | d + 1, C, hC, U, F, F', hF, hF', h, z, hz => by
    have hC' := hG.wellFormed_compile hC
    -- the used attempts agree at the sites above `U`
    have huse : ∀ w : G.EncLoc C, w.1 ∈ U →
        useAt (effT G R m d (G.compile C)) F (siteOf G C w) =
          useAt (effT G R m d (G.compile C)) F' (siteOf G C w) := by
      intro w hw
      classical
      refine PauliFrame.PrepGadget.select_congr _ _ _ _ fun b => ?_
      refine siteAcc_congr G R hC hanc hfirst d (siteOf G C w) _ _
        (support_effT _ (support_placeAt F hF _ b))
        (support_effT _ (support_placeAt F' hF' _ b)) fun z' _ hz' => ?_
      refine effT_congr hG hanc hfirst d (G.compile C) hC' {w' | siteOf G C w' = siteOf G C w}
        _ _ (support_placeAt F hF _ b) (support_placeAt F' hF' _ b) (fun y hy => ?_) z' hz'
      refine h _ ?_
      change (topLoc G d (G.compile C) y.val.1).1 ∈ U
      rw [fst_eq_of_siteOf_eq G hy]
      exact hw
    refine effT_congr hG hanc hfirst d (G.compile C) hC' {w | w.1 ∈ U} _ _
      (support_placeUsed _ F hF) (support_placeUsed _ F' hF') (fun y hy => ?_) z hz
    have key : ∀ (a a' : Fin (m + 1)) ha ha', a = a' →
        F (liftLoc y a ha) = F' (liftLoc y a' ha') := by
      rintro a _ ha ha' rfl
      exact h _ hy
    refine key _ _ _ _ ?_
    split_ifs
    · exact huse (slotOf y) hy
    · rfl

end Gadgets

end FTQCLean.Tower
