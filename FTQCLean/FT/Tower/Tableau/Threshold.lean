/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Threshold
import FTQCLean.FT.Tower.Tableau.Gadgets

/-!
# The threshold theorem from tableau certificates

The hypotheses `Gadgets.IsLogical` and `Gadgets.IsLogical.SupportedIn` of the threshold theorem
for concatenated gadgets (`Gadgets.toleratesRate_iterate`) follow from certificates per fragment
at frame `0` (`Gadgets.TableauCert0`) whose detector-consistent records lie in the records `R k`
and `Rec` on which the frame rules are additive. The remaining hypotheses are unchanged.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3; Aliferis–Gottesman–Preskill, quant-ph/0504218, §3–§5.

## Main statements

* `FTQCLean.Tower.Gadgets.toleratesRate_iterate_of_tableauCert0`: the threshold theorem.
* `FTQCLean.Tower.Gadgets.totalVariationDistance_out_ideal_le_iterate_of_tableauCert0`: the
  accuracy at level `l`.
-/

open Finset

namespace FTQCLean.Tower.Gadgets

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]
  {G : Gadgets} {V : Submodule F2 (Symp G.B F2)}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
  {Rec : Set (G.ec.Loc → F2)}

/-- **The threshold theorem for concatenated gadgets with tableau certificates** (Gottesman,
Theorem 10.4, for `t = 1`): `Gadgets.toleratesRate_iterate` with the fault-free behaviour of the
fragments given by certificates at frame `0` whose detector-consistent records are among the
records on which the frame rules are additive. -/
theorem toleratesRate_iterate_of_tableauCert0 (hG : G.IsWellFormed) (hFT : G.IsFT V w T ideal)
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (Θ : G.TableauCert0)
    (hR : ∀ k, Θ.R k ⊆ R k) (hRec : Θ.Rec ⊆ Rec) (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed)
    {p : ℝ} (hp : 0 ≤ p) (hθ : (G.exRecBound.choose 2 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  toleratesRate_iterate hG hFT hlog hT (Θ.isLogical hT) (Θ.supportedIn_of hT R Rec hR hRec) C₀
    hC₀ hp hθ

/-- **The accuracy of the level `l` of the tower with tableau certificates** (Gottesman,
Theorem 10.4 and eq. (14.57), `t = 1`): `Gadgets.totalVariationDistance_out_ideal_le_iterate`
under the hypotheses of `Gadgets.toleratesRate_iterate_of_tableauCert0`. -/
theorem totalVariationDistance_out_ideal_le_iterate_of_tableauCert0 (hG : G.IsWellFormed)
    (hFT : G.IsFT V w T ideal) (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hT : G.IsTracked R Rec) (Θ : G.TableauCert0) (hR : ∀ k, Θ.R k ⊆ R k) (hRec : Θ.Rec ⊆ Rec)
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p ≤ 1) (l : ℕ)
    (ν : AdvNoise (pauliModel (G.compile^[l] C₀)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (pauliModel C₀).ideal ≤
      Fintype.card C₀.frag.Loc * (p * ((G.exRecBound.choose 2 : ℝ) * p) ^ (2 ^ l - 1)) :=
  totalVariationDistance_out_ideal_le_iterate hG hFT hlog hT (Θ.isLogical hT)
    (Θ.supportedIn_of hT R Rec hR hRec) C₀ hC₀ hp hθ l ν hν

end FTQCLean.Tower.Gadgets
