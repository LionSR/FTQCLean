/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.NoiselessSim

/-!
# The records of the fault-free encoded register circuit

The register form of `FTQCLean.FT.Tower.Gadgets.Noiseless.Support`: for logical register gadgets
(`RGadgets.IsLogical`), a record of nonzero ideal law of the encoded circuit has nonzero weight
at every rectangle along the decoder run (`RGadgets.IsLogical.wt_ne_zero`), so every fragment has
a nonzero junk state at its record. If the junk states of the fragments are supported on records
that, corrected by the flip of the input frame, lie in `R k` and `Rec`
(`RGadgets.IsLogical.SupportedIn`), the records of nonzero law of the encoded circuit are ideal
(`RGadgets.IsLogical.SupportedIn.recordsIdeal`). This is the field `support` of
`RGadgets.RCertificateT`, derived from a statement about single fragments.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (the ideal decoder sees the code
space); Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2;
Yamasaki–Koashi, arXiv:2207.08826v3, the gadgets of `Q_{r_l}` on registers.

## Main definitions

* `FTQCLean.Tower.RGadgets.IsLogical.SupportedIn`: junk states supported on ideal records.

## Main statements

* `FTQCLean.Tower.RGadgets.IsLogical.wt_ne_zero`: a record of nonzero law has nonzero weight at
  every rectangle.
* `FTQCLean.Tower.RGadgets.IsLogical.SupportedIn.recordsIdeal`: the records of nonzero law of
  the encoded circuit are ideal.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace FTQCLean.Tower

open Noiseless

namespace RGadgets

variable {μ : Type} [Fintype μ] [DecidableEq μ] {G : RGadgets μ} {Out : Type} {C : Circ Out}

namespace IsLogical

variable (H : G.IsLogical) (s : G.toGadgets.EncLoc C → F2)

/-- From weight `0`, the encoded vector after the remaining rectangles vanishes. -/
theorem vecNormSq_listOp_eq_zero : ∀ (ℓ : List C.Loc) (f : C.Q → Symp G.toGadgets.B F2)
    (Φ : (G.toGadgets.EncQ C → F2) → ℂ) (ψ : (C.Q → μ → F2) → ℂ), H.Inv ℓ f 0 Φ ψ →
      vecNormSq (listOp (fun L => G.toGadgets.rectOp C L (G.toGadgets.rectRec C s L)) ℓ *ᵥ Φ) = 0
  | [], f, Φ, ψ, h => by
    rw [listOp_nil, one_mulVec, H.inv_vecNormSq_eq h, zero_mul]
  | L :: ℓ, f, Φ, ψ, h => by
    have h' := H.inv_step L ℓ f 0 Φ ψ (G.toGadgets.rectRec C s L) h
    rw [zero_mul] at h'
    rw [listOp_cons, ← mulVec_mulVec]
    exact vecNormSq_listOp_eq_zero ℓ _ _ _ h'

/-- **A record of nonzero law has nonzero weight at every rectangle** along the decoder run (the
register form of `Gadgets.SimRel.wt_ne_zero`). -/
theorem wt_ne_zero : ∀ (ℓ : List C.Loc) (f : C.Q → Symp G.toGadgets.B F2) (c : ℝ)
    (Φ : (G.toGadgets.EncQ C → F2) → ℂ) (ψ : (C.Q → μ → F2) → ℂ), H.Inv ℓ f c Φ ψ →
      vecNormSq (listOp (fun L => G.toGadgets.rectOp C L (G.toGadgets.rectRec C s L)) ℓ *ᵥ Φ) ≠ 0 →
      ∀ pre L post, ℓ = pre ++ L :: post →
        H.wt L (pre.foldl (fun f L =>
          (G.toGadgets.frameStep C L f (G.toGadgets.rectRec C s L)).1) f)
          (G.toGadgets.rectRec C s L) ≠ 0
  | [], _, _, _, _, _, _, pre, _, _, hℓ => by simp at hℓ
  | L₀ :: ℓ, f, c, Φ, ψ, h, hne, pre, L, post, hℓ => by
    have h' := H.inv_step L₀ ℓ f c Φ ψ (G.toGadgets.rectRec C s L₀) h
    rw [listOp_cons, ← mulVec_mulVec] at hne
    rcases pre with _ | ⟨L₁, pre⟩
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hℓ
      intro hw
      have hw0 : H.wt L₀ f (G.toGadgets.rectRec C s L₀) = 0 := hw
      rw [hw0, mul_zero] at h'
      exact hne (H.vecNormSq_listOp_eq_zero s ℓ _ _ _ h')
    · obtain ⟨rfl, hℓ'⟩ := List.cons_eq_cons.1 hℓ
      exact wt_ne_zero ℓ _ _ _ _ h' hne pre L post hℓ'

/-- **The junk states of the register fragments are supported on ideal records** (the register
form of `Gadgets.IsLogical.SupportedIn`): a record of a fragment at which its junk state is
nonzero, corrected by the flip of the input frame of the fragment, lies in `R k` for a gate
fragment of kind `k` and in `Rec` for error correction. Each field is a statement about one
fixed fragment. -/
structure SupportedIn (R : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2))
    (Rec : Set (G.toGadgets.ec.Loc → F2)) : Prop where
  /-- Gate fragments that are not measurements; a preparation is only entered with the initial
  frame `0`. -/
  gate : ∀ k, ¬k.IsMeas → ∀ fin t, (k.IsPrep → fin = 0) → H.gateJunk k fin t ≠ 0 →
    t + (G.toGadgets.gate k).flipIn (extendInl fin) 0 ∈ R k
  /-- Measurement fragments. -/
  meas : ∀ k, k.IsMeas → ∀ fin t, H.measJunk k fin t ≠ 0 →
    t + (G.toGadgets.gate k).flipIn (extendInl fin) 0 ∈ R k
  /-- Error correction. -/
  ec : ∀ f t, H.ecJunk f t ≠ 0 → t + G.toGadgets.ec.flipIn (extendInl f) 0 ∈ Rec

/-- **The records of nonzero law of the encoded register circuit are ideal** (the register form
of `Gadgets.IsLogical.SupportedIn.recordsIdeal`; Aliferis–Gottesman–Preskill, §3). -/
theorem SupportedIn.recordsIdeal {R : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2)}
    {Rec : Set (G.toGadgets.ec.Loc → F2)} {H : G.IsLogical} (hS : H.SupportedIn R Rec)
    (hC : C.frag.WellFormed) (s : G.toGadgets.EncLoc C → F2)
    (hs : (G.toGadgets.compile C).frag.recLaw s ≠ 0) : G.toGadgets.RecordsIdeal R Rec C s := by
  intro L
  obtain ⟨A, B, hAB, hA⟩ : ∃ A B, C.frag.order = A ++ L :: B ∧ Gadgets.preLoc L = A :=
    ⟨_, _, (List.eq_takeWhile_append_cons (C.frag.mem_order L)).choose_spec, rfl⟩
  have hne : vecNormSq (listOp (fun L => G.toGadgets.rectOp C L (G.toGadgets.rectRec C s L))
      C.frag.order *ᵥ Gadgets.vac (G.toGadgets.EncQ C)) ≠ 0 := by
    intro h0
    apply hs
    rw [(G.toGadgets.compile C).frag.recLaw_eq_vecNormSq s]
    refine Eq.trans ?_ h0
    rw [G.toGadgets.locOp_compile C s]
    rfl
  have hw := H.wt_ne_zero s _ _ _ _ _ (H.inv_init hC) hne A L B hAB
  have hfr : A.foldl (fun f L => (G.toGadgets.frameStep C L f
      (G.toGadgets.rectRec C s L)).1) (fun _ => 0) =
      (Gadgets.decState s (Gadgets.preLoc L)).1 := by
    rw [hA, Gadgets.decState, Gadgets.foldl_decodeStep_fst]
  rw [hfr] at hw
  rw [wt] at hw
  obtain ⟨hg, hec⟩ := mul_ne_zero_iff.1 hw
  refine ⟨?_, fun j => ?_⟩
  · unfold gateWt at hg
    by_cases hm : (C.frag.op L).kind.IsMeas
    · rw [ite_eq_left hm] at hg
      exact hS.meas _ hm _ _ (Gadgets.IsLogical.ne_zero_of_vecNormSq_ne_zero hg)
    · rw [ite_eq_right hm] at hg
      exact hS.gate _ hm _ _ (Gadgets.decFin_eq_zero_of_isPrep hC s)
        (Gadgets.IsLogical.ne_zero_of_vecNormSq_ne_zero hg)
  · exact hS.ec _ _ (Gadgets.IsLogical.ne_zero_of_vecNormSq_ne_zero
      (prod_ne_zero_iff.1 hec j (mem_univ j)))

end IsLogical

end RGadgets

end FTQCLean.Tower
