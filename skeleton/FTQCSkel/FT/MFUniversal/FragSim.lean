/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadCoh
import FTQCSkel.FT.MFUniversal.FragLevel

/-!
# Theorem 14.1 up to the labels with fragile gadgets (Sections 13.5, 15.3.1)

Gottesman, Section 13.5 with Section 15.3.1: the gadget that prepares an encoded magic state
is not fault tolerant; one fault in it may leave an encoded error. In the simulation `FT(C)` of
a channel circuit by blocks with two codes (`BlockCode.mbSimCohX`) the gadget of a location
`j` is therefore only required to satisfy the gate properties when none of its fragile
locations `frag j` is faulty. The exRecs with at most `t` faults, none at a fragile location
of the gadget, are still correct up to the labels.

## Main definitions

* `BlockCode.mbSimCohXF`: the simulation with fragile gadget locations.

## Main statements

* `BlockCode.mbSimCohXF_correctL`: Theorem 14.1 up to the labels for the criterion
  `fragCount frag t`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 15.3.1, Definitions 10.17, 10.18, Theorem 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]

variable (Q : B → BlockCode Y Lb Rb) (cl : B → Bool)

/-- **The simulation `FT(C)` of a channel circuit by blocks with the codes `Q b`, the blocks
`cl` classical, with fragile gadget locations**: as `BlockCode.mbSimCohX`, the gadget of the
location `j` acting on the blocks of `j` and satisfying the GPP and the GCP up to the labels
when none of its fragile locations `frag j` is faulty. -/
noncomputable def mbSimCohXF {n : ℕ} {Out : Type} (C : ChCircuit n (B → Lb) Out) {Lk : Type}
    (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [DecidableEq Lg]
    (frag : Fin (n + 2) → Finset Lg) (σ0 : Matrix (B → Rb) (B → Rb) ℂ)
    (hσ0 : σ0.PosSemidef) (hσ1 : σ0.trace = 1) :
    MBSim C.shadow Λ (fun _ : B => Y) (B → Rb) Le Lg where
  dec := fDec Q
  dec_isometry := fDec_isometry Q
  dec_unitary := fDec_unitary Q
  initState := (fDec Q)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ σ0) * fDec Q
  initEnv := σ0
  initEnv_psd := hσ0
  initEnv_trace := hσ1
  dec_initState := by
    simp only [← Matrix.mul_assoc, fDec_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, fDec_unitary, Matrix.mul_one]
    rfl
  admEC k Fs K := K.IsTP ∧
    ∀ a, ∃ N, K.op a = place1 (Λ.lblk k) N ∧ IsECx Q cl (Λ.lblk k) t N Fs.card
  admGad j Fs K := K.IsTP ∧ SuppOn K (Λ.blk j) ∧
    (Disjoint Fs (frag j) → ∀ a, IsGaCoh Q t (Λ.blk j) (C.gate j) (K.op a) Fs.card)
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC k _ _ h a := by
    obtain ⟨N, hN, -⟩ := h.2 a
    rw [hN]
    exact isSupportedOn_place1 _ _
  supp_of_admGad _ _ _ h := h.2.1

variable {n : ℕ} {Out : Type} {C : ChCircuit n (B → Lb) Out} {Lk : Type} [Fintype Lk]
  [DecidableEq Lk] {Λ : Layout n B Lk} {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {frag : Fin (n + 2) → Finset Lg}
  {σ0 : Matrix (B → Rb) (B → Rb) ℂ} {hσ0 : σ0.PosSemidef} {hσ1 : σ0.trace = 1}

omit [Fintype Lk] in
variable {Q cl} in
-- SKEL unit=g15.mx_real size=S route=copy of listK_op_eqX (uses ec_adm only)
/-- **The EC gadgets of links on distinct blocks compose to a product operator**, each factor
the identity or an EC gadget of the code of its block. -/
theorem listK_op_eqXF {Φ : Finset (Site n Lk Le Lg)}
    (r : (mbSimCohXF Q cl C Λ t Le Lg frag σ0 hσ0 hσ1).Realization Φ)
    (s : Finset Lk) (hs : ∀ k ∈ s, ∀ k' ∈ s, Λ.lblk k = Λ.lblk k' → k = k')
    (a : (r.listK s).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.listK s).op a = piKron K ∧
      ∀ c, K c = 1 ∨
        ∃ k ∈ s, Λ.lblk k = c ∧ IsECx Q cl c t (K c) (ecFaults Φ k).card := by
  sorry

-- SKEL unit=g15.mx_real size=M route=copy of mbSimCohX_correctL; no fragile fault gives gad_adm
/-- **Theorem 14.1 for blocks with different codes and fragile gadgets, up to the labels, with
local filters** (Gottesman, Theorem 14.1, eqs. (14.9)–(14.14), with Sections 13.5, 15.3.1):
for the simulation with fragile gadget locations and any initial syndrome state passing the
`0`-filters, every exRec with at most `t` faults, none of them at a fragile location of its
gadget, is correct up to the labels. -/
theorem mbSimCohXF_correctL (hff : Λ.FedOrFresh)
    (hσf : ∀ b, place1 b ((Q b).filt 0) * σ0 = σ0)
    (hout : ∀ j u g, clProj cl (Λ.blk j) u * (C.gate j).op g ∈
      Submodule.span ℂ (Set.range (C.gate j).op)) :
    (mbSimCohXF Q cl C Λ t Le Lg frag σ0 hσ0 hσ1).CorrectCohL (fragCount frag t) := by
  sorry

end BlockCode

end HilbertMB
