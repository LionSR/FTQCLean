/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Coh
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragLevel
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
  intro Φ r j cut hgood
  have hc : Λ.FewFaults Φ t j cut :=
    Layout.fewFaults_of_card_le (Nat.le_of_lt_succ (not_le.1 fun h => hgood (Or.inl h)))
  -- no fragile location of the gadget is faulty
  have hfr : Disjoint (gadFaults Φ j) (frag j) :=
    Finset.disjoint_left.2 fun a ha haf => hgood (Or.inr ⟨a, haf, Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 ha).2, (Λ.W.inExRec_gad (Lg := fun _ => Lg) j cut j a).2 rfl⟩⟩)
  exact exists_cohGoodData_of_fewFaults Q rfl rfl hσf hff
    (p := fun b N s => IsECx Q cl b t N s) (fun _ _ _ hs h => h.1.ecrp hs) r hc
    (fun k => (r.ec_adm k).2) ((r.gad_adm j).2.2 hfr) fun K hG hK =>
      rectX_correct Q cl hG (hout j) hc.1 K hK

end BlockCode

end HilbertMB
