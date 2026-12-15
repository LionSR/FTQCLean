/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.HadAncilla
import FTQCSkel.FT.SurfaceUniversal.HadLogic

/-!
# The gadget of the logical Hadamard from the run of its program

Given gadgets `G t` for the steps of `hadProg x` on the register read through `ancEnc` (the spare
`|0̄⟩` patch as the ancilla), the run of the program followed by the Pauli frame `hadFrame` on
the patch of `x` is a gadget of the logical Hadamard on `x` for the encoding `regEnc`:

* its slots are those of the run, its records the coordinates of the eight steps, its bit `0`;
* `HadRun.op_complete`: it is a complete Kraus family (the frame is unitary on one patch);
* `HadRun.fails_witnessed`: it fails when some step fails, with weight `8 β`;
* `HadRun.op_law`: unless it fails, it acts on `regEnc m φ` as a multiple of
  `regEnc m (H_x φ)` (`ancEnc_tens`, `Run.A_law`, `hadFrame_spec`).

The Pauli frame is applied as a noiseless Pauli operator on the patch, as the frames of the
library are (the restriction of `SrcThreshold`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.4.
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery LogicalCompile

section HadRun

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ} {p β : ℝ} (x : κ)
  (G : ∀ t : Fin (hadProg x).length, Gadget (ancEnc m) ((hadProg x).get t).instr.kraus p β)

/-- The records of the run of the Hadamard program: a coordinate of every step. -/
abbrev HadRun.Rec : Type :=
  Fin (hadProg x).length → Option (Σ t : Fin (hadProg x).length, (G t).Rec)

/-- The coordinates of the run for the faulty locations `F` and a record. -/
def HadRun.coords (F : Finset (RunLoc G)) (r : HadRun.Rec x G) :
    Fin (hadProg x).length → RunCoord G :=
  fun t => (F, r t)

/-- The word of recorded bits of the run. -/
noncomputable def HadRun.bits (F : Finset (RunLoc G)) (r : HadRun.Rec x G) :
    Fin (hadProg x).length → F2 :=
  fun t => Run.bit G (HadRun.coords x G F r t)

/-- **The operator of the Hadamard gadget**: the run of the program, then the logical Pauli
frame `hadFrame` of the recorded bits on the patch of `x`. -/
noncomputable def HadRun.op (F : Finset (RunLoc G)) (r : HadRun.Rec x G) :
    Matrix (SurfReg (nPatch κ) m) (SurfReg (nPatch κ) m) ℂ :=
  onPatch (dataPatch x) (LogicalRound.patchPauli m (hadFrame x (HadRun.bits x G F r)).1
      (hadFrame x (HadRun.bits x G F r)).2) *
    runProd (hadProg x).length (Run.A G) (HadRun.coords x G F r)

/-- The failure event of the Hadamard gadget: some executed step fails. -/
def HadRun.fails (θ : Finset (RunLoc G) × HadRun.Rec x G) : Prop :=
  ∃ t, ¬ Run.Good G t (HadRun.coords x G θ.1 θ.2)

/-- **The Hadamard gadget is complete.** -/
theorem HadRun.op_complete (F : Finset (RunLoc G)) (Ψ : SurfReg (nPatch κ) m → ℂ) :
    ∑ r, vecNormSq (HadRun.op x G F r *ᵥ Ψ) = vecNormSq Ψ := by
  classical
  simp only [HadRun.op, ← mulVec_mulVec, vecNormSq_onPatch_mulVec (dataPatch_ne_spareZero x) _
    (LogicalRound.vecNormSq_patchPauli_mulVec _ _)]
  rw [← sum_vecNormSq_runProd_eq (hadProg x).length (Run.A G) Prod.fst (Run.A_causal G)
    (fun t ω f ψ => by convert Run.A_complete G t ω f ψ) (fun _ => F) Ψ]
  refine sum_nbij' (fun r t => (F, r t)) (fun ω t => (ω t).2)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun ω hω => funext fun t => ?_) fun _ _ => rfl
  exact Prod.ext ((mem_filter.mp hω).2 t).symm rfl

/-- **The failure of the Hadamard gadget is witnessed** with weight `|hadProg x| β`. -/
theorem HadRun.fails_witnessed :
    Witnessed (fun θ : Finset (RunLoc G) × HadRun.Rec x G => θ.1) (fun _ => p) Finset.univ
      (HadRun.fails x G) ((hadProg x).length * β) := by
  classical
  obtain ⟨Fam, -, hw, he⟩ := Witnessed.biUnion_of_disjoint (path := Run.path G)
    (ρ := fun _ => p) (E := fun t ω => ¬ Run.Good G t ω) (b := fun _ => β) univ
    (R := fun t => univ.map ⟨Sigma.mk t, sigma_mk_injective⟩)
    (fun t _ s _ hts => disjoint_left.mpr fun l hl hl' => hts <| by
      obtain ⟨x, -, rfl⟩ := mem_map.mp hl
      obtain ⟨y, -, hy⟩ := mem_map.mp hl'
      exact (congrArg Sigma.fst hy).symm)
    fun t _ => Run.witnessed_not_good G t
  refine ⟨Fam, fun _ _ => subset_univ _, fun θ ⟨t, ht⟩ => ?_, ?_⟩
  · obtain ⟨f, hf, hfp⟩ := hw (HadRun.coords x G θ.1 θ.2) ⟨t, mem_univ _, ht⟩
    exact ⟨f, hf, hfp.trans fun l hl => (mem_filter.mp hl).2⟩
  · simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using he

/-- **The law of the Hadamard gadget**: unless some step fails, the gadget acts on encoded
states as a multiple of the encoded Hadamard on `x`. -/
theorem HadRun.op_law (F : Finset (RunLoc G)) (r : HadRun.Rec x G)
    (h : ¬ HadRun.fails x G (F, r)) :
    ∃ c : ℂ, ∀ φ : (κ → F2) → ℂ,
      HadRun.op x G F r *ᵥ regEnc m φ = c • regEnc m ((LInstr.had x).kraus 0 *ᵥ φ) := by
  obtain ⟨c, hc⟩ := hadFrame_spec x (HadRun.bits x G F r)
  refine ⟨(∏ t, Run.c G t (HadRun.coords x G F r)) * c *
    sgn ((hadFrame x (HadRun.bits x G F r)).1 * (hadFrame x (HadRun.bits x G F r)).2),
    fun φ => ?_⟩
  have hrun : runProd (hadProg x).length (Run.A G) (HadRun.coords x G F r) *ᵥ
      ancEnc m (LogicalCompile.tens φ (Pi.single 0 1)) =
      (∏ t, Run.c G t (HadRun.coords x G F r)) •
        ancEnc m (progProd (hadProg x) (HadRun.bits x G F r) *ᵥ
          LogicalCompile.tens φ (Pi.single 0 1)) :=
    ofFn_reverse_prod_mulVec_enc (ancEnc m) _ _ _ _
      (fun t φ => Run.A_law G t _ (by_contra fun ht => h ⟨t, ht⟩) φ) _
  rw [HadRun.op, ← mulVec_mulVec, ← ancEnc_tens, hrun, hc, map_smul, ancEnc_tens, mulVec_smul,
    mulVec_smul, LogicalRound.onPatch_patchPauli_regEnc, pauliAt_mulVec_pauliAt, map_smul,
    smul_smul, smul_smul]
  simp [LInstr.kraus]

/-- **The gadget of the logical Hadamard on `x`** from gadgets of the steps of `hadProg x` on
the register with the ancilla: weight `|hadProg x| β = 8 β`. -/
noncomputable def hadGadget :
    Gadget (regEnc m) (LInstr.had x).kraus p ((hadProg x).length * β) where
  Slot := RunLoc G
  Rec := HadRun.Rec x G
  decEqRec := Classical.decEq _
  bit _ := 0
  op := HadRun.op x G
  complete := HadRun.op_complete x G
  fails := HadRun.fails x G
  witnessed := HadRun.fails_witnessed x G
  law F r h := HadRun.op_law x G F r h

end HadRun

end SurfaceComputation
