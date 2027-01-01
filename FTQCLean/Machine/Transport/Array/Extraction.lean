/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Coherent
import FTQCLean.Machine.Transport.Array.Records

/-!
# A complete CSS syndrome instrument on a moving atom array

The input has zero ancillary bits, the schedule returns to the original layout, every
measured atom is discarded, and outcomes are in bijection with the check strings.
Every coarse graining gives the corresponding sum of the exact projective data maps.
-/

open Finset Matrix ConstantOverheadCSS ExtractionSchedule

namespace AtomArray.Transport

variable {A Q B : Type} [Fintype A] [DecidableEq A] [Fintype Q] [DecidableEq Q]

/-- The complete nondemolition measurement of a Pauli family. Records may appear in
a different order from the check labels. No independence or nonempty-sector assumption. -/
def Extracts (M : B → Pauli Q) (c : FlatCircuit A) (g f : Q ↪ A) (a : A → F2) : Prop :=
  ∃ e : (Fin c.numMeas → F2) ≃ (B → F2), ∀ S ρ,
    (dataFamily c g f a S).map ρ =
      ∑ r ∈ S, (Pauli.syndromeSpace M (e r)).projMatrix * ρ *
        (Pauli.syndromeSpace M (e r)).projMatrix

/-- Selecting the zero syndrome gives the test used by the time converse. -/
theorem Extracts.projector {M : B → Pauli Q} {c : FlatCircuit A} {g f : Q ↪ A} {a : A → F2}
    (h : Extracts M c g f a) {C : StabCode Q} (hM : C.IsGeneratedBy M) :
    ∃ S, (dataFamily c g f a S).map 1 = C.projector := by
  obtain ⟨e, he⟩ := h
  refine ⟨{e.symm 0}, ?_⟩
  rw [he, sum_singleton, Equiv.apply_symm_apply, hM.syndromeSpace_zero, Matrix.mul_one,
    Submodule.projMatrix_mul_self, C.projector_eq_projMatrix]

variable {X Z : Type} [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
  {HX : Matrix X Q F2} {HZ : Matrix Z Q F2} {S : ℕ}
  {τX : X → Q → Fin S} {τZ : Z → Q → Fin S} {t u : ℕ}
  {F ticks : ℕ → ℕ} {params : Params}

private theorem branch_extraction {c : FlatCircuit (Wire Q X Z)}
    (h0 : c.numMeas = 0) (hc : zeroOp c * initAncilla .inl 0 = extractor HX HZ)
    (s : X ⊕ Z → F2) :
    (FlatCircuit.branchOp (c ++ readoutLayer (auxiliary Q (X ⊕ Z))) (record c h0 s)) *
        initAncilla .inl 0 =
      initAncilla .inl (Sum.elim 0 s) *
        (Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) s).projMatrix := by
  let qs := auxiliary Q (X ⊕ Z)
  change FlatCircuit.branchOp (c ++ readoutLayer qs)
    ((FlatCircuit.splitRecord c (readoutLayer qs)).symm (0, bits qs (Sum.elim 0 s))) *
      initAncilla .inl 0 = _
  rw [FlatCircuit.branchOp_splitRecord_symm, Matrix.mul_assoc]
  change (readoutLayer qs).branchOp _ * (zeroOp c * initAncilla .inl 0) = _
  rw [hc, extractor, Matrix.mul_sum]
  rw [sum_eq_single_of_mem s (mem_univ _) (by
    intro m _ hne
    rw [← Matrix.mul_assoc, readoutLayer_init]
    simp [hne])]
  rw [← Matrix.mul_assoc, readoutLayer_init]
  simp

/-- Measurement of the ancillas of the coherent extractor gives the exact syndrome
instrument, with the original input and output data carriers. -/
theorem extracts_of_coherent {c : FlatCircuit (Wire Q X Z)}
    (h0 : c.numMeas = 0) (hc : zeroOp c * initAncilla .inl 0 = extractor HX HZ) :
    Extracts (CSSCode.checkGenerators HX HZ)
      (c ++ readoutLayer (auxiliary Q (X ⊕ Z))) .inl .inl 0 := by
  let e := record c h0
  let K := fun r ↦ (Pauli.syndromeSpace (CSSCode.checkGenerators HX HZ) (e.symm r)).projMatrix
  refine ⟨e.symm, fun T ρ ↦ ?_⟩
  rw [dataFamily_map_resolved _ _ _ _ (fun r ↦ Sum.elim 0 (e.symm r)) K (by
    intro r
    obtain ⟨s, rfl⟩ := e.surjective r
    simp only [K, Equiv.symm_apply_apply]
    exact branch_extraction h0 hc s)]
  simp only [K, Submodule.conjTranspose_projMatrix]

/-- Duration allowance for an entire round, including the return from readout. -/
def roundTime (params : Params) (t S : ℕ) (ticks : ℕ → ℕ) : ℕ :=
  S * layerTime params t ticks + 2 * params.tRaman + 2 * ticks 0 +
    2 * ticks (t + 1) + params.tMeasure

/-- **Complete physical CSS syndrome extraction.** Return every atom, including the
measured ancillas. This is an ideal projective instrument on all input matrices. -/
theorem ArraySpec.extraction (h : ArraySpec params t u F ticks)
    (p : Wire Q X Z ↪ Slot (t + 1)) (hN : Fintype.card (Wire Q X Z) ≤ 4 ^ t)
    (hXZ : HX * HZᵀ = 0) (hm : IsMeasuringCSS HX HZ τX τZ) :
    ∃ c : FlatCircuit (Wire Q X Z),
      Implements params u F (footprint t) (centre p) (centre p) c
        (S * (48 * (t + 1) + 5) + 7) (roundTime params t S ticks) ∧
      Extracts (CSSCode.checkGenerators HX HZ) c .inl .inl 0 := by
  obtain ⟨c, hc, h0, hop⟩ := h.toGridSpec.coherent (square_subset_footprint t) p hN hXZ hm
  have hm' := h.readoutLayer p auxiliary_nodup
  exact ⟨_, (hc.append hm').mono (by omega) (by unfold roundTime; omega),
    extracts_of_coherent h0 hop⟩

end AtomArray.Transport
