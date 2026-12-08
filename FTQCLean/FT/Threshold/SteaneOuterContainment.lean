/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneOuterLocations

/-! # Support and fixed-record recovery through the noisy two-level factory

The same inner coordinate can occur on many outer blocks. Containment is in
the union of affected inner columns over the original charged locations.
The proof applies even to many faults confined to one such column. -/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Extraction Steane713.Ancilla.Preparation.Nested

namespace Steane713.Ancilla.Preparation.Outer

def Supported (E : Frames) (s : Finset Wire) : Prop := ∀ j, (E j).support ⊆ s

private theorem mul_sub (P Q : Pauli Wire) (s : Finset Wire)
    (hp : P.support ⊆ s) (hq : Q.support ⊆ s) : (P*Q).support ⊆ s := by
  have lift (R : Pauli Wire) : R ∈ GenPauli.supportedOn (s : Set Wire) ↔ R.support ⊆ s :=
    GenPauli.mem_supportedOn_iff_support
  apply (lift _).mp
  exact (GenPauli.supportedOn (s : Set Wire)).mul_mem ((lift _).mpr hp) ((lift _).mpr hq)

private theorem mul_supported {E F : Frames} {s : Finset Wire}
    (h : Supported E s) (k : Supported F s) : Supported (E*F) s :=
  fun j => mul_sub _ _ _ (h j) (k j)

private theorem sources {l : Labels} {s : Finset Wire} (hit : ∀ j i, l j i ≠ 1 → i ∈ s) :
    Supported (words l) s := by
  intro j i hi
  apply hit j i
  intro eq
  simp [words,BareRead.whole,signed,BareRead.exponents,PauliHistory.pauli,xz,
    GenPauli.mem_support,eq] at hi

private theorem encoder_supported (l : Clocks) (s : Finset Wire)
    (src : ∀ k, Supported (words (l k)) s) : Supported (added l) s := by
  have run (ks : List (Fin 9)) (E : Frames) (he : Supported E s) :
      Supported (ks.foldl (fun F k => words (l k) * moved (outerPair k) F) E) s := by
    induction ks generalizing E with
    | nil => exact he
    | cons k ks ih => exact ih _ (mul_supported (src _) (moved_support _ _ _ he))
  exact run ticks 1 fun j i hi => by simp [GenPauli.mem_support] at hi

private theorem turned {s : Finset Wire} (a : Axis) (E : Frames)
    (h : Supported E s) : Supported (fun j => inBasis a (E j)) s := by
  cases a
  · exact h
  · intro j i hi
    apply h j
    simpa [inBasis,GenPauli.mem_support,Pauli.transversalHFun,or_comm] using hi

/-- Both the surviving output and the destructive verifier inherit the
same support bound. A joint fault on a check CNOT is charged once. -/
theorem final_support (h : History) (a : Axis) {Φ : Finset Address} (ins : Confined h Φ) :
    Supported (outputFrame h a) (affected h Φ) ∧ Supported (detectorFrame h) (affected h Φ) := by
  let s := affected h Φ
  have onsite {l : Address} (hl : l ∈ Φ) : columns h l ⊆ s := subset_biUnion_of_mem _ hl
  have lower (b : Bool) : Supported (inputFrames (h.lower b)) s := by
    intro j
    by_cases empty : (h.lower b j).path = ∅
    · rw [inputFrames,empty_seed empty,clean_frame]
      exact fun i hi => by simp [GenPauli.mem_support] at hi
    · obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
      exact onsite (ins.lower b j k hk)
  have enc (b : Bool) : Supported (beforeCheck h b) s := by
    apply mul_supported _ (transported_support _ _ (lower b))
    apply encoder_supported
    intro k
    apply sources
    intro j i nz
    exact onsite (ins.encoder b k j i nz) (by simp [columns])
  have pair (b : Bool) : Supported (checked h b) s := by
    apply mul_supported
    · exact sources fun j i nz => onsite (ins.check b j i nz) (by simp [columns])
    · intro j
      apply WaitHistory.Gate.prop_support .cnot _ b _ rfl
      intro t _
      cases t <;> exact enc _ j
  have last (b : Bool) : Supported (words (h.last b)) s :=
    sources fun j i nz => onsite (ins.last b j i nz) (by simp [columns])
  exact ⟨mul_supported (last false) (turned a _ (pair false)),mul_supported (last true) (pair true)⟩

theorem check_accepts {F : Frames} {s : Finset Wire} (sub : Supported F s) (one : s.card ≤ 1) :
    accepts (decoded fun j => (F j).x) = true := by
  have eq : decoded (fun j => (F j).x) = 0 := by
    funext j
    have ok := WaitHistory.readable_small (F j) ((card_le_card (sub j)).trans one)
    simp [decoded,BareRead.reported,WaitHistory.correctWord,WaitHistory.Readable] at ok ⊢
    simp [ok,PauliHistory.parity]
  rw [eq]
  decide +kernel

theorem good_result (h : History) (a : Axis) {Φ : Finset Address} (ins : Confined h Φ)
    (few : (affected h Φ).card ≤ 1) : (historyFlags h).check = true ∧
      ∀ j, (normal (outputFrame h a j)).val = Pauli.scalar (outputFrame h a j).phase := by
  obtain ⟨out,ver⟩ := final_support h a ins
  constructor
  · simp only [historyFlags]
    exact @check_accepts (detectorFrame h) (affected h Φ) ver few
  · intro j
    apply small_normal (P := outputFrame h a j)
    exact (card_le_card (out j)).trans few

/-- An accepted lower batch and one total charged address guarantee a good
outer verification. The comparison removes the seven actual Hamming
representatives and retains each residual central phase. -/
theorem one_fault_branch (h : History) (p : Paths h) (a : Axis)
    (q : Wire → CNOT.Gate.ideal.circuit.Index)
    (r : FinishPath a (h.last false)) (m : Words) (d : Old × Old → ℂ) {Φ : Finset Address}
    (ins : Confined h Φ) (one : Φ.card ≤ 1) (ok : LowerOK h) :
    let E := outputFrame h a
    (historyFlags h).check = true ∧
    frameMatrix (recovery fun j => syndromeOf (E j)) *ᵥ branch h p a q r m d =
      (d (oldPair h p) * lowerWeight h p * applyFrames (detectorFrame h) zero m *
        ∏ j, Pauli.phaseChar (E j).phase) • target a := by
  obtain ⟨det,res⟩ := good_result h a ins (affected_one h ins one ok)
  refine ⟨det,?_⟩
  rw [branch_eq,mulVec_smul,recover_frames _ _ res,smul_smul]

end Steane713.Ancilla.Preparation.Outer
