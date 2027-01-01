/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.CNOT.BoundaryAbsorption

/-!
# Clean input wires and faults outside the shared boundary

A clean incoming wire cannot acquire a nonscalar logical map from a leading
EC fault, even with an arbitrary quantum spectator. If both leading ECs are
ideal, their raw records select one pair of incoming sectors before the gate.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.CNOT

def slice (b : Bool) (w : Word) : State →ₗ[ℂ] Ket where
  toFun d x := d (if b then pack w x else pack x w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def encodedWire (b : Bool) (d : State) := ∀ w, slice b w d ∈ code.codeSpace

theorem encoded_wire {d : State} (hd : d ∈ Encoded) (b : Bool) : encodedWire b d := by
  intro w
  have inc : Encoded ≤ code.codeSpace.comap (slice b w) := by
    rw [Encoded, ← CSSCode.span_cosetState_eq_codeSpace]
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hx, hy⟩ := dual_parts hs
    rw [coset_product]
    cases b
    · change (fun x => css.cosetState _ x * css.cosetState _ w) ∈ code.codeSpace
      simp_rw [mul_comm _ (css.cosetState (fun i => s (true, i)) w)]
      exact code.codeSpace.smul_mem (css.cosetState (fun i => s (true, i)) w)
          (css.cosetState_mem_codeSpace hx)
    · change (fun x => css.cosetState _ w * css.cosetState _ x) ∈ code.codeSpace
      exact code.codeSpace.smul_mem (css.cosetState (fun i => s (false, i)) w)
          (css.cosetState_mem_codeSpace hy)
  exact inc hd

/-- The spectator may be outside the code. One scalar suffices for every slice. -/
theorem Boundary.absorbed_clean (r : Boundary) (b : Bool) (c : Circuit) (u : OutputSector) :
    ∃ k : ℂ, ∀ d, encodedWire b d → r.absorbed b c u d = k • d := by
  obtain ⟨k, hk⟩ := logicalRow_clean (r.log b) c u.val
  refine ⟨k, fun d hd => ?_⟩
  funext s
  let word (t : Bool) : Word := fun i => s (t, i)
  have recover : pack (word false) (word true) = s := by funext ⟨t, i⟩; cases t <;> rfl
  cases b
  · have eq := congrFun (hk _ (hd (word true))) (word false)
    change _ = k * d (pack (word false) (word true)) at eq
    exact eq.trans (congrArg (fun z => k * d z) recover)
  · have eq := congrFun (hk _ (hd (word false))) (word true)
    change _ = k * d (pack (word false) (word true)) at eq
    exact eq.trans (congrArg (fun z => k * d z) recover)

theorem both_encoded (A B : EndBlock) (ha : ∀ x, A x ∈ code.codeSpace)
    (hb : ∀ y, B y ∈ code.codeSpace) (d : State) : blocks A B d ∈ Encoded := by
  have h : Encoded.mkQ.comp (blocks A B) = 0 := by
    apply product_ext
    intro x y
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [blocks_product]
    exact tensor_encoded (ha x) (hb y)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h d)

/-- With its sole fault in the shared trailing EC, the producer supplies an encoded
wire immediately before that EC, for either kind of scheduled gate and arbitrary inputs. -/
theorem producer_before_shared (r : Boundary) (t : Transcript) (d : State) (x : Ket) :
    (∀ b, encodedWire b (U *ᵥ r.ideal d)) ∧ H *ᵥ t.branch .ideal x ∈ code.codeSpace := by
  have incoming := both_encoded _ _ r.control.ideal_code r.target.ideal_code d
  exact ⟨encoded_wire (logical_encoded incoming),
    hadamard_encoded (t.ideal_code x)⟩

/-- Both records address the simultaneous joint input, including different
syndromes on the two entangled banks. -/
theorem Boundary.ideal_decodes (r : Boundary) :
    r.ideal = (r.control.amplitude * r.target.amplitude) •
      blocks (decodeAt (sector r.control.first)) (decodeAt (sector r.target.first)) := by
  apply product_ext
  intro x y
  simp only [Boundary.ideal, Boundary.run, LinearMap.smul_apply]
  rw [blocks_product, blocks_product, Transcript.ideal_sector, Transcript.ideal_sector]
  funext s
  simp only [tensorBlock, Pi.smul_apply, smul_eq_mul, decodeAt, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
  ring

/-- The clean-boundary case of decoder insertion, with the actual pair of
leading EC branches. A gate or trailing fault can only enter the residual. -/
theorem Suffix.ideal_inputs (s : Suffix) (r : Boundary) (p : s.AllowedPath)
    (clean : ∀ b, p.val.input b = .ideal) :
    ∃ a : Coeff, ∀ d, s.branch r p d = residual a (U *ᵥ r.ideal d) := by
  let after := (s.run (p.val.output false) (p.val.output true)).comp p.val.gate.matrix.mulVecLin
  have good : after ∈ replacements U.mulVecLin := by
    obtain ⟨p, h⟩ := p
    cases p with
    | ideal =>
      simpa only [after, Path.output, Path.gate, Gate.matrix_ideal] using
        replaces_after_CNOT (s.run_clean .ideal .ideal)
    | fault l F =>
      rcases l with ⟨b, a⟩ | i | ⟨b, a⟩
      · simpa [Path.input] using clean b
      · exact s.gate_fault i F
      · simpa only [after, Path.gate, Gate.matrix_ideal] using
          replaces_after_CNOT (s.run_clean _ _)
  obtain ⟨a, ha⟩ := good
  refine ⟨a, fun d => ?_⟩
  change after (p.val.leading r d) = _
  rw [p.val.leading_eq, clean, clean]
  exact ha _ (both_encoded _ _ r.control.ideal_code r.target.ideal_code d)

end Steane713.Syndrome.CNOT
