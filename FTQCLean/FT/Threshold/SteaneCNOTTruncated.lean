/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneCNOTResidual

/-!
# Physical replacement of a partly truncated Steane CNOT

The coefficients for one allowed faulty address are common to all logical inputs
and reference amplitudes. The continuation may act jointly on the two outputs
and the reference, including the EC delegated from either output.
-/

open Finset Matrix Steane713.Ancilla
open Steane713.Syndrome.HadamardRect (Shift)
open Steane713.Syndrome.Layout.ThreeRound (Address Circuit)

universe u v

namespace Steane713.Syndrome.CNOT.Suffix

theorem propagated (s : Suffix) (target : Bool) (e : Shift) :
    (s.run .ideal .ideal).comp (U.mulVecLin.comp (sideError target e)) ∈
      replacements U.mulVecLin := by
  obtain ⟨P, Q, hp, hq, he⟩ := propagated_side target e
  have term := s.correct_product (errorOp P Q) (Pauli.toMatrix P).mulVecLin
    (Pauli.toMatrix Q).mulVecLin (error_product P Q)
    (fun _ _ => act_mem hp _) (fun _ _ => act_mem hq _)
  refine replaces_of_agree (replaces_after_CNOT term) fun d _ => ?_
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
  exact congrArg (s.run .ideal .ideal) (he d)

theorem leading (s : Suffix) (r : Boundary) (b : Bool) (c : Circuit) :
    (s.run .ideal .ideal).comp (U.mulVecLin.comp (r.onSide b c)) ∈ replacements U.mulVecLin := by
  obtain ⟨a, ha⟩ := r.side_expansion b c
  let term e := (s.run .ideal .ideal).comp (U.mulVecLin.comp (sideError b e))
  have hs : (∑ e, a e • term e) ∈ replacements U.mulVecLin :=
    (replacements _).sum_mem fun e _ => (replacements _).smul_mem _ (s.propagated b e)
  apply replaces_of_agree hs
  intro d hd
  simp [term, ha d hd]

theorem gate_fault (s : Suffix) (i : Wire) (F : Matrix Cell Cell ℂ) :
    (s.run .ideal .ideal).comp (Gate.fault i F).matrix.mulVecLin ∈ replacements U.mulVecLin := by
  refine replaces_of_agree (replaces_after_CNOT (s.correct_column i F)) fun d _ => ?_
  simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply]
  exact congrArg (s.run .ideal .ideal) (Gate.fault_apply i F d)

private theorem prepend_clean (r : Boundary) {L : EndPair} (h : L ∈ replacements U.mulVecLin) :
    L.comp r.ideal ∈ replacements U.mulVecLin := by
  obtain ⟨k, hk⟩ := r.clean_scalar
  apply replaces_of_agree ((replacements _).smul_mem k h)
  intro d hd
  simp [hk d hd]

/-! Equations for the components of each kind of path, stated separately so that `simp` does
not have to discharge the side conditions of the overlapping-pattern equation lemmas. -/

private theorem ideal_leading (r : Boundary) : Path.ideal.leading r = r.ideal := rfl
private theorem ideal_gate : Path.ideal.gate = .ideal := rfl
private theorem ideal_output (t : Bool) : Path.ideal.output t = .ideal := rfl

private theorem inl_leading (b : Bool) (a : Address) (F : Site.Error (.inl (b, a)))
    (r : Boundary) :
    (Path.fault (.inl (b, a)) F).leading r = r.onSide b (.fault a.1 a.2.1 a.2.2 F) := rfl
private theorem inl_gate (b : Bool) (a : Address) (F : Site.Error (.inl (b, a))) :
    (Path.fault (.inl (b, a)) F).gate = .ideal := rfl
private theorem inl_output (b : Bool) (a : Address) (F : Site.Error (.inl (b, a))) (t : Bool) :
    (Path.fault (.inl (b, a)) F).output t = .ideal := rfl

private theorem mid_leading (i : Wire) (F : Site.Error (.inr (.inl i))) (r : Boundary) :
    (Path.fault (.inr (.inl i)) F).leading r = r.ideal := rfl
private theorem mid_gate (i : Wire) (F : Site.Error (.inr (.inl i))) :
    (Path.fault (.inr (.inl i)) F).gate = .fault i F := rfl
private theorem mid_output (i : Wire) (F : Site.Error (.inr (.inl i))) (t : Bool) :
    (Path.fault (.inr (.inl i)) F).output t = .ideal := rfl

private theorem inr_leading (b : Bool) (a : Address) (F : Site.Error (.inr (.inr (b, a))))
    (r : Boundary) : (Path.fault (.inr (.inr (b, a))) F).leading r = r.ideal := rfl
private theorem inr_gate (b : Bool) (a : Address) (F : Site.Error (.inr (.inr (b, a)))) :
    (Path.fault (.inr (.inr (b, a))) F).gate = .ideal := rfl

theorem replacement (s : Suffix) (r : Boundary) (p : s.AllowedPath) :
    s.branch r p ∈ replacements U.mulVecLin := by
  obtain ⟨p, good⟩ := p
  cases p with
  | ideal =>
    simp only [branch, ideal_output, ideal_gate, ideal_leading, Gate.matrix_ideal]
    rw [← LinearMap.comp_assoc]
    exact prepend_clean r (replaces_after_CNOT (s.run_clean .ideal .ideal))
  | fault l F =>
    rcases l with ⟨b, a⟩ | i | ⟨b, a⟩
    · simp only [branch, inl_output, inl_gate, inl_leading, Gate.matrix_ideal]
      exact s.leading r b (.fault a.1 a.2.1 a.2.2 F)
    · simp only [branch, mid_output, mid_leading, mid_gate, ← LinearMap.comp_assoc]
      exact prepend_clean r (s.gate_fault i F)
    · simp only [branch, inr_gate, inr_leading, Gate.matrix_ideal]
      rw [← LinearMap.comp_assoc]
      exact prepend_clean r (replaces_after_CNOT (s.run_clean _ _))

/-- A coherent incoming one-error span on each bank is corrected on ideal hardware. -/
theorem ideal_corrects (s : Suffix) (r : Boundary) {d v : State} (hd : d ∈ Encoded)
    (hv : v ∈ near d) : s.branch r ⟨.ideal, trivial⟩ v ∈ ℂ ∙ (U *ᵥ d) := by
  have hr := r.corrects hd hv
  rw [Submodule.mem_span_singleton] at hr
  obtain ⟨a, ha⟩ := hr
  obtain ⟨k, hk⟩ := s.clean_scalar
  simp only [branch, ideal_gate, ideal_output, ideal_leading, Gate.matrix_ideal,
    LinearMap.comp_apply, Matrix.mulVecLin_apply]
  rw [← ha, mulVec_smul, map_smul, hk _ (logical_encoded hd), smul_smul]
  exact (ℂ ∙ (U *ᵥ d)).smul_mem _ (Submodule.mem_span_singleton_self _)

/-- Coherent correctable errors on an encoded data/reference state. A generating
Pauli pair acts on the data and leaves the reference untouched. -/
noncomputable def nearReference {I : Type*} (d : I → State) : Submodule ℂ (I → State) :=
  Submodule.span ℂ {v | ∃ P Q : Pauli Wire, P.weight ≤ 1 ∧ Q.weight ≤ 1 ∧
    v = fun j => errorOp P Q (d j)}

/-- With ideal hardware, error amplitudes on the data can be coherent without
revealing the encoded state in the reference. The branch has one joint scalar. -/
theorem ideal_reference {I : Type*} (s : Suffix) (r : Boundary) {d v : I → State}
    (hd : ∀ j, d j ∈ Encoded) (hv : v ∈ nearReference d) :
    ∃ k : ℂ, ∀ j, s.branch r ⟨.ideal, trivial⟩ (v j) = k • (U *ᵥ d j) := by
  let L := LinearMap.pi fun j : I => (s.branch r ⟨.ideal, trivial⟩).comp (LinearMap.proj j)
  let line := ℂ ∙ (fun j => U *ᵥ d j)
  suffices incl : nearReference d ≤ line.comap L by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (incl hv)
    exact ⟨a, fun j => (congrFun ha j).symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨P, Q, hp, hq, rfl⟩
  obtain ⟨a, ha⟩ := r.correct_product (errorOp P Q) (Pauli.toMatrix P).mulVecLin
    (Pauli.toMatrix Q).mulVecLin (error_product P Q)
    (fun _ _ => act_mem hp _) (fun _ _ => act_mem hq _)
  obtain ⟨b, hb⟩ := s.clean_scalar
  apply Submodule.mem_span_singleton.mpr
  refine ⟨a * b, funext fun j => ?_⟩
  change (a * b) • (U *ᵥ d j) = s.branch r ⟨.ideal, trivial⟩ (errorOp P Q (d j))
  simp only [branch, ideal_gate, ideal_output, ideal_leading, Gate.matrix_ideal,
    LinearMap.comp_apply, Matrix.mulVecLin_apply]
  change _ = s.run .ideal .ideal (U *ᵥ r.ideal (errorOp P Q (d j)))
  rw [ha _ (hd j), mulVec_smul, map_smul, hb _ (logical_encoded (hd j)), smul_smul]

/-- A reference is described in any basis by its array of data amplitudes.
All slices use one set of complex coefficients. The continuation may mix all
reference labels and both physical banks after the masked branch. -/
theorem transfer (s : Suffix) (r : Boundary) (p : s.AllowedPath) :
    ∃ a : Coeff, ∀ {I : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]
      (d : I → State), (∀ j, d j ∈ Encoded) → ∀ (next : (I → State) →ₗ[ℂ] V),
      next (fun j => s.branch r p (d j)) =
        ∑ e, a e • next (fun j => errorOp e.1.pauli e.2.pauli (U *ᵥ d j)) := by
  obtain ⟨a, ha⟩ := s.replacement r p
  refine ⟨a, ?_⟩
  intro I V _ _ d hd next
  have eq : (fun j => s.branch r p (d j)) =
      ∑ e, a e • fun j => errorOp e.1.pauli e.2.pauli (U *ᵥ d j) := by
    funext j
    simp only [ha _ (hd j), residual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
      LinearMap.smul_apply, Matrix.mulVecLin_apply, Finset.sum_apply, Pi.smul_apply]
  rw [eq, map_sum]
  simp only [map_smul]

end Steane713.Syndrome.CNOT.Suffix
