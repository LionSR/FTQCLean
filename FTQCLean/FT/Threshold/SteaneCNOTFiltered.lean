/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneCNOTSectorTransfer

/-!
# Output containment of a masked Steane CNOT on arbitrary input

The joint one-error-per-bank filter allows the encoded logical state to vary with
the incoming sectors. The fixed-record physical gadget maps the whole two-bank
register into this subspace.
-/

open Matrix Finset Steane713.Ancilla Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open Steane713.Syndrome.Layout.ThreeRound.Hadamard (Transcript)
open GateTeleportation (tensorBlock)

namespace Steane713.Syndrome.CNOT

/-- Linear insertion of one ket into either bank of a product. -/
private def insertBank (target : Bool) (fixed : Ket) : Ket →ₗ[ℂ] State where
  toFun x := if target then tensorBlock fixed x else tensorBlock x fixed
  map_add' x y := by cases target <;> funext t <;> simp [tensorBlock, add_mul, mul_add]
  map_smul' a x := by cases target <;> funext t <;> simp [tensorBlock, mul_left_comm, mul_assoc]

private theorem insertBank_true (fixed x : Ket) : insertBank true fixed x = tensorBlock fixed x :=
  rfl

private theorem insertBank_false (fixed x : Ket) : insertBank false fixed x = tensorBlock x fixed :=
  rfl

theorem tensor_encoded {x y : Ket} (hx : x ∈ code.codeSpace) (hy : y ∈ code.codeSpace) :
    tensorBlock x y ∈ Encoded := by
  have basis (v w : Word) (hv : v ∈ css.C_Z.dual) (hw : w ∈ css.C_Z.dual) :
      tensorBlock (css.cosetState v) (css.cosetState w) ∈ Encoded := by
    have h : pack v w ∈ css.twoBlock.C_Z.dual := by
      apply LinearCode.mem_dual.mpr
      intro z hz
      obtain ⟨h₀, h₁⟩ := CSSCode.mem_twoBlock_C_Z.mp hz
      simpa [dotProduct, Fintype.sum_prod_type, pack] using
        congrArg₂ (· + ·) (LinearCode.mem_dual.mp hw _ h₁) (LinearCode.mem_dual.mp hv _ h₀)
    simpa only [coset_product, pack, Bool.false_eq_true, ite_true, ite_false] using
      css.twoBlock.cosetState_mem_codeSpace h
  have right (v : Word) (hv : v ∈ css.C_Z.dual) :
      code.codeSpace ≤ Encoded.comap (insertBank true (css.cosetState v)) := by
    rw [show code.codeSpace = _ from css.span_cosetState_eq_codeSpace.symm]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact basis v w hv hw
  have left : code.codeSpace ≤ Encoded.comap (insertBank false y) := by
    rw [show code.codeSpace = _ from css.span_cosetState_eq_codeSpace.symm]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    have h := right v hv hy
    rw [Submodule.mem_comap, insertBank_true] at h
    rw [SetLike.mem_coe, Submodule.mem_comap, insertBank_false]
    exact h
  exact left hx

/-- Span of states with at most one data error on each output bank, with arbitrary
encoded logical amplitudes under those errors. -/
noncomputable def filtered : Submodule ℂ State :=
  Submodule.span ℂ {v | ∃ d ∈ Encoded, v ∈ near d}

private theorem replaces_filtered {T L : EndPair} (h : L ∈ replacements T) {d : State}
    (hd : d ∈ Encoded) (ht : T d ∈ Encoded) : L d ∈ filtered := by
  obtain ⟨a, ha⟩ := h
  rw [ha d hd]
  exact Submodule.subset_span ⟨T d, ht, residual_near _ _⟩

private theorem leading_filtered (s : Suffix) (target : Bool) {v y : Ket}
    (hv : v ∈ code.errorSpace 1) (hy : y ∈ code.codeSpace) :
    s.run .ideal .ideal (U *ᵥ insertBank target y v) ∈ filtered := by
  let L := (s.run .ideal .ideal).comp (U.mulVecLin.comp (insertBank target y))
  change L v ∈ filtered
  have restore : L v = ∑ u, L (act (representative u) (sectorCoordinates v u).val) := by
    conv_lhs => rw [← assemble_coordinates v, assemble_apply, map_sum]
  rw [restore]
  apply filtered.sum_mem
  intro u _
  by_cases hu : u ∈ Hadamard.correctableSectors
  · let e : Shift := ⟨(Hamming743.decoder u.1, Hamming743.decoder u.2), (mem_filter.mp hu).2⟩
    let x := sectorCoordinates v u
    have hxy : insertBank target y x.val ∈ Encoded := by
      cases target
      · exact tensor_encoded x.property hy
      · exact tensor_encoded hy x.property
    have he : insertBank target y (act (representative u) x.val) =
        sideError target e (insertBank target y x.val) := by
      cases target
      · change tensorBlock (act e.pauli x.val) y = errorOp e.pauli 1 (tensorBlock x.val y)
        rw [error_product]
        simp only [act, map_one, one_mulVec]
      · change tensorBlock y (act e.pauli x.val) = errorOp 1 e.pauli (tensorBlock y x.val)
        rw [error_product]
        simp only [act, map_one, one_mulVec]
    change s.run .ideal .ideal (U *ᵥ insertBank target y (act (representative u) x.val)) ∈ _
    rw [he]
    exact replaces_filtered (s.propagated target e) hxy (logical_encoded hxy)
  · have hz := Hadamard.filter_row_zero hu hv
    simp [hz, act]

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

private theorem path_filtered (s : Suffix) (r : Boundary) (p : s.AllowedPath) (x y : Ket) :
    s.branch r p (tensorBlock x y) ∈ filtered := by
  have clean : r.ideal (tensorBlock x y) ∈ Encoded := by
    rw [Boundary.ideal, Boundary.run, blocks_product]
    exact tensor_encoded (r.control.ideal_code x) (r.target.ideal_code y)
  have ec (t : Transcript) (c : Circuit) (v : Ket) : t.branch c v ∈ code.errorSpace 1 := by
    rw [t.branch_apply]
    exact arbitrary_input c t.first t.middle t.last v
  obtain ⟨p, hp⟩ := p
  cases p with
  | ideal =>
    simp only [Suffix.branch, ideal_output, ideal_leading, ideal_gate, Gate.matrix_ideal,
      LinearMap.comp_apply, Matrix.mulVecLin_apply]
    exact replaces_filtered (s.run_clean _ _) (logical_encoded clean) (logical_encoded clean)
  | fault l F =>
    rcases l with ⟨b, a⟩ | i | ⟨b, a⟩
    · cases b <;> simp only [Suffix.branch, inl_output, inl_leading, inl_gate, Gate.matrix_ideal,
        LinearMap.comp_apply, Matrix.mulVecLin_apply, Boundary.onSide, ite_true, Bool.false_eq_true,
        ite_false, Boundary.run, blocks_product]
      · exact leading_filtered s false (ec _ _ x) (r.target.ideal_code y)
      · exact leading_filtered s true (ec _ _ y) (r.control.ideal_code x)
    · have h := replaces_filtered (s.gate_fault i F) clean
        (by rw [Matrix.mulVecLin_apply]; exact logical_encoded clean)
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply] at h
      simpa only [Suffix.branch, mid_output, mid_leading, mid_gate, LinearMap.comp_apply,
        Matrix.mulVecLin_apply] using h
    · simp only [Suffix.branch, inr_leading, inr_gate, Gate.matrix_ideal, LinearMap.comp_apply,
        Matrix.mulVecLin_apply]
      exact replaces_filtered (s.run_clean _ _) (logical_encoded clean) (logical_encoded clean)

/-- A one-fault branch on any incoming state lands in the joint physical filter.
Each reference amplitude satisfies the same linear range inclusion. -/
theorem Suffix.arbitrary_filtered (s : Suffix) (r : Boundary) (p : s.AllowedPath) (d : State) :
    s.branch r p d ∈ filtered := by
  have zero : filtered.mkQ.comp (s.branch r p) = 0 := by
    apply product_ext
    intro x y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (path_filtered s r p x y)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun zero d)

end Steane713.Syndrome.CNOT
