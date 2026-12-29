/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.LabelPath

/-!
# Pauli spaces with classical records

Keep an upper bound on the labels spanning every adjoint branch,
uniform over the recorded word. A fixed outcome may add its measured
Pauli to the span but never adds a noncommuting pair.
-/

open Module Matrix Finset Pauli FTQCLean.Semantics

namespace FlatCircuit

variable {A : Type} [Fintype A] [DecidableEq A]

local notation "Space" => Submodule F2 (Symp A F2)
local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- Complex span of the Paulis with labels in an arbitrary set. -/
noncomputable def pauliSpan (S : Set (Symp A F2)) : Submodule ℂ Mat :=
  Submodule.span ℂ {X | ∃ P : Pauli A, P.toSymp ∈ S ∧ X = toMatrix P}

theorem mem_pauliSpan {S : Set (Symp A F2)} {P : Pauli A} (hp : P.toSymp ∈ S) :
    toMatrix P ∈ pauliSpan S := Submodule.subset_span ⟨_, hp, rfl⟩

/-- Specialization to an entire binary subspace. -/
noncomputable def pauliSpace (V : Space) : Submodule ℂ Mat := pauliSpan V

theorem mem_pauliSpace {V : Space} {P : Pauli A} (hp : P.toSymp ∈ V) :
    toMatrix P ∈ pauliSpace V := Submodule.subset_span ⟨_, hp, rfl⟩

/-- Common adjoint update, retaining all possible measurement branches. -/
def labelsBack : FlatCircuit A → Space → Space
  | [], V => V
  | .gate g :: m, V =>
      (labelsBack m V).map (AddMonoidHom.toZModLinearMap 2 (g.toPauliAut⁻¹).sympImage)
  | .mpp P :: m, V => Symp.read P.toSymp (labelsBack m V)

/-- Forgetting the endpoint relation recovers ordinary propagation of
linear subspaces. -/
theorem sources_eq_labelsBack (m : FlatCircuit A) (V : Space) :
    m.sources V = (m.labelsBack V : Set (Symp A F2)) := by
  induction m with
  | nil => rw [sources_nil]; rfl
  | cons o m ih =>
    rw [sources_cons, ih]
    ext v
    rw [sources_single]
    cases o with
    | gate => rfl
    | mpp P =>
      constructor
      · rintro ⟨w, hw, hc, a, rfl⟩
        exact Submodule.mem_sup.mpr
          ⟨w, ⟨hw, hc⟩, _, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, rfl⟩
      intro hv
      obtain ⟨w, hw, y, hy, he⟩ := Submodule.mem_sup.mp
        (show v ∈ Symp.read P.toSymp (labelsBack m V) from hv)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨w, hw.1, hw.2, a, he⟩

theorem labelsBack_append (m n : FlatCircuit A) (V : Space) :
    (m ++ n).labelsBack V = m.labelsBack (n.labelsBack V) := by
  induction m with
  | nil => rfl
  | cons o m ih => cases o <;> simp only [List.cons_append, labelsBack, ih]

theorem labelsBack_size (m : FlatCircuit A) (V : Space) :
    finrank F2 (m.labelsBack V) ≤ finrank F2 V + m.numMeas ∧
      Symp.pairCount (m.labelsBack V) ≤ Symp.pairCount V := by
  induction m with
  | nil => exact ⟨Nat.le_refl _, le_rfl⟩
  | cons o m ih =>
    cases o with
    | gate g =>
      rw [labelsBack, numMeas_cons_gate]
      refine ⟨(Submodule.finrank_map_le _ _).trans ih.1, le_trans (le_of_eq ?_) ih.2⟩
      apply Symp.pairCount_map
      intro u _ v _
      change Symp.form (g.toPauliAut⁻¹ (ofSymp u)).toSymp
        (g.toPauliAut⁻¹ (ofSymp v)).toSymp = _
      rw [PauliAut.form_toSymp_apply, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]
    | mpp P =>
      rw [labelsBack, numMeas_cons_mpp]
      refine ⟨(Symp.finrank_read_le _ _).trans ?_, (Symp.pairCount_read_le _ _).trans ih.2⟩
      omega

private theorem single {o : CircuitInstr A} (ho : MeasHermitian [o])
    (r : Fin (numMeas [o]) → F2) {V : Set (Symp A F2)} {X : Mat} (hx : X ∈ pauliSpan V) :
    (branchOp [o] r)ᴴ * X * branchOp [o] r ∈ pauliSpan (sources [o] V) := by
  let K := branchOp [o] r
  let W := pauliSpan (sources [o] V)
  refine Submodule.span_induction (p := fun Y _ => Kᴴ * Y * K ∈ W) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨P, hp, rfl⟩
    unfold K W
    cases o with
    | gate g =>
      have he := pull_gate g P
      rw [pull_apply] at he
      change (∑ _ : Fin 0 → F2, (1 * g.toMatrix)ᴴ * toMatrix P * (1 * g.toMatrix)) = _ at he
      rw [Fintype.sum_unique] at he
      change (1 * g.toMatrix)ᴴ * toMatrix P * (1 * g.toMatrix) ∈ _
      rw [he]
      apply mem_pauliSpan
      rw [sources_single]
      exact ⟨P.toSymp, hp, PauliAut.toSymp_apply_congr _
        (GenPauli.toSymp_ofSymp P.toSymp)⟩
    | mpp B =>
      let b := (show Fin 1 → F2 from r) 0
      change (1 * measProj B b)ᴴ * toMatrix P * (1 * measProj B b) ∈ _
      rw [Matrix.one_mul, project_pauli ho.1]
      split_ifs with hc
      · have hs (Q : Pauli A) (a : F2) (he : P.toSymp + a • B.toSymp = Q.toSymp) :
            toMatrix Q ∈ pauliSpan (sources [.mpp B] V) :=
          mem_pauliSpan ((sources_single _ _ _).mpr
            ⟨P.toSymp, hp, (Symp.form_comm _ _).trans hc, a, he⟩)
        rw [measProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, ← map_mul]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (hs P 0 (by simp)) (hs (P * signed b B) 1 (by
            rw [one_smul, GenPauli.toSymp_mul, toSymp_signed])))
      exact Submodule.zero_mem _
  · simp
  · intro Y Z _ _ hy hz
    rw [Matrix.mul_add, Matrix.add_mul]
    exact W.add_mem hy hz
  · intro c Y _ hy
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact W.smul_mem _ hy

/-- The bound holds separately on every record, before any averaging. -/
theorem branch_span {m : FlatCircuit A} (hm : m.MeasHermitian)
    (r : Fin m.numMeas → F2) {V : Set (Symp A F2)} {X : Mat} (hx : X ∈ pauliSpan V) :
    (m.branchOp r)ᴴ * X * m.branchOp r ∈ pauliSpan (m.sources V) := by
  induction m generalizing X with
  | nil => simpa [branchOp] using hx
  | cons o m ih =>
    obtain ⟨ho, hm⟩ := (measHermitian_append_iff [o] m).mp hm
    obtain ⟨⟨r', s⟩, rfl⟩ := (splitRecord [o] m).symm.surjective r
    change (branchOp ([o] ++ m) _)ᴴ * X * branchOp ([o] ++ m) _ ∈
      pauliSpan (sources (o :: m) V)
    rw [branchOp_splitRecord_symm, sources_cons, conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using single ho r' (ih hm s hx)

/-- The bound holds separately on every record, before any averaging. -/
theorem branch_labels {m : FlatCircuit A} (hm : m.MeasHermitian)
    (r : Fin m.numMeas → F2) {V : Space} {X : Mat} (hx : X ∈ pauliSpace V) :
    (m.branchOp r)ᴴ * X * m.branchOp r ∈ pauliSpace (m.labelsBack V) := by
  have h := branch_span hm r (V := V) hx
  rw [sources_eq_labelsBack] at h
  exact h

end FlatCircuit
