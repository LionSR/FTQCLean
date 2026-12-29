/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordParity
import FTQCLean.Codes.Quantum.PairDynamics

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

/-- Complex span of the Paulis with labels in a binary subspace. -/
noncomputable def pauliSpace (V : Space) : Submodule ℂ Mat :=
  Submodule.span ℂ {X | ∃ P : Pauli A, P.toSymp ∈ V ∧ X = toMatrix P}

theorem mem_pauliSpace {V : Space} {P : Pauli A} (hp : P.toSymp ∈ V) :
    toMatrix P ∈ pauliSpace V := Submodule.subset_span ⟨_, hp, rfl⟩

/-- Common adjoint update, retaining all possible measurement branches. -/
def labelsBack : FlatCircuit A → Space → Space
  | [], V => V
  | .gate g :: m, V =>
      (labelsBack m V).map (AddMonoidHom.toZModLinearMap 2 (g.toPauliAut⁻¹).sympImage)
  | .mpp P :: m, V => Symp.read P.toSymp (labelsBack m V)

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
    (r : Fin (numMeas [o]) → F2) {V : Space} {X : Mat} (hx : X ∈ pauliSpace V) :
    (branchOp [o] r)ᴴ * X * branchOp [o] r ∈ pauliSpace (labelsBack [o] V) := by
  let K := branchOp [o] r
  let W := pauliSpace (labelsBack [o] V)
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
      rw [he, labelsBack, labelsBack]
      exact mem_pauliSpace ⟨P.toSymp, hp, PauliAut.toSymp_apply_congr _
        (GenPauli.toSymp_ofSymp P.toSymp)⟩
    | mpp B =>
      let b := (show Fin 1 → F2 from r) 0
      change (1 * measProj B b)ᴴ * toMatrix P * (1 * measProj B b) ∈ _
      rw [Matrix.one_mul, project_pauli ho.1, labelsBack, labelsBack]
      split_ifs with hc
      · have h : P.toSymp ∈ Symp.read B.toSymp V :=
          Submodule.mem_sup_left ⟨hp, (Symp.form_comm _ _).trans hc⟩
        have h' : (P * signed b B).toSymp ∈ Symp.read B.toSymp V := by
          rw [GenPauli.toSymp_mul, toSymp_signed]
          exact Submodule.add_mem _ h
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        rw [measProj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, ← map_mul]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ (mem_pauliSpace h) (mem_pauliSpace h'))
      exact Submodule.zero_mem _
  · simp
  · intro Y Z _ _ hy hz
    rw [Matrix.mul_add, Matrix.add_mul]
    exact W.add_mem hy hz
  · intro c Y _ hy
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact W.smul_mem _ hy

/-- The bound holds separately on every record, before any averaging. -/
theorem branch_labels {m : FlatCircuit A} (hm : m.MeasHermitian)
    (r : Fin m.numMeas → F2) {V : Space} {X : Mat} (hx : X ∈ pauliSpace V) :
    (m.branchOp r)ᴴ * X * m.branchOp r ∈ pauliSpace (m.labelsBack V) := by
  induction m generalizing X with
  | nil => simpa [branchOp, labelsBack] using hx
  | cons o m ih =>
    obtain ⟨ho, hm⟩ := (measHermitian_append_iff [o] m).mp hm
    obtain ⟨⟨r', s⟩, rfl⟩ := (splitRecord [o] m).symm.surjective r
    change (branchOp ([o] ++ m) _)ᴴ * X * branchOp ([o] ++ m) _ ∈
      pauliSpace (labelsBack ([o] ++ m) V)
    rw [branchOp_splitRecord_symm, labelsBack_append, conjTranspose_mul]
    simpa only [Matrix.mul_assoc] using single ho r' (ih hm s hx)

end FlatCircuit
