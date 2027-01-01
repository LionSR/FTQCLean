/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.RecordPull
import FTQCLean.Machine.Transport.Array.PauliPull

/-!
# Pauli spaces at the data boundary

Compressing onto initialized computational-basis ancillas keeps labels
diagonal off the data. Restriction to the data then preserves all
commutators. Conversely, every lift through a computational-basis
readout is spanned by exactly these types of labels.
-/

open Matrix Finset Pauli FlatCircuit Module

namespace AtomArray.Transport

variable {A δ : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]

local notation "Space" => Submodule F2 (Symp A F2)
local notation "Labels" => Submodule F2 (Symp δ F2)
local notation "Mat" => Matrix (A → F2) (A → F2) ℂ

/-- Restriction of a label to the data locations. -/
def onData (g : δ ↪ A) : Symp A F2 →ₗ[F2] Symp δ F2 :=
  AddMonoidHom.toZModLinearMap 2
    { toFun := fun v => Symp.mk (Symp.x v ∘ g) (Symp.z v ∘ g)
      map_zero' := by simp [Function.comp_def]; rfl
      map_add' := fun u v => by
        rw [map_add, map_add, Symp.mk_add]
        rfl }

/-- A computational-basis ancillary state kills every other label. -/
def diagonalOff (g : δ ↪ A) : Space where
  carrier := {v | ∀ i ∉ univ.map g, Symp.x v i = 0}
  zero_mem' _ _ := by simp
  add_mem' hv hw i hi := by rw [map_add, Pi.add_apply, hv i hi, hw i hi, zero_add]
  smul_mem' a v hv i hi := by rw [map_smul, Pi.smul_apply, hv i hi, smul_zero]

omit [DecidableEq A] [DecidableEq δ] in
private theorem form_onData (g : δ ↪ A) {v w : Symp A F2}
    (hv : v ∈ diagonalOff g) (hw : w ∈ diagonalOff g) :
    Symp.form (onData g v) (onData g w) = Symp.form v w := by
  have he (u : Symp A F2) (h : u ∈ diagonalOff g) :
      Symp.x u = Function.extend g (Symp.x u ∘ g) 0 := by
    funext i
    by_cases hi : i ∈ univ.map g
    · obtain ⟨j, _, rfl⟩ := mem_map.mp hi
      simp only [Function.Injective.extend_apply g.injective, Function.comp_apply]
    have hn : ¬∃ j, g j = i := by simpa [Set.mem_range] using hi
    rw [Function.extend_apply' _ _ _ hn]
    exact h i hi
  change Symp.form (Symp.mk (Symp.x v ∘ g) (Symp.z v ∘ g))
    (Symp.mk (Symp.x w ∘ g) (Symp.z w ∘ g)) = _
  rw [Symp.form_mk, Symp.form_apply]
  congr 1
  · rw [dotProduct_comm]
    conv_rhs => rw [dotProduct_comm, he w hw, Function.Embedding.extend_dotProduct]
  conv_rhs => rw [he v hv, Function.Embedding.extend_dotProduct]

/-- Data labels seen after compressing a space of physical observables. -/
def compressLabels (g : δ ↪ A) (V : Space) : Labels :=
  (V ⊓ diagonalOff g : Space).map (onData g)

/-- Physical labels compatible with a fixed computational-basis readout
of the complement and with the tested data labels. -/
def liftLabels (g : δ ↪ A) (W : Labels) : Space :=
  diagonalOff g ⊓ W.comap (onData g)

omit [DecidableEq A] [DecidableEq δ] in
theorem pairs_compress_eq (g : δ ↪ A) (V : Space) :
    Symp.pairCount (compressLabels g V) = Symp.pairCount (V ⊓ diagonalOff g) :=
  Symp.pairCount_map (V ⊓ diagonalOff g) (onData g)
    (fun _ hv _ hw => form_onData g hv.2 hw.2)

omit [DecidableEq A] [DecidableEq δ] in
theorem pairs_compress (g : δ ↪ A) (V : Space) :
    Symp.pairCount (compressLabels g V) ≤ Symp.pairCount V := by
  rw [pairs_compress_eq]
  exact Symp.pairCount_mono inf_le_left

omit [DecidableEq A] [DecidableEq δ] in
theorem pairs_lift (g : δ ↪ A) (W : Labels) :
    Symp.pairCount (liftLabels g W) ≤ Symp.pairCount W := by
  rw [← Symp.pairCount_map (liftLabels g W) (onData g)
    (fun _ hv _ hw => form_onData g hv.1 hw.1)]
  exact Symp.pairCount_mono (Submodule.map_le_iff_le_comap.mpr inf_le_right)

private theorem orthogonal {P Q : Pauli δ} (h : P.toSymp ≠ Q.toSymp) :
    ((toMatrix P)ᴴ * toMatrix Q).trace = 0 := by
  rw [GenPauli.trace_conjTranspose_mul_toMatrix phaseChar isPrimitive_phaseChar_toPhase,
    ite_eq_right h]

/-- Physical representatives of a specified set of data labels. -/
def liftSet (g : δ ↪ A) (S : Set (Symp δ F2)) : Set (Symp A F2) :=
  {v | v ∈ diagonalOff g ∧ onData g v ∈ S}

/-- The data labels that can pass a basis initialization. -/
def compressSet (g : δ ↪ A) (S : Set (Symp A F2)) : Set (Symp δ F2) :=
  {w | ∃ v, (v ∈ S ∧ v ∈ diagonalOff g) ∧ onData g v = w}

/-- An input Pauli outside the compressed label space has zero transfer. -/
theorem compressSet_zero (g : δ ↪ A) (a : A → F2) {V : Set (Symp A F2)} {P : Pauli δ}
    (hp : P.toSymp ∉ compressSet g V) {X : Mat} (hx : X ∈ pauliSpan V) :
    ((initAncilla g a)ᴴ * X * initAncilla g a * (toMatrix P)ᴴ).trace = 0 := by
  let J := initAncilla g a
  refine Submodule.span_induction
    (p := fun Y _ => (Jᴴ * Y * J * (toMatrix P)ᴴ).trace = 0) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨Q, hq, rfl⟩
    unfold J
    rw [trace_mul_comm, compress_initAncilla]
    rcases compress_pauli g a Q with h0 | ⟨R, he, ho, hr⟩
    · rw [h0, Matrix.mul_zero, trace_zero]
    rw [he]
    exact orthogonal fun h => hp ⟨Q.toSymp, ⟨hq, ho⟩, (h.trans hr).symm⟩
  · simp
  · intro Y Z _ _ hy hz
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, hy, hz, add_zero]
  intro c Y _ hy
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, hy, smul_zero]

theorem compression_zero (g : δ ↪ A) (a : A → F2) {V : Space} {P : Pauli δ}
    (hp : P.toSymp ∉ compressLabels g V) {X : Mat} (hx : X ∈ pauliSpace V) :
    ((initAncilla g a)ᴴ * X * initAncilla g a * (toMatrix P)ᴴ).trace = 0 :=
  compressSet_zero g a (V := V) hp hx

/-- Lifting a data Pauli through one basis readout keeps the observable
inside the lifted label space, uniformly over all outcomes. -/
theorem lift_mem_span (g : δ ↪ A) (a : A → F2) {W : Set (Symp δ F2)} {P : Pauli δ}
    (hp : P.toSymp ∈ W) :
    initAncilla g a * toMatrix P * (initAncilla g a)ᴴ ∈ pauliSpan (liftSet g W) := by
  rw [eq_sum_trace_smul_toMatrix_herm (initAncilla g a * toMatrix P * (initAncilla g a)ᴴ)]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases hv : v ∈ liftSet g W
  · exact Submodule.smul_mem _ _ (mem_pauliSpan (by rw [toSymp_herm]; exact hv))
  suffices (toMatrix (herm v) *
      (initAncilla g a * toMatrix P * (initAncilla g a)ᴴ)).trace = 0 by
    rw [this, mul_zero, zero_smul]
    exact Submodule.zero_mem _
  rw [← Matrix.mul_assoc, trace_mul_cycle, ← Matrix.mul_assoc, compress_initAncilla]
  rcases compress_pauli g a (herm v) with h0 | ⟨R, he, ho, hr⟩
  · rw [h0, Matrix.zero_mul, trace_zero]
  have hn : R.toSymp ≠ P.toSymp := by
    intro h
    apply hv
    rw [← toSymp_herm v]
    refine ⟨ho, ?_⟩
    change Symp.mk ((herm v).x ∘ g) ((herm v).z ∘ g) ∈ W
    rw [← hr, h]
    exact hp
  rw [he, ← map_mul, trace_toMatrix, GenPauli.toSymp_mul, ite_eq_right]
  exact fun h => hn (add_right_cancel (h.trans (F2.vec_add_self P.toSymp).symm))

theorem lift_mem (g : δ ↪ A) (a : A → F2) {W : Labels} {P : Pauli δ}
    (hp : P.toSymp ∈ W) :
    initAncilla g a * toMatrix P * (initAncilla g a)ᴴ ∈ pauliSpace (liftLabels g W) :=
  lift_mem_span g a (W := W) hp

end AtomArray.Transport
