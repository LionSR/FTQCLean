/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Gate
import FTQCLean.Clifford.Tableau

/-!
# Generation of the Clifford group by Hadamard, phase and controlled-NOT gates

The Hadamard gates, the phase gates and the controlled-NOT gates generate the group of
phase-fixing automorphisms of the Pauli group, that is, the Clifford group modulo global phases.
The proof goes through the binary symplectic group: the symplectic matrices of the three kinds
of gates act on a symplectic matrix by row operations (left multiplication) and column
operations (right multiplication), and a symplectic Gaussian elimination reduces any symplectic
matrix to the identity. The signs are then corrected by Pauli operators, which the gates
generate as well. No matrices over the complex numbers appear here; the statement for unitary
matrices is `Clifford.exists_smul_mem_closure_gateSet` in
`FTQCLean.Clifford.Matrix.Generation`.

Source: Gottesman, Section 6.3 (Theorem 6.8, Table 6.1, Procedure 6.5).

## Main definitions

* `PauliAut.gateSet ι`: the Hadamard gates, the phase gates and the controlled-NOT gates on the
  qubits `ι`, as a set of automorphisms of the Pauli group.

## Main statements

* `Symp.hadamardMatrix_mulVec`, `Symp.phaseMatrix_mulVec`, `Symp.cnotMatrix_mulVec`: the row
  operations of Table 6.1.
* `Symp.closure_gateSet`: the symplectic matrices of the gates generate the binary symplectic
  group (Procedure 6.5).
* `PauliAut.closure_gateSet`: the gates generate `PauliAut ι` (Theorem 6.8 modulo phases).
-/

open Matrix

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hadamardMatrix_mem (j : ι) : hadamardMatrix j ∈ Matrix.symplecticGroup ι F2 :=
  PauliAut.symplecticMatrix_hadamard j ▸ PauliAut.symplecticMatrix_mem _

theorem phaseMatrix_mem (j : ι) : phaseMatrix j ∈ Matrix.symplecticGroup ι F2 :=
  PauliAut.symplecticMatrix_phaseGate j ▸ PauliAut.symplecticMatrix_mem _

theorem cnotMatrix_mem {c t : ι} (h : c ≠ t) : cnotMatrix c t ∈ Matrix.symplecticGroup ι F2 :=
  PauliAut.symplecticMatrix_cnot c t h ▸ PauliAut.symplecticMatrix_mem _

/-- Left multiplication by the symplectic matrix of the Hadamard gate on qubit `j` exchanges the
coordinates `x_j` and `z_j` (Gottesman, Table 6.1, p. 102). -/
theorem hadamardMatrix_mulVec (j : ι) (v : Symp ι F2) :
    hadamardMatrix j *ᵥ v =
      Symp.mk (Function.update (Symp.x v) j (Symp.z v j))
        (Function.update (Symp.z v) j (Symp.x v j)) := by
  rw [← PauliAut.symplecticMatrix_hadamard, PauliAut.symplecticMatrix_mulVec]
  rfl

/-- Left multiplication by the symplectic matrix of the phase gate on qubit `j` adds the
coordinate `x_j` to the coordinate `z_j` (Gottesman, Table 6.1, p. 102). -/
theorem phaseMatrix_mulVec (j : ι) (v : Symp ι F2) :
    phaseMatrix j *ᵥ v =
      Symp.mk (Symp.x v) (Function.update (Symp.z v) j (Symp.z v j + Symp.x v j)) := by
  rw [← PauliAut.symplecticMatrix_phaseGate, PauliAut.symplecticMatrix_mulVec]
  rfl

/-- Left multiplication by the symplectic matrix of the controlled-NOT with control `c` and
target `t` adds `x_c` to `x_t` and `z_t` to `z_c` (Gottesman, Table 6.1, p. 102). -/
theorem cnotMatrix_mulVec (c t : ι) (v : Symp ι F2) :
    cnotMatrix c t *ᵥ v =
      Symp.mk (Function.update (Symp.x v) t (Symp.x v t + Symp.x v c))
        (Function.update (Symp.z v) c (Symp.z v c + Symp.z v t)) := by
  have hsingle : ∀ (a b : ι) (u : ι → F2),
      (1 + Matrix.single a b (1 : F2)) *ᵥ u = Function.update u a (u a + u b) := by
    intro a b u
    ext i
    rw [add_mulVec, one_mulVec, Pi.add_apply]
    by_cases h : i = a
    · subst h
      simp [mulVec, dotProduct, Matrix.single_apply]
    · simp [mulVec, dotProduct, h, Ne.symm h]
  rw [← Symp.mk_x_z v, cnotMatrix, Symp.mk, Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec,
    add_zero, zero_add, hsingle, hsingle]
  rfl

end Symp

namespace PauliAut

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The generating gates of the Clifford group, acting on the Pauli group: the Hadamard gates,
the phase gates `R_{π/4}` and the controlled-NOT gates on all qubits and ordered pairs of
distinct qubits (Gottesman, Theorem 6.8, p. 100). -/
def gateSet : Set (PauliAut ι) :=
  Set.range hadamard ∪ Set.range phaseGate ∪ {φ | ∃ c t, ∃ h : c ≠ t, φ = cnot c t h}

variable {ι}

theorem hadamard_mem_gateSet (j : ι) : hadamard j ∈ gateSet ι :=
  Or.inl (Or.inl ⟨j, rfl⟩)

theorem phaseGate_mem_gateSet (j : ι) : phaseGate j ∈ gateSet ι :=
  Or.inl (Or.inr ⟨j, rfl⟩)

theorem cnot_mem_gateSet (c t : ι) (h : c ≠ t) : cnot c t h ∈ gateSet ι :=
  Or.inr ⟨c, t, h, rfl⟩

end PauliAut

namespace Symp

section Closure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev gateSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.symplecticGroup ι F2) :=
  Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι)

private def eX (j : ι) : Symp ι F2 := Symp.mk (Pi.single j 1) 0

private def eZ (j : ι) : Symp ι F2 := Symp.mk 0 (Pi.single j 1)

private theorem form_eZ_left (j : ι) (v : Symp ι F2) : Symp.form (eZ j) v = Symp.x v j := by
  simp [eZ, Symp.form_apply]

private theorem form_eX_right (j : ι) (v : Symp ι F2) : Symp.form v (eX j) = Symp.z v j := by
  simp [eX, Symp.form_apply]

private def sympH (j : ι) : Matrix.symplecticGroup ι F2 :=
  ⟨hadamardMatrix j, hadamardMatrix_mem j⟩

private def sympS (j : ι) : Matrix.symplecticGroup ι F2 :=
  ⟨phaseMatrix j, phaseMatrix_mem j⟩

private def sympCNOT (c t : ι) (h : c ≠ t) : Matrix.symplecticGroup ι F2 :=
  ⟨cnotMatrix c t, cnotMatrix_mem h⟩

private def sympCZ (a b : ι) (h : a ≠ b) : Matrix.symplecticGroup ι F2 :=
  PauliAut.toSymplectic (PauliAut.cz a b h)

private def sympDualS (j : ι) : Matrix.symplecticGroup ι F2 :=
  sympH j * sympS j * sympH j

private theorem sympH_mem (j : ι) : sympH j ∈ gateSubgroup ι :=
  Subgroup.subset_closure ⟨PauliAut.hadamard j, PauliAut.hadamard_mem_gateSet j,
    Subtype.ext (PauliAut.symplecticMatrix_hadamard j)⟩

private theorem sympS_mem (j : ι) : sympS j ∈ gateSubgroup ι :=
  Subgroup.subset_closure ⟨PauliAut.phaseGate j, PauliAut.phaseGate_mem_gateSet j,
    Subtype.ext (PauliAut.symplecticMatrix_phaseGate j)⟩

private theorem sympCNOT_mem (c t : ι) (h : c ≠ t) : sympCNOT c t h ∈ gateSubgroup ι :=
  Subgroup.subset_closure ⟨PauliAut.cnot c t h, PauliAut.cnot_mem_gateSet c t h,
    Subtype.ext (PauliAut.symplecticMatrix_cnot c t h)⟩

private theorem sympCZ_mem (a b : ι) (h : a ≠ b) : sympCZ a b h ∈ gateSubgroup ι := by
  have heq : sympCZ a b h = sympH b * sympCNOT a b h * sympH b := by
    apply Subtype.ext
    rw [sympCZ, PauliAut.cz_eq a b h, map_mul, map_mul]
    simp [sympH, sympCNOT, PauliAut.symplecticMatrix_hadamard, PauliAut.symplecticMatrix_cnot]
  rw [heq]
  exact mul_mem (mul_mem (sympH_mem b) (sympCNOT_mem a b h)) (sympH_mem b)

private theorem sympDualS_mem (j : ι) : sympDualS j ∈ gateSubgroup ι :=
  mul_mem (mul_mem (sympH_mem j) (sympS_mem j)) (sympH_mem j)

private theorem sympCZ_mulVec (a b : ι) (h : a ≠ b) (v : Symp ι F2) :
    (sympCZ a b h : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ v =
      Symp.mk (Symp.x v)
        (Function.update (Function.update (Symp.z v) a (Symp.z v a + Symp.x v b))
          b (Symp.z v b + Symp.x v a)) := by
  rw [sympCZ, PauliAut.coe_toSymplectic, PauliAut.symplecticMatrix_mulVec]
  rfl

private theorem sympDualS_mulVec (j : ι) (v : Symp ι F2) :
    (sympDualS j : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) *ᵥ v =
      Symp.mk (Function.update (Symp.x v) j (Symp.x v j + Symp.z v j)) (Symp.z v) := by
  change (hadamardMatrix j * phaseMatrix j * hadamardMatrix j) *ᵥ v = _
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hadamardMatrix_mulVec, phaseMatrix_mulVec, hadamardMatrix_mulVec]
  simp

private def Fixes (s : Finset ι) (M : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) : Prop :=
  ∀ j ∈ s, M *ᵥ eX j = eX j ∧ M *ᵥ eZ j = eZ j

private def SupportedOff (s : Finset ι) (v : Symp ι F2) : Prop :=
  ∀ j ∈ s, Symp.x v j = 0 ∧ Symp.z v j = 0

private theorem fixes_one (s : Finset ι) : Fixes s (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) F2) :=
  fun _ _ => ⟨one_mulVec _, one_mulVec _⟩

private theorem fixes_mul {s : Finset ι} {A B : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hA : Fixes s A) (hB : Fixes s B) : Fixes s (A * B) := fun j hj => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, (hB j hj).1, (hB j hj).2]
  exact hA j hj

private theorem fixes_sympH {s : Finset ι} {j : ι} (hj : j ∉ s) : Fixes s (sympH j).val := by
  intro i hi
  have hij : j ≠ i := fun h => hj (h ▸ hi)
  refine ⟨?_, ?_⟩
  · change hadamardMatrix j *ᵥ eX i = eX i
    rw [hadamardMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eX, h, hij]
  · change hadamardMatrix j *ᵥ eZ i = eZ i
    rw [hadamardMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eZ, h, hij]

private theorem fixes_sympS {s : Finset ι} {j : ι} (hj : j ∉ s) : Fixes s (sympS j).val := by
  intro i hi
  have hij : j ≠ i := fun h => hj (h ▸ hi)
  refine ⟨?_, ?_⟩
  · change phaseMatrix j *ᵥ eX i = eX i
    rw [phaseMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eX, h, hij]
  · change phaseMatrix j *ᵥ eZ i = eZ i
    rw [phaseMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eZ, h, hij]

private theorem fixes_sympCNOT {s : Finset ι} {c t : ι} (hct : c ≠ t) (hc : c ∉ s)
    (ht : t ∉ s) : Fixes s (sympCNOT c t hct).val := by
  intro i hi
  have hci : c ≠ i := fun h => hc (h ▸ hi)
  have hti : t ≠ i := fun h => ht (h ▸ hi)
  refine ⟨?_, ?_⟩
  · change cnotMatrix c t *ᵥ eX i = eX i
    rw [cnotMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h1 : l = t <;> by_cases h2 : l = c <;>
      simp [eX, h1, h2, hci, hti, hct]
  · change cnotMatrix c t *ᵥ eZ i = eZ i
    rw [cnotMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h1 : l = t <;> by_cases h2 : l = c <;>
      simp [eZ, h1, h2, hci, hti, hct.symm]

private theorem fixes_sympCZ {s : Finset ι} {a b : ι} (hab : a ≠ b) (ha : a ∉ s)
    (hb : b ∉ s) : Fixes s (sympCZ a b hab).val := by
  have heq : (sympCZ a b hab).val = (sympH b).val * (sympCNOT a b hab).val * (sympH b).val := by
    rw [sympCZ, PauliAut.coe_toSymplectic, PauliAut.cz_eq a b hab, PauliAut.symplecticMatrix_mul,
      PauliAut.symplecticMatrix_mul]
    simp [sympH, sympCNOT, PauliAut.symplecticMatrix_hadamard, PauliAut.symplecticMatrix_cnot]
  rw [heq]
  exact fixes_mul (fixes_mul (fixes_sympH hb) (fixes_sympCNOT hab ha hb)) (fixes_sympH hb)

private theorem fixes_sympDualS {s : Finset ι} {j : ι} (hj : j ∉ s) : Fixes s (sympDualS j).val :=
  fixes_mul (fixes_mul (fixes_sympH hj) (fixes_sympS hj)) (fixes_sympH hj)

private theorem sympCNOT_mulVec_eX_target {a k : ι} (h : a ≠ k) :
    (sympCNOT a k h).val *ᵥ eX k = eX k := by
  change cnotMatrix a k *ᵥ eX k = eX k
  rw [cnotMatrix_mulVec]
  apply Symp.ext_xz <;> funext l <;> by_cases h1 : l = k <;> by_cases h2 : l = a <;>
    simp [eX, h1, h2, h]

private theorem sympDualS_mulVec_eX (k : ι) : (sympDualS k).val *ᵥ eX k = eX k := by
  rw [sympDualS_mulVec]
  apply Symp.ext_xz <;> funext l <;> by_cases h : l = k <;> simp [eX, h]

private theorem supportedOff_mulVec {s : Finset ι} {L : Matrix.symplecticGroup ι F2}
    {v : Symp ι F2} (hL : Fixes s L.val) (hv : SupportedOff s v) :
    SupportedOff s (L.val *ᵥ v) := by
  intro j hj
  have hmem := (mem_symplecticGroup_iff L.val).1 L.property
  have hx : Symp.x (L.val *ᵥ v) j = 0 := by
    rw [← form_eZ_left, ← (hL j hj).2, hmem, form_eZ_left, (hv j hj).1]
  have hz : Symp.z (L.val *ᵥ v) j = 0 := by
    rw [← form_eX_right, ← (hL j hj).1, hmem, form_eX_right, (hv j hj).2]
  exact ⟨hx, hz⟩

private theorem exists_x_eq_one {s : Finset ι} {k : ι} (hk : k ∉ s) {v : Symp ι F2}
    (hv0 : v ≠ 0) (hvs : SupportedOff s v) :
    ∃ L ∈ gateSubgroup ι, Fixes s L.val ∧ Symp.x (L.val *ᵥ v) k = 1 := by
  have hex : ∃ i, Symp.x v i ≠ 0 ∨ Symp.z v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    exact Symp.eq_zero_iff.2 ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
  obtain ⟨i, hi⟩ := hex
  have his : i ∉ s := fun h => by rcases hi with hx | hz <;> simp [(hvs i h).1, (hvs i h).2] at *
  have step1 : ∃ L₁ ∈ gateSubgroup ι, Fixes s L₁.val ∧ Symp.x (L₁.val *ᵥ v) i = 1 := by
    rcases F2.eq_zero_or_eq_one (Symp.x v i) with hx | hx
    · have hz : Symp.z v i = 1 := by
        rcases hi with h | h
        · exact absurd hx h
        · exact (F2.eq_zero_or_eq_one _).resolve_left h
      refine ⟨sympH i, sympH_mem i, fixes_sympH his, ?_⟩
      change Symp.x (hadamardMatrix i *ᵥ v) i = 1
      rw [hadamardMatrix_mulVec]
      simp [hz]
    · exact ⟨1, one_mem _, fixes_one s, by simpa using hx⟩
  obtain ⟨L₁, hL₁G, hL₁fix, hxi⟩ := step1
  set v₁ := L₁.val *ᵥ v
  rcases F2.eq_zero_or_eq_one (Symp.x v₁ k) with hxk | hxk
  · have hik : i ≠ k := fun h => by rw [h, hxk] at hxi; exact zero_ne_one hxi
    refine ⟨sympCNOT i k hik * L₁, mul_mem (sympCNOT_mem i k hik) hL₁G,
      fixes_mul (fixes_sympCNOT hik his hk) hL₁fix, ?_⟩
    rw [MulMemClass.coe_mul, ← mulVec_mulVec]
    change Symp.x (cnotMatrix i k *ᵥ v₁) k = 1
    rw [cnotMatrix_mulVec]
    simp [hxk, hxi]
  · exact ⟨L₁, hL₁G, hL₁fix, hxk⟩

private theorem clear_x_on_finset {s : Finset ι} {k : ι} (hk : k ∉ s) (t : Finset ι)
    (ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s) (v : Symp ι F2) (hvk : Symp.x v k = 1) :
    ∃ L ∈ gateSubgroup ι, Fixes s L.val ∧ Symp.x (L.val *ᵥ v) k = 1 ∧
      ∀ j ∈ t, Symp.x (L.val *ᵥ v) j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fixes_one s, by simpa using hvk, fun _ h => by simp at h⟩
  | @insert a t' ha ih =>
    have hat := ht a (Finset.mem_insert_self a t')
    obtain ⟨L₁, hL₁G, hL₁fix, hxk, hxt'⟩ :=
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    set v' := L₁.val *ᵥ v
    rcases F2.eq_zero_or_eq_one (Symp.x v' a) with hxa | hxa
    · refine ⟨L₁, hL₁G, hL₁fix, hxk, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact hxa
      · exact hxt' j hj'
    · refine ⟨sympCNOT k a hat.1.symm * L₁, mul_mem (sympCNOT_mem k a hat.1.symm) hL₁G,
        fixes_mul (fixes_sympCNOT hat.1.symm hk hat.2) hL₁fix, ?_, ?_⟩
      · rw [MulMemClass.coe_mul, ← mulVec_mulVec]
        change Symp.x (cnotMatrix k a *ᵥ v') k = 1
        rw [cnotMatrix_mulVec]
        simp [hat.1.symm, hxk]
      · intro j hj
        rw [MulMemClass.coe_mul, ← mulVec_mulVec]
        change Symp.x (cnotMatrix k a *ᵥ v') j = 0
        rw [cnotMatrix_mulVec]
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · simp [hxa, hxk, CharTwo.add_self_eq_zero]
        · have hja : j ≠ a := fun h => ha (h ▸ hj')
          simp [hja, hxt' j hj']

private theorem clear_z_on_finset {s : Finset ι} {k : ι} (hk : k ∉ s) (t : Finset ι)
    (ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s) (v : Symp ι F2) (hvx : Symp.x v = Pi.single k 1) :
    ∃ L ∈ gateSubgroup ι, Fixes s L.val ∧ Symp.x (L.val *ᵥ v) = Pi.single k 1 ∧
      ∀ j ∈ t, Symp.z (L.val *ᵥ v) j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fixes_one s, by simpa using hvx, fun _ h => by simp at h⟩
  | @insert a t' ha ih =>
    have hat := ht a (Finset.mem_insert_self a t')
    obtain ⟨L₁, hL₁G, hL₁fix, hxv', hzt'⟩ :=
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    set v' := L₁.val *ᵥ v
    rcases F2.eq_zero_or_eq_one (Symp.z v' a) with hza | hza
    · refine ⟨L₁, hL₁G, hL₁fix, hxv', fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact hza
      · exact hzt' j hj'
    · refine ⟨sympCZ k a hat.1.symm * L₁, mul_mem (sympCZ_mem k a hat.1.symm) hL₁G,
        fixes_mul (fixes_sympCZ hat.1.symm hk hat.2) hL₁fix, ?_, ?_⟩
      · rw [MulMemClass.coe_mul, ← mulVec_mulVec, sympCZ_mulVec]
        simpa using hxv'
      · intro j hj
        rw [MulMemClass.coe_mul, ← mulVec_mulVec]
        change Symp.z ((sympCZ k a hat.1.symm).val *ᵥ v') j = 0
        rw [sympCZ_mulVec]
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · simp only [Symp.z_mk, Function.update_self, hza, hxv', Pi.single_eq_same,
            CharTwo.add_self_eq_zero]
        · have hja : j ≠ a := fun h => ha (h ▸ hj')
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj')).1
          simp only [Symp.z_mk, Function.update_of_ne hja, Function.update_of_ne hjk, hzt' j hj']

private theorem exists_mulVec_eq_eX {s : Finset ι} {k : ι} (hk : k ∉ s) {v : Symp ι F2}
    (hv0 : v ≠ 0) (hvs : SupportedOff s v) :
    ∃ L ∈ gateSubgroup ι, Fixes s L.val ∧ L.val *ᵥ v = eX k := by
  obtain ⟨L₁, hL₁G, hL₁fix, hx1⟩ := exists_x_eq_one hk hv0 hvs
  set v₁ := L₁.val *ᵥ v
  have hv₁s : SupportedOff s v₁ := supportedOff_mulVec hL₁fix hvs
  let t : Finset ι := Finset.univ.filter fun j => j ≠ k ∧ j ∉ s
  have ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s := fun j hj => (Finset.mem_filter.1 hj).2
  obtain ⟨L₂, hL₂G, hL₂fix, hxk2, hxt2⟩ := clear_x_on_finset hk t ht v₁ hx1
  set v₂ := L₂.val *ᵥ v₁
  have hv₂s : SupportedOff s v₂ := supportedOff_mulVec hL₂fix hv₁s
  have hv₂x : Symp.x v₂ = Pi.single k 1 := by
    funext j
    by_cases hjk : j = k
    · subst hjk; simpa using hxk2
    · by_cases hjs : j ∈ s
      · simp [hjk, (hv₂s j hjs).1]
      · simp [hjk, hxt2 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk, hjs⟩)]
  obtain ⟨L₃, hL₃G, hL₃fix, hv₃x, hzt3⟩ := clear_z_on_finset hk t ht v₂ hv₂x
  set v₃ := L₃.val *ᵥ v₂
  have hv₃s : SupportedOff s v₃ := supportedOff_mulVec hL₃fix hv₂s
  have hv₃z_ne : ∀ j ≠ k, Symp.z v₃ j = 0 := by
    intro j hjk
    by_cases hjs : j ∈ s
    · exact (hv₃s j hjs).2
    · exact hzt3 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk, hjs⟩)
  have hv₃ : (L₃ * L₂ * L₁).val *ᵥ v = v₃ := by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  rcases F2.eq_zero_or_eq_one (Symp.z v₃ k) with hzk | hzk
  · refine ⟨L₃ * L₂ * L₁, mul_mem (mul_mem hL₃G hL₂G) hL₁G,
      fixes_mul (fixes_mul hL₃fix hL₂fix) hL₁fix, ?_⟩
    rw [hv₃]
    apply Symp.ext_xz
    · simpa [eX] using hv₃x
    · funext j
      by_cases hjk : j = k
      · subst hjk; simpa [eX] using hzk
      · simpa [eX] using hv₃z_ne j hjk
  · refine ⟨sympS k * (L₃ * L₂ * L₁),
      mul_mem (sympS_mem k) (mul_mem (mul_mem hL₃G hL₂G) hL₁G),
      fixes_mul (fixes_sympS hk) (fixes_mul (fixes_mul hL₃fix hL₂fix) hL₁fix), ?_⟩
    rw [MulMemClass.coe_mul, ← mulVec_mulVec, hv₃]
    change phaseMatrix k *ᵥ v₃ = eX k
    rw [phaseMatrix_mulVec]
    apply Symp.ext_xz
    · simpa [eX] using hv₃x
    · funext j
      by_cases hjk : j = k
      · subst hjk
        simp only [Symp.z_mk, Function.update_self, hzk, hv₃x, Pi.single_eq_same,
          CharTwo.add_self_eq_zero, eX, Pi.zero_apply]
      · simp [eX, hjk, hv₃z_ne j hjk]

private theorem clear_xz_fixing_eX {s : Finset ι} {k : ι} (hk : k ∉ s) (t : Finset ι)
    (ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s) (w : Symp ι F2) (hwk : Symp.z w k = 1) :
    ∃ L ∈ gateSubgroup ι, Fixes s L.val ∧ L.val *ᵥ eX k = eX k ∧
      Symp.z (L.val *ᵥ w) k = 1 ∧
      ∀ j ∈ t, Symp.x (L.val *ᵥ w) j = 0 ∧ Symp.z (L.val *ᵥ w) j = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem _, fixes_one s, one_mulVec _, by simpa using hwk, fun _ h => by simp at h⟩
  | @insert a t' ha ih =>
    have hat := ht a (Finset.mem_insert_self a t')
    obtain ⟨L₁, hL₁G, hL₁fix, hL₁X, hzk, hzt'⟩ :=
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    set w' := L₁.val *ᵥ w
    have hHaX : (sympH a).val *ᵥ eX k = eX k :=
      (fixes_sympH (s := {k}) (by simpa using hat.1) k (Finset.mem_singleton_self k)).1
    have hSaX : (sympS a).val *ᵥ eX k = eX k :=
      (fixes_sympS (s := {k}) (by simpa using hat.1) k (Finset.mem_singleton_self k)).1
    have hCX : (sympCNOT a k hat.1).val *ᵥ eX k = eX k := sympCNOT_mulVec_eX_target hat.1
    have step : ∃ L₂ ∈ gateSubgroup ι, Fixes s L₂.val ∧ L₂.val *ᵥ eX k = eX k ∧
        Symp.z (L₂.val *ᵥ w') k = 1 ∧
        Symp.x (L₂.val *ᵥ w') a = 0 ∧ Symp.z (L₂.val *ᵥ w') a = 0 ∧
        ∀ j ∈ t', Symp.x (L₂.val *ᵥ w') j = 0 ∧ Symp.z (L₂.val *ᵥ w') j = 0 := by
      rcases F2.eq_zero_or_eq_one (Symp.x w' a) with hxa | hxa <;>
        rcases F2.eq_zero_or_eq_one (Symp.z w' a) with hza | hza
      · exact ⟨1, one_mem _, fixes_one s, one_mulVec _, by simpa using hzk,
          by simpa using hxa, by simpa using hza, fun j hj => by simpa using hzt' j hj⟩
      · refine ⟨sympCNOT a k hat.1, sympCNOT_mem a k hat.1,
          fixes_sympCNOT hat.1 hat.2 hk, hCX, ?_, ?_, ?_, ?_⟩
        · change Symp.z (cnotMatrix a k *ᵥ w') k = 1
          rw [cnotMatrix_mulVec]; simp [hat.1.symm, hzk]
        · change Symp.x (cnotMatrix a k *ᵥ w') a = 0
          rw [cnotMatrix_mulVec]; simp [hat.1, hxa]
        · change Symp.z (cnotMatrix a k *ᵥ w') a = 0
          rw [cnotMatrix_mulVec]; simp [hza, hzk, CharTwo.add_self_eq_zero]
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj)).1
          change Symp.x (cnotMatrix a k *ᵥ w') j = 0 ∧ Symp.z (cnotMatrix a k *ᵥ w') j = 0
          rw [cnotMatrix_mulVec]; simp [hja, hjk, (hzt' j hj).1, (hzt' j hj).2]
      · refine ⟨sympCNOT a k hat.1 * sympH a,
          mul_mem (sympCNOT_mem a k hat.1) (sympH_mem a),
          fixes_mul (fixes_sympCNOT hat.1 hat.2 hk) (fixes_sympH hat.2),
          by rw [MulMemClass.coe_mul, ← mulVec_mulVec, hHaX, hCX], ?_, ?_, ?_, ?_⟩
        · change Symp.z ((cnotMatrix a k * hadamardMatrix a) *ᵥ w') k = 1
          rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hzk]
        · change Symp.x ((cnotMatrix a k * hadamardMatrix a) *ᵥ w') a = 0
          rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hza]
        · change Symp.z ((cnotMatrix a k * hadamardMatrix a) *ᵥ w') a = 0
          rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hxa, hzk, CharTwo.add_self_eq_zero]
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj)).1
          change Symp.x ((cnotMatrix a k * hadamardMatrix a) *ᵥ w') j = 0 ∧
            Symp.z ((cnotMatrix a k * hadamardMatrix a) *ᵥ w') j = 0
          rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hja, hjk, (hzt' j hj).1, (hzt' j hj).2]
      · refine ⟨sympCNOT a k hat.1 * sympH a * sympS a,
          mul_mem (mul_mem (sympCNOT_mem a k hat.1) (sympH_mem a)) (sympS_mem a),
          fixes_mul (fixes_mul (fixes_sympCNOT hat.1 hat.2 hk) (fixes_sympH hat.2))
            (fixes_sympS hat.2),
          by rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
            hSaX, hHaX, hCX], ?_, ?_, ?_, ?_⟩
        · change Symp.z ((cnotMatrix a k * hadamardMatrix a * phaseMatrix a) *ᵥ w') k = 1
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hzk]
        · change Symp.x ((cnotMatrix a k * hadamardMatrix a * phaseMatrix a) *ᵥ w') a = 0
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hxa, hza, CharTwo.add_self_eq_zero]
        · change Symp.z ((cnotMatrix a k * hadamardMatrix a * phaseMatrix a) *ᵥ w') a = 0
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hxa, hzk, CharTwo.add_self_eq_zero]
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj)).1
          change Symp.x ((cnotMatrix a k * hadamardMatrix a * phaseMatrix a) *ᵥ w') j = 0 ∧
            Symp.z ((cnotMatrix a k * hadamardMatrix a * phaseMatrix a) *ᵥ w') j = 0
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hja, hjk, (hzt' j hj).1, (hzt' j hj).2]
    obtain ⟨L₂, hL₂G, hL₂fix, hL₂X, hzk2, hxa2, hza2, hzt2⟩ := step
    refine ⟨L₂ * L₁, mul_mem hL₂G hL₁G, fixes_mul hL₂fix hL₁fix, ?_, ?_, ?_⟩
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec, hL₁X, hL₂X]
    · rw [MulMemClass.coe_mul, ← mulVec_mulVec]; exact hzk2
    · intro j hj
      rw [MulMemClass.coe_mul, ← mulVec_mulVec]
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact ⟨hxa2, hza2⟩
      · exact hzt2 j hj'

private theorem exists_mulVec_eq_eZ_fixing_eX {s : Finset ι} {k : ι} (hk : k ∉ s)
    {w : Symp ι F2} (hws : SupportedOff s w) (hwk : Symp.z w k = 1) :
    ∃ L ∈ gateSubgroup ι, Fixes s L.val ∧ L.val *ᵥ eX k = eX k ∧ L.val *ᵥ w = eZ k := by
  let t : Finset ι := Finset.univ.filter fun j => j ≠ k ∧ j ∉ s
  have ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s := fun j hj => (Finset.mem_filter.1 hj).2
  obtain ⟨L₁, hL₁G, hL₁fix, hL₁X, hzk1, hzt1⟩ := clear_xz_fixing_eX hk t ht w hwk
  set w₁ := L₁.val *ᵥ w
  have hw₁s : SupportedOff s w₁ := supportedOff_mulVec hL₁fix hws
  have hw₁_ne : ∀ j ≠ k, Symp.x w₁ j = 0 ∧ Symp.z w₁ j = 0 := by
    intro j hjk
    by_cases hjs : j ∈ s
    · exact hw₁s j hjs
    · exact hzt1 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk, hjs⟩)
  rcases F2.eq_zero_or_eq_one (Symp.x w₁ k) with hxk | hxk
  · refine ⟨L₁, hL₁G, hL₁fix, hL₁X, ?_⟩
    apply Symp.ext_xz <;> funext j <;> by_cases hjk : j = k
    · subst hjk; simpa [eZ] using hxk
    · simpa [eZ] using (hw₁_ne j hjk).1
    · subst hjk; simpa [eZ] using hzk1
    · simpa [eZ, hjk] using (hw₁_ne j hjk).2
  · refine ⟨sympDualS k * L₁, mul_mem (sympDualS_mem k) hL₁G,
      fixes_mul (fixes_sympDualS hk) hL₁fix,
      by rw [MulMemClass.coe_mul, ← mulVec_mulVec, hL₁X, sympDualS_mulVec_eX], ?_⟩
    rw [MulMemClass.coe_mul, ← mulVec_mulVec]
    change (sympDualS k).val *ᵥ w₁ = eZ k
    rw [sympDualS_mulVec]
    apply Symp.ext_xz <;> funext j <;> by_cases hjk : j = k
    · subst hjk
      simp only [Symp.x_mk, Function.update_self, hxk, hzk1, CharTwo.add_self_eq_zero,
        eZ, Pi.zero_apply]
    · simp only [Symp.x_mk, Function.update_of_ne hjk, (hw₁_ne j hjk).1, eZ, Pi.zero_apply]
    · subst hjk; simpa [eZ] using hzk1
    · simpa [eZ, hjk] using (hw₁_ne j hjk).2

private theorem exists_fixes_mul (s : Finset ι) (U : Matrix.symplecticGroup ι F2) :
    ∃ L ∈ gateSubgroup ι, Fixes s (L * U).val := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, fun _ h => by simp at h⟩
  | @insert k s' hk ih =>
    obtain ⟨L₀, hL₀G, hL₀fix⟩ := ih
    set U₀ := L₀ * U
    have hU₀mem := (mem_symplecticGroup_iff U₀.val).1 U₀.property
    have hvs : SupportedOff s' (U₀.val *ᵥ eX k) := by
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      refine ⟨?_, ?_⟩
      · rw [← form_eZ_left, ← (hL₀fix j hj).2, hU₀mem, form_eZ_left]
        simp [eX, hjk]
      · rw [← form_eX_right, ← (hL₀fix j hj).1, hU₀mem, form_eX_right]
        simp [eX]
    have hv0 : U₀.val *ᵥ eX k ≠ 0 := by
      intro h0
      have h1 : Symp.form (U₀.val *ᵥ eZ k) (U₀.val *ᵥ eX k) = 1 := by
        rw [hU₀mem, form_eZ_left]
        simp [eX]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    obtain ⟨L₁, hL₁G, hL₁fix, hL₁v⟩ := exists_mulVec_eq_eX hk hv0 hvs
    set U₁ := L₁ * U₀
    have hU₁fix : Fixes s' U₁.val := by
      rw [MulMemClass.coe_mul]
      exact fixes_mul hL₁fix hL₀fix
    have hU₁X : U₁.val *ᵥ eX k = eX k := by
      rw [MulMemClass.coe_mul, ← mulVec_mulVec]
      exact hL₁v
    have hU₁mem := (mem_symplecticGroup_iff U₁.val).1 U₁.property
    have hws : SupportedOff s' (U₁.val *ᵥ eZ k) := by
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      refine ⟨?_, ?_⟩
      · rw [← form_eZ_left, ← (hU₁fix j hj).2, hU₁mem, form_eZ_left]
        simp [eZ]
      · rw [← form_eX_right, ← (hU₁fix j hj).1, hU₁mem, form_eX_right]
        simp [eZ, hjk.symm]
    have hwk : Symp.z (U₁.val *ᵥ eZ k) k = 1 := by
      rw [← form_eX_right, ← hU₁X, hU₁mem, form_eX_right]
      simp [eZ]
    obtain ⟨L₂, hL₂G, hL₂fix, hL₂X, hL₂w⟩ := exists_mulVec_eq_eZ_fixing_eX hk hws hwk
    refine ⟨L₂ * L₁ * L₀, mul_mem (mul_mem hL₂G hL₁G) hL₀G, ?_⟩
    have hLU : L₂ * L₁ * L₀ * U = L₂ * U₁ := by simp [U₁, U₀, mul_assoc]
    rw [hLU, MulMemClass.coe_mul]
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · rw [← mulVec_mulVec, ← mulVec_mulVec, hU₁X, hL₂X, hL₂w]
      exact ⟨rfl, rfl⟩
    · exact fixes_mul hL₂fix hU₁fix j hj'

end Closure

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The symplectic matrices of the Hadamard gates, the phase gates and the controlled-NOT gates
generate the binary symplectic group (Gottesman, Procedure 6.5, p. 103, and the proof of
Theorem 6.8). -/
theorem closure_gateSet :
    Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι) = ⊤ := by
  refine eq_top_iff.2 fun U _ => ?_
  obtain ⟨L, hLG, hfix⟩ := exists_fixes_mul (Finset.univ : Finset ι) U
  have hLU : L * U = 1 := by
    apply Subtype.ext
    ext r (j | j)
    · have h := congrFun (hfix j (Finset.mem_univ j)).1 r
      rw [eX, mk_single_zero, mulVec_single_one] at h
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
    · have h := congrFun (hfix j (Finset.mem_univ j)).2 r
      rw [eZ, mk_zero_single, mulVec_single_one] at h
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hU : U = L⁻¹ := eq_inv_of_mul_eq_one_right hLU
  rw [hU]
  exact inv_mem hLG

end Symp

namespace PauliAut

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Hadamard gates, the phase gates and the controlled-NOT gates generate the group of
phase-fixing automorphisms of the Pauli group: every Clifford operation is, up to a global
phase, a product of these gates (Gottesman, Theorem 6.8, p. 100, modulo phases). -/
theorem closure_gateSet : Subgroup.closure (gateSet ι) = ⊤ := by
  set G := Subgroup.closure (gateSet ι)
  have hinner : ∀ Q : Pauli ι, inner Q ∈ G := by
    have hle : (⊤ : Subgroup (Pauli ι)) ≤ G.comap inner := by
      rw [← Pauli.closure_generators, Subgroup.closure_le]
      rintro Q ((rfl | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · change inner (Pauli.scalar 1) ∈ G
        rw [inner_eq_one_iff.2 ⟨1, rfl⟩]
        exact one_mem G
      · change inner (Pauli.X j) ∈ G
        have hZ : inner (Pauli.Z j) ∈ G := by
          rw [← phaseGate_mul_phaseGate j]
          exact mul_mem (Subgroup.subset_closure (phaseGate_mem_gateSet j))
            (Subgroup.subset_closure (phaseGate_mem_gateSet j))
        rw [← hadamard_Z j, ← mul_inner_mul_inv]
        exact mul_mem (mul_mem (Subgroup.subset_closure (hadamard_mem_gateSet j)) hZ)
          (inv_mem (Subgroup.subset_closure (hadamard_mem_gateSet j)))
      · change inner (Pauli.Z j) ∈ G
        rw [← phaseGate_mul_phaseGate j]
        exact mul_mem (Subgroup.subset_closure (phaseGate_mem_gateSet j))
          (Subgroup.subset_closure (phaseGate_mem_gateSet j))
    exact fun Q => hle trivial
  have hmap : G.map toSymplectic = ⊤ := by
    rw [MonoidHom.map_closure, Symp.closure_gateSet ι]
  refine eq_top_iff.2 fun φ _ => ?_
  have hmem : toSymplectic φ ∈ G.map toSymplectic := by rw [hmap]; trivial
  obtain ⟨γ, hγG, hγ⟩ := Subgroup.mem_map.1 hmem
  have hker : γ⁻¹ * φ ∈ toSymplectic.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hγ, inv_mul_cancel]
  rw [ker_toSymplectic] at hker
  obtain ⟨Q, hQ⟩ := hker
  have hφ : φ = γ * inner Q := by rw [hQ, mul_inv_cancel_left]
  rw [hφ]
  exact mul_mem hγG (hinner Q)

end PauliAut
