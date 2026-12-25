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

* `Symp.IsGateProduct m L`: `L` is a product of at most `m` symplectic matrices of gates.

## Main statements

* `Symp.hadamardMatrix_mulVec`, `Symp.phaseMatrix_mulVec`, `Symp.cnotMatrix_mulVec`: the row
  operations of Table 6.1.
* `Symp.isGateProduct_of_mem`: Procedure 6.5 with its gate count, `n (5n + 6)` gates.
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

section Elimination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `L` is a product of at most `m` symplectic matrices of Hadamard, phase, controlled-NOT and
controlled-`Z` gates. -/
inductive IsGateProduct : ℕ → Matrix (ι ⊕ ι) (ι ⊕ ι) F2 → Prop
  | one : IsGateProduct 0 1
  | hadamard (j : ι) : IsGateProduct 1 (hadamardMatrix j)
  | phase (j : ι) : IsGateProduct 1 (phaseMatrix j)
  | cnot {c t : ι} (h : c ≠ t) : IsGateProduct 1 (cnotMatrix c t)
  | cz {a b : ι} (h : a ≠ b) : IsGateProduct 1 (czMatrix a b)
  | mul {m m' : ℕ} {L L' : Matrix (ι ⊕ ι) (ι ⊕ ι) F2} (h : IsGateProduct m L)
      (h' : IsGateProduct m' L') : IsGateProduct (m' + m) (L' * L)
  | mono {m m' : ℕ} {L : Matrix (ι ⊕ ι) (ι ⊕ ι) F2} (h : IsGateProduct m L) (hm : m ≤ m') :
      IsGateProduct m' L

/-- A product of gate matrices is the matrix of an element of the group generated by the Hadamard,
phase and controlled-NOT gates. -/
theorem IsGateProduct.exists_mem_closure {m : ℕ} {L : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (h : IsGateProduct m L) :
    ∃ φ ∈ Subgroup.closure (PauliAut.gateSet ι), φ.symplecticMatrix = L := by
  have hH (j : ι) := Subgroup.subset_closure (PauliAut.hadamard_mem_gateSet j)
  induction h with
  | one => exact ⟨1, one_mem _, PauliAut.symplecticMatrix_one⟩
  | hadamard j => exact ⟨_, hH j, PauliAut.symplecticMatrix_hadamard j⟩
  | phase j =>
    exact ⟨_, Subgroup.subset_closure (PauliAut.phaseGate_mem_gateSet j),
      PauliAut.symplecticMatrix_phaseGate j⟩
  | @cnot c t h =>
    exact ⟨_, Subgroup.subset_closure (PauliAut.cnot_mem_gateSet c t h),
      PauliAut.symplecticMatrix_cnot c t h⟩
  | @cz a b h =>
    refine ⟨PauliAut.cz a b h, ?_, PauliAut.symplecticMatrix_cz a b h⟩
    rw [PauliAut.cz_eq a b h]
    exact mul_mem (mul_mem (hH b)
      (Subgroup.subset_closure (PauliAut.cnot_mem_gateSet a b h))) (hH b)
  | mul _ _ ih ih' =>
    obtain ⟨φ, hφ, rfl⟩ := ih
    obtain ⟨φ', hφ', rfl⟩ := ih'
    exact ⟨φ' * φ, mul_mem hφ' hφ, PauliAut.symplecticMatrix_mul _ _⟩
  | mono _ _ ih => exact ih

theorem IsGateProduct.mem {m : ℕ} {L : Matrix (ι ⊕ ι) (ι ⊕ ι) F2} (h : IsGateProduct m L) :
    L ∈ Matrix.symplecticGroup ι F2 := by
  obtain ⟨φ, -, rfl⟩ := h.exists_mem_closure
  exact PauliAut.symplecticMatrix_mem _

private def eX (j : ι) : Symp ι F2 := Symp.mk (Pi.single j 1) 0

private def eZ (j : ι) : Symp ι F2 := Symp.mk 0 (Pi.single j 1)

private theorem form_eZ_left (j : ι) (v : Symp ι F2) : Symp.form (eZ j) v = Symp.x v j := by
  simp [eZ, Symp.form_apply]

private theorem form_eX_right (j : ι) (v : Symp ι F2) : Symp.form v (eX j) = Symp.z v j := by
  simp [eX, Symp.form_apply]

/-- The matrix of `H R_{π/4} H` on qubit `j`. -/
private def dualS (j : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) F2 :=
  hadamardMatrix j * (phaseMatrix j * hadamardMatrix j)

private theorem isGateProduct_dualS (j : ι) : IsGateProduct 3 (dualS j) :=
  ((IsGateProduct.hadamard j).mul (IsGateProduct.phase j)).mul (IsGateProduct.hadamard j)

private theorem czMatrix_mulVec {a b : ι} (h : a ≠ b) (v : Symp ι F2) :
    czMatrix a b *ᵥ v =
      Symp.mk (Symp.x v)
        (Function.update (Function.update (Symp.z v) a (Symp.z v a + Symp.x v b))
          b (Symp.z v b + Symp.x v a)) := by
  rw [← PauliAut.symplecticMatrix_cz a b h, PauliAut.symplecticMatrix_mulVec]
  rfl

private theorem czMatrix_eq {a b : ι} (h : a ≠ b) :
    czMatrix a b = hadamardMatrix b * cnotMatrix a b * hadamardMatrix b := by
  rw [← PauliAut.symplecticMatrix_cz a b h, PauliAut.cz_eq a b h, PauliAut.symplecticMatrix_mul,
    PauliAut.symplecticMatrix_mul, PauliAut.symplecticMatrix_hadamard,
    PauliAut.symplecticMatrix_cnot]

private theorem dualS_mulVec (j : ι) (v : Symp ι F2) :
    dualS j *ᵥ v =
      Symp.mk (Function.update (Symp.x v) j (Symp.x v j + Symp.z v j)) (Symp.z v) := by
  rw [dualS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hadamardMatrix_mulVec,
    phaseMatrix_mulVec, hadamardMatrix_mulVec]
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

private theorem fixes_hadamard {s : Finset ι} {j : ι} (hj : j ∉ s) :
    Fixes s (hadamardMatrix j) := by
  intro i hi
  have hij : j ≠ i := fun h => hj (h ▸ hi)
  refine ⟨?_, ?_⟩
  · rw [hadamardMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eX, h, hij]
  · rw [hadamardMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eZ, h, hij]

private theorem fixes_phase {s : Finset ι} {j : ι} (hj : j ∉ s) : Fixes s (phaseMatrix j) := by
  intro i hi
  have hij : j ≠ i := fun h => hj (h ▸ hi)
  refine ⟨?_, ?_⟩
  · rw [phaseMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eX, h, hij]
  · rw [phaseMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h : l = j <;> simp [eZ, h, hij]

private theorem fixes_cnot {s : Finset ι} {c t : ι} (hct : c ≠ t) (hc : c ∉ s)
    (ht : t ∉ s) : Fixes s (cnotMatrix c t) := by
  intro i hi
  have hci : c ≠ i := fun h => hc (h ▸ hi)
  have hti : t ≠ i := fun h => ht (h ▸ hi)
  refine ⟨?_, ?_⟩
  · rw [cnotMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h1 : l = t <;> by_cases h2 : l = c <;>
      simp [eX, h1, h2, hci, hti, hct]
  · rw [cnotMatrix_mulVec]
    apply Symp.ext_xz <;> funext l <;> by_cases h1 : l = t <;> by_cases h2 : l = c <;>
      simp [eZ, h1, h2, hci, hti, hct.symm]

private theorem fixes_cz {s : Finset ι} {a b : ι} (hab : a ≠ b) (ha : a ∉ s)
    (hb : b ∉ s) : Fixes s (czMatrix a b) := by
  rw [czMatrix_eq hab]
  exact fixes_mul (fixes_mul (fixes_hadamard hb) (fixes_cnot hab ha hb)) (fixes_hadamard hb)

private theorem fixes_dualS {s : Finset ι} {j : ι} (hj : j ∉ s) : Fixes s (dualS j) :=
  fixes_mul (fixes_hadamard hj) (fixes_mul (fixes_phase hj) (fixes_hadamard hj))

private theorem cnot_mulVec_eX_target {a k : ι} (h : a ≠ k) :
    cnotMatrix a k *ᵥ eX k = eX k := by
  rw [cnotMatrix_mulVec]
  apply Symp.ext_xz <;> funext l <;> by_cases h1 : l = k <;> by_cases h2 : l = a <;>
    simp [eX, h1, h2, h]

private theorem dualS_mulVec_eX (k : ι) : dualS k *ᵥ eX k = eX k := by
  rw [dualS_mulVec]
  apply Symp.ext_xz <;> funext l <;> by_cases h : l = k <;> simp [eX, h]

private theorem supportedOff_mulVec {s : Finset ι} {L : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hLmem : L ∈ Matrix.symplecticGroup ι F2) {v : Symp ι F2} (hL : Fixes s L)
    (hv : SupportedOff s v) : SupportedOff s (L *ᵥ v) := by
  intro j hj
  have hmem := (mem_symplecticGroup_iff L).1 hLmem
  have hx : Symp.x (L *ᵥ v) j = 0 := by
    rw [← form_eZ_left, ← (hL j hj).2, hmem, form_eZ_left, (hv j hj).1]
  have hz : Symp.z (L *ᵥ v) j = 0 := by
    rw [← form_eX_right, ← (hL j hj).1, hmem, form_eX_right, (hv j hj).2]
  exact ⟨hx, hz⟩

private theorem exists_x_eq_one {s : Finset ι} {k : ι} (hk : k ∉ s) {v : Symp ι F2}
    (hv0 : v ≠ 0) (hvs : SupportedOff s v) :
    ∃ L, IsGateProduct 2 L ∧ Fixes s L ∧ Symp.x (L *ᵥ v) k = 1 := by
  have hex : ∃ i, Symp.x v i ≠ 0 ∨ Symp.z v i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0
    exact Symp.eq_zero_iff.2 ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
  obtain ⟨i, hi⟩ := hex
  have his : i ∉ s := fun h => by rcases hi with hx | hz <;> simp [(hvs i h).1, (hvs i h).2] at *
  have step1 : ∃ L₁, IsGateProduct 1 L₁ ∧ Fixes s L₁ ∧ Symp.x (L₁ *ᵥ v) i = 1 := by
    rcases F2.eq_zero_or_eq_one (Symp.x v i) with hx | hx
    · have hz : Symp.z v i = 1 := by
        rcases hi with h | h
        · exact absurd hx h
        · exact (F2.eq_zero_or_eq_one _).resolve_left h
      refine ⟨hadamardMatrix i, IsGateProduct.hadamard i, fixes_hadamard his, ?_⟩
      rw [hadamardMatrix_mulVec]
      simp [hz]
    · exact ⟨1, IsGateProduct.one.mono (by omega), fixes_one s, by simpa using hx⟩
  obtain ⟨L₁, hL₁G, hL₁fix, hxi⟩ := step1
  set v₁ := L₁ *ᵥ v
  rcases F2.eq_zero_or_eq_one (Symp.x v₁ k) with hxk | hxk
  · have hik : i ≠ k := fun h => by rw [h, hxk] at hxi; exact zero_ne_one hxi
    refine ⟨cnotMatrix i k * L₁, hL₁G.mul (IsGateProduct.cnot hik),
      fixes_mul (fixes_cnot hik his hk) hL₁fix, ?_⟩
    rw [← mulVec_mulVec]
    change Symp.x (cnotMatrix i k *ᵥ v₁) k = 1
    rw [cnotMatrix_mulVec]
    simp [hxk, hxi]
  · exact ⟨L₁, hL₁G.mono (by omega), hL₁fix, hxk⟩

private theorem clear_x_on_finset {s : Finset ι} {k : ι} (hk : k ∉ s) (t : Finset ι)
    (ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s) (v : Symp ι F2) (hvk : Symp.x v k = 1) :
    ∃ L, IsGateProduct t.card L ∧ Fixes s L ∧ Symp.x (L *ᵥ v) k = 1 ∧
      ∀ j ∈ t, Symp.x (L *ᵥ v) j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, IsGateProduct.one, fixes_one s, by simpa using hvk, fun _ h => by simp at h⟩
  | @insert a t' ha ih =>
    have hat := ht a (Finset.mem_insert_self a t')
    obtain ⟨L₁, hL₁G, hL₁fix, hxk, hxt'⟩ :=
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem ha]
    set v' := L₁ *ᵥ v
    rcases F2.eq_zero_or_eq_one (Symp.x v' a) with hxa | hxa
    · refine ⟨L₁, hL₁G.mono (by omega), hL₁fix, hxk, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact hxa
      · exact hxt' j hj'
    · refine ⟨cnotMatrix k a * L₁, (hL₁G.mul (IsGateProduct.cnot hat.1.symm)).mono (by omega),
        fixes_mul (fixes_cnot hat.1.symm hk hat.2) hL₁fix, ?_, ?_⟩
      · rw [← mulVec_mulVec]
        change Symp.x (cnotMatrix k a *ᵥ v') k = 1
        rw [cnotMatrix_mulVec]
        simp [hat.1.symm, hxk]
      · intro j hj
        rw [← mulVec_mulVec]
        change Symp.x (cnotMatrix k a *ᵥ v') j = 0
        rw [cnotMatrix_mulVec]
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · simp [hxa, hxk, CharTwo.add_self_eq_zero]
        · have hja : j ≠ a := fun h => ha (h ▸ hj')
          simp [hja, hxt' j hj']

private theorem clear_z_on_finset {s : Finset ι} {k : ι} (hk : k ∉ s) (t : Finset ι)
    (ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s) (v : Symp ι F2) (hvx : Symp.x v = Pi.single k 1) :
    ∃ L, IsGateProduct t.card L ∧ Fixes s L ∧ Symp.x (L *ᵥ v) = Pi.single k 1 ∧
      ∀ j ∈ t, Symp.z (L *ᵥ v) j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, IsGateProduct.one, fixes_one s, by simpa using hvx, fun _ h => by simp at h⟩
  | @insert a t' ha ih =>
    have hat := ht a (Finset.mem_insert_self a t')
    obtain ⟨L₁, hL₁G, hL₁fix, hxv', hzt'⟩ :=
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem ha]
    set v' := L₁ *ᵥ v
    rcases F2.eq_zero_or_eq_one (Symp.z v' a) with hza | hza
    · refine ⟨L₁, hL₁G.mono (by omega), hL₁fix, hxv', fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact hza
      · exact hzt' j hj'
    · refine ⟨czMatrix k a * L₁, (hL₁G.mul (IsGateProduct.cz hat.1.symm)).mono (by omega),
        fixes_mul (fixes_cz hat.1.symm hk hat.2) hL₁fix, ?_, ?_⟩
      · rw [← mulVec_mulVec]
        change Symp.x (czMatrix k a *ᵥ v') = Pi.single k 1
        rw [czMatrix_mulVec hat.1.symm]
        simpa using hxv'
      · intro j hj
        rw [← mulVec_mulVec]
        change Symp.z (czMatrix k a *ᵥ v') j = 0
        rw [czMatrix_mulVec hat.1.symm]
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · simp only [Symp.z_mk, Function.update_self, hza, hxv', Pi.single_eq_same,
            CharTwo.add_self_eq_zero]
        · have hja : j ≠ a := fun h => ha (h ▸ hj')
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj')).1
          simp only [Symp.z_mk, Function.update_of_ne hja, Function.update_of_ne hjk, hzt' j hj']

private theorem exists_mulVec_eq_eX {s : Finset ι} {k : ι} (hk : k ∉ s) {v : Symp ι F2}
    (hv0 : v ≠ 0) (hvs : SupportedOff s v) :
    ∃ L, IsGateProduct (2 * Fintype.card ι + 3) L ∧ Fixes s L ∧ L *ᵥ v = eX k := by
  obtain ⟨L₁, hL₁G, hL₁fix, hx1⟩ := exists_x_eq_one hk hv0 hvs
  set v₁ := L₁ *ᵥ v
  have hv₁s : SupportedOff s v₁ := supportedOff_mulVec hL₁G.mem hL₁fix hvs
  let t : Finset ι := Finset.univ.filter fun j => j ≠ k ∧ j ∉ s
  have ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s := fun j hj => (Finset.mem_filter.1 hj).2
  have htc : t.card ≤ Fintype.card ι := Finset.card_le_univ t
  obtain ⟨L₂, hL₂G, hL₂fix, hxk2, hxt2⟩ := clear_x_on_finset hk t ht v₁ hx1
  set v₂ := L₂ *ᵥ v₁
  have hv₂s : SupportedOff s v₂ := supportedOff_mulVec hL₂G.mem hL₂fix hv₁s
  have hv₂x : Symp.x v₂ = Pi.single k 1 := by
    funext j
    by_cases hjk : j = k
    · subst hjk; simpa using hxk2
    · by_cases hjs : j ∈ s
      · simp [hjk, (hv₂s j hjs).1]
      · simp [hjk, hxt2 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk, hjs⟩)]
  obtain ⟨L₃, hL₃G, hL₃fix, hv₃x, hzt3⟩ := clear_z_on_finset hk t ht v₂ hv₂x
  set v₃ := L₃ *ᵥ v₂
  have hv₃s : SupportedOff s v₃ := supportedOff_mulVec hL₃G.mem hL₃fix hv₂s
  have hv₃z_ne : ∀ j ≠ k, Symp.z v₃ j = 0 := by
    intro j hjk
    by_cases hjs : j ∈ s
    · exact (hv₃s j hjs).2
    · exact hzt3 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk, hjs⟩)
  have hv₃ : (L₃ * (L₂ * L₁)) *ᵥ v = v₃ := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hG : IsGateProduct (t.card + (t.card + 2)) (L₃ * (L₂ * L₁)) := (hL₁G.mul hL₂G).mul hL₃G
  rcases F2.eq_zero_or_eq_one (Symp.z v₃ k) with hzk | hzk
  · refine ⟨L₃ * (L₂ * L₁), hG.mono (by omega), fixes_mul hL₃fix (fixes_mul hL₂fix hL₁fix), ?_⟩
    rw [hv₃]
    apply Symp.ext_xz
    · simpa [eX] using hv₃x
    · funext j
      by_cases hjk : j = k
      · subst hjk; simpa [eX] using hzk
      · simpa [eX] using hv₃z_ne j hjk
  · refine ⟨phaseMatrix k * (L₃ * (L₂ * L₁)), (hG.mul (IsGateProduct.phase k)).mono (by omega),
      fixes_mul (fixes_phase hk) (fixes_mul hL₃fix (fixes_mul hL₂fix hL₁fix)), ?_⟩
    rw [← mulVec_mulVec, hv₃, phaseMatrix_mulVec]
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
    ∃ L, IsGateProduct (3 * t.card) L ∧ Fixes s L ∧ L *ᵥ eX k = eX k ∧
      Symp.z (L *ᵥ w) k = 1 ∧
      ∀ j ∈ t, Symp.x (L *ᵥ w) j = 0 ∧ Symp.z (L *ᵥ w) j = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨1, IsGateProduct.one, fixes_one s, one_mulVec _, by simpa using hwk,
      fun _ h => by simp at h⟩
  | @insert a t' ha ih =>
    have hat := ht a (Finset.mem_insert_self a t')
    obtain ⟨L₁, hL₁G, hL₁fix, hL₁X, hzk, hzt'⟩ :=
      ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))
    rw [Finset.card_insert_of_notMem ha]
    set w' := L₁ *ᵥ w
    have hHaX : hadamardMatrix a *ᵥ eX k = eX k :=
      (fixes_hadamard (s := {k}) (by simpa using hat.1) k (Finset.mem_singleton_self k)).1
    have hSaX : phaseMatrix a *ᵥ eX k = eX k :=
      (fixes_phase (s := {k}) (by simpa using hat.1) k (Finset.mem_singleton_self k)).1
    have hCX : cnotMatrix a k *ᵥ eX k = eX k := cnot_mulVec_eX_target hat.1
    have step : ∃ L₂, IsGateProduct 3 L₂ ∧ Fixes s L₂ ∧ L₂ *ᵥ eX k = eX k ∧
        Symp.z (L₂ *ᵥ w') k = 1 ∧
        Symp.x (L₂ *ᵥ w') a = 0 ∧ Symp.z (L₂ *ᵥ w') a = 0 ∧
        ∀ j ∈ t', Symp.x (L₂ *ᵥ w') j = 0 ∧ Symp.z (L₂ *ᵥ w') j = 0 := by
      rcases F2.eq_zero_or_eq_one (Symp.x w' a) with hxa | hxa <;>
        rcases F2.eq_zero_or_eq_one (Symp.z w' a) with hza | hza
      · exact ⟨1, IsGateProduct.one.mono (by omega), fixes_one s, one_mulVec _, by simpa using hzk,
          by simpa using hxa, by simpa using hza, fun j hj => by simpa using hzt' j hj⟩
      · refine ⟨cnotMatrix a k, (IsGateProduct.cnot hat.1).mono (by omega),
          fixes_cnot hat.1 hat.2 hk, hCX, ?_, ?_, ?_, ?_⟩
        · rw [cnotMatrix_mulVec]; simp [hat.1.symm, hzk]
        · rw [cnotMatrix_mulVec]; simp [hat.1, hxa]
        · rw [cnotMatrix_mulVec]; simp [hza, hzk, CharTwo.add_self_eq_zero]
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj)).1
          rw [cnotMatrix_mulVec]; simp [hja, hjk, (hzt' j hj).1, (hzt' j hj).2]
      · refine ⟨cnotMatrix a k * hadamardMatrix a,
          ((IsGateProduct.hadamard a).mul (IsGateProduct.cnot hat.1)).mono (by omega),
          fixes_mul (fixes_cnot hat.1 hat.2 hk) (fixes_hadamard hat.2),
          by rw [← mulVec_mulVec, hHaX, hCX], ?_, ?_, ?_, ?_⟩
        · rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hzk]
        · rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hza]
        · rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hxa, hzk, CharTwo.add_self_eq_zero]
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj)).1
          rw [← mulVec_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hja, hjk, (hzt' j hj).1, (hzt' j hj).2]
      · refine ⟨cnotMatrix a k * (hadamardMatrix a * phaseMatrix a),
          (((IsGateProduct.phase a).mul (IsGateProduct.hadamard a)).mul
            (IsGateProduct.cnot hat.1)).mono (by omega),
          fixes_mul (fixes_cnot hat.1 hat.2 hk) (fixes_mul (fixes_hadamard hat.2)
            (fixes_phase hat.2)),
          by rw [← mulVec_mulVec, ← mulVec_mulVec, hSaX, hHaX, hCX], ?_, ?_, ?_, ?_⟩
        · rw [← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hzk]
        · rw [← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hxa, hza, CharTwo.add_self_eq_zero]
        · rw [← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hat.1.symm, hxa, hzk, CharTwo.add_self_eq_zero]
        · intro j hj
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          have hjk : j ≠ k := (ht j (Finset.mem_insert_of_mem hj)).1
          rw [← mulVec_mulVec, ← mulVec_mulVec,
            phaseMatrix_mulVec, hadamardMatrix_mulVec, cnotMatrix_mulVec]
          simp [hja, hjk, (hzt' j hj).1, (hzt' j hj).2]
    obtain ⟨L₂, hL₂G, hL₂fix, hL₂X, hzk2, hxa2, hza2, hzt2⟩ := step
    refine ⟨L₂ * L₁, (hL₁G.mul hL₂G).mono (by omega), fixes_mul hL₂fix hL₁fix, ?_, ?_, ?_⟩
    · rw [← mulVec_mulVec, hL₁X, hL₂X]
    · rw [← mulVec_mulVec]; exact hzk2
    · intro j hj
      rw [← mulVec_mulVec]
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact ⟨hxa2, hza2⟩
      · exact hzt2 j hj'

private theorem exists_mulVec_eq_eZ_fixing_eX {s : Finset ι} {k : ι} (hk : k ∉ s)
    {w : Symp ι F2} (hws : SupportedOff s w) (hwk : Symp.z w k = 1) :
    ∃ L, IsGateProduct (3 * Fintype.card ι + 3) L ∧ Fixes s L ∧ L *ᵥ eX k = eX k ∧
      L *ᵥ w = eZ k := by
  let t : Finset ι := Finset.univ.filter fun j => j ≠ k ∧ j ∉ s
  have ht : ∀ j ∈ t, j ≠ k ∧ j ∉ s := fun j hj => (Finset.mem_filter.1 hj).2
  have htc : t.card ≤ Fintype.card ι := Finset.card_le_univ t
  obtain ⟨L₁, hL₁G, hL₁fix, hL₁X, hzk1, hzt1⟩ := clear_xz_fixing_eX hk t ht w hwk
  set w₁ := L₁ *ᵥ w
  have hw₁s : SupportedOff s w₁ := supportedOff_mulVec hL₁G.mem hL₁fix hws
  have hw₁_ne : ∀ j ≠ k, Symp.x w₁ j = 0 ∧ Symp.z w₁ j = 0 := by
    intro j hjk
    by_cases hjs : j ∈ s
    · exact hw₁s j hjs
    · exact hzt1 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjk, hjs⟩)
  rcases F2.eq_zero_or_eq_one (Symp.x w₁ k) with hxk | hxk
  · refine ⟨L₁, hL₁G.mono (by omega), hL₁fix, hL₁X, ?_⟩
    apply Symp.ext_xz <;> funext j <;> by_cases hjk : j = k
    · subst hjk; simpa [eZ] using hxk
    · simpa [eZ] using (hw₁_ne j hjk).1
    · subst hjk; simpa [eZ] using hzk1
    · simpa [eZ, hjk] using (hw₁_ne j hjk).2
  · refine ⟨dualS k * L₁, (hL₁G.mul (isGateProduct_dualS k)).mono (by omega),
      fixes_mul (fixes_dualS hk) hL₁fix,
      by rw [← mulVec_mulVec, hL₁X, dualS_mulVec_eX], ?_⟩
    rw [← mulVec_mulVec]
    change dualS k *ᵥ w₁ = eZ k
    rw [dualS_mulVec]
    apply Symp.ext_xz <;> funext j <;> by_cases hjk : j = k
    · subst hjk
      simp only [Symp.x_mk, Function.update_self, hxk, hzk1, CharTwo.add_self_eq_zero,
        eZ, Pi.zero_apply]
    · simp only [Symp.x_mk, Function.update_of_ne hjk, (hw₁_ne j hjk).1, eZ, Pi.zero_apply]
    · subst hjk; simpa [eZ] using hzk1
    · simpa [eZ, hjk] using (hw₁_ne j hjk).2

private theorem exists_fixes_mul (s : Finset ι) {U : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hU : U ∈ Matrix.symplecticGroup ι F2) :
    ∃ L, IsGateProduct (s.card * (5 * Fintype.card ι + 6)) L ∧ Fixes s (L * U) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, IsGateProduct.one.mono (by simp), fun _ h => by simp at h⟩
  | @insert k s' hk ih =>
    obtain ⟨L₀, hL₀G, hL₀fix⟩ := ih
    set U₀ := L₀ * U
    have hU₀ : U₀ ∈ Matrix.symplecticGroup ι F2 := mul_mem hL₀G.mem hU
    have hU₀mem := (mem_symplecticGroup_iff U₀).1 hU₀
    have hvs : SupportedOff s' (U₀ *ᵥ eX k) := by
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      refine ⟨?_, ?_⟩
      · rw [← form_eZ_left, ← (hL₀fix j hj).2, hU₀mem, form_eZ_left]
        simp [eX, hjk]
      · rw [← form_eX_right, ← (hL₀fix j hj).1, hU₀mem, form_eX_right]
        simp [eX]
    have hv0 : U₀ *ᵥ eX k ≠ 0 := by
      intro h0
      have h1 : Symp.form (U₀ *ᵥ eZ k) (U₀ *ᵥ eX k) = 1 := by
        rw [hU₀mem, form_eZ_left]
        simp [eX]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    obtain ⟨L₁, hL₁G, hL₁fix, hL₁v⟩ := exists_mulVec_eq_eX hk hv0 hvs
    set U₁ := L₁ * U₀
    have hU₁fix : Fixes s' U₁ := fixes_mul hL₁fix hL₀fix
    have hU₁X : U₁ *ᵥ eX k = eX k := by
      rw [← mulVec_mulVec]
      exact hL₁v
    have hU₁mem := (mem_symplecticGroup_iff U₁).1 (mul_mem hL₁G.mem hU₀)
    have hws : SupportedOff s' (U₁ *ᵥ eZ k) := by
      intro j hj
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      refine ⟨?_, ?_⟩
      · rw [← form_eZ_left, ← (hU₁fix j hj).2, hU₁mem, form_eZ_left]
        simp [eZ]
      · rw [← form_eX_right, ← (hU₁fix j hj).1, hU₁mem, form_eX_right]
        simp [eZ, hjk.symm]
    have hwk : Symp.z (U₁ *ᵥ eZ k) k = 1 := by
      rw [← form_eX_right, ← hU₁X, hU₁mem, form_eX_right]
      simp [eZ]
    obtain ⟨L₂, hL₂G, hL₂fix, hL₂X, hL₂w⟩ := exists_mulVec_eq_eZ_fixing_eX hk hws hwk
    refine ⟨L₂ * (L₁ * L₀), ((hL₀G.mul hL₁G).mul hL₂G).mono ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hk]
      nlinarith
    have hLU : L₂ * (L₁ * L₀) * U = L₂ * U₁ := by simp [U₁, U₀, Matrix.mul_assoc]
    rw [hLU]
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · refine ⟨?_, ?_⟩
      · rw [← mulVec_mulVec, hU₁X, hL₂X]
      · rw [← mulVec_mulVec, hL₂w]
    · exact fixes_mul hL₂fix hU₁fix j hj'

/-- **Procedure 6.5, counted.** Every binary symplectic matrix is a product of at most
`n (5n + 6)` matrices of Hadamard, phase, controlled-NOT and controlled-`Z` gates (Gottesman,
Section 6.3, p. 103). -/
theorem isGateProduct_of_mem {U : Matrix (ι ⊕ ι) (ι ⊕ ι) F2}
    (hU : U ∈ Matrix.symplecticGroup ι F2) :
    IsGateProduct (Fintype.card ι * (5 * Fintype.card ι + 6)) U := by
  have hUinv : U⁻¹ ∈ Matrix.symplecticGroup ι F2 := by
    have h := (⟨U, hU⟩ : Matrix.symplecticGroup ι F2)⁻¹.property
    rwa [SymplecticGroup.coe_inv'] at h
  obtain ⟨L, hLG, hfix⟩ := exists_fixes_mul (Finset.univ : Finset ι) hUinv
  have hLU : L * U⁻¹ = 1 := by
    ext r (j | j)
    · have h := congrFun (hfix j (Finset.mem_univ j)).1 r
      rw [eX, mk_single_zero, mulVec_single_one] at h
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
    · have h := congrFun (hfix j (Finset.mem_univ j)).2 r
      rw [eZ, mk_zero_single, mulVec_single_one] at h
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hLeq : L = U := by
    calc L = L * (U⁻¹ * U) := by
          rw [Matrix.nonsing_inv_mul U (SymplecticGroup.symplectic_det hU), Matrix.mul_one]
      _ = U := by rw [← Matrix.mul_assoc, hLU, Matrix.one_mul]
  exact hLeq ▸ hLG.mono (by simp)

end Elimination

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The symplectic matrices of the Hadamard gates, the phase gates and the controlled-NOT gates
generate the binary symplectic group (Gottesman, Procedure 6.5, p. 103, and the proof of
Theorem 6.8). -/
theorem closure_gateSet :
    Subgroup.closure (PauliAut.toSymplectic '' PauliAut.gateSet ι) = ⊤ := by
  refine eq_top_iff.2 fun U _ => ?_
  obtain ⟨φ, hφ, hU⟩ := (isGateProduct_of_mem U.property).exists_mem_closure
  rw [← MonoidHom.map_closure]
  exact ⟨φ, hφ, Subtype.ext hU⟩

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
