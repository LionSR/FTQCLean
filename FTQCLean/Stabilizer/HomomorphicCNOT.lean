/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.Gate
import FTQCLean.Stabilizer.Homological
import FTQCLean.Stabilizer.PropagationRules

/-!
# Homomorphic CNOT from chain maps

A homomorphism `γ : Q′ → Q` of the chain complexes of two CSS codes gives a pattern of physical
CNOT gates, controlled by the qubits of `Q` and targeting the qubits of `Q′`, with a CNOT from
qubit `i` of `Q` to qubit `j` of `Q′` exactly when `γ₁[i, j] = 1`. This pattern preserves the
stabilizer group of the two blocks (Huang–Jochym-O'Connor–Yoder; Xu et al., arXiv:2407.18490,
Def. *Homomorphic CNOT*, §II.D).

This file proves the statement once for two arbitrary CSS codes: the CNOT pattern of a matrix `γ`
preserves the joint stabilizer of `Q` and `Q′` if and only if `γᵀ` maps the `X`-stabilizers of
`Q` into those of `Q′` and `γ` maps the `Z`-stabilizers of `Q′` into those of `Q`. Both
conditions follow from the commutation of `γ` with the boundary maps, for check-matrix codes and
for the codes of a based chain complex. It then proves the two propositions of §III.A of the
source, that tensor products of chain maps are chain maps of the total complex
`BasedComplex.tensor`. The hypergraph product is `FTQCLean.Stabilizer.HGPHomomorphism`.

## Main definitions

* `CSSCode.directSum`: two CSS codes side by side on `ι ⊕ ι'`.
* `PauliAut.homCNOT γ`: the CNOT pattern of `γ : Matrix ι ι' F2`, as a Pauli automorphism.
* `BasedComplex.IsChainMap`: degreewise matrices that commute with the boundary maps.

## Main statements

* `CSSCode.hat_directSum`: comparison with `StabCode.directSum`.
* `PauliAut.homCNOT_eq_noncommProd`: `homCNOT γ` is the commuting product of the physical gates
  `CNOT(inl i, inr j)` over the entries `γ i j = 1`.
* `CSSCode.mapAut_homCNOT_iff`: the stabilizer-preservation criterion.
* `CSSCode.mapAut_homCNOT_ofCheck`: chain-map commutation suffices for check-matrix codes.
* `BasedComplex.IsChainMap.mapAut_homCNOT`: chain maps of based complexes give homomorphic CNOTs.
* `BasedComplex.IsChainMap.tensor`: the tensor product of chain maps is a chain map (Props.
  *classically induced homomorphism* for product complexes and for homological product codes).
-/

open Matrix
open scoped Kronecker

/-! ### Two CSS codes side by side -/

namespace CSSCode

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The CSS code of two independent blocks `Q` on `ι` and `Q'` on `ι'`, on the qubits `ι ⊕ ι'`. -/
def directSum (Q : CSSCode ι) (Q' : CSSCode ι') : CSSCode (ι ⊕ ι') where
  C_X :=
    { carrier := {x | x ∘ Sum.inl ∈ Q.C_X ∧ x ∘ Sum.inr ∈ Q'.C_X}
      add_mem' := fun hx hy => ⟨Q.C_X.add_mem hx.1 hy.1, Q'.C_X.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨Q.C_X.zero_mem, Q'.C_X.zero_mem⟩
      smul_mem' := fun c _ hx => ⟨Q.C_X.smul_mem c hx.1, Q'.C_X.smul_mem c hx.2⟩ }
  C_Z :=
    { carrier := {z | z ∘ Sum.inl ∈ Q.C_Z ∧ z ∘ Sum.inr ∈ Q'.C_Z}
      add_mem' := fun hx hy => ⟨Q.C_Z.add_mem hx.1 hy.1, Q'.C_Z.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨Q.C_Z.zero_mem, Q'.C_Z.zero_mem⟩
      smul_mem' := fun c _ hx => ⟨Q.C_Z.smul_mem c hx.1, Q'.C_Z.smul_mem c hx.2⟩ }
  orth := by
    intro x hx
    rw [LinearCode.mem_dual]
    intro z hz
    have h1 := Q.dotProduct_eq_zero' hx.1 hz.1
    have h2 := Q'.dotProduct_eq_zero' hx.2 hz.2
    simp only [dotProduct, Function.comp_apply] at h1 h2
    rw [dotProduct, Fintype.sum_sum_type, h1, h2, add_zero]

@[simp] theorem mem_directSum_C_X {Q : CSSCode ι} {Q' : CSSCode ι'} {x : ι ⊕ ι' → F2} :
    x ∈ (Q.directSum Q').C_X ↔ x ∘ Sum.inl ∈ Q.C_X ∧ x ∘ Sum.inr ∈ Q'.C_X :=
  Iff.rfl

@[simp] theorem mem_directSum_C_Z {Q : CSSCode ι} {Q' : CSSCode ι'} {z : ι ⊕ ι' → F2} :
    z ∈ (Q.directSum Q').C_Z ↔ z ∘ Sum.inl ∈ Q.C_Z ∧ z ∘ Sum.inr ∈ Q'.C_Z :=
  Iff.rfl

/-- The symplectic image of the direct sum is that of `StabCode.directSum`, so the two codes have
the same number of logical qubits and the same distance. -/
theorem hat_directSum (Q : CSSCode ι) (Q' : CSSCode ι') :
    (Q.directSum Q').toStabCode.hat = (StabCode.directSum Q.toStabCode Q'.toStabCode).hat := by
  ext v
  rw [StabCode.hat_directSum, StabCode.mem_sumHat, mem_hat_toStabCode, mem_hat_toStabCode,
    mem_hat_toStabCode]
  exact and_and_and_comm

end CSSCode

/-! ### The CNOT pattern of a matrix -/

namespace Pauli

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The action of the CNOT pattern of `γ : Matrix ι ι' F2` (a CNOT from qubit `inl i` to qubit
`inr j` for each entry `γ i j = 1`) on a Pauli operator in normal form: the `x` part of the target
block gains `x_ι ᵥ* γ`, and the `z` part of the control block gains `γ *ᵥ z_ι'`. -/
def homCNOTFun (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) : Pauli (ι ⊕ ι') :=
  ⟨Sum.elim (P.x ∘ Sum.inl) (P.x ∘ Sum.inr + (P.x ∘ Sum.inl) ᵥ* γ),
   Sum.elim (P.z ∘ Sum.inl + γ *ᵥ (P.z ∘ Sum.inr)) (P.z ∘ Sum.inr), P.phase⟩

@[simp] theorem homCNOTFun_x_inl (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    (homCNOTFun γ P).x ∘ Sum.inl = P.x ∘ Sum.inl := rfl

@[simp] theorem homCNOTFun_x_inr (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    (homCNOTFun γ P).x ∘ Sum.inr = P.x ∘ Sum.inr + (P.x ∘ Sum.inl) ᵥ* γ := rfl

@[simp] theorem homCNOTFun_z_inl (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    (homCNOTFun γ P).z ∘ Sum.inl = P.z ∘ Sum.inl + γ *ᵥ (P.z ∘ Sum.inr) := rfl

@[simp] theorem homCNOTFun_z_inr (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    (homCNOTFun γ P).z ∘ Sum.inr = P.z ∘ Sum.inr := rfl

@[simp] theorem homCNOTFun_phase (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    (homCNOTFun γ P).phase = P.phase := rfl

omit [Fintype ι] [Fintype ι'] in
private theorem matrix_add_self (γ : Matrix ι ι' F2) : γ + γ = 0 := by
  ext i j; exact CharTwo.add_self_eq_zero _

/-- The composite of the CNOT patterns of `γ` and `δ` is the CNOT pattern of `γ + δ`. -/
theorem homCNOTFun_homCNOTFun (γ δ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    homCNOTFun γ (homCNOTFun δ P) = homCNOTFun (γ + δ) P := by
  ext p
  · cases p with
    | inl i => rfl
    | inr j =>
      simp only [homCNOTFun, Sum.elim_inr, Pi.add_apply, Function.comp_apply, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.vecMul_add]
      ring
  · cases p with
    | inl i =>
      simp only [homCNOTFun, Sum.elim_inl, Pi.add_apply, Function.comp_apply, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.add_mulVec]
      ring
    | inr j => rfl
  · rfl

theorem homCNOTFun_zero (P : Pauli (ι ⊕ ι')) : homCNOTFun (0 : Matrix ι ι' F2) P = P := by
  ext p
  · cases p <;> simp [homCNOTFun]
  · cases p <;> simp [homCNOTFun]
  · rfl

theorem homCNOTFun_invol (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    homCNOTFun γ (homCNOTFun γ P) = P := by
  rw [homCNOTFun_homCNOTFun, matrix_add_self, homCNOTFun_zero]

theorem homCNOTFun_scalar (γ : Matrix ι ι' F2) (k : ZMod 4) :
    homCNOTFun γ (scalar k : Pauli (ι ⊕ ι')) = scalar k := by
  ext p
  · cases p <;> simp [homCNOTFun, scalar]
  · cases p <;> simp [homCNOTFun, scalar]
  · rfl

theorem homCNOTFun_mul (γ : Matrix ι ι' F2) (P Q : Pauli (ι ⊕ ι')) :
    homCNOTFun γ (P * Q) = homCNOTFun γ P * homCNOTFun γ Q := by
  ext p
  · cases p with
    | inl i => rfl
    | inr j =>
      simp only [homCNOTFun, GenPauli.mul_x, Sum.elim_inr, Pi.add_apply, Function.comp_apply,
        Pi.add_comp, Matrix.add_vecMul]
      ring
  · cases p with
    | inl i =>
      simp only [homCNOTFun, GenPauli.mul_z, Sum.elim_inl, Pi.add_apply, Function.comp_apply,
        Pi.add_comp, Matrix.mulVec_add]
      ring
    | inr j => rfl
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase + F2.toPhase ((homCNOTFun γ P).z ⬝ᵥ (homCNOTFun γ Q).x)
    congr 2
    rw [Matrix.dotProduct_block, Matrix.dotProduct_block]
    simp only [homCNOTFun, Sum.elim_comp_inl, Sum.elim_comp_inr, add_dotProduct, dotProduct_add]
    have hcross : (γ *ᵥ (P.z ∘ Sum.inr)) ⬝ᵥ (Q.x ∘ Sum.inl) =
        (P.z ∘ Sum.inr) ⬝ᵥ ((Q.x ∘ Sum.inl) ᵥ* γ) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    rw [hcross]
    generalize (P.z ∘ Sum.inl) ⬝ᵥ (Q.x ∘ Sum.inl) = a
    generalize (P.z ∘ Sum.inr) ⬝ᵥ (Q.x ∘ Sum.inr) = b
    generalize (P.z ∘ Sum.inr) ⬝ᵥ ((Q.x ∘ Sum.inl) ᵥ* γ) = c
    revert a b c
    decide

end Pauli

namespace PauliAut

open Pauli

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- **Homomorphic CNOT** (arXiv:2407.18490, Def. *Homomorphic CNOT*): the pattern of physical
CNOT gates given by `γ : Matrix ι ι' F2`, with control `inl i` and target `inr j` for each
entry `γ i j = 1`, as a phase-fixing automorphism of the Pauli group on `ι ⊕ ι'`. It equals the
commuting product of those gates (`homCNOT_eq_noncommProd`). -/
def homCNOT (γ : Matrix ι ι' F2) : PauliAut (ι ⊕ ι') :=
  mk { toFun := homCNOTFun γ
       invFun := homCNOTFun γ
       left_inv := homCNOTFun_invol γ
       right_inv := homCNOTFun_invol γ
       map_mul' := homCNOTFun_mul γ }
    (homCNOTFun_scalar γ)

@[simp] theorem homCNOT_apply (γ : Matrix ι ι' F2) (P : Pauli (ι ⊕ ι')) :
    homCNOT γ P = homCNOTFun γ P :=
  rfl

/-- Homomorphic CNOTs compose additively: `homCNOT (γ + δ) = homCNOT γ * homCNOT δ`. -/
theorem homCNOT_add (γ δ : Matrix ι ι' F2) : homCNOT (γ + δ) = homCNOT γ * homCNOT δ :=
  ext fun P => (homCNOTFun_homCNOTFun γ δ P).symm

@[simp] theorem homCNOT_zero : homCNOT (0 : Matrix ι ι' F2) = 1 :=
  ext homCNOTFun_zero

/-- A homomorphic CNOT is an involution. -/
@[simp] theorem inv_homCNOT (γ : Matrix ι ι' F2) : (homCNOT γ)⁻¹ = homCNOT γ :=
  inv_eq_of_mul_eq_one_right (by
    rw [← homCNOT_add, show γ + γ = 0 from by ext i j; exact CharTwo.add_self_eq_zero _,
      homCNOT_zero])

/-- Any two homomorphic CNOTs between the same two blocks commute. -/
theorem commute_homCNOT (γ δ : Matrix ι ι' F2) : Commute (homCNOT γ) (homCNOT δ) := by
  change homCNOT γ * homCNOT δ = homCNOT δ * homCNOT γ
  rw [← homCNOT_add, ← homCNOT_add, add_comm]

variable [DecidableEq ι] [DecidableEq ι']

/-- The homomorphic CNOT of a matrix unit is the single physical CNOT gate. -/
theorem homCNOT_single (i : ι) (j : ι') :
    homCNOT (Matrix.single i j (1 : F2)) = cnot (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr := by
  refine ext fun P => ?_
  ext p
  · cases p with
    | inl i' => simp [homCNOTFun, cnotFun]
    | inr j' =>
      simp only [homCNOT_apply, homCNOTFun, Sum.elim_inr, Pi.add_apply, Function.comp_apply]
      change _ = Function.update P.x (Sum.inr j) (P.x (Sum.inr j) + P.x (Sum.inl i)) (Sum.inr j')
      by_cases hj : j' = j
      · subst hj
        simp [Matrix.vecMul, dotProduct, Matrix.single_apply]
      · simp [Matrix.vecMul, dotProduct, hj, Ne.symm hj]
  · cases p with
    | inl i' =>
      simp only [homCNOT_apply, homCNOTFun, Sum.elim_inl, Pi.add_apply, Function.comp_apply]
      change _ = Function.update P.z (Sum.inl i) (P.z (Sum.inl i) + P.z (Sum.inr j)) (Sum.inl i')
      by_cases hi : i' = i
      · subst hi
        simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, hi, Ne.symm hi]
    | inr j' => simp [homCNOTFun, cnotFun]
  · rfl

private theorem pairwise_commute_cnot (s : Finset (ι × ι')) :
    (s : Set (ι × ι')).Pairwise fun p q =>
      Commute (cnot (Sum.inl p.1) (Sum.inr p.2) Sum.inl_ne_inr : PauliAut (ι ⊕ ι'))
        (cnot (Sum.inl q.1) (Sum.inr q.2) Sum.inl_ne_inr) := by
  intro p _ q _ _
  rw [← homCNOT_single, ← homCNOT_single]
  exact commute_homCNOT _ _

private theorem noncommProd_cnot_eq (s : Finset (ι × ι')) :
    s.noncommProd (fun p => (cnot (Sum.inl p.1) (Sum.inr p.2) Sum.inl_ne_inr : PauliAut (ι ⊕ ι')))
      (pairwise_commute_cnot s) =
    homCNOT (∑ p ∈ s, Matrix.single p.1 p.2 (1 : F2)) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, ih, Finset.sum_insert ha, homCNOT_add,
      homCNOT_single]

/-- **The homomorphic CNOT is a CNOT circuit.** `homCNOT γ` is the commuting product of the
physical gates `CNOT(inl i, inr j)` over the entries with `γ i j = 1`, the gate pattern of
arXiv:2407.18490, Def. *Homomorphic CNOT*. -/
theorem homCNOT_eq_noncommProd (γ : Matrix ι ι' F2) :
    homCNOT γ =
      (Finset.univ.filter fun p : ι × ι' => γ p.1 p.2 = 1).noncommProd
        (fun p => cnot (Sum.inl p.1) (Sum.inr p.2) Sum.inl_ne_inr) (pairwise_commute_cnot _) := by
  rw [noncommProd_cnot_eq]
  congr 1
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.single_apply]
  by_cases h : γ i j = 1
  · rw [Finset.sum_eq_single_of_mem (i, j) (by simp [h])]
    · simp [h]
    · rintro ⟨i', j'⟩ _ hne
      simp only [ite_eq_right_iff]
      rintro ⟨h1, h2⟩
      exact absurd (Prod.ext h1 h2) hne
  · have h0 : γ i j = 0 := by
      have key : ∀ a : F2, a ≠ 1 → a = 0 := by decide
      exact key _ h
    rw [h0]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    have hp' : γ p.1 p.2 = 1 := (Finset.mem_filter.1 hp).2
    simp only [ite_eq_right_iff]
    rintro ⟨h1, h2⟩
    exact absurd (by rw [← h1, ← h2]; exact hp') h

end PauliAut

/-! ### Stabilizer preservation -/

namespace CSSCode

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

open Pauli

private theorem add_add_self_f2 {κ : Type*} (a b : κ → F2) : a + b + b = a := by
  funext k
  simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **Homomorphic CNOTs preserve the stabilizer** (arXiv:2407.18490, Def. *Homomorphic CNOT* and
the paragraph after it). The CNOT pattern of `γ` maps the joint stabilizer group of the blocks
`Q` (controls) and `Q'` (targets) onto itself if and only if `γᵀ` maps the `X`-stabilizers of
`Q` into those of `Q'` and `γ` maps the `Z`-stabilizers of `Q'` into those of `Q`. -/
theorem mapAut_homCNOT_iff (Q : CSSCode ι) (Q' : CSSCode ι') (γ : Matrix ι ι' F2) :
    (Q.directSum Q').toStabCode.mapAut (PauliAut.homCNOT γ) = (Q.directSum Q').toStabCode ↔
      (∀ x ∈ Q.C_X, x ᵥ* γ ∈ Q'.C_X) ∧ (∀ z ∈ Q'.C_Z, γ *ᵥ z ∈ Q.C_Z) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · have hP : (ofX (Sum.elim x 0) : Pauli (ι ⊕ ι')) ∈ (Q.directSum Q').toStabCode :=
        ⟨⟨by simpa using hx, by simp⟩, ⟨Q.C_Z.zero_mem, Q'.C_Z.zero_mem⟩,
          rfl⟩
      rw [← h, StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply] at hP
      have := hP.1.2
      simpa [homCNOTFun, ofX] using this
    · have hP : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')) ∈ (Q.directSum Q').toStabCode :=
        ⟨⟨Q.C_X.zero_mem, Q'.C_X.zero_mem⟩, ⟨by simp, by simpa using hz⟩,
          rfl⟩
      rw [← h, StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply] at hP
      have := hP.2.1.1
      simpa [homCNOTFun, ofZ] using this
  · rintro ⟨hX, hZ⟩
    ext P
    rw [StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply, mem_toStabCode,
      mem_toStabCode, mem_directSum_C_X, mem_directSum_C_Z, mem_directSum_C_X, mem_directSum_C_Z,
      homCNOTFun_x_inl, homCNOTFun_x_inr, homCNOTFun_z_inl, homCNOTFun_z_inr, homCNOTFun_phase]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hz0, hz1⟩, hp⟩
      refine ⟨⟨hx0, ?_⟩, ⟨?_, hz1⟩, hp⟩
      · have h := Q'.C_X.add_mem hx1 (hX _ hx0)
        rwa [add_add_self_f2] at h
      · have h := Q.C_Z.add_mem hz0 (hZ _ hz1)
        rwa [add_add_self_f2] at h
    · rintro ⟨⟨hx0, hx1⟩, ⟨hz0, hz1⟩, hp⟩
      exact ⟨⟨hx0, Q'.C_X.add_mem hx1 (hX _ hx0)⟩, ⟨Q.C_Z.add_mem hz0 (hZ _ hz1), hz1⟩, hp⟩

/-- **Logical action of a homomorphic CNOT on `X`-type operators of the control block**: `X^x`
on `Q` is mapped to `X^x ⊗ X^{γᵀ x}` (arXiv:2407.18490, §III.C). -/
theorem homCNOT_ofX_inl (γ : Matrix ι ι' F2) (x : ι → F2) :
    PauliAut.homCNOT γ (ofX (Sum.elim x 0)) = ofX (Sum.elim x (x ᵥ* γ)) := by
  ext p
  · cases p <;> simp [homCNOTFun, ofX]
  · cases p <;> simp [homCNOTFun, ofX]
  · rfl

/-- **Logical action of a homomorphic CNOT on `Z`-type operators of the target block**: `Z^z`
on `Q'` is mapped to `Z^{γ z} ⊗ Z^z` (arXiv:2407.18490, §III.C). -/
theorem homCNOT_ofZ_inr (γ : Matrix ι ι' F2) (z : ι' → F2) :
    PauliAut.homCNOT γ (ofZ (Sum.elim 0 z)) = ofZ (Sum.elim (γ *ᵥ z) z) := by
  ext p
  · cases p <;> simp [homCNOTFun, ofZ]
  · cases p <;> simp [homCNOTFun, ofZ]
  · rfl

/-- `X`-type operators of the target block and `Z`-type operators of the control block are left
unchanged by a homomorphic CNOT. -/
theorem homCNOT_ofX_inr (γ : Matrix ι ι' F2) (x : ι' → F2) :
    PauliAut.homCNOT γ (ofX (Sum.elim 0 x)) = ofX (Sum.elim 0 x) := by
  ext p
  · cases p <;> simp [homCNOTFun, ofX]
  · cases p <;> simp [homCNOTFun, ofX]
  · rfl

theorem homCNOT_ofZ_inl (γ : Matrix ι ι' F2) (z : ι → F2) :
    PauliAut.homCNOT γ (ofZ (Sum.elim z 0)) = ofZ (Sum.elim z 0) := by
  ext p
  · cases p <;> simp [homCNOTFun, ofZ]
  · cases p <;> simp [homCNOTFun, ofZ]
  · rfl

/-- **Chain-map commutation gives a homomorphic CNOT** for check-matrix codes. If
`HX * γ = γ₀ * HX'` and `γ * HZ'ᵀ = HZᵀ * γ₂` (the two squares of the commutative diagram in
arXiv:2407.18490, Def. *Homomorphic CNOT*, with `∂₁ = HX` and `∂₂ = HZᵀ`), the CNOT pattern of
`γ` preserves the joint stabilizer. -/
theorem mapAut_homCNOT_ofCheck {ρX ρZ ρX' ρZ' : Type*} [Fintype ρX] [Fintype ρZ] [Fintype ρX']
    [Fintype ρZ'] (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0)
    (HX' : Matrix ρX' ι' F2) (HZ' : Matrix ρZ' ι' F2) (h' : HX' * HZ'ᵀ = 0)
    (γ : Matrix ι ι' F2) (γ₀ : Matrix ρX ρX' F2) (γ₂ : Matrix ρZ ρZ' F2)
    (h₁ : HX * γ = γ₀ * HX') (h₂ : γ * HZ'ᵀ = HZᵀ * γ₂) :
    ((ofCheck HX HZ h).directSum (ofCheck HX' HZ' h')).toStabCode.mapAut (PauliAut.homCNOT γ) =
      ((ofCheck HX HZ h).directSum (ofCheck HX' HZ' h')).toStabCode := by
  rw [mapAut_homCNOT_iff]
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hx
    refine LinearCode.mem_ofGenerator.2 ⟨c ᵥ* γ₀, ?_⟩
    rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h₁]
  · obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.1 hz
    refine LinearCode.mem_ofGenerator.2 ⟨γ₂ *ᵥ c, ?_⟩
    rw [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose]
    simp only [Matrix.mulVec_mulVec, h₂]

end CSSCode

/-! ### Chain maps of based complexes -/

namespace BasedComplex

/-- `f` is a **chain map** `C₁ → C₂` of finite based complexes over `F2`: degreewise matrices
with `f n * C₁.d n = C₂.d n * f (n + 1)` (arXiv:2407.18490, eq. (quantum_code_homo)). -/
def IsChainMap (C₁ C₂ : BasedComplex) (f : (n : ℕ) → Matrix (C₂.Cell n) (C₁.Cell n) F2) : Prop :=
  ∀ n, f n * C₁.d n = C₂.d n * f (n + 1)

/-- A chain equivalence is a chain map. -/
theorem ChainEquiv.isChainMap {C₁ C₂ : BasedComplex} (e : ChainEquiv C₁ C₂) :
    IsChainMap C₁ C₂ e.toMat :=
  e.comm

namespace IsChainMap

/-- The identity is a chain map. -/
theorem one (C : BasedComplex) : IsChainMap C C fun _ => 1 :=
  fun _ => by rw [Matrix.one_mul, Matrix.mul_one]

/-- **Homomorphic CNOT from a chain map** (arXiv:2407.18490, Def. *Homomorphic CNOT*). A chain
map `f : C' → C` gives, in every degree `i + 1`, a CNOT pattern controlled by the qubits of the
code `C.css i` and targeting the qubits of `C'.css i` that preserves the joint stabilizer. -/
theorem mapAut_homCNOT {C' C : BasedComplex} {f : (n : ℕ) → Matrix (C.Cell n) (C'.Cell n) F2}
    (hf : IsChainMap C' C f) (i : ℕ) :
    ((C.css i).directSum (C'.css i)).toStabCode.mapAut (PauliAut.homCNOT (f (i + 1))) =
      ((C.css i).directSum (C'.css i)).toStabCode :=
  CSSCode.mapAut_homCNOT_ofCheck _ _ _ _ _ _ _ (f i) (f (i + 2)) (hf i).symm
    (by rw [Matrix.transpose_transpose, Matrix.transpose_transpose]; exact hf (i + 1))

private theorem tensorMat_same {C₁ C₁' C₂ C₂' : BasedComplex}
    (P₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2)
    (P₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2) {k : ℕ} (u : Antidiag k)
    (p : C₁'.Cell u.val.1 × C₂'.Cell u.val.2) (q : C₁.Cell u.val.1 × C₂.Cell u.val.2) :
    ChainEquiv.tensorMat P₁ P₂ k ⟨u, p⟩ ⟨u, q⟩ = (P₁ u.val.1 ⊗ₖ P₂ u.val.2) p q :=
  dite_eq_left rfl

private theorem tensorMat_ne {C₁ C₁' C₂ C₂' : BasedComplex}
    (P₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2)
    (P₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2) {k : ℕ} {u w : Antidiag k} (h : w ≠ u)
    (p : C₁'.Cell u.val.1 × C₂'.Cell u.val.2) (q : C₁.Cell w.val.1 × C₂.Cell w.val.2) :
    ChainEquiv.tensorMat P₁ P₂ k ⟨u, p⟩ ⟨w, q⟩ = 0 :=
  dite_eq_right h

/-- **Tensor product of chain maps** (arXiv:2407.18490, Props. *Classically induced homomorphism
for product complexes* and *for homological product codes*). The block-diagonal Kronecker product
`γ_k = ⊕_{a + b = k} f₁_a ⊗ f₂_b` of two chain maps is a chain map of the total complexes
`C₁ ⊗ C₂ → C₁' ⊗ C₂'`. -/
theorem tensor {C₁ C₁' C₂ C₂' : BasedComplex} {f₁ : (n : ℕ) → Matrix (C₁'.Cell n) (C₁.Cell n) F2}
    {f₂ : (n : ℕ) → Matrix (C₂'.Cell n) (C₂.Cell n) F2} (h₁ : IsChainMap C₁ C₁' f₁)
    (h₂ : IsChainMap C₂ C₂' f₂) :
    IsChainMap (C₁.tensor C₂) (C₁'.tensor C₂') (ChainEquiv.tensorMat f₁ f₂) := by
  intro k
  ext ⟨⟨⟨a, b⟩, hab⟩, p⟩ ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
  have hL : (ChainEquiv.tensorMat f₁ f₂ k * (C₁.tensor C₂).d k)
      ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a', b'), hab'⟩, q⟩ =
      ((f₁ a ⊗ₖ f₂ b) * tensorBlock C₁ C₂ a b a' b') p q := by
    change ∑ x : (Σ v : Antidiag k, C₁.Cell v.val.1 × C₂.Cell v.val.2),
        ChainEquiv.tensorMat f₁ f₂ k ⟨⟨(a, b), hab⟩, p⟩ x *
          tensorBlock C₁ C₂ x.1.val.1 x.1.val.2 a' b' x.2 q = _
    rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a, b), hab⟩, Matrix.mul_apply]
    · exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_same]
    · intro v _ hv
      exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_ne _ _ hv, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ((C₁'.tensor C₂').d k * ChainEquiv.tensorMat f₁ f₂ (k + 1))
      ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a', b'), hab'⟩, q⟩ =
      (tensorBlock C₁' C₂' a b a' b' * (f₁ a' ⊗ₖ f₂ b')) p q := by
    change ∑ x : (Σ v : Antidiag (k + 1), C₁'.Cell v.val.1 × C₂'.Cell v.val.2),
        tensorBlock C₁' C₂' a b x.1.val.1 x.1.val.2 p x.2 *
          ChainEquiv.tensorMat f₁ f₂ (k + 1) x ⟨⟨(a', b'), hab'⟩, q⟩ = _
    rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a', b'), hab'⟩, Matrix.mul_apply]
    · exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_same]
    · intro v _ hv
      exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_ne _ _ (Ne.symm hv), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  by_cases h1 : a' = a + 1 ∧ b' = b
  · obtain ⟨e₁, e₂⟩ := h1
    subst a' b'
    rw [tensorBlock_succ_left, tensorBlock_succ_left, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h₁ a]
  · by_cases h2 : a' = a ∧ b' = b + 1
    · obtain ⟨e₁, e₂⟩ := h2
      subst a' b'
      rw [tensorBlock_succ_right, tensorBlock_succ_right, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, h₂ b]
    · rw [tensorBlock_eq_zero C₁ C₂ h1 h2, tensorBlock_eq_zero C₁' C₂' h1 h2, Matrix.mul_zero,
        Matrix.zero_mul]

/-- **Homomorphic CNOT between homological product codes from classical homomorphisms**
(arXiv:2407.18490, §III.A). Chain maps `f₁ : C₁' → C₁` and `f₂ : C₂' → C₂` give, in every
degree, a stabilizer-preserving CNOT pattern from the code of `C₁ ⊗ C₂` to that of
`C₁' ⊗ C₂'`. -/
theorem mapAut_homCNOT_tensor {C₁ C₁' C₂ C₂' : BasedComplex}
    {f₁ : (n : ℕ) → Matrix (C₁.Cell n) (C₁'.Cell n) F2}
    {f₂ : (n : ℕ) → Matrix (C₂.Cell n) (C₂'.Cell n) F2} (h₁ : IsChainMap C₁' C₁ f₁)
    (h₂ : IsChainMap C₂' C₂ f₂) (i : ℕ) :
    (((C₁.tensor C₂).css i).directSum ((C₁'.tensor C₂').css i)).toStabCode.mapAut
        (PauliAut.homCNOT (ChainEquiv.tensorMat f₁ f₂ (i + 1))) =
      (((C₁.tensor C₂).css i).directSum ((C₁'.tensor C₂').css i)).toStabCode :=
  (h₁.tensor h₂).mapAut_homCNOT i

end IsChainMap

end BasedComplex
