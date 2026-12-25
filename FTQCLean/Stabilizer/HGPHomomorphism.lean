/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGP
import FTQCLean.Stabilizer.Homological
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.Gate
import Mathlib.Data.Matrix.ColumnRowPartitioned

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
source, that tensor products of chain maps are chain maps of the total complex (the library's
`BasedComplex.tensor` is the total complex), with the direct hypergraph-product instance, and the
puncture–augment homomorphism of §III.B.

## Main definitions

* `CSSCode.blockSum`: two CSS codes side by side on `ι ⊕ ι'`.
* `PauliAut.homCNOT γ`: the CNOT pattern of `γ : Matrix ι ι' F2`, as a Pauli automorphism.
* `BasedComplex.ChainMap`: a chain map of based complexes, and `ChainMap.tensor`.
* `hgpChainMap`: the qubit map of the hypergraph product induced by two classical chain maps.
* `punctureAugment`, `punctureIncl`, `punctureProj`: the puncture–augment construction.

## Main statements

* `PauliAut.homCNOT_eq_noncommProd`: `homCNOT γ` is the commuting product of the physical gates
  `CNOT(inl i, inr j)` over the entries `γ i j = 1`.
* `CSSCode.mapAut_homCNOT_iff`: the stabilizer-preservation criterion.
* `CSSCode.mapAut_homCNOT_ofCheck`: chain-map commutation suffices for check-matrix codes.
* `BasedComplex.ChainMap.mapAut_homCNOT`: chain maps of based complexes give homomorphic CNOTs.
* `BasedComplex.ChainMap.tensor`: tensor product of chain maps (Props. *classically induced
  homomorphism* for product complexes and for homological product codes).
* `mapAut_homCNOT_hgp`: the hypergraph-product instance.
* `mul_punctureIncl_eq`: the puncture–augment homomorphism `H γ₁ = H^S = γ₀ H^{S,+H₀}`
  (Prop. *Puncturing–Augmenting homomorphism*), with no rank hypothesis.
-/

open Matrix
open scoped Kronecker

/-! ### Two CSS codes side by side -/

namespace CSSCode

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The CSS code of two independent blocks `Q` on `ι` and `Q'` on `ι'`, on the qubits `ι ⊕ ι'`. -/
def blockSum (Q : CSSCode ι) (Q' : CSSCode ι') : CSSCode (ι ⊕ ι') where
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

@[simp] theorem mem_blockSum_C_X {Q : CSSCode ι} {Q' : CSSCode ι'} {x : ι ⊕ ι' → F2} :
    x ∈ (Q.blockSum Q').C_X ↔ x ∘ Sum.inl ∈ Q.C_X ∧ x ∘ Sum.inr ∈ Q'.C_X :=
  Iff.rfl

@[simp] theorem mem_blockSum_C_Z {Q : CSSCode ι} {Q' : CSSCode ι'} {z : ι ⊕ ι' → F2} :
    z ∈ (Q.blockSum Q').C_Z ↔ z ∘ Sum.inl ∈ Q.C_Z ∧ z ∘ Sum.inr ∈ Q'.C_Z :=
  Iff.rfl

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
    (Q.blockSum Q').toStabCode.mapAut (PauliAut.homCNOT γ) = (Q.blockSum Q').toStabCode ↔
      (∀ x ∈ Q.C_X, x ᵥ* γ ∈ Q'.C_X) ∧ (∀ z ∈ Q'.C_Z, γ *ᵥ z ∈ Q.C_Z) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · have hP : (ofX (Sum.elim x 0) : Pauli (ι ⊕ ι')) ∈ (Q.blockSum Q').toStabCode :=
        ⟨⟨by simpa using hx, by simp⟩, ⟨Q.C_Z.zero_mem, Q'.C_Z.zero_mem⟩,
          rfl⟩
      rw [← h, StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply] at hP
      have := hP.1.2
      simpa [homCNOTFun, ofX] using this
    · have hP : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')) ∈ (Q.blockSum Q').toStabCode :=
        ⟨⟨Q.C_X.zero_mem, Q'.C_X.zero_mem⟩, ⟨by simp, by simpa using hz⟩,
          rfl⟩
      rw [← h, StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply] at hP
      have := hP.2.1.1
      simpa [homCNOTFun, ofZ] using this
  · rintro ⟨hX, hZ⟩
    ext P
    rw [StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply, mem_toStabCode,
      mem_toStabCode, mem_blockSum_C_X, mem_blockSum_C_Z, mem_blockSum_C_X, mem_blockSum_C_Z,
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
    ((ofCheck HX HZ h).blockSum (ofCheck HX' HZ' h')).toStabCode.mapAut (PauliAut.homCNOT γ) =
      ((ofCheck HX HZ h).blockSum (ofCheck HX' HZ' h')).toStabCode := by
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

/-- A chain map `C₁ → C₂` of finite based complexes over `F2`: degreewise matrices `toMat n`
with `toMat n * C₁.d n = C₂.d n * toMat (n + 1)` (arXiv:2407.18490, eq. (quantum_code_homo)). -/
structure ChainMap (C₁ C₂ : BasedComplex) where
  /-- The matrix of the chain map in degree `n`. -/
  toMat : (n : ℕ) → Matrix (C₂.Cell n) (C₁.Cell n) F2
  /-- The chain-map commutation `toMat n * C₁.d n = C₂.d n * toMat (n + 1)`. -/
  comm : ∀ n, toMat n * C₁.d n = C₂.d n * toMat (n + 1)

/-- A chain equivalence is a chain map. -/
def ChainEquiv.toChainMap {C₁ C₂ : BasedComplex} (e : ChainEquiv C₁ C₂) : ChainMap C₁ C₂ :=
  ⟨e.toMat, e.comm⟩

namespace ChainMap

/-- The identity chain map. -/
def id (C : BasedComplex) : ChainMap C C :=
  ⟨fun _ => 1, fun _ => by rw [Matrix.one_mul, Matrix.mul_one]⟩

/-- **Homomorphic CNOT from a chain map** (arXiv:2407.18490, Def. *Homomorphic CNOT*). A chain
map `f : C' → C` gives, in every degree `i + 1`, a CNOT pattern controlled by the qubits of the
code `C.css i` and targeting the qubits of `C'.css i` that preserves the joint stabilizer. -/
theorem mapAut_homCNOT {C' C : BasedComplex} (f : ChainMap C' C) (i : ℕ) :
    ((C.css i).blockSum (C'.css i)).toStabCode.mapAut (PauliAut.homCNOT (f.toMat (i + 1))) =
      ((C.css i).blockSum (C'.css i)).toStabCode :=
  CSSCode.mapAut_homCNOT_ofCheck _ _ _ _ _ _ _ (f.toMat i) (f.toMat (i + 2)) (f.comm i).symm
    (by rw [Matrix.transpose_transpose, Matrix.transpose_transpose]; exact f.comm (i + 1))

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
def tensor {C₁ C₁' C₂ C₂' : BasedComplex} (f₁ : ChainMap C₁ C₁') (f₂ : ChainMap C₂ C₂') :
    ChainMap (C₁.tensor C₂) (C₁'.tensor C₂') where
  toMat := ChainEquiv.tensorMat f₁.toMat f₂.toMat
  comm k := by
    ext ⟨⟨⟨a, b⟩, hab⟩, p⟩ ⟨⟨⟨a', b'⟩, hab'⟩, q⟩
    have hL : (ChainEquiv.tensorMat f₁.toMat f₂.toMat k * (C₁.tensor C₂).d k)
        ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a', b'), hab'⟩, q⟩ =
        ((f₁.toMat a ⊗ₖ f₂.toMat b) * tensorBlock C₁ C₂ a b a' b') p q := by
      change ∑ x : (Σ v : Antidiag k, C₁.Cell v.val.1 × C₂.Cell v.val.2),
          ChainEquiv.tensorMat f₁.toMat f₂.toMat k ⟨⟨(a, b), hab⟩, p⟩ x *
            tensorBlock C₁ C₂ x.1.val.1 x.1.val.2 a' b' x.2 q = _
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a, b), hab⟩, Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_same]
      · intro v _ hv
        exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_ne _ _ hv, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : ((C₁'.tensor C₂').d k * ChainEquiv.tensorMat f₁.toMat f₂.toMat (k + 1))
        ⟨⟨(a, b), hab⟩, p⟩ ⟨⟨(a', b'), hab'⟩, q⟩ =
        (tensorBlock C₁' C₂' a b a' b' * (f₁.toMat a' ⊗ₖ f₂.toMat b')) p q := by
      change ∑ x : (Σ v : Antidiag (k + 1), C₁'.Cell v.val.1 × C₂'.Cell v.val.2),
          tensorBlock C₁' C₂' a b x.1.val.1 x.1.val.2 p x.2 *
            ChainEquiv.tensorMat f₁.toMat f₂.toMat (k + 1) x ⟨⟨(a', b'), hab'⟩, q⟩ = _
      rw [Fintype.sum_sigma, Finset.sum_eq_single ⟨(a', b'), hab'⟩, Matrix.mul_apply]
      · exact Finset.sum_congr rfl fun y _ => by rw [tensorMat_same]
      · intro v _ hv
        exact Finset.sum_eq_zero fun y _ => by rw [tensorMat_ne _ _ (Ne.symm hv), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    by_cases h1 : a' = a + 1 ∧ b' = b
    · obtain ⟨h₁, h₂⟩ := h1
      subst a' b'
      rw [tensorBlock_succ_left, tensorBlock_succ_left, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, f₁.comm a]
    · by_cases h2 : a' = a ∧ b' = b + 1
      · obtain ⟨h₁, h₂⟩ := h2
        subst a' b'
        rw [tensorBlock_succ_right, tensorBlock_succ_right, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, f₂.comm b]
      · rw [tensorBlock_eq_zero C₁ C₂ h1 h2, tensorBlock_eq_zero C₁' C₂' h1 h2, Matrix.mul_zero,
          Matrix.zero_mul]

@[simp] theorem tensor_toMat {C₁ C₁' C₂ C₂' : BasedComplex} (f₁ : ChainMap C₁ C₁')
    (f₂ : ChainMap C₂ C₂') : (f₁.tensor f₂).toMat = ChainEquiv.tensorMat f₁.toMat f₂.toMat :=
  rfl

/-- **Homomorphic CNOT between homological product codes from classical homomorphisms**
(arXiv:2407.18490, §III.A). Chain maps `f₁ : C₁' → C₁` and `f₂ : C₂' → C₂` give, in every
degree, a stabilizer-preserving CNOT pattern from the code of `C₁ ⊗ C₂` to that of
`C₁' ⊗ C₂'`. -/
theorem mapAut_homCNOT_tensor {C₁ C₁' C₂ C₂' : BasedComplex} (f₁ : ChainMap C₁' C₁)
    (f₂ : ChainMap C₂' C₂) (i : ℕ) :
    (((C₁.tensor C₂).css i).blockSum ((C₁'.tensor C₂').css i)).toStabCode.mapAut
        (PauliAut.homCNOT (ChainEquiv.tensorMat f₁.toMat f₂.toMat (i + 1))) =
      (((C₁.tensor C₂).css i).blockSum ((C₁'.tensor C₂').css i)).toStabCode :=
  (f₁.tensor f₂).mapAut_homCNOT i

end ChainMap

end BasedComplex

/-! ### The hypergraph-product instance -/

section HGP

variable {rA nA rB nB rA' nA' rB' nB' : Type*}
  [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB]
  [Fintype rA'] [Fintype nA'] [Fintype rB'] [Fintype nB']
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB]
  [DecidableEq rA'] [DecidableEq nA'] [DecidableEq rB'] [DecidableEq nB']

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [DecidableEq nA] [DecidableEq rB] in
theorem hgpHX_eq_fromCols (A : Matrix rA nA F2) (B : Matrix rB nB F2) :
    hgpHX A B = Matrix.fromCols (A ⊗ₖ (1 : Matrix nB nB F2)) ((1 : Matrix rA rA F2) ⊗ₖ Bᵀ) :=
  rfl

omit [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [DecidableEq rA] [DecidableEq nB] in
theorem hgpHZ_transpose_eq_fromRows (A : Matrix rA nA F2) (B : Matrix rB nB F2) :
    (hgpHZ A B)ᵀ = Matrix.fromRows ((1 : Matrix nA nA F2) ⊗ₖ Bᵀ) (A ⊗ₖ (1 : Matrix rB rB F2)) := by
  ext (p | p) q <;> simp [hgpHZ, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]

/-- The qubit map of the hypergraph product induced by a chain map `(α₁, α₀)` of the first factor
`nA → rA` (check matrix `A`) and a chain map `(β₁, β₀)` of the second factor `rB → nB` (boundary
`Bᵀ`): `γ₁ = (α₁ ⊗ β₀) ⊕ (α₀ ⊗ β₁)` on `(nA × nB) ⊕ (rA × rB)` (arXiv:2407.18490,
eq. (total_complex_homo)). -/
def hgpChainMap (α₁ : Matrix nA nA' F2) (α₀ : Matrix rA rA' F2) (β₁ : Matrix rB rB' F2)
    (β₀ : Matrix nB nB' F2) :
    Matrix ((nA × nB) ⊕ (rA × rB)) ((nA' × nB') ⊕ (rA' × rB')) F2 :=
  Matrix.fromBlocks (α₁ ⊗ₖ β₀) 0 0 (α₀ ⊗ₖ β₁)

/-- **Classically induced homomorphic CNOT for hypergraph product codes** (arXiv:2407.18490,
Prop. *Classically induced homomorphism for homological product codes*, `D = 2`). If
`A α₁ = α₀ A'` and `Bᵀ β₁ = β₀ B'ᵀ`, the CNOT pattern of `hgpChainMap α₁ α₀ β₁ β₀` from
`CSSCode.hgp A B` to `CSSCode.hgp A' B'` preserves the joint stabilizer. -/
theorem mapAut_homCNOT_hgp (A : Matrix rA nA F2) (B : Matrix rB nB F2) (A' : Matrix rA' nA' F2)
    (B' : Matrix rB' nB' F2) (α₁ : Matrix nA nA' F2) (α₀ : Matrix rA rA' F2)
    (β₁ : Matrix rB rB' F2) (β₀ : Matrix nB nB' F2) (hA : A * α₁ = α₀ * A')
    (hB : Bᵀ * β₁ = β₀ * B'ᵀ) :
    ((CSSCode.hgp A B).blockSum (CSSCode.hgp A' B')).toStabCode.mapAut
        (PauliAut.homCNOT (hgpChainMap α₁ α₀ β₁ β₀)) =
      ((CSSCode.hgp A B).blockSum (CSSCode.hgp A' B')).toStabCode := by
  refine CSSCode.mapAut_homCNOT_ofCheck _ _ _ _ _ _ _ (α₀ ⊗ₖ β₀) (α₁ ⊗ₖ β₁) ?_ ?_
  · rw [hgpHX_eq_fromCols, hgpHX_eq_fromCols, hgpChainMap, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_fromCols]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hA, hB]
  · rw [hgpHZ_transpose_eq_fromRows, hgpHZ_transpose_eq_fromRows, hgpChainMap,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
    simp only [Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, hA, hB]

end HGP

/-! ### Puncturing and augmenting -/

section Puncture

variable {r n m : Type*} [Fintype r] [Fintype n] [Fintype m] [DecidableEq r] [DecidableEq n]

/-- **Puncturing and augmenting** (arXiv:2407.18490, Defs. *Puncturing and shortening* and
*Augmenting and expurgating*): delete the columns of `H` indexed by `S`, then append the new
checks `H₀` on the remaining bits, `H^{S,+H₀} = (H|_{n∖S} ; H₀)`. -/
def punctureAugment (H : Matrix r n F2) (S : Finset n) (H₀ : Matrix m {j // j ∉ S} F2) :
    Matrix (r ⊕ m) {j // j ∉ S} F2 :=
  Matrix.fromRows (H.submatrix id Subtype.val) H₀

/-- The bit map `γ₁` of the puncture–augment homomorphism: the inclusion of the remaining bits
`n ∖ S` into `n` (arXiv:2407.18490, eq. (puncturing_maps)). -/
def punctureIncl (S : Finset n) : Matrix n {j // j ∉ S} F2 :=
  (1 : Matrix n n F2).submatrix id Subtype.val

variable (r m) in
/-- The check map `γ₀ = (I, 0)` of the puncture–augment homomorphism, forgetting the new
checks (arXiv:2407.18490, eq. (puncturing_maps)). -/
def punctureProj : Matrix r (r ⊕ m) F2 :=
  Matrix.fromCols 1 0

omit [Fintype n] in
@[simp] theorem punctureIncl_apply (S : Finset n) (i : n) (j : {j // j ∉ S}) :
    punctureIncl S i j = if i = j.val then 1 else 0 := by
  simp [punctureIncl, Matrix.one_apply]

/-- `x ᵥ* γ₁` restricts `x` to the remaining bits. -/
@[simp] theorem vecMul_punctureIncl (S : Finset n) (x : n → F2) (j : {j // j ∉ S}) :
    (x ᵥ* punctureIncl S) j = x j.val := by
  simp [Matrix.vecMul, dotProduct]

/-- `γ₁ *ᵥ v` extends `v` by zero on the punctured bits. -/
theorem punctureIncl_mulVec (S : Finset n) (v : {j // j ∉ S} → F2) (i : n) :
    (punctureIncl S *ᵥ v) i = if h : i ∈ S then 0 else v ⟨i, h⟩ := by
  simp only [Matrix.mulVec, dotProduct, punctureIncl_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · refine Finset.sum_eq_zero fun j _ => ?_
    simp only [ite_eq_right_iff]
    intro hij
    exact absurd (hij ▸ h) j.property
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro j _ hj
      simp only [ite_eq_right_iff]
      intro hij
      exact absurd (Subtype.ext hij.symm) hj
    · intro h'; exact absurd (Finset.mem_univ _) h'

omit [Fintype r] [DecidableEq r] in
theorem mul_punctureIncl (H : Matrix r n F2) (S : Finset n) :
    H * punctureIncl S = H.submatrix id Subtype.val := by
  ext i j
  simp [Matrix.mul_apply]

omit [Fintype n] [DecidableEq n] in
theorem punctureProj_mul_punctureAugment (H : Matrix r n F2) (S : Finset n)
    (H₀ : Matrix m {j // j ∉ S} F2) :
    punctureProj r m * punctureAugment H S H₀ = H.submatrix id Subtype.val := by
  rw [punctureProj, punctureAugment, Matrix.fromCols_mul_fromRows, Matrix.one_mul,
    Matrix.zero_mul, add_zero]

/-- **Puncture–augment homomorphism** (arXiv:2407.18490, Prop. *Puncturing–Augmenting
homomorphism for classical codes*): `H γ₁ = H^S = γ₀ H^{S,+H₀}`.

**Local fix (rank hypothesis):** the source writes `γ₀ = (I_{n−k}, 0)` and so takes `H` with
`n − k` rows, that is, of full row rank. With `γ₀ = (I_r, 0)` for the actual number `r` of rows
the identity holds for every `H`. Documented in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/
theorem mul_punctureIncl_eq (H : Matrix r n F2) (S : Finset n) (H₀ : Matrix m {j // j ∉ S} F2) :
    H * punctureIncl S = punctureProj r m * punctureAugment H S H₀ := by
  rw [mul_punctureIncl, punctureProj_mul_punctureAugment]

end Puncture

section HGPPuncture

variable {rA nA rB nB m : Type*}
  [Fintype rA] [Fintype nA] [Fintype rB] [Fintype nB] [Fintype m]
  [DecidableEq rA] [DecidableEq nA] [DecidableEq rB] [DecidableEq nB] [DecidableEq m]

/-- **Homomorphic CNOT from a punctured and augmented hypergraph product** (arXiv:2407.18490,
§III.C and Alg. *Horizontal PPMs*). Puncturing the first factor `A` on `S` and augmenting it with
`H₀` gives an ancilla code `hgp (A^{S,+H₀}) B` whose qubits are identified with the qubits of
`hgp A B` outside `S × nB` (and with the old check qubits); the CNOT pattern of this
identification preserves the joint stabilizer. -/
theorem mapAut_homCNOT_hgp_punctureAugment (A : Matrix rA nA F2) (B : Matrix rB nB F2)
    (S : Finset nA) (H₀ : Matrix m {j // j ∉ S} F2) :
    ((CSSCode.hgp A B).blockSum (CSSCode.hgp (punctureAugment A S H₀) B)).toStabCode.mapAut
        (PauliAut.homCNOT (hgpChainMap (punctureIncl S) (punctureProj rA m) 1 1)) =
      ((CSSCode.hgp A B).blockSum (CSSCode.hgp (punctureAugment A S H₀) B)).toStabCode :=
  mapAut_homCNOT_hgp _ _ _ _ _ _ _ _ (mul_punctureIncl_eq A S H₀)
    (by rw [Matrix.mul_one, Matrix.one_mul])

end HGPPuncture
