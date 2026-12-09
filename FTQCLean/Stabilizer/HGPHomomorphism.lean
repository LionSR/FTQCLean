/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGP
import FTQCLean.Stabilizer.Homological
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.Gate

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

private theorem elim_comp (f : ι ⊕ ι' → F2) : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  funext p; cases p <;> rfl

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
  rw [homCNOTFun_homCNOTFun, CharTwo.add_self_eq_zero, homCNOTFun_zero]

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
        Matrix.add_vecMul]
      have : (fun i => P.x (Sum.inl i) + Q.x (Sum.inl i)) =
          (P.x ∘ Sum.inl) + (Q.x ∘ Sum.inl) := rfl
      rw [this, Matrix.add_vecMul]
      simp only [Pi.add_apply]
      ring
  · cases p with
    | inl i =>
      simp only [homCNOTFun, GenPauli.mul_z, Sum.elim_inl, Pi.add_apply, Function.comp_apply]
      have : (fun j => P.z (Sum.inr j) + Q.z (Sum.inr j)) =
          (P.z ∘ Sum.inr) + (Q.z ∘ Sum.inr) := rfl
      rw [this, Matrix.mulVec_add]
      simp only [Pi.add_apply]
      ring
    | inr j => rfl
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase + F2.toPhase ((homCNOTFun γ P).z ⬝ᵥ (homCNOTFun γ Q).x)
    congr 2
    simp only [homCNOTFun, Matrix.sum_elim_dotProduct_sum_elim, add_dotProduct, dotProduct_add]
    have hcross : (γ *ᵥ (P.z ∘ Sum.inr)) ⬝ᵥ (Q.x ∘ Sum.inl) =
        (P.z ∘ Sum.inr) ⬝ᵥ ((Q.x ∘ Sum.inl) ᵥ* γ) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    rw [hcross]
    have hsplit : P.z ⬝ᵥ Q.x = (P.z ∘ Sum.inl) ⬝ᵥ (Q.x ∘ Sum.inl) +
        (P.z ∘ Sum.inr) ⬝ᵥ (Q.x ∘ Sum.inr) := by
      rw [← Matrix.sum_elim_dotProduct_sum_elim, elim_comp, elim_comp]
    rw [hsplit]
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
  inv_eq_of_mul_eq_one_right (by rw [← homCNOT_add, CharTwo.add_self_eq_zero, homCNOT_zero])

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
      · simp [Matrix.vecMul, dotProduct, Matrix.single_apply, hj]
  · cases p with
    | inl i' =>
      simp only [homCNOT_apply, homCNOTFun, Sum.elim_inl, Pi.add_apply, Function.comp_apply]
      change _ = Function.update P.z (Sum.inl i) (P.z (Sum.inl i) + P.z (Sum.inr j)) (Sum.inl i')
      by_cases hi : i' = i
      · subst hi
        simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hi]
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
  rw [Finset.sum_eq_single (i, j)]
  · simp only [and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize γ i j = a
    revert a; decide
  · rintro ⟨i', j'⟩ _ hne
    have : ¬(i' = i ∧ j' = j) := fun h => hne (by rw [h.1, h.2])
    simp [this]
  · intro h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    have : γ i j = 0 := by
      generalize hg : γ i j = a at h
      revert a; decide
    simp [this]

end PauliAut

/-! ### Stabilizer preservation -/

namespace CSSCode

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

open Pauli

private theorem add_add_self_f2 {κ : Type*} (a b : κ → F2) : a + b + b = a := by
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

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
        ⟨⟨by simpa using hx, by simpa using Q'.C_X.zero_mem⟩, ⟨Q.C_Z.zero_mem, Q'.C_Z.zero_mem⟩,
          rfl⟩
      rw [← h, StabCode.mem_mapAut, PauliAut.inv_homCNOT, PauliAut.homCNOT_apply] at hP
      have := hP.1.2
      simpa [homCNOTFun, ofX] using this
    · have hP : (ofZ (Sum.elim 0 z) : Pauli (ι ⊕ ι')) ∈ (Q.blockSum Q').toStabCode :=
        ⟨⟨Q.C_X.zero_mem, Q'.C_X.zero_mem⟩, ⟨by simpa using Q.C_Z.zero_mem, by simpa using hz⟩,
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
