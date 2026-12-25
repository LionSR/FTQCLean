/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertGadgets

/-!
# Steane error correction as a Hilbert-space circuit

`FTQCLean.FT.HilbertGadgets` proves Theorems 12.5 and 12.6 in Hilbert space under arbitrary CP
faults for every circuit whose Pauli branches *realize* the frame gadgets `PauliFrame.steaneEC`
and `PauliFrame.knillEC` (`PauliFrame.RealizesEC`). This file builds the Steane EC circuit as a
concrete circuit with locations on three code blocks and proves that hypothesis, so that
Theorem 12.5 holds unconditionally in Hilbert space. The Knill EC circuit is built on the same
infrastructure in `FTQCLean.FT.HilbertKnillCircuit`.

## The model

* **Register.** Three blocks of `n` qubits, `Fin 3 × ι`: the data block `0` and two ancilla
  blocks `1`, `2`. A gadget is a `LocGadget (Fin 3 × ι) Loc (Matrix (ι → F2) (ι → F2) ℂ)`: its
  value for given fault operators is the Kraus operator, from the input data block to the output
  block, for one fixed record of its final transversal measurements (`ecCircuit`).
* **Ancillas.** A preparation circuit is a `LocGadget ι L ((ι → F2) → ℂ)` with its own locations;
  inside the big circuit its fault operators are the restrictions (`restrictLin`) of operators on
  the register to its block. The ancilla hypothesis is that its Pauli branches realize a frame
  preparation gadget (`PauliFrame.RealizesPrep`) of the ideal encoded state: `zeroState C`
  (`|0̄⟩`, the superposition of `C_X`) or `plusState C` (`|+̄⟩`, the superposition of `C_Z^⊥`),
  unnormalized. `idealPrep` (the ideal preparation followed by a fault location on every qubit)
  meets it for `PrepGadget.idealWithError`.
* **Gates and measurements.** Transversal `CNOT` layers are permutation matrices (`cnotMat`);
  a transversal `X` measurement with record `m` contributes the amplitude
  `⟨m| H^{⊗n} |a⟩ = 2^{-n/2} (-1)^{m·a}` (`hadRow`), a transversal `Z` measurement the
  evaluation at its record (`contract`). The decoded Pauli correction is a fixed matrix for each
  record.
* **Faults.** Every gate, measurement and correction is a location whose fault operator, an
  arbitrary operator supported on its qubits, follows it (precedes it for a measurement); the
  circuit operator is multilinear in the fault operators (`mlSumElim`, `layer`).
* **Steane EC** (`steaneCircuit`, Figures 12.8–12.9 with phase correction first as in
  Table 12.1): `|0̄⟩` on block `1`, transversal `CNOT` from block `1` to the data, transversal `X`
  measurement of block `1` (record `mA`); `|+̄⟩` on block `2`, transversal `CNOT` from the data to
  block `2`, transversal `Z` measurement of block `2` (record `mB`); the correction
  `X^{δZ(HZ mB)} Z^{δX(HX mA)}` of the data.

The proof pushes all Pauli operators of a Pauli branch through the transversal `CNOT`s
(`cnotMat_mulVec_toMatrix`), uses that the ideal circuit fixes `χ ⊗ |0̄⟩ ⊗ |+̄⟩`
(`steane_cnots_ideal`), and evaluates the final measurements: Paulis before them shift the
records and multiply by a sign (`contract_mulVec_toMatrix`), and an `X` measurement of `|0̄⟩`
only returns words of `C_X^⊥` (`mem_dual_of_ampX_zeroState_ne_zero`). The frame branch is read
off the fault layers (`steaneFaults`) and its output frame is computed by Pauli algebra
(`steaneEC_out_steaneFaults`).

## Main statements

* `PauliFrame.ECCircuit.contract_mulVec_toMatrix`: Pauli operators before a transversal
  measurement of two blocks shift the records and act on the kept block.
* `PauliFrame.ECCircuit.steane_chain`: a Pauli branch of the Steane circuit on `E χ`.
* `PauliFrame.ECCircuit.steaneCircuit_realizesEC`: the Pauli branches of the Steane circuit
  realize `PauliFrame.steaneEC` with as many faults as faulty locations.
* `PauliFrame.ECCircuit.isFTECH_of_realizesEC'`: Corollary 10.2 for a circuit on a register with
  ancilla qubits.
* `PauliFrame.ECCircuit.steaneCircuit_hilbert_isFTECH` (**Theorem 12.5 in Hilbert space** for
  the Steane circuit, arbitrary CP faults at every location of a fault path, including the
  ancilla preparations).
* `PauliFrame.ECCircuit.idealPrep_realizesPrep`,
  `PauliFrame.ECCircuit.exists_steaneCircuit_hilbert_isFTECH` (**Theorem 12.5 in Hilbert space,
  unconditional**: every CSS code of distance `2 t + 1`, minimum-weight decoders, ancillas from
  the ideal preparation with a fault location on every qubit).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.1, Corollary 10.2, Definitions 10.13–10.18, Section 12.3.1
(Figures 12.8–12.9, Table 12.1), Theorem 12.5.
-/

open Finset Matrix

namespace PauliFrame

namespace ECCircuit

/-! ### Multilinear maps of disjoint families of locations -/

section Multilinear

variable {R L₁ L₂ N N₁ N₂ M : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
  [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid M]
  [Module R M]

/-- Two multilinear maps of disjoint families of variables combined by a bilinear map. -/
def mlSumElim (B : N₁ →ₗ[R] N₂ →ₗ[R] M) (a : MultilinearMap (RingHom.id R) (fun _ : L₁ => N) N₁)
    (b : MultilinearMap (RingHom.id R) (fun _ : L₂ => N) N₂) :
    MultilinearMap (RingHom.id R) (fun _ : L₁ ⊕ L₂ => N) M where
  toFun v := B (a fun i => v (Sum.inl i)) (b fun i => v (Sum.inr i))
  map_update_add' := by
    rintro _ v (i | i) x y
    · let := Classical.decEq L₁
      simp
    · let := Classical.decEq L₂
      simp
  map_update_smul' := by
    rintro _ v (i | i) c x
    · let := Classical.decEq L₁
      simp
    · let := Classical.decEq L₂
      simp

theorem mlSumElim_apply (B : N₁ →ₗ[R] N₂ →ₗ[R] M)
    (a : MultilinearMap (RingHom.id R) (fun _ : L₁ => N) N₁)
    (b : MultilinearMap (RingHom.id R) (fun _ : L₂ => N) N₂) (v : L₁ ⊕ L₂ → N) :
    mlSumElim B a b v = B (a fun i => v (Sum.inl i)) (b fun i => v (Sum.inr i)) :=
  rfl

end Multilinear

/-! ### Signs, pulled-back Pauli operators and product states -/

section Tensor

variable {Q Q₁ Q₂ : Type*}

/-- The sign `(-1)^v` of a bit, as the phase character of its phase. -/
noncomputable def sgn (v : F2) : ℂ := Pauli.phaseChar (F2.toPhase v)

theorem sgn_add (v w : F2) : sgn (v + w) = sgn v * sgn w := by
  rw [sgn, map_add, AddChar.map_add_eq_mul]
  rfl

@[simp] theorem sgn_zero : sgn 0 = 1 := by
  simp [sgn]

theorem sgn_one : sgn 1 = -1 := by
  simp [sgn]

theorem sgn_mul_self (v : F2) : sgn v * sgn v = 1 := by
  rw [← sgn_add, f2_add_self, sgn_zero]

theorem f2fun_sub (a b : Q → F2) : a - b = a + b := f2_sub a b

/-- The Pauli operator `P` read on the sites `e a`, with its phase. -/
def pullP (e : Q₁ → Q) (P : Pauli Q) : Pauli Q₁ := ⟨P.x ∘ e, P.z ∘ e, P.phase⟩

/-- The Pauli operator `P` read on the sites `e a`, without its phase. -/
def pullP0 (e : Q₁ → Q) (P : Pauli Q) : Pauli Q₁ := ⟨P.x ∘ e, P.z ∘ e, 0⟩

@[simp] theorem pullP_x (e : Q₁ → Q) (P : Pauli Q) : (pullP e P).x = P.x ∘ e := rfl
@[simp] theorem pullP_z (e : Q₁ → Q) (P : Pauli Q) : (pullP e P).z = P.z ∘ e := rfl
@[simp] theorem pullP_phase (e : Q₁ → Q) (P : Pauli Q) : (pullP e P).phase = P.phase := rfl
@[simp] theorem pullP0_x (e : Q₁ → Q) (P : Pauli Q) : (pullP0 e P).x = P.x ∘ e := rfl
@[simp] theorem pullP0_z (e : Q₁ → Q) (P : Pauli Q) : (pullP0 e P).z = P.z ∘ e := rfl
@[simp] theorem pullP0_phase (e : Q₁ → Q) (P : Pauli Q) : (pullP0 e P).phase = 0 := rfl

/-- The Pauli operator on `Q ≅ Q₁ ⊕ Q₂` acting as `P₁` on `Q₁` and `P₂` on `Q₂` (phase of
`P₁`). -/
def glueP (σ : Q₁ ⊕ Q₂ ≃ Q) (P₁ : Pauli Q₁) (P₂ : Pauli Q₂) : Pauli Q :=
  ⟨fun q => Sum.elim P₁.x P₂.x (σ.symm q), fun q => Sum.elim P₁.z P₂.z (σ.symm q), P₁.phase⟩

@[simp] theorem pullP_glueP (σ : Q₁ ⊕ Q₂ ≃ Q) (P₁ : Pauli Q₁) (P₂ : Pauli Q₂) :
    pullP (σ ∘ Sum.inl) (glueP σ P₁ P₂) = P₁ := by
  ext <;> simp [glueP, pullP]

theorem pullP0_glueP (σ : Q₁ ⊕ Q₂ ≃ Q) (P₁ : Pauli Q₁) {P₂ : Pauli Q₂} (h : P₂.phase = 0) :
    pullP0 (σ ∘ Sum.inr) (glueP σ P₁ P₂) = P₂ := by
  ext <;> simp [glueP, pullP0, h]

/-- The product state `ψ₁ ⊗ ψ₂` on `Q ≅ Q₁ ⊕ Q₂`. -/
def tensor (σ : Q₁ ⊕ Q₂ ≃ Q) (ψ₁ : (Q₁ → F2) → ℂ) (ψ₂ : (Q₂ → F2) → ℂ) : (Q → F2) → ℂ :=
  fun t => ψ₁ (fun a => t (σ (Sum.inl a))) * ψ₂ (fun b => t (σ (Sum.inr b)))

theorem tensor_smul_left (σ : Q₁ ⊕ Q₂ ≃ Q) (c : ℂ) (ψ₁ : (Q₁ → F2) → ℂ)
    (ψ₂ : (Q₂ → F2) → ℂ) : tensor σ (c • ψ₁) ψ₂ = c • tensor σ ψ₁ ψ₂ := by
  funext t
  simp [tensor, mul_assoc]

theorem tensor_smul_right (σ : Q₁ ⊕ Q₂ ≃ Q) (c : ℂ) (ψ₁ : (Q₁ → F2) → ℂ)
    (ψ₂ : (Q₂ → F2) → ℂ) : tensor σ ψ₁ (c • ψ₂) = c • tensor σ ψ₁ ψ₂ := by
  funext t
  simp only [tensor, Pi.smul_apply, smul_eq_mul]
  ring

variable [Fintype Q] [Fintype Q₁] [Fintype Q₂]

/-- The dot product splits along `Q ≅ Q₁ ⊕ Q₂`. -/
theorem dotProduct_split (σ : Q₁ ⊕ Q₂ ≃ Q) (z t : Q → F2) :
    z ⬝ᵥ t = (fun a => z (σ (Sum.inl a))) ⬝ᵥ (fun a => t (σ (Sum.inl a))) +
      (fun b => z (σ (Sum.inr b))) ⬝ᵥ (fun b => t (σ (Sum.inr b))) := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]

variable [DecidableEq Q] [DecidableEq Q₁] [DecidableEq Q₂]

/-- The action of a Pauli matrix on a state: `(i^k X^x Z^z ψ)(t) = i^k (-1)^(z · (t + x))
ψ(t + x)`. -/
theorem toMatrix_mulVec_apply (P : Pauli Q) (ψ : (Q → F2) → ℂ) (t : Q → F2) :
    (Pauli.toMatrix P *ᵥ ψ) t = Pauli.phaseChar P.phase * sgn (P.z ⬝ᵥ (t + P.x)) * ψ (t + P.x) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (t + P.x)]
  · rw [GenPauli.toMatrix_apply, ite_eq_left (by rw [add_assoc, f2_add_self, add_zero])]
    rfl
  · intro s _ hs
    rw [GenPauli.toMatrix_apply, ite_eq_right, zero_mul]
    intro h
    exact hs (by rw [h, add_assoc, f2_add_self, add_zero])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **A Pauli operator acts factorwise on a product state.** -/
theorem toMatrix_mulVec_tensor (σ : Q₁ ⊕ Q₂ ≃ Q) (P : Pauli Q) (ψ₁ : (Q₁ → F2) → ℂ)
    (ψ₂ : (Q₂ → F2) → ℂ) :
    Pauli.toMatrix P *ᵥ tensor σ ψ₁ ψ₂ =
      tensor σ (Pauli.toMatrix (pullP (σ ∘ Sum.inl) P) *ᵥ ψ₁)
        (Pauli.toMatrix (pullP0 (σ ∘ Sum.inr) P) *ᵥ ψ₂) := by
  funext t
  simp only [tensor, toMatrix_mulVec_apply]
  rw [dotProduct_split σ]
  simp only [sgn_add, pullP, pullP0, AddChar.map_zero_eq_one, Pi.add_apply, Function.comp_def,
    Pi.add_def]
  ring

/-- **A Pauli operator glued from two blocks acts blockwise on a product state.** -/
theorem toMatrix_glueP_mulVec_tensor (σ : Q₁ ⊕ Q₂ ≃ Q) (P₁ : Pauli Q₁) {P₂ : Pauli Q₂}
    (h : P₂.phase = 0) (ψ₁ : (Q₁ → F2) → ℂ) (ψ₂ : (Q₂ → F2) → ℂ) :
    tensor σ (Pauli.toMatrix P₁ *ᵥ ψ₁) (Pauli.toMatrix P₂ *ᵥ ψ₂) =
      Pauli.toMatrix (glueP σ P₁ P₂) *ᵥ tensor σ ψ₁ ψ₂ := by
  rw [toMatrix_mulVec_tensor, pullP_glueP, pullP0_glueP σ P₁ h]

end Tensor

/-! ### Restriction of operators to a sub-register -/

section Restrict

variable {Q Q₁ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]

/-- A basis state of the sub-register `e (Q₁)` extended by `0` to the register `Q`. -/
noncomputable def extendZero (e : Q₁ → Q) (u : Q₁ → F2) : Q → F2 := Function.extend e u 0

/-- **Restriction of an operator to a sub-register**: the block of its matrix between the basis
states that vanish off the image of `e`. On an operator `A ⊗ I` it returns `A`. -/
noncomputable def restrictLin (e : Q₁ → Q) :
    Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] Matrix (Q₁ → F2) (Q₁ → F2) ℂ where
  toFun M := Matrix.of fun u v => M (extendZero e u) (extendZero e v)
  map_add' M N := by
    ext
    simp
  map_smul' c M := by
    ext
    simp

/-- The restriction of a Pauli operator supported on the image of `e` is the Pauli operator read
on the sub-register. -/
theorem restrictLin_toMatrix {e : Q₁ → Q} (he : Function.Injective e) {P : Pauli Q}
    (hP : ∀ q ∉ Set.range e, P.x q = 0 ∧ P.z q = 0) :
    restrictLin e (Pauli.toMatrix P) = Pauli.toMatrix (pullP e P) := by
  ext u v
  have hcond : extendZero e u = extendZero e v + P.x ↔ u = v + P.x ∘ e := by
    constructor
    · intro h
      funext a
      have := congrFun h (e a)
      simpa [extendZero, he.extend_apply] using this
    · intro h
      funext q
      by_cases hq : ∃ a, e a = q
      · obtain ⟨a, rfl⟩ := hq
        simp [extendZero, he.extend_apply, h]
      · have h0 := (hP q (by simpa using hq)).1
        simp [extendZero, Function.extend_apply' _ _ _ hq, h0]
  have hdot : P.z ⬝ᵥ extendZero e v = (P.z ∘ e) ⬝ᵥ v := by
    simp only [dotProduct]
    refine (Fintype.sum_of_injective e he _ _ (fun q hq => ?_) (fun a => ?_)).symm
    · simp [extendZero, Function.extend_apply' _ _ _ (by simpa using hq)]
    · simp [extendZero, he.extend_apply]
  simp only [restrictLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    GenPauli.toMatrix_apply, hcond, hdot, pullP]

end Restrict

/-! ### Products of layers of Pauli faults -/

section Layers

variable {L Q : Type*} [Fintype L] [Fintype Q] [DecidableEq Q]

/-- The product of the Pauli operators at the locations `L`, in the order of `prodML`. -/
noncomputable def lprod (P : L → Pauli Q) : Pauli Q :=
  (List.ofFn fun k => P ((Fintype.equivFin L).symm k)).prod

theorem prodML_toMatrix_lprod (P : L → Pauli Q) :
    prodML L (Matrix (Q → F2) (Q → F2) ℂ) (fun l => Pauli.toMatrix (P l)) =
      Pauli.toMatrix (lprod P) := by
  rw [prodML_apply, lprod, map_list_prod, List.map_ofFn]
  rfl

omit [DecidableEq Q] in
/-- A layer of faults: the locations `l ∈ Φ` carry Pauli operators supported on `supp l`, the
others the identity. Then the product is supported on the union of the `supp l`, `l ∈ Φ`. -/
theorem mem_support_lprod {P : L → Pauli Q} {Φ : Finset L} {supp : L → Finset Q}
    (h1 : ∀ l ∈ Φ, (P l).support ⊆ supp l) (h2 : ∀ l ∉ Φ, P l = 1) {q : Q}
    (hq : q ∈ (lprod P).support) : ∃ l ∈ Φ, q ∈ supp l := by
  classical
  have hsub : (lprod P).support ⊆ Φ.biUnion supp := by
    refine support_list_prod_subset _ _ fun R hR => ?_
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hR
    set l := (Fintype.equivFin L).symm k
    by_cases hl : l ∈ Φ
    · exact (h1 l hl).trans (Finset.subset_biUnion_of_mem supp hl)
    · rw [h2 l hl]
      intro j hj
      simp [GenPauli.mem_support] at hj
  simpa using hsub hq

/-- The Pauli operator `P` read on the sites `e i`, as a symplectic vector. -/
def siteSymp {ι : Type*} (e : ι → Q) (P : Pauli Q) : Symp ι F2 :=
  Symp.mk (fun i => P.x (e i)) (fun i => P.z (e i))

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem x_siteSymp {ι : Type*} (e : ι → Q) (P : Pauli Q) (i : ι) :
    Symp.x (siteSymp e P) i = P.x (e i) := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem z_siteSymp {ι : Type*} (e : ι → Q) (P : Pauli Q) (i : ι) :
    Symp.z (siteSymp e P) i = P.z (e i) := rfl

/-- **A layer of Pauli faults** on the fault path `Φ`: the location `l ∈ Φ` carries a Pauli
operator on the qubits `supp l`, every other location the identity. -/
def IsFaultLayer (P : L → Pauli Q) (Φ : Finset L) (supp : L → Finset Q) : Prop :=
  (∀ l ∈ Φ, (P l).support ⊆ supp l) ∧ ∀ l ∉ Φ, P l = 1

omit [Fintype L] in
/-- The faults of a circuit at some of its locations are a layer. -/
theorem IsFaultLayer.of_isPauliFault {Loc V : Type*} [AddCommMonoid V] [Module ℂ V]
    {G : LocGadget Q Loc V} {Φ : Finset Loc} {Pf : Loc → Pauli Q} (h : G.IsPauliFault Φ Pf)
    (g : L → Loc) {Φ' : Finset L} (hΦ : ∀ l, l ∈ Φ' ↔ g l ∈ Φ) :
    IsFaultLayer (fun l => Pf (g l)) Φ' fun l => G.supp (g l) :=
  ⟨fun l hl => h.1 _ ((hΦ l).1 hl), fun l hl => h.2 _ fun h' => hl ((hΦ l).2 h')⟩

namespace IsFaultLayer

variable {P : L → Pauli Q} {Φ : Finset L} {supp : L → Finset Q} (h : IsFaultLayer P Φ supp)
include h

omit [DecidableEq Q] in
/-- A layer vanishes on every qubit outside the qubits of its faulty locations. -/
theorem eq_zero {q : Q} (hq : ∀ l ∈ Φ, q ∉ supp l) : (lprod P).x q = 0 ∧ (lprod P).z q = 0 := by
  by_contra hne
  obtain ⟨l, hl, hql⟩ := mem_support_lprod h.1 h.2
    (show q ∈ (lprod P).support by rw [GenPauli.mem_support]; tauto)
  exact hq l hl hql

variable {e : L → Q} (he : ∀ l j, e j ∈ supp l → j = l)
include he

omit [DecidableEq Q] in
/-- **The faults of a transversal layer are supported on its faulty locations**: if the location
`l` acts among the sites `e` only on `e l`, the part of the layer on these sites is supported on
the fault path. -/
theorem support_siteSymp_subset : Symp.support (siteSymp e (lprod P)) ⊆ Φ := by
  intro j hj
  by_contra hjΦ
  have h0 := h.eq_zero (q := e j) fun l hl hql => hjΦ (he l j hql ▸ hl)
  simp [Symp.mem_support, siteSymp, h0.1, h0.2] at hj

omit [DecidableEq Q] in
theorem hammingNorm_x_le : hammingNorm (fun j => (lprod P).x (e j)) ≤ Φ.card :=
  (Symp.hammingNorm_x_le_weight (siteSymp e (lprod P))).trans
    (Finset.card_le_card (h.support_siteSymp_subset he))

omit [DecidableEq Q] in
theorem hammingNorm_z_le : hammingNorm (fun j => (lprod P).z (e j)) ≤ Φ.card :=
  (Symp.hammingNorm_z_le_weight (siteSymp e (lprod P))).trans
    (Finset.card_le_card (h.support_siteSymp_subset he))

end IsFaultLayer

section Pull

variable {Q₁ : Type*} [Fintype Q₁] [DecidableEq Q₁]

/-- The restriction of a Pauli operator supported on the image of `T` under an injective `e` is
the Pauli operator read on the sub-register. -/
theorem restrictLin_toMatrix_of_subset {e : Q₁ → Q} (he : Function.Injective e) {P : Pauli Q}
    {T : Finset Q₁} (h : P.support ⊆ T.image e) :
    restrictLin e (Pauli.toMatrix P) = Pauli.toMatrix (pullP e P) := by
  refine restrictLin_toMatrix he fun q hq => ?_
  by_contra hne
  have hq' : q ∈ P.support := by
    rw [GenPauli.mem_support]
    tauto
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (h hq')
  exact hq ⟨j, rfl⟩

omit [DecidableEq Q₁] in
/-- The pull-back of a Pauli operator supported on the image of `T` is supported on `T`. -/
theorem support_pullP_subset {e : Q₁ → Q} (he : Function.Injective e) {P : Pauli Q}
    {T : Finset Q₁} (h : P.support ⊆ T.image e) : (pullP e P).support ⊆ T := by
  intro j hj
  have hq : e j ∈ P.support := by simpa [GenPauli.mem_support] using hj
  obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 (h hq)
  rwa [he hjj] at hj'

omit [Fintype L] in
/-- **A layer read on a sub-register** that contains the qubits of its locations is a layer, and
the operators of its locations are Pauli operators of the sub-register. -/
theorem IsFaultLayer.pull {m : Q₁ → Q} (hm : Function.Injective m) {P : L → Pauli Q} {Φ : Finset L}
    {supp : L → Finset Q₁} (h : IsFaultLayer P Φ fun l => (supp l).image m) :
    IsFaultLayer (fun l => pullP m (P l)) Φ supp ∧
      ∀ l, restrictLin m (Pauli.toMatrix (P l)) = Pauli.toMatrix (pullP m (P l)) := by
  refine ⟨⟨fun l hl => support_pullP_subset hm (h.1 l hl), fun l hl => ?_⟩, fun l => ?_⟩
  · dsimp only
    rw [h.2 l hl]
    rfl
  · by_cases hl : l ∈ Φ
    · exact restrictLin_toMatrix_of_subset hm (h.1 l hl)
    · rw [h.2 l hl]
      exact restrictLin_toMatrix_of_subset hm (T := ∅)
        (fun q hq => by simp [GenPauli.mem_support] at hq)

end Pull

end Layers

/-! ### Three code blocks: transversal `CNOT` layers and transversal measurements -/

section Blocks

variable {ι : Type*}

/-- The basis-state map of a transversal `CNOT` from the block `c` (controls) to the block `g`
(targets) of the register `Fin 3 × ι`: the bits of block `g` are increased by those of block
`c`. -/
def cnotMap (c g : Fin 3) (t : Fin 3 × ι → F2) : Fin 3 × ι → F2 :=
  fun q => t q + if q.1 = g then t (c, q.2) else 0

/-- The map of `Z` parts under the transversal `CNOT` from `c` to `g`: the `Z` parts of block `c`
are increased by those of block `g`. -/
def cnotAdj (c g : Fin 3) (z : Fin 3 × ι → F2) : Fin 3 × ι → F2 :=
  fun q => z q + if q.1 = c then z (g, q.2) else 0

theorem cnotMap_add (c g : Fin 3) (s t : Fin 3 × ι → F2) :
    cnotMap c g (s + t) = cnotMap c g s + cnotMap c g t := by
  funext q
  simp only [cnotMap, Pi.add_apply]
  split_ifs <;> ring

theorem cnotMap_cnotMap {c g : Fin 3} (h : c ≠ g) (t : Fin 3 × ι → F2) :
    cnotMap c g (cnotMap c g t) = t := by
  funext q
  by_cases hq : q.1 = g <;> simp [cnotMap, hq, h, add_assoc, f2_add_self]

theorem cnotAdj_dotProduct [Fintype ι] (c g : Fin 3) (z u : Fin 3 × ι → F2) :
    cnotAdj c g z ⬝ᵥ u = z ⬝ᵥ cnotMap c g u := by
  simp only [dotProduct, cnotAdj, cnotMap, add_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp [ite_mul, mul_ite]

/-- The matrix of a transversal `CNOT` layer from the block `c` to the block `g`. -/
noncomputable def cnotMat [Fintype ι] [DecidableEq ι] (c g : Fin 3) :
    Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ :=
  LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (cnotMap c g))

theorem cnotMat_mulVec [Fintype ι] [DecidableEq ι] (c g : Fin 3) (f : (Fin 3 × ι → F2) → ℂ) :
    cnotMat c g *ᵥ f = f ∘ cnotMap c g := by
  rw [cnotMat, LinearMap.toMatrix'_mulVec]
  rfl

/-- The conjugate of a Pauli operator by a transversal `CNOT` layer: `X` propagates from the
controls to the targets, `Z` from the targets to the controls (Gottesman, Table 6.1). -/
def cnotConj (c g : Fin 3) (P : Pauli (Fin 3 × ι)) : Pauli (Fin 3 × ι) :=
  ⟨cnotMap c g P.x, cnotAdj c g P.z, P.phase⟩

@[simp] theorem cnotConj_x (c g : Fin 3) (P : Pauli (Fin 3 × ι)) :
    (cnotConj c g P).x = cnotMap c g P.x := rfl
@[simp] theorem cnotConj_z (c g : Fin 3) (P : Pauli (Fin 3 × ι)) :
    (cnotConj c g P).z = cnotAdj c g P.z := rfl
@[simp] theorem cnotConj_phase (c g : Fin 3) (P : Pauli (Fin 3 × ι)) :
    (cnotConj c g P).phase = P.phase := rfl

/-- **Pushing a Pauli operator through a transversal `CNOT` layer**: `U P = (U P U†) U`, with the
conjugate given by `cnotConj`, including the phase. -/
theorem cnotMat_mulVec_toMatrix [Fintype ι] [DecidableEq ι] {c g : Fin 3} (h : c ≠ g)
    (P : Pauli (Fin 3 × ι)) (f : (Fin 3 × ι → F2) → ℂ) :
    cnotMat c g *ᵥ (Pauli.toMatrix P *ᵥ f) =
      Pauli.toMatrix (cnotConj c g P) *ᵥ (cnotMat c g *ᵥ f) := by
  funext s
  rw [cnotMat_mulVec, cnotMat_mulVec, Function.comp_apply, toMatrix_mulVec_apply,
    toMatrix_mulVec_apply, Function.comp_apply]
  have h1 : cnotMap c g (s + cnotMap c g P.x) = cnotMap c g s + P.x := by
    rw [cnotMap_add, cnotMap_cnotMap h]
  simp only [cnotConj_x, cnotConj_z, cnotConj_phase]
  rw [h1, cnotAdj_dotProduct, h1]

theorem toMatrix_mulVec_toMatrix {Q : Type*} [Fintype Q] [DecidableEq Q] (P R : Pauli Q)
    (f : (Q → F2) → ℂ) :
    Pauli.toMatrix P *ᵥ (Pauli.toMatrix R *ᵥ f) = Pauli.toMatrix (P * R) *ᵥ f := by
  rw [Matrix.mulVec_mulVec, map_mul]

/-- The block `b` of a Pauli operator on three blocks, as a symplectic vector. -/
def blkSymp (b : Fin 3) (P : Pauli (Fin 3 × ι)) : Symp ι F2 :=
  Symp.mk (fun i => P.x (b, i)) (fun i => P.z (b, i))

/-- The Pauli operator with symplectic vector `v` on the block `b` (and trivial phase). -/
def blockPauli (b : Fin 3) (v : Symp ι F2) : Pauli (Fin 3 × ι) :=
  ⟨fun q => if q.1 = b then Symp.x v q.2 else 0, fun q => if q.1 = b then Symp.z v q.2 else 0, 0⟩

/-! #### Transversal measurements of two blocks -/

variable {Q : Type*}

/-- The basis state of the register with the three blocks `d`, `a`, `b`, the blocks being placed
by `σ`. -/
def glue (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (d a b : ι → F2) : Q → F2 :=
  fun q => Sum.elim d (Sum.elim a b) (σ.symm q)

theorem glue_add (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (d a b d' a' b' : ι → F2) :
    glue σ d a b + glue σ d' a' b' = glue σ (d + d') (a + a') (b + b') := by
  funext q
  simp only [glue, Pi.add_apply]
  rcases σ.symm q with i | i | i <;> rfl

theorem eq_glue (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (v : Q → F2) :
    v = glue σ (fun i => v (σ (Sum.inl i))) (fun i => v (σ (Sum.inr (Sum.inl i))))
      (fun i => v (σ (Sum.inr (Sum.inr i)))) := by
  funext q
  rw [← σ.apply_symm_apply q]
  simp only [glue, Equiv.symm_apply_apply]
  rcases σ.symm q with i | i | i <;> rfl

theorem dotProduct_glue [Fintype ι] [Fintype Q] (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (z : Q → F2)
    (d a b : ι → F2) :
    z ⬝ᵥ glue σ d a b = (fun i => z (σ (Sum.inl i))) ⬝ᵥ d +
      (fun i => z (σ (Sum.inr (Sum.inl i)))) ⬝ᵥ a +
      (fun i => z (σ (Sum.inr (Sum.inr i)))) ⬝ᵥ b := by
  simp only [dotProduct]
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  simp [glue]

/-- The amplitude `⟨m| H^{⊗n} |a⟩ = 2^{-n/2} (-1)^{m · a}` of the transversal `X` measurement
with the record `m` on the basis state `a`. -/
noncomputable def hadRow [Fintype ι] (m a : ι → F2) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * sgn (m ⬝ᵥ a)

theorem hadRow_add_left [Fintype ι] (m z a : ι → F2) :
    hadRow (m + z) a = hadRow m a * sgn (z ⬝ᵥ a) := by
  rw [hadRow, hadRow, add_dotProduct, sgn_add, mul_assoc]

theorem hadRow_add_right [Fintype ι] (m a x : ι → F2) :
    hadRow m (a + x) = hadRow m a * sgn (m ⬝ᵥ x) := by
  rw [hadRow, hadRow, dotProduct_add, sgn_add, mul_assoc]

/-- **The transversal measurement of two blocks**, as a linear map to the states of the
remaining block: the block `σ (inr (inl ·))` is measured in the `X` basis with the record `mX`,
the block `σ (inr (inr ·))` in the `Z` basis with the record `mZ`, and the block `σ (inl ·)` is
kept: `Ψ ↦ (⟨mX| H^{⊗n} ⊗ ⟨mZ|) Ψ`. -/
noncomputable def contractLin [Fintype ι] [DecidableEq ι] (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (mX mZ : ι → F2) :
    ((Q → F2) → ℂ) →ₗ[ℂ] ((ι → F2) → ℂ) where
  toFun Ψ d := ∑ a, hadRow mX a * Ψ (glue σ d a mZ)
  map_add' Ψ Ψ' := by
    funext d
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Ψ := by
    funext d
    simp [Finset.mul_sum, mul_left_comm]

/-- The Kraus operator of the transversal measurement of two blocks with the records `mX`, `mZ`
(see `contractLin`). -/
noncomputable def contract [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (mX mZ : ι → F2) :
    Matrix (ι → F2) (Q → F2) ℂ :=
  LinearMap.toMatrix' (contractLin σ mX mZ)

theorem contract_mulVec [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (mX mZ : ι → F2) (Ψ : (Q → F2) → ℂ)
    (d : ι → F2) : (contract σ mX mZ *ᵥ Ψ) d = ∑ a, hadRow mX a * Ψ (glue σ d a mZ) := by
  rw [contract, LinearMap.toMatrix'_mulVec]
  rfl

/-- **Pauli operators before a transversal measurement.** A Pauli operator `P` applied before the
measurement of two blocks shifts the `X`-basis record by the `Z` part of `P` on that block and
the `Z`-basis record by the `X` part of `P` on the other one, multiplies the amplitude by a sign
independent of the state, and acts on the kept block by its part there (without phase). -/
theorem contract_mulVec_toMatrix [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (σ : ι ⊕ (ι ⊕ ι) ≃ Q) (mX mZ : ι → F2) (P : Pauli Q)
    (Ψ : (Q → F2) → ℂ) :
    contract σ mX mZ *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn (mX ⬝ᵥ fun i => P.x (σ (Sum.inr (Sum.inl i)))) *
          sgn ((fun i => P.z (σ (Sum.inr (Sum.inr i)))) ⬝ᵥ
            (mZ + fun i => P.x (σ (Sum.inr (Sum.inr i)))))) •
        (Pauli.toMatrix (pullP0 (σ ∘ Sum.inl) P) *ᵥ
          (contract σ (mX + fun i => P.z (σ (Sum.inr (Sum.inl i))))
            (mZ + fun i => P.x (σ (Sum.inr (Sum.inr i)))) *ᵥ Ψ)) := by
  funext d
  set xO : ι → F2 := fun i => P.x (σ (Sum.inl i))
  set xX : ι → F2 := fun i => P.x (σ (Sum.inr (Sum.inl i)))
  set xZ : ι → F2 := fun i => P.x (σ (Sum.inr (Sum.inr i)))
  set zO : ι → F2 := fun i => P.z (σ (Sum.inl i))
  set zX : ι → F2 := fun i => P.z (σ (Sum.inr (Sum.inl i)))
  set zZ : ι → F2 := fun i => P.z (σ (Sum.inr (Sum.inr i)))
  have hx : P.x = glue σ xO xX xZ := eq_glue σ P.x
  rw [Pi.smul_apply, toMatrix_mulVec_apply, contract_mulVec, contract_mulVec, smul_eq_mul]
  simp only [toMatrix_mulVec_apply]
  rw [← Equiv.sum_comp (Equiv.addRight xX), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.coe_addRight, pullP0_phase, pullP0_x, pullP0_z, AddChar.map_zero_eq_one,
    one_mul]
  rw [hx, glue_add, add_assoc a xX xX, f2_add_self, add_zero, dotProduct_glue, sgn_add, sgn_add,
    hadRow_add_right, hadRow_add_left]
  have e1 : (P.z ∘ σ ∘ Sum.inl) ⬝ᵥ (d + (glue σ xO xX xZ ∘ σ ∘ Sum.inl)) = zO ⬝ᵥ (d + xO) := by
    congr 1
    funext i
    simp [glue, xO]
  rw [e1]
  have e2 : d + (glue σ xO xX xZ ∘ σ ∘ Sum.inl) = d + xO := by
    funext i
    simp [glue, xO]
  rw [e2]
  ring

end Blocks

/-! ### Gadgets on three blocks with a two-block ancilla -/

section Circuit

variable {ι : Type*}

/-- The register of three blocks as the data block `0` and the ancilla blocks `1`, `2`. -/
def dataAncEquiv (ι : Type*) : ι ⊕ (Fin 2 × ι) ≃ Fin 3 × ι where
  toFun := Sum.elim (fun i => (0, i)) (fun p => (p.1.succ, p.2))
  invFun q := if h : q.1 = 0 then Sum.inl q.2 else Sum.inr (q.1.pred h, q.2)
  left_inv := by
    rintro (i | ⟨j, i⟩)
    · simp
    · simp [Fin.succ_ne_zero]
  right_inv := by
    rintro ⟨b, i⟩
    by_cases h : b = 0
    · subst h
      simp
    · simp [h]

/-- The register of two blocks. -/
def pairEquiv (ι : Type*) : ι ⊕ ι ≃ Fin 2 × ι where
  toFun := Sum.elim (fun i => (0, i)) (fun i => (1, i))
  invFun q := if q.1 = 0 then Sum.inl q.2 else Sum.inr q.2
  left_inv := by
    rintro (i | i) <;> simp
  right_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> simp

/-- The roles of the blocks in Steane error correction: the data block `0` is kept, the block `1`
(the `|0̄⟩` ancilla) is measured in the `X` basis and the block `2` (the `|+̄⟩` ancilla) in the `Z`
basis. -/
def steaneEquiv (ι : Type*) : ι ⊕ (ι ⊕ ι) ≃ Fin 3 × ι where
  toFun := Sum.elim (fun i => (0, i)) (Sum.elim (fun i => (1, i)) (fun i => (2, i)))
  invFun q := if q.1 = 0 then Sum.inl q.2 else
    if q.1 = 1 then Sum.inr (Sum.inl q.2) else Sum.inr (Sum.inr q.2)
  left_inv := by
    rintro (i | i | i) <;> simp
  right_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> simp

/-- The roles of the blocks in Knill error correction: the second Bell block `2` is kept, the data
block `0` is measured in the `X` basis and the first Bell block `1` in the `Z` basis. -/
def knillEquiv (ι : Type*) : ι ⊕ (ι ⊕ ι) ≃ Fin 3 × ι where
  toFun := Sum.elim (fun i => (2, i)) (Sum.elim (fun i => (0, i)) (fun i => (1, i)))
  invFun q := if q.1 = 2 then Sum.inl q.2 else
    if q.1 = 0 then Sum.inr (Sum.inl q.2) else Sum.inr (Sum.inr q.2)
  left_inv := by
    rintro (i | i | i) <;> simp
  right_inv := by
    rintro ⟨b, i⟩
    fin_cases b <;> simp

@[simp] theorem dataAncEquiv_symm_zero (i : ι) :
    (dataAncEquiv ι).symm (0, i) = Sum.inl i := rfl
@[simp] theorem dataAncEquiv_symm_one (i : ι) :
    (dataAncEquiv ι).symm (1, i) = Sum.inr (0, i) := rfl
@[simp] theorem dataAncEquiv_symm_two (i : ι) :
    (dataAncEquiv ι).symm (2, i) = Sum.inr (1, i) := rfl
@[simp] theorem pairEquiv_symm_zero (i : ι) : (pairEquiv ι).symm (0, i) = Sum.inl i := rfl
@[simp] theorem pairEquiv_symm_one (i : ι) : (pairEquiv ι).symm (1, i) = Sum.inr i := rfl
@[simp] theorem knillEquiv_symm_zero (i : ι) :
    (knillEquiv ι).symm (0, i) = Sum.inr (Sum.inl i) := rfl
@[simp] theorem knillEquiv_symm_one (i : ι) :
    (knillEquiv ι).symm (1, i) = Sum.inr (Sum.inr i) := rfl
@[simp] theorem knillEquiv_symm_two (i : ι) : (knillEquiv ι).symm (2, i) = Sum.inl i := rfl

variable [Fintype ι] [DecidableEq ι]

/-- **The input of a gadget with a two-block ancilla**: the matrix of `ψ ↦ ψ ⊗ Γ`, the data on
block `0` and the ancilla state `Γ` on blocks `1` and `2`. It is linear in `Γ`. -/
noncomputable def embedLin :
    ((Fin 2 × ι → F2) → ℂ) →ₗ[ℂ] Matrix (Fin 3 × ι → F2) (ι → F2) ℂ where
  toFun Γ := Matrix.of fun t d =>
    if (fun i => t (dataAncEquiv ι (Sum.inl i))) = d then
      Γ (fun p => t (dataAncEquiv ι (Sum.inr p))) else 0
  map_add' Γ Γ' := by
    ext t d
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c Γ := by
    ext t d
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem embedLin_mulVec (Γ : (Fin 2 × ι → F2) → ℂ) (ψ : (ι → F2) → ℂ) :
    embedLin Γ *ᵥ ψ = tensor (dataAncEquiv ι) ψ Γ := by
  funext t
  simp only [Matrix.mulVec, dotProduct, embedLin, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensor]
  ring

/-- The bilinear map `(Γ, M) ↦ K M (· ⊗ Γ)`: the ancilla state `Γ` is attached to the data, the
operator `M` of the circuit is applied and the Kraus operator `K` of the final measurements is
applied. -/
noncomputable def circBil (K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ) :
    ((Fin 2 × ι → F2) → ℂ) →ₗ[ℂ] Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun Γ M => K * M * embedLin Γ)
    (fun Γ Γ' M => by rw [map_add, Matrix.mul_add])
    (fun c Γ M => by rw [map_smul, Matrix.mul_smul])
    (fun Γ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
    (fun c Γ M => by rw [Matrix.mul_smul, Matrix.smul_mul])

/-- **A gadget on three blocks with a two-block ancilla**, as a circuit with locations. The
locations `La` are those of the ancilla preparation, whose output `anc N` (a state of the blocks
`1`, `2`) is a multilinear function of their fault operators; the locations `Lb` are those of
the rest of the circuit, whose operator `body N` on the three blocks is a multilinear function
of their fault operators; `K` is the Kraus operator of the final transversal measurements. -/
noncomputable def ecCircuit {La Lb : Type*} (supp : La ⊕ Lb → Finset (Fin 3 × ι))
    (anc : MultilinearMap (RingHom.id ℂ) (fun _ : La => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      ((Fin 2 × ι → F2) → ℂ))
    (body : MultilinearMap (RingHom.id ℂ) (fun _ : Lb => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ))
    (K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ) :
    LocGadget (Fin 3 × ι) (La ⊕ Lb) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := supp
  eval := mlSumElim (circBil K) anc body

theorem ecCircuit_pauliBranch {La Lb : Type*} (supp : La ⊕ Lb → Finset (Fin 3 × ι))
    (anc : MultilinearMap (RingHom.id ℂ) (fun _ : La => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      ((Fin 2 × ι → F2) → ℂ))
    (body : MultilinearMap (RingHom.id ℂ) (fun _ : Lb => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ))
    (K : Matrix (ι → F2) (Fin 3 × ι → F2) ℂ) (Pf : La ⊕ Lb → Pauli (Fin 3 × ι)) :
    (ecCircuit supp anc body K).pauliBranch Pf =
      K * body (fun l => Pauli.toMatrix (Pf (Sum.inr l))) *
        embedLin (anc fun l => Pauli.toMatrix (Pf (Sum.inl l))) :=
  rfl

/-- A layer of fault locations, one on each site, followed (on the right) by the matrix `F`:
`N ↦ (∏ᵢ N i) F`. -/
noncomputable def layer (F : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :=
  (LinearMap.mulRight ℂ F).compMultilinearMap (prodML ι _)

/-- Sequential composition `(A, B) ↦ B A` (first `A`, then `B`). -/
noncomputable def seqBil :
    Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ →ₗ[ℂ]
      Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ →ₗ[ℂ]
        Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ :=
  (LinearMap.mul ℂ _).flip

theorem layer_pauli (F : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) (P : ι → Pauli (Fin 3 × ι)) :
    layer F (fun i => Pauli.toMatrix (P i)) = Pauli.toMatrix (lprod P) * F := by
  rw [layer, LinearMap.compMultilinearMap_apply, prodML_toMatrix_lprod]
  rfl

end Circuit

/-! ### The ideal ancillas and the ideal circuits -/

section Ideal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The bilinear map `(ψ₁, ψ₂) ↦ ψ₁ ⊗ ψ₂`. -/
noncomputable def tensorBil {Q Q₁ Q₂ : Type*} (σ : Q₁ ⊕ Q₂ ≃ Q) :
    ((Q₁ → F2) → ℂ) →ₗ[ℂ] ((Q₂ → F2) → ℂ) →ₗ[ℂ] ((Q → F2) → ℂ) :=
  LinearMap.mk₂ ℂ (tensor σ)
    (fun _ _ _ => by
      funext t
      simp [tensor, add_mul])
    (fun c ψ₁ ψ₂ => tensor_smul_left σ c ψ₁ ψ₂)
    (fun _ _ _ => by
      funext t
      simp [tensor, mul_add])
    (fun c ψ₁ ψ₂ => tensor_smul_right σ c ψ₁ ψ₂)

open Classical in
/-- **The encoded state `|0̄…0̄⟩` of a CSS code** (unnormalized): the uniform superposition of the
words of `C_X`. It is stabilized by the `X` stabilizers and by all logical `Z` operators
(`PauliFrame.zeroHat`). -/
noncomputable def zeroState (C : CSSCode ι) : (ι → F2) → ℂ :=
  fun x => if x ∈ C.C_X then 1 else 0

open Classical in
/-- **The encoded state `|+̄…+̄⟩` of a CSS code** (unnormalized): the uniform superposition of the
words of `C_Z^⊥`. It is stabilized by the `Z` stabilizers and by all logical `X` operators
(`PauliFrame.plusHat`). -/
noncomputable def plusState (C : CSSCode ι) : (ι → F2) → ℂ :=
  fun x => if x ∈ C.C_Z.dual then 1 else 0

/-- The amplitude of the outcome `m` of the transversal `X` measurement of a state `ζ`. -/
noncomputable def ampX (m : ι → F2) (ζ : (ι → F2) → ℂ) : ℂ := ∑ a, hadRow m a * ζ a

/-- A codeword of a CSS code is invariant under the `X` stabilizers. -/
theorem cssCodeword_add {C : CSSCode ι} {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ C.toStabCode.codeSpace) {a : ι → F2} (ha : a ∈ C.C_X) (d : ι → F2) :
    χ (d + a) = χ d := by
  have h := congrFun (hχ (Pauli.ofX a) (CSSCode.ofX_mem_toStabCode ha)) d
  rw [toMatrix_mulVec_apply] at h
  simpa using h

/-- **The transversal `X` measurement of `|0̄⟩` only gives words of `C_X^⊥`**: the amplitude of
the outcome `m` vanishes unless `m ∈ C_X^⊥`. -/
theorem mem_dual_of_ampX_zeroState_ne_zero {C : CSSCode ι} {m : ι → F2}
    (h : ampX m (zeroState C) ≠ 0) : m ∈ C.C_X.dual := by
  classical
  by_contra hm
  rw [LinearCode.mem_dual] at hm
  push Not at hm
  obtain ⟨c, hc, hmc⟩ := hm
  apply h
  have hneg : ampX m (zeroState C) = -ampX m (zeroState C) := by
    conv_lhs => rw [ampX, ← Equiv.sum_comp (Equiv.addRight c)]
    rw [ampX, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmem : a + c ∈ C.C_X ↔ a ∈ C.C_X :=
      ⟨fun h' => by simpa [add_assoc, f2_add_self] using C.C_X.add_mem h' hc,
        fun h' => C.C_X.add_mem h' hc⟩
    simp only [Equiv.coe_addRight, hadRow_add_right, zeroState, hmem,
      dotProduct_comm m c, F2.eq_one_of_ne_zero hmc, sgn_one]
    ring
  exact CharZero.eq_neg_self_iff.1 hneg

/-- The ideal transversal `CNOT`s of Steane error correction (from the `|0̄⟩` ancilla to the
data, then from the data to the `|+̄⟩` ancilla) leave `χ ⊗ |0̄⟩ ⊗ |+̄⟩` invariant for every
codeword `χ`. -/
theorem steane_cnots_ideal (C : CSSCode ι) {χ : (ι → F2) → ℂ}
    (hχ : χ ∈ C.toStabCode.codeSpace) :
    cnotMat 0 2 *ᵥ (cnotMat 1 0 *ᵥ tensor (dataAncEquiv ι) χ
      (tensor (pairEquiv ι) (zeroState C) (plusState C))) =
      tensor (dataAncEquiv ι) χ (tensor (pairEquiv ι) (zeroState C) (plusState C)) := by
  classical
  funext s
  rw [cnotMat_mulVec, cnotMat_mulVec]
  simp only [Function.comp_apply, tensor]
  set d : ι → F2 := fun i => s (0, i)
  set a : ι → F2 := fun i => s (1, i)
  set b : ι → F2 := fun i => s (2, i)
  have e1 : (fun i => cnotMap 1 0 (cnotMap 0 2 s) (dataAncEquiv ι (Sum.inl i))) = d + a := by
    funext i
    simp [cnotMap, dataAncEquiv, d, a]
  have e2 : (fun i => cnotMap 1 0 (cnotMap 0 2 s) (dataAncEquiv ι (Sum.inr
      (pairEquiv ι (Sum.inl i))))) = a := by
    funext i
    simp [cnotMap, dataAncEquiv, pairEquiv, a]
  have e3 : (fun i => cnotMap 1 0 (cnotMap 0 2 s) (dataAncEquiv ι (Sum.inr
      (pairEquiv ι (Sum.inr i))))) = b + d := by
    funext i
    simp [cnotMap, dataAncEquiv, pairEquiv, b, d, Fin.succ_one_eq_two]
  have f1 : (fun i => s (dataAncEquiv ι (Sum.inl i))) = d := rfl
  have f2 : (fun i => s (dataAncEquiv ι (Sum.inr (pairEquiv ι (Sum.inl i))))) = a := rfl
  have f3 : (fun i => s (dataAncEquiv ι (Sum.inr (pairEquiv ι (Sum.inr i))))) = b := rfl
  rw [e1, e2, e3, f1, f2, f3]
  by_cases ha : a ∈ C.C_X
  · rw [cssCodeword_add hχ ha]
    by_cases hd : d ∈ C.C_Z.dual
    · have hb : b + d ∈ C.C_Z.dual ↔ b ∈ C.C_Z.dual :=
        ⟨fun h' => by simpa [add_assoc, f2_add_self] using C.C_Z.dual.add_mem h' hd,
          fun h' => C.C_Z.dual.add_mem h' hd⟩
      simp [plusState, hb]
    · rw [cssCodeword_eq_zero hχ hd]
      simp
  · simp [zeroState, ha]

/-- The final transversal measurements of Steane error correction on a product state: the kept
data block is multiplied by the amplitudes of the two records. -/
theorem steane_contract_tensor (mA mB : ι → F2) (χ α β : (ι → F2) → ℂ) :
    contract (steaneEquiv ι) mA mB *ᵥ tensor (dataAncEquiv ι) χ (tensor (pairEquiv ι) α β) =
      (ampX mA α * β mB) • χ := by
  funext d
  rw [contract_mulVec, Pi.smul_apply, smul_eq_mul, ampX, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e1 : (fun i => glue (steaneEquiv ι) d a mB (dataAncEquiv ι (Sum.inl i))) = d := by
    funext i
    simp [glue, steaneEquiv, dataAncEquiv]
  have e2 : (fun i => glue (steaneEquiv ι) d a mB (dataAncEquiv ι (Sum.inr
      (pairEquiv ι (Sum.inl i))))) = a := by
    funext i
    simp [glue, steaneEquiv, dataAncEquiv, pairEquiv]
  have e3 : (fun i => glue (steaneEquiv ι) d a mB (dataAncEquiv ι (Sum.inr
      (pairEquiv ι (Sum.inr i))))) = mB := by
    funext i
    simp [glue, steaneEquiv, dataAncEquiv, pairEquiv, Fin.succ_one_eq_two]
  simp only [tensor, e1, e2, e3]
  ring

end Ideal

/-! ### Layers of Pauli faults on three blocks and preparation sub-circuits -/

section LayerFacts

variable {ι : Type*} [Fintype ι]

/-- A layer of Pauli faults on three blocks, one location on each site `i`, on the fault path
`Φ'`: the location `i ∈ Φ'` carries a Pauli operator on the qubits `(b, i)`, `b ∈ B`, every other
location the identity. -/
def IsLayer (P : ι → Pauli (Fin 3 × ι)) (Φ' : Finset ι) (B : Finset (Fin 3)) : Prop :=
  (∀ i ∈ Φ', ∀ q ∈ (P i).support, q.2 = i ∧ q.1 ∈ B) ∧ ∀ i ∉ Φ', P i = 1

theorem isLayer_of {P : ι → Pauli (Fin 3 × ι)} {Φ' : Finset ι} {B : Finset (Fin 3)}
    (supp : ι → Finset (Fin 3 × ι)) (h1 : ∀ i ∈ Φ', (P i).support ⊆ supp i)
    (h2 : ∀ i ∉ Φ', P i = 1) (hs : ∀ i, ∀ q ∈ supp i, q.2 = i ∧ q.1 ∈ B) : IsLayer P Φ' B :=
  ⟨fun i hi q hq => hs i q (h1 i hi hq), h2⟩

/-- The product of a layer of faults vanishes on the sites off the fault path and on the blocks
off `B`. -/
theorem IsLayer.eq_zero {P : ι → Pauli (Fin 3 × ι)} {Φ' : Finset ι} {B : Finset (Fin 3)}
    (hL : IsLayer P Φ' B) {b : Fin 3} {i : ι} (h : i ∉ Φ' ∨ b ∉ B) :
    (lprod P).x (b, i) = 0 ∧ (lprod P).z (b, i) = 0 := by
  by_contra hne
  have hq : (b, i) ∈ (lprod P).support := by
    rw [GenPauli.mem_support]
    tauto
  obtain ⟨l, hl, hql⟩ := mem_support_lprod (supp := fun i => (P i).support)
    (fun l _ => subset_refl _) hL.2 hq
  obtain ⟨hli, hb⟩ := hL.1 l hl _ hql
  simp only at hli
  subst hli
  rcases h with h | h
  · exact h hl
  · exact h hb

/-- The block `b` of a layer of faults is supported on the fault path. -/
theorem IsLayer.support_blkSymp_subset {P : ι → Pauli (Fin 3 × ι)} {Φ' : Finset ι}
    {B : Finset (Fin 3)} (hL : IsLayer P Φ' B) (b : Fin 3) :
    Symp.support (blkSymp b (lprod P)) ⊆ Φ' := by
  intro i hi
  by_contra hiΦ
  have h0 := hL.eq_zero (b := b) (Or.inl hiΦ)
  simp [Symp.mem_support, blkSymp, h0.1, h0.2] at hi

/-- The bits of one Pauli part of a block of a layer of faults are supported on the fault
path. -/
theorem IsLayer.hammingNorm_le {P : ι → Pauli (Fin 3 × ι)} {Φ' : Finset ι}
    {B : Finset (Fin 3)} (hL : IsLayer P Φ' B) (b : Fin 3) :
    hammingNorm (fun i => (lprod P).x (b, i)) ≤ Φ'.card ∧
      hammingNorm (fun i => (lprod P).z (b, i)) ≤ Φ'.card := by
  constructor <;>
  · refine Finset.card_le_card fun i hi => ?_
    by_contra hiΦ
    have h0 := hL.eq_zero (b := b) (Or.inl hiΦ)
    simp [h0.1, h0.2] at hi

/-- The weight of the block `b` of a layer of faults is at most the number of faulty
locations. -/
theorem IsLayer.weight_le {P : ι → Pauli (Fin 3 × ι)} {Φ' : Finset ι} {B : Finset (Fin 3)}
    (hL : IsLayer P Φ' B) (b : Fin 3) : Symp.weight (blkSymp b (lprod P)) ≤ Φ'.card :=
  Finset.card_le_card (hL.support_blkSymp_subset b)

variable [DecidableEq ι]

/-- The two blocks `b`, `b'` of a layer of two-qubit gates have at most as many faulty gates as
faulty locations. -/
theorem IsLayer.gateCount_le {P : ι → Pauli (Fin 3 × ι)} {Φ' : Finset ι} {B : Finset (Fin 3)}
    (hL : IsLayer P Φ' B) (b b' : Fin 3) :
    gateCount (blkSymp b (lprod P)) (blkSymp b' (lprod P)) ≤ Φ'.card :=
  Finset.card_le_card (Finset.union_subset (hL.support_blkSymp_subset b)
    (hL.support_blkSymp_subset b'))

omit [Fintype ι] [DecidableEq ι] in
/-- **A sub-circuit on a sub-register.** Pauli faults of a big circuit at the locations of a
circuit `P` placed on the sub-register `e (Q₁)` restrict to a Pauli branch of `P`, and the
restricted operators are the matrices of these Pauli operators. -/
theorem restrict_pauli {Q Q₁ L W : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁]
    [DecidableEq Q₁] [AddCommMonoid W] [Module ℂ W] (P : LocGadget Q₁ L W) {e : Q₁ → Q}
    (he : Function.Injective e) {Pf : L → Pauli Q} {Φ' : Finset L}
    (h1 : ∀ l ∈ Φ', (Pf l).support ⊆ (P.supp l).image e) (h2 : ∀ l ∉ Φ', Pf l = 1) :
    P.IsPauliFault Φ' (fun l => pullP e (Pf l)) ∧
      (fun l => restrictLin e (Pauli.toMatrix (Pf l))) =
        fun l => Pauli.toMatrix (pullP e (Pf l)) :=
  have h := IsFaultLayer.pull he ⟨h1, h2⟩
  ⟨h.1, funext h.2⟩

/-- **A preparation sub-circuit on one block.** Pauli faults of the big circuit at the locations
of a preparation circuit `P` placed on the block `b` restrict to a Pauli branch of `P`, and the
restricted operators are the matrices of these Pauli operators. -/
theorem prep_restrict {L W : Type*} [AddCommMonoid W] [Module ℂ W] (P : LocGadget ι L W)
    (b : Fin 3) {Pf : L → Pauli (Fin 3 × ι)} {Φ' : Finset L}
    (h1 : ∀ l ∈ Φ', (Pf l).support ⊆ (P.supp l).image fun i => (b, i))
    (h2 : ∀ l ∉ Φ', Pf l = 1) :
    P.IsPauliFault Φ' (fun l => pullP (fun i => (b, i)) (Pf l)) ∧
      (fun l => restrictLin (fun i : ι => (b, i)) (Pauli.toMatrix (Pf l))) =
        fun l => Pauli.toMatrix (pullP (fun i => (b, i)) (Pf l)) :=
  restrict_pauli P (fun _ _ h => (Prod.mk.inj h).2) h1 h2

end LayerFacts

/-! ### Steane error correction as a circuit -/

section Steane

variable {ι L0 Lp ρX ρZ : Type*} [Fintype ι] [DecidableEq ι]

/-- The locations of the Steane EC circuit: those of the `|0̄⟩` and `|+̄⟩` preparations, then one
location on each site for the first transversal `CNOT`, the `X` measurement of the `|0̄⟩`
ancilla, the second transversal `CNOT`, the `Z` measurement of the `|+̄⟩` ancilla and the final
correction. -/
abbrev SteaneLoc (ι L0 Lp : Type*) := (L0 ⊕ Lp) ⊕ (ι ⊕ (ι ⊕ (ι ⊕ (ι ⊕ ι))))

/-- The qubits of the locations of the Steane EC circuit (data block `0`, `|0̄⟩` ancilla block `1`,
`|+̄⟩` ancilla block `2`). -/
def steaneSupp (P0 : LocGadget ι L0 ((ι → F2) → ℂ)) (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) :
    SteaneLoc ι L0 Lp → Finset (Fin 3 × ι)
  | Sum.inl (Sum.inl l) => (P0.supp l).image fun i => (1, i)
  | Sum.inl (Sum.inr l) => (Pp.supp l).image fun i => (2, i)
  | Sum.inr (Sum.inl i) => {(0, i), (1, i)}
  | Sum.inr (Sum.inr (Sum.inl i)) => {(1, i)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => {(0, i), (2, i)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => {(2, i)}
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => {(0, i)}

/-- The ancilla state of the Steane EC circuit: the outputs of the two preparation circuits on the
blocks `1` and `2`, as a multilinear function of the fault operators at their locations (each
restricted to the block it acts on). -/
noncomputable def steaneAnc (P0 : LocGadget ι L0 ((ι → F2) → ℂ))
    (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : L0 ⊕ Lp => Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
      ((Fin 2 × ι → F2) → ℂ) :=
  mlSumElim (tensorBil (pairEquiv ι))
    (P0.eval.compLinearMap fun _ => restrictLin fun i : ι => ((1 : Fin 3), i))
    (Pp.eval.compLinearMap fun _ => restrictLin fun i : ι => ((2 : Fin 3), i))

/-- The operator of the Steane EC circuit between the ancilla preparation and the final
measurements, with the correction `R`: transversal `CNOT` from block `1` to the data, its faults,
the faults of the `X` measurement of block `1`, transversal `CNOT` from the data to block `2`,
its faults, the faults of the `Z` measurement of block `2`, the correction `R` and its faults:
`N ↦ Cf R M₂ G₂ U₂ M₁ G₁ U₁`. -/
noncomputable def steaneBody (R : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ι ⊕ (ι ⊕ (ι ⊕ (ι ⊕ ι))) =>
      Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) (Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :=
  mlSumElim seqBil (layer (cnotMat 1 0)) (mlSumElim seqBil (layer 1)
    (mlSumElim seqBil (layer (cnotMat 0 2)) (mlSumElim seqBil (layer 1) (layer R))))

/-- The Pauli correction of Steane EC for the records `mA` (the `X` measurement of the `|0̄⟩`
ancilla) and `mB` (the `Z` measurement of the `|+̄⟩` ancilla), on the data block: `X^{sx} Z^{sz}`
with `sx = δZ (HZ mB)` and `sz = δX (HX mA)`. -/
def steaneCorr (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (δX : (ρX → F2) → ι → F2)
    (δZ : (ρZ → F2) → ι → F2) (mA mB : ι → F2) : Pauli (Fin 3 × ι) :=
  blockPauli 0 (Symp.mk (δZ (HZ *ᵥ mB)) (δX (HX *ᵥ mA)))

/-- **The Steane EC circuit in Hilbert space** for the records `mA`, `mB` (Gottesman,
Section 12.3.1, Figures 12.8–12.9, phase correction first as in Table 12.1). The data is on
block `0`; the preparation circuits `P0` and `Pp` produce the ancillas `|0̄⟩` and `|+̄⟩` on the
blocks `1` and `2`; a transversal `CNOT` from block `1` to the data and the transversal `X`
measurement of block `1` (record `mA`); a transversal `CNOT` from the data to block `2` and the
transversal `Z` measurement of block `2` (record `mB`); the Pauli correction
`steaneCorr HX HZ δX δZ mA mB` of the data. Every gate, measurement and correction is a location
whose fault operator follows it (precedes it for a measurement). The value is the Kraus operator
of the noisy gadget for the records, from the data block to the data block. -/
noncomputable def steaneCircuit (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (δX : (ρX → F2) → ι → F2) (δZ : (ρZ → F2) → ι → F2) (P0 : LocGadget ι L0 ((ι → F2) → ℂ))
    (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) (mA mB : ι → F2) :
    LocGadget (Fin 3 × ι) (SteaneLoc ι L0 Lp) (Matrix (ι → F2) (ι → F2) ℂ) :=
  ecCircuit (steaneSupp P0 Pp) (steaneAnc P0 Pp)
    (steaneBody (Pauli.toMatrix (steaneCorr HX HZ δX δZ mA mB))) (contract (steaneEquiv ι) mA mB)

/-- The total Pauli operator of a Pauli branch of the Steane circuit, pushed through the
transversal `CNOT`s to the final measurements: the input error `E`, the ancilla frames `a` and `b`,
the layers `G1`, `M1`, `G2`, `M2` and `Cf` of faults and the correction `R`. -/
def steaneTotal (G1 M1 G2 M2 Cf R : Pauli (Fin 3 × ι)) (E : Pauli ι) (a b : Symp ι F2) :
    Pauli (Fin 3 × ι) :=
  Cf * (R * (M2 * (G2 * cnotConj 0 2 (M1 * (G1 * cnotConj 1 0
    (glueP (dataAncEquiv ι) E (glueP (pairEquiv ι) (GenPauli.ofSymp a) (GenPauli.ofSymp b))))))))

/-- The amplitude of a Pauli branch of the Steane circuit with total Pauli operator `P` for the
records `mA`, `mB`: a sign, times the amplitudes of the shifted records on the ideal ancillas. -/
noncomputable def steaneAmp (C : CSSCode ι) (mA mB : ι → F2) (P : Pauli (Fin 3 × ι)) : ℂ :=
  Pauli.phaseChar P.phase * sgn (mA ⬝ᵥ fun i => P.x (1, i)) *
    sgn ((fun i => P.z (2, i)) ⬝ᵥ (mB + fun i => P.x (2, i))) *
    (ampX (mA + fun i => P.z (1, i)) (zeroState C) * plusState C (mB + fun i => P.x (2, i)))

/-- **The Steane circuit on a Pauli branch, in Hilbert space.** With the ancillas `|0̄⟩` and `|+̄⟩`
carrying the Pauli frames `a` and `b` and the layers of Pauli faults `G1`, `M1`, `G2`, `M2`, `Cf`,
the circuit maps `E χ` (`χ` a codeword) to an amplitude, independent of `χ`, times the frame state
of the data part of the total Pauli operator. -/
theorem steane_chain (C : CSSCode ι) {χ : (ι → F2) → ℂ} (hχ : χ ∈ C.toStabCode.codeSpace)
    (mA mB : ι → F2) (G1 M1 G2 M2 Cf R : Pauli (Fin 3 × ι)) (E : Pauli ι) (a b : Symp ι F2) :
    contract (steaneEquiv ι) mA mB *ᵥ (Pauli.toMatrix Cf *ᵥ (Pauli.toMatrix R *ᵥ
      (Pauli.toMatrix M2 *ᵥ (Pauli.toMatrix G2 *ᵥ (cnotMat 0 2 *ᵥ (Pauli.toMatrix M1 *ᵥ
        (Pauli.toMatrix G1 *ᵥ (cnotMat 1 0 *ᵥ tensor (dataAncEquiv ι) (Pauli.toMatrix E *ᵥ χ)
          (tensor (pairEquiv ι) (frameState a (zeroState C)) (frameState b (plusState C))))))))))) =
      steaneAmp C mA mB (steaneTotal G1 M1 G2 M2 Cf R E a b) •
        frameState (blkSymp 0 (steaneTotal G1 M1 G2 M2 Cf R E a b)) χ := by
  rw [frameState, frameState, toMatrix_glueP_mulVec_tensor (pairEquiv ι) _
    (GenPauli.ofSymp_phase b), toMatrix_glueP_mulVec_tensor (dataAncEquiv ι) _
    (by simp [glueP])]
  simp only [cnotMat_mulVec_toMatrix (show (1 : Fin 3) ≠ 0 by decide),
    cnotMat_mulVec_toMatrix (show (0 : Fin 3) ≠ 2 by decide), toMatrix_mulVec_toMatrix]
  rw [steane_cnots_ideal C hχ, contract_mulVec_toMatrix, steane_contract_tensor,
    Matrix.mulVec_smul, smul_smul, frameState]
  rfl

/-- The branch of the frame Steane EC gadget read off a Pauli branch of the circuit: the branches
`φ0`, `φp` of the preparations, the blocks of the layers of faults `G1`, `M1`, `G2`, `M2`, `Cf`
(the flips of the `X` measurement are the `Z` parts of `M1`, those of the `Z` measurement the
`X` parts of `M2`), and the ideal records `z₀`, `x₀`. -/
def steaneFaults (C : CSSCode ι) {Φ0 Φp : Type*} (φ0 : Φ0) (φp : Φp)
    (G1 M1 G2 M2 Cf : Pauli (Fin 3 × ι)) (z₀ : C.C_X.dual) (x₀ : C.C_Z.dual) :
    SteaneECFaults C Φ0 Φp where
  anc0 := φ0
  gate1Data := blkSymp 0 G1
  gate1Anc := blkSymp 1 G1
  flip1 i := M1.z (1, i)
  ancP := φp
  gate2Data := blkSymp 0 G2
  gate2Anc := blkSymp 2 G2
  flip2 i := M2.x (2, i)
  corr := blkSymp 0 Cf
  z₀ := z₀
  x₀ := x₀

/-- **The frame of a Pauli branch of the Steane circuit is the frame of the Steane gadget.** When
the ideal records are the measured records shifted by the total Pauli operator, the output frame
of `steaneEC` on the branch `steaneFaults` is the data block of the total Pauli operator. -/
theorem steaneEC_out_steaneFaults (C : CSSCode ι) (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (δX : (ρX → F2) → ι → F2) (δZ : (ρZ → F2) → ι → F2) {Φ0 Φp : Type*} (A0 : PrepGadget ι Φ0)
    (Ap : PrepGadget ι Φp) (φ0 : Φ0) (φp : Φp) (G1 M1 G2 M2 Cf : Pauli (Fin 3 × ι))
    (E : Pauli ι) (mA mB : ι → F2) (z₀ : C.C_X.dual) (x₀ : C.C_Z.dual)
    (hG1 : ∀ i, G1.x (2, i) = 0 ∧ G1.z (2, i) = 0)
    (hM1 : ∀ i, (M1.x (0, i) = 0 ∧ M1.z (0, i) = 0) ∧ (M1.x (2, i) = 0 ∧ M1.z (2, i) = 0))
    (hG2 : ∀ i, G2.x (1, i) = 0 ∧ G2.z (1, i) = 0)
    (hM2 : ∀ i, (M2.x (0, i) = 0 ∧ M2.z (0, i) = 0) ∧ (M2.x (1, i) = 0 ∧ M2.z (1, i) = 0))
    (hCf : ∀ i, (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0) ∧ (Cf.x (2, i) = 0 ∧ Cf.z (2, i) = 0))
    (hz₀ : (z₀ : ι → F2) = mA + fun i => (steaneTotal G1 M1 G2 M2 Cf
      (steaneCorr HX HZ δX δZ mA mB) E (A0.out φ0) (Ap.out φp)).z (1, i))
    (hx₀ : (x₀ : ι → F2) = mB + fun i => (steaneTotal G1 M1 G2 M2 Cf
      (steaneCorr HX HZ δX δZ mA mB) E (A0.out φ0) (Ap.out φp)).x (2, i)) :
    (steaneEC C HX HZ δX δZ A0 Ap).out E.toSymp (steaneFaults C φ0 φp G1 M1 G2 M2 Cf z₀ x₀) =
      blkSymp 0 (steaneTotal G1 M1 G2 M2 Cf (steaneCorr HX HZ δX δZ mA mB) E (A0.out φ0)
        (Ap.out φp)) := by
  have hrecZ : (steaneFaults C φ0 φp G1 M1 G2 M2 Cf z₀ x₀).recZ (A0.out φ0) E.toSymp = mA := by
    funext i
    simp only [SteaneECFaults.recZ, steaneFaults, blkSymp, Fin.isValue, hz₀, steaneTotal,
      steaneCorr, blockPauli, Symp.x_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP,
      GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_z, cnotConj_z,
      Pi.add_apply, one_ne_zero, ↓reduceIte, cnotAdj, dataAncEquiv_symm_one, Sum.elim_inr,
      pairEquiv_symm_zero, Sum.elim_inl, dataAncEquiv_symm_zero, add_zero, zero_add,
      GenPauli.z_toSymp, Symp.z_mk, hCf i, hM2 i, hG2 i]
    f2_abel
  have hrecX : (steaneFaults C φ0 φp G1 M1 G2 M2 Cf z₀ x₀).recX (A0.out φ0) (Ap.out φp)
      E.toSymp = mB := by
    funext i
    simp only [SteaneECFaults.recX, steaneFaults, blkSymp, Fin.isValue, hx₀, steaneTotal,
      steaneCorr, blockPauli, Symp.x_apply, Symp.mk_inl, Symp.z_apply, Symp.mk_inr, glueP,
      GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase, GenPauli.mul_x, cnotConj_x,
      Pi.add_apply, Fin.reduceEq, ↓reduceIte, cnotMap, dataAncEquiv_symm_two, Sum.elim_inr,
      pairEquiv_symm_one, add_zero, dataAncEquiv_symm_zero, Sum.elim_inl, dataAncEquiv_symm_one,
      pairEquiv_symm_zero, zero_add, GenPauli.x_toSymp, Symp.x_mk, hCf i, hM1 i, hG1 i]
    f2_abel
  change Symp.mk (Symp.x E.toSymp + Symp.x (A0.out φ0) + Symp.x (blkSymp 0 G1) +
      Symp.x (blkSymp 0 G2) + δZ (HZ *ᵥ (steaneFaults C φ0 φp G1 M1 G2 M2 Cf z₀ x₀).recX
        (A0.out φ0) (Ap.out φp) E.toSymp))
    (Symp.z E.toSymp + Symp.z (blkSymp 0 G1) + Symp.z (Ap.out φp) + Symp.z (blkSymp 0 G2) +
      δX (HX *ᵥ (steaneFaults C φ0 φp G1 M1 G2 M2 Cf z₀ x₀).recZ (A0.out φ0) E.toSymp)) +
      blkSymp 0 Cf = _
  rw [hrecZ, hrecX]
  apply Symp.ext_xz <;> funext i <;>
    simp only [GenPauli.x_toSymp, blkSymp, Fin.isValue, Symp.x_mk, GenPauli.z_toSymp, Symp.z_mk,
      Symp.mk_add, Symp.x_apply, Symp.mk_inl, Pi.add_apply, steaneTotal, steaneCorr, blockPauli,
      Symp.z_apply, Symp.mk_inr, glueP, GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase,
      GenPauli.mul_x, cnotConj_x, ↓reduceIte, cnotMap, dataAncEquiv_symm_zero, Sum.elim_inl,
      dataAncEquiv_symm_one, Sum.elim_inr, pairEquiv_symm_zero, Fin.reduceEq, add_zero,
      GenPauli.mul_z, cnotConj_z, cnotAdj, zero_ne_one, dataAncEquiv_symm_two, pairEquiv_symm_one,
      hM2 i, hM1 i, zero_add, hG1 i] <;>
    f2_abel

/-- A nonzero amplitude of a Pauli branch of the Steane circuit forces the shifted records to be
ideal records: words of `C_X^⊥` and `C_Z^⊥`. -/
theorem mem_of_steaneAmp_ne_zero {C : CSSCode ι} {mA mB : ι → F2} {P : Pauli (Fin 3 × ι)}
    (h : steaneAmp C mA mB P ≠ 0) :
    (mA + fun i => P.z (1, i)) ∈ C.C_X.dual ∧ (mB + fun i => P.x (2, i)) ∈ C.C_Z.dual := by
  classical
  rw [steaneAmp] at h
  have h' := right_ne_zero_of_mul h
  refine ⟨mem_dual_of_ampX_zeroState_ne_zero (left_ne_zero_of_mul h'), ?_⟩
  by_contra hB
  exact right_ne_zero_of_mul h' (by simp [plusState, hB])

theorem steaneBody_pauli (R : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ)
    (P : ι ⊕ (ι ⊕ (ι ⊕ (ι ⊕ ι))) → Pauli (Fin 3 × ι)) :
    steaneBody R (fun l => Pauli.toMatrix (P l)) =
      Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))) * R *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) * 1) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inr (Sum.inl i)))) * cnotMat 0 2) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inr (Sum.inl i))) * 1) *
        (Pauli.toMatrix (lprod fun i => P (Sum.inl i)) * cnotMat 1 0) := by
  simp only [steaneBody, mlSumElim_apply, seqBil, LinearMap.flip_apply, LinearMap.mul_apply',
    layer_pauli]

omit [Fintype ι] [DecidableEq ι] in
/-- The number of locations of a fault path of the Steane circuit is the sum over its seven
kinds of locations. -/
theorem card_steaneLoc (Φ : Finset (SteaneLoc ι L0 Lp)) :
    Φ.card = Φ.toLeft.toLeft.card + Φ.toLeft.toRight.card + Φ.toRight.toLeft.card +
      Φ.toRight.toRight.toLeft.card + Φ.toRight.toRight.toRight.toLeft.card +
      Φ.toRight.toRight.toRight.toRight.toLeft.card +
      Φ.toRight.toRight.toRight.toRight.toRight.card := by
  have h1 := Φ.card_toLeft_add_card_toRight
  have h2 := Φ.toLeft.card_toLeft_add_card_toRight
  have h3 := Φ.toRight.card_toLeft_add_card_toRight
  have h4 := Φ.toRight.toRight.card_toLeft_add_card_toRight
  have h5 := Φ.toRight.toRight.toRight.card_toLeft_add_card_toRight
  have h6 := Φ.toRight.toRight.toRight.toRight.card_toLeft_add_card_toRight
  omega

/-- **The Pauli branches of the Steane EC circuit realize the frame Steane gadget.** Let the Pauli
branches of the preparation circuits `P0` and `Pp` realize frame preparation gadgets `A0` and
`Ap` of `|0̄⟩` and `|+̄⟩` (with as many faults as faulty locations). Then for all records `mA`,
`mB`, every Pauli branch of the Steane circuit on a fault path `Φ` realizes the frame gadget
`steaneEC C HX HZ δX δZ A0 Ap` with `#Φ` faults: on every input `E χ` it returns an amplitude,
independent of the codeword `χ`, times the frame state of one frame branch with at most `#Φ`
faults. -/
theorem steaneCircuit_realizesEC (C : CSSCode ι) (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (δX : (ρX → F2) → ι → F2) (δZ : (ρZ → F2) → ι → F2) {Φ0 Φp : Type*}
    {A0 : PrepGadget ι Φ0} {Ap : PrepGadget ι Φp} {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    {Pp : LocGadget ι Lp ((ι → F2) → ℂ)}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A0 Ψ.card (zeroState C) (P0.pauliBranch Pf))
    (hPp : ∀ (Ψ : Finset Lp) (Pf : Lp → Pauli ι), Pp.IsPauliFault Ψ Pf →
      RealizesPrep Ap Ψ.card (plusState C) (Pp.pauliBranch Pf))
    (mA mB : ι → F2) {Φ : Finset (SteaneLoc ι L0 Lp)} {Pf : SteaneLoc ι L0 Lp → Pauli (Fin 3 × ι)}
    (hPf : (steaneCircuit HX HZ δX δZ P0 Pp mA mB).IsPauliFault Φ Pf) :
    RealizesEC C.toStabCode (steaneEC C HX HZ δX δZ A0 Ap) Φ.card
      ((steaneCircuit HX HZ δX δZ P0 Pp mA mB).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  -- the two preparations
  obtain ⟨hF0, hr0⟩ := prep_restrict P0 1 (Pf := fun l => Pf (Sum.inl (Sum.inl l)))
    (Φ' := Φ.toLeft.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨hFp, hrp⟩ := prep_restrict Pp 2 (Pf := fun l => Pf (Sum.inl (Sum.inr l)))
    (Φ' := Φ.toLeft.toRight) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φ0, hφ0, cα, hα⟩ := hP0 _ _ hF0
  obtain ⟨φp, hφp, cβ, hβ⟩ := hPp _ _ hFp
  -- the five layers
  set G1 := lprod fun i => Pf (Sum.inr (Sum.inl i))
  set M1 := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))
  set G2 := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
  set M2 := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
  set Cf := lprod fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))
  have L1 : IsLayer (fun i => Pf (Sum.inr (Sum.inl i))) Φ.toRight.toLeft {0, 1} :=
    isLayer_of (fun i => {(0, i), (1, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp)
  have L2 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inl i)))) Φ.toRight.toRight.toLeft {1} :=
    isLayer_of (fun i => {(1, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have L3 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
      Φ.toRight.toRight.toRight.toLeft {0, 2} :=
    isLayer_of (fun i => {(0, i), (2, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp)
  have L4 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
      Φ.toRight.toRight.toRight.toRight.toLeft {2} :=
    isLayer_of (fun i => {(2, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have L5 : IsLayer (fun i => Pf (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))
      Φ.toRight.toRight.toRight.toRight.toRight {0} :=
    isLayer_of (fun i => {(0, i)}) (fun i hi => hPf1 _ (by simpa using hi))
      (fun i hi => hPf2 _ (by simpa using hi)) (by
        intro i q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        simp)
  have hG1 : ∀ i, G1.x (2, i) = 0 ∧ G1.z (2, i) = 0 := fun i => L1.eq_zero (Or.inr (by decide))
  have hM1 : ∀ i, (M1.x (0, i) = 0 ∧ M1.z (0, i) = 0) ∧ (M1.x (2, i) = 0 ∧ M1.z (2, i) = 0) :=
    fun i => ⟨L2.eq_zero (Or.inr (by decide)), L2.eq_zero (Or.inr (by decide))⟩
  have hG2 : ∀ i, G2.x (1, i) = 0 ∧ G2.z (1, i) = 0 := fun i => L3.eq_zero (Or.inr (by decide))
  have hM2 : ∀ i, (M2.x (0, i) = 0 ∧ M2.z (0, i) = 0) ∧ (M2.x (1, i) = 0 ∧ M2.z (1, i) = 0) :=
    fun i => ⟨L4.eq_zero (Or.inr (by decide)), L4.eq_zero (Or.inr (by decide))⟩
  have hCf : ∀ i, (Cf.x (1, i) = 0 ∧ Cf.z (1, i) = 0) ∧ (Cf.x (2, i) = 0 ∧ Cf.z (2, i) = 0) :=
    fun i => ⟨L5.eq_zero (Or.inr (by decide)), L5.eq_zero (Or.inr (by decide))⟩
  -- the number of faults of the frame branch
  have hcount : ∀ z₀ x₀, (steaneFaults C φ0 φp G1 M1 G2 M2 Cf z₀ x₀).count A0 Ap ≤ Φ.card := by
    intro z₀ x₀
    have c1 : gateCount (blkSymp 0 G1) (blkSymp 1 G1) ≤ Φ.toRight.toLeft.card :=
      L1.gateCount_le 0 1
    have c2 : hammingNorm (fun i => M1.z (1, i)) ≤ Φ.toRight.toRight.toLeft.card :=
      (L2.hammingNorm_le 1).2
    have c3 : gateCount (blkSymp 0 G2) (blkSymp 2 G2) ≤ Φ.toRight.toRight.toRight.toLeft.card :=
      L3.gateCount_le 0 2
    have c4 : hammingNorm (fun i => M2.x (2, i)) ≤
        Φ.toRight.toRight.toRight.toRight.toLeft.card := (L4.hammingNorm_le 2).1
    have c5 : Symp.weight (blkSymp 0 Cf) ≤ Φ.toRight.toRight.toRight.toRight.toRight.card :=
      L5.weight_le 0
    have hc := card_steaneLoc Φ
    change A0.faults φ0 + gateCount (blkSymp 0 G1) (blkSymp 1 G1) +
      hammingNorm (fun i => M1.z (1, i)) + Ap.faults φp + gateCount (blkSymp 0 G2) (blkSymp 2 G2) +
      hammingNorm (fun i => M2.x (2, i)) + Symp.weight (blkSymp 0 Cf) ≤ Φ.card
    omega
  -- the value of the branch
  have hbranch : ∀ E : Pauli ι, ∀ χ ∈ C.toStabCode.codeSpace,
      (steaneCircuit HX HZ δX δZ P0 Pp mA mB).pauliBranch Pf *ᵥ (Pauli.toMatrix E *ᵥ χ) =
        (cα * cβ * steaneAmp C mA mB (steaneTotal G1 M1 G2 M2 Cf
          (steaneCorr HX HZ δX δZ mA mB) E (A0.out φ0) (Ap.out φp))) •
          frameState (blkSymp 0 (steaneTotal G1 M1 G2 M2 Cf (steaneCorr HX HZ δX δZ mA mB) E
            (A0.out φ0) (Ap.out φp))) χ := by
    intro E χ hχ
    have e0 : P0.eval (fun l => restrictLin (fun i : ι => ((1 : Fin 3), i))
        (Pauli.toMatrix (Pf (Sum.inl (Sum.inl l))))) =
          cα • frameState (A0.out φ0) (zeroState C) := by
      rw [← hα]
      exact congrArg P0.eval hr0
    have ep : Pp.eval (fun l => restrictLin (fun i : ι => ((2 : Fin 3), i))
        (Pauli.toMatrix (Pf (Sum.inl (Sum.inr l))))) =
          cβ • frameState (Ap.out φp) (plusState C) := by
      rw [← hβ]
      exact congrArg Pp.eval hrp
    have hanc : steaneAnc P0 Pp (fun l => Pauli.toMatrix (Pf (Sum.inl l))) =
        (cα * cβ) • tensor (pairEquiv ι) (frameState (A0.out φ0) (zeroState C))
          (frameState (Ap.out φp) (plusState C)) := by
      change tensor (pairEquiv ι) (P0.eval fun l => restrictLin (fun i : ι => ((1 : Fin 3), i))
        (Pauli.toMatrix (Pf (Sum.inl (Sum.inl l))))) (Pp.eval fun l => restrictLin
          (fun i : ι => ((2 : Fin 3), i)) (Pauli.toMatrix (Pf (Sum.inl (Sum.inr l))))) = _
      rw [e0, ep, tensor_smul_left, tensor_smul_right, smul_smul]
    have hbody : steaneBody (Pauli.toMatrix (steaneCorr HX HZ δX δZ mA mB))
        (fun l => Pauli.toMatrix (Pf (Sum.inr l))) =
        Pauli.toMatrix Cf * Pauli.toMatrix (steaneCorr HX HZ δX δZ mA mB) *
          (Pauli.toMatrix M2 * 1) * (Pauli.toMatrix G2 * cnotMat 0 2) *
          (Pauli.toMatrix M1 * 1) * (Pauli.toMatrix G1 * cnotMat 1 0) :=
      steaneBody_pauli _ _
    rw [steaneCircuit, ecCircuit_pauliBranch, hbody, hanc, map_smul, Matrix.mul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, embedLin_mulVec]
    simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [steane_chain C hχ, smul_smul]
  intro E
  by_cases hκ : steaneAmp C mA mB (steaneTotal G1 M1 G2 M2 Cf (steaneCorr HX HZ δX δZ mA mB) E
    (A0.out φ0) (Ap.out φp)) = 0
  · refine ⟨steaneFaults C φ0 φp G1 M1 G2 M2 Cf 0 0, hcount _ _, 0, fun χ hχ => ?_⟩
    rw [hbranch E χ hχ, hκ, mul_zero, zero_smul, zero_smul]
  · obtain ⟨hA, hB⟩ := mem_of_steaneAmp_ne_zero hκ
    refine ⟨steaneFaults C φ0 φp G1 M1 G2 M2 Cf ⟨_, hA⟩ ⟨_, hB⟩, hcount _ _,
      cα * cβ * steaneAmp C mA mB (steaneTotal G1 M1 G2 M2 Cf (steaneCorr HX HZ δX δZ mA mB) E
        (A0.out φ0) (Ap.out φp)), fun χ hχ => ?_⟩
    rw [hbranch E χ hχ, steaneEC_out_steaneFaults C HX HZ δX δZ A0 Ap φ0 φp G1 M1 G2 M2 Cf E mA mB
      _ _ hG1 hM1 hG2 hM2 hCf rfl rfl]

end Steane

/-! ### Theorem 12.5 in Hilbert space for the Steane circuit -/

section SteaneHilbert

variable {ι L0 Lp ρX ρZ lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam]
  [DecidableEq lam]

/-- **Hilbert FTEC for a circuit on any register.** A circuit with locations on the register `Q`
whose Kraus operators map the data block to the data block, and whose Pauli branches on the fault
path `Φ` realize a frame FTEC gadget with `#Φ` faults, satisfies the Hilbert ECRP and ECCP with
`#Φ` faults for every family of fault operators faulty at most on `Φ` (Theorem 10.1 and
Corollary 10.2 with Definitions 10.17–10.18; `LocGadget.isFTECH_of_realizesEC` for a register
with ancilla qubits). -/
theorem isFTECH_of_realizesEC' {Q Loc Φf : Type*} [Fintype Q] [DecidableEq Q] [Finite Loc]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι}
    (G : LocGadget Q Loc (Matrix (ι → F2) (ι → F2) ℂ)) {Gf : ECGadget ι Φf} {t : ℕ}
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) (hGf : Gf.IsFTEC S.hat t) {Φ : Finset Loc}
    (hreal : ∀ Pf, G.IsPauliFault Φ Pf → RealizesEC S Gf Φ.card (G.pauliBranch Pf))
    {N : Loc → Matrix (Q → F2) (Q → F2) ℂ} (hN : G.IsFaultFamily Φ N) :
    Gadget.IsFTECH F z t (G.eval N) Φ.card :=
  Gadget.mem_ftecSpace.1 (G.mem_of_forall_pauli (fun Pf hPf =>
    Gadget.mem_ftecSpace.2 ((hreal Pf hPf).isFTECH F z hMin hd hGf)) hN)

/-- **Theorem 12.5 in Hilbert space for the Steane EC circuit, arbitrary CP faults.** Let `C` be
a CSS code of distance at least `2 t + 1`, `δX`, `δZ` bounded syndrome decoders for check matrices
`HX`, `HZ` of `C_X^⊥` and `C_Z^⊥`, and `P0`, `Pp` preparation circuits of `|0̄⟩` and `|+̄⟩` whose
Pauli branches realize frame preparation gadgets `A0`, `Ap` satisfying PPP and PCP. For all
records `mA`, `mB` of the two transversal measurements, every fault path `Φ` of the Steane EC
circuit (preparation, gate, measurement and correction locations) and every choice of Kraus
operators of arbitrary CP maps at the locations of `Φ` (supported on their qubits; multiples of
the identity elsewhere), the Kraus operator of the noisy Steane EC circuit satisfies the Hilbert
ECRP and ECCP with `#Φ` faults, for every frame of least weight of the code. -/
theorem steaneCircuit_hilbert_isFTECH [Fintype κ] [DecidableEq κ] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {t : ℕ} {δX : (ρX → F2) → ι → F2}
    {δZ : (ρZ → F2) → ι → F2} {Φ0 Φp : Type*} {A0 : PrepGadget ι Φ0} {Ap : PrepGadget ι Φp}
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδX : IsWordDecoder HX t δX)
    (hδZ : IsWordDecoder HZ t δZ) (h0P : A0.IsPPP C.toStabCode.hat t)
    (h0C : A0.IsPCP (zeroHat C) t) (hpP : Ap.IsPPP C.toStabCode.hat t)
    (hpC : Ap.IsPCP (plusHat C) t) [Finite L0] [Finite Lp] {P0 : LocGadget ι L0 ((ι → F2) → ℂ)}
    {Pp : LocGadget ι Lp ((ι → F2) → ℂ)}
    (hP0 : ∀ (Ψ : Finset L0) (Pf : L0 → Pauli ι), P0.IsPauliFault Ψ Pf →
      RealizesPrep A0 Ψ.card (zeroState C) (P0.pauliBranch Pf))
    (hPp : ∀ (Ψ : Finset Lp) (Pf : Lp → Pauli ι), Pp.IsPauliFault Ψ Pf →
      RealizesPrep Ap Ψ.card (plusState C) (Pp.pauliBranch Pf))
    (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (mA mB : ι → F2) {Φ : Finset (SteaneLoc ι L0 Lp)} {A : SteaneLoc ι L0 Lp → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ}
    (hK : (steaneCircuit HX HZ δX δZ P0 Pp mA mB).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((steaneCircuit HX HZ δX δZ P0 Pp mA mB).krausOp K a) Φ.card :=
  isFTECH_of_realizesEC' _ F z hMin hd (steaneEC_isFTEC hHX hHZ hd hδX hδZ h0P h0C hpP hpC)
    (fun _ hPf => steaneCircuit_realizesEC C HX HZ δX δZ hP0 hPp mA mB hPf) (hK a)

end SteaneHilbert

/-! ### An ideal preparation with arbitrary faults, and Theorem 12.5 unconditionally -/

section IdealPrep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M ↦ M ζ`, linear in `M`. -/
noncomputable def applyLin {Q : Type*} [Fintype Q] [DecidableEq Q] (ζ : (Q → F2) → ℂ) :
    Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] ((Q → F2) → ℂ) where
  toFun M := M *ᵥ ζ
  map_add' M N := Matrix.add_mulVec M N ζ
  map_smul' c M := Matrix.smul_mulVec c M ζ

/-- **The ideal preparation of `ζ` followed by one fault location on each qubit**, as a
preparation circuit with locations: `N ↦ (∏ᵢ N i) ζ`, `supp i = {i}`. -/
noncomputable def idealPrep {Q : Type*} [Fintype Q] [DecidableEq Q] (ζ : (Q → F2) → ℂ) :
    LocGadget Q Q ((Q → F2) → ℂ) where
  supp q := {q}
  eval := (applyLin ζ).compMultilinearMap (prodML Q _)

/-- A Pauli operator is a phase times the operator of its symplectic vector. -/
theorem toMatrix_eq_smul_ofSymp {Q : Type*} [Fintype Q] [DecidableEq Q] (P : Pauli Q) :
    ∃ c : ℂ, Pauli.toMatrix P = c • Pauli.toMatrix (GenPauli.ofSymp P.toSymp) := by
  obtain ⟨a, ha⟩ := exists_eq_scalar_mul_of_toSymp_eq (P := P)
    (P' := GenPauli.ofSymp P.toSymp) (GenPauli.toSymp_ofSymp _).symm
  refine ⟨Complex.I ^ a.val, ?_⟩
  conv_lhs => rw [ha]
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- A Pauli branch of the ideal preparation with faults: the product of the faults is supported
on the fault path. -/
theorem idealPrep_support {Q : Type*} [Fintype Q] [DecidableEq Q] {ζ : (Q → F2) → ℂ}
    {Ψ : Finset Q} {Pf : Q → Pauli Q} (hPf : (idealPrep ζ).IsPauliFault Ψ Pf) :
    (lprod Pf).support ⊆ Ψ := by
  intro q hq
  obtain ⟨l, hl, hql⟩ := mem_support_lprod (supp := fun q => {q}) hPf.1 hPf.2 hq
  rw [Finset.mem_singleton.1 hql]
  exact hl

/-- **The ideal preparation with faults realizes `PrepGadget.idealWithError`**: each Pauli branch
on the fault path `Ψ` is a phase times the frame state of the product of its faults, of weight at
most `#Ψ`. -/
theorem idealPrep_realizesPrep (ζ : (ι → F2) → ℂ) {Ψ : Finset ι} {Pf : ι → Pauli ι}
    (hPf : (idealPrep ζ).IsPauliFault Ψ Pf) :
    RealizesPrep (PrepGadget.idealWithError ι) Ψ.card ζ ((idealPrep ζ).pauliBranch Pf) := by
  obtain ⟨c, hc⟩ := toMatrix_eq_smul_ofSymp (lprod Pf)
  refine ⟨(lprod Pf).toSymp, Finset.card_le_card (idealPrep_support hPf), c, ?_⟩
  change applyLin ζ (prodML ι _ fun l => Pauli.toMatrix (Pf l)) = _
  rw [prodML_toMatrix_lprod]
  change Pauli.toMatrix (lprod Pf) *ᵥ ζ = _
  rw [hc, Matrix.smul_mulVec]
  rfl

end IdealPrep

section SteaneIdeal

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.5 in Hilbert space, unconditionally.** Every CSS code of distance at least
`2 t + 1` has check matrices `HX`, `HZ` of `C_X^⊥` and `C_Z^⊥` such that the Steane EC circuit
with the minimum-weight decoders and with ancillas from the ideal preparation of `|0̄⟩` and `|+̄⟩`
followed by a fault location on each ancilla qubit satisfies the Hilbert ECRP and ECCP: for all
records of the two transversal measurements, every fault path `Φ` and every choice of Kraus
operators of arbitrary CP maps at the locations of `Φ`, its Kraus operator is a Hilbert FTEC
branch with `#Φ` faults, for every frame of least weight. -/
theorem exists_steaneCircuit_hilbert_isFTECH [Fintype κ] [DecidableEq κ] (C : CSSCode ι)
    {t : ℕ} (hd : C.toStabCode.DistGE (2 * t + 1)) :
    ∃ (rX rZ : ℕ) (HX : Matrix (Fin rX) ι F2) (HZ : Matrix (Fin rZ) ι F2),
      LinearCode.ofCheck HX = C.C_X.dual ∧ LinearCode.ofCheck HZ = C.C_Z.dual ∧
      ∀ (F : C.toStabCode.Frame lam κ) (z : F.toLogicalFrame.ZeroState), F.IsMinWeight →
        ∀ (mA mB : ι → F2) (Φ : Finset (SteaneLoc ι ι ι)) (A : SteaneLoc ι ι ι → Type*)
          (K : ∀ l, A l → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ),
          (steaneCircuit HX HZ (LinearCode.minWeightDecoder HX) (LinearCode.minWeightDecoder HZ)
            (idealPrep (zeroState C)) (idealPrep (plusState C)) mA mB).IsKrausFault Φ K →
          ∀ a : ∀ l, A l, Gadget.IsFTECH F z t
            ((steaneCircuit HX HZ (LinearCode.minWeightDecoder HX)
              (LinearCode.minWeightDecoder HZ) (idealPrep (zeroState C))
              (idealPrep (plusState C)) mA mB).krausOp K a) Φ.card := by
  have hle : ∀ L : LinearCode F2 ι, Module.finrank F2 L ≤ Fintype.card ι := fun L =>
    (Submodule.finrank_le L).trans (Module.finrank_fintype_fun_eq_card F2).le
  obtain ⟨HX, -, hHX⟩ := LinearCode.exists_check C.C_X.dual
    (r := Fintype.card ι - Module.finrank F2 C.C_X.dual) (by have := hle C.C_X.dual; omega)
  obtain ⟨HZ, -, hHZ⟩ := LinearCode.exists_check C.C_Z.dual
    (r := Fintype.card ι - Module.finrank F2 C.C_Z.dual) (by have := hle C.C_Z.dual; omega)
  refine ⟨_, _, HX, HZ, hHX, hHZ, fun F z hMin mA mB Φ A K hK a => ?_⟩
  exact steaneCircuit_hilbert_isFTECH C hHX hHZ hd (isWordDecoder_minWeightDecoder HX t)
    (isWordDecoder_minWeightDecoder HZ t) (PrepGadget.idealWithError_isPPP t)
    (PrepGadget.idealWithError_isPCP _ t) (PrepGadget.idealWithError_isPPP t)
    (PrepGadget.idealWithError_isPCP _ t) (fun _ _ hPf => idealPrep_realizesPrep _ hPf)
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf) F z hMin mA mB hK a

end SteaneIdeal

end ECCircuit

end PauliFrame
