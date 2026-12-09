/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.ShorTP
import FTQCLean.FT.Transversal

/-!
# Transversal gates are fault-tolerant encoded gates

A transversal single-block gate `U = ⊗ᵢ Uᵢ` with Clifford factors conjugates Pauli operators to
Pauli operators, `U P = f(P) U` for a phase-fixing automorphism `f` of the Pauli group, and acts on
each qubit separately, so that `f` does not increase weights: an error on `w` qubits before the
gate is an error on `w` qubits after it. If moreover `f` maps the stabilizer `S` onto itself,
`U` preserves the code space and acts on the encoded qubits as the unitary
`U_L = Encᴴ U Enc` (`FT.IsTransversalGate.logicalGate`).

**The gadget.** The physical locations of a transversal gate are its single-qubit gates; a Pauli
fault at a location applies a Pauli operator on that qubit after the gate. With `s` faults the
gadget realizes the single Kraus operator `G U` with `G` a Pauli operator of weight at most `s`
(`FT.transversalGadget`).

**Fault tolerance** (`FT.IsTransversalGate.isFTGate`). For a code of distance at least three with
a correction table of least weight the gadget satisfies `IsFTGate 1` for the logical gate `U_L`:
(1) an input with at most `r` errors leaves with at most `r + s` errors, since
`G U E ψ = G f(E) U ψ` with `U ψ` a code state; (2) for `r + s ≤ 1` decoding the output equals
decoding the input and applying `U_L`, since `G f(E)` is again an error of weight at most one, and
errors in distinct syndrome classes stay in distinct classes (`f` maps the normalizer onto
itself). The second part is checked on the spanning set of encoded states acted on by the
entries of the table (`FT.ShorEC.errorSpace_le_span`) and extended by sesquilinearity
(`FT.IsSesq.eq_of_mem_span`).

The transversal Hadamard and phase gates preserve weights (`PauliAut.weight_transversalH`,
`PauliAut.weight_transversalS`), so on a self-dual (doubly even) CSS code such as the Steane code
they are fault-tolerant encoded gates.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.2 (conditions (1) and (2) for gates)
and §2.1 (transversal gates: "a transversal gate maps weight-`w` errors to weight-`w` errors");
D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.1.

## Main definitions

* `FT.IsSesq`: sesquilinear maps of two vectors.
* `FT.IsTransversalGate`: a unitary acting as a weight-preserving automorphism of the Pauli
  group that preserves the stabilizer.
* `FT.IsTransversalGate.logicalGate`: its logical action.
* `FT.transversalGadget`: the gadget of a transversal gate with Pauli faults.

## Main statements

* `FT.IsSesq.eq_of_mem_span`: sesquilinear maps agreeing on a spanning set agree on its span.
* `FT.IsTransversalGate.mul_encoderMatrix`: the gate acts on encoded states as `U_L`.
* `FT.IsTransversalGate.isFTGate`: transversal gates satisfy `IsFTGate 1`.
* `FT.decodeOut_toMatrix_mul_eq`: a Pauli error of weight at most `s` does not change the
  decoding of states with at most `r` errors when `r + s ≤ 1`.
-/

open Finset Pauli Matrix

namespace FT

/-! ### Sesquilinear maps -/

section Sesq

variable {X M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A map of two vectors, linear in the first and conjugate linear in the second. -/
structure IsSesq (f : (X → ℂ) → (X → ℂ) → M) : Prop where
  add_left : ∀ u₁ u₂ v, f (u₁ + u₂) v = f u₁ v + f u₂ v
  smul_left : ∀ (a : ℂ) u v, f (a • u) v = a • f u v
  add_right : ∀ u v₁ v₂, f u (v₁ + v₂) = f u v₁ + f u v₂
  smul_right : ∀ (a : ℂ) u v, f u (a • v) = star a • f u v

namespace IsSesq

variable {f g : (X → ℂ) → (X → ℂ) → M}

theorem zero_left (hf : IsSesq f) (v : X → ℂ) : f 0 v = 0 := by
  simpa using hf.smul_left 0 0 v

theorem zero_right (hf : IsSesq f) (u : X → ℂ) : f u 0 = 0 := by
  simpa using hf.smul_right 0 u 0

/-- A sesquilinear map followed by a linear map is sesquilinear. -/
theorem comp {N : Type*} [AddCommGroup N] [Module ℂ N] (hf : IsSesq f) (L : M →ₗ[ℂ] N) :
    IsSesq fun u v ↦ L (f u v) where
  add_left u₁ u₂ v := by rw [hf.add_left, map_add]
  smul_left a u v := by rw [hf.smul_left, map_smul]
  add_right u v₁ v₂ := by rw [hf.add_right, map_add]
  smul_right a u v := by rw [hf.smul_right, map_smul]

/-- **Sesquilinear maps agreeing on a spanning set agree on its span** (Trivedi, NAT3045 (2026),
Part 3, §1.2: the diagrams are equalities on all operators supported in an error space). -/
theorem eq_of_mem_span (hf : IsSesq f) (hg : IsSesq g) {T : Set (X → ℂ)}
    (h : ∀ u ∈ T, ∀ v ∈ T, f u v = g u v) {u v : X → ℂ} (hu : u ∈ Submodule.span ℂ T)
    (hv : v ∈ Submodule.span ℂ T) : f u v = g u v := by
  have h1 : ∀ v ∈ T, f u v = g u v := fun v hv ↦ by
    induction hu using Submodule.span_induction with
    | mem u hu => exact h u hu v hv
    | zero => rw [hf.zero_left, hg.zero_left]
    | add u₁ u₂ _ _ h₁ h₂ => rw [hf.add_left, hg.add_left, h₁, h₂]
    | smul a u _ hu => rw [hf.smul_left, hg.smul_left, hu]
  induction hv using Submodule.span_induction with
  | mem v hv => exact h1 v hv
  | zero => rw [hf.zero_right, hg.zero_right]
  | add v₁ v₂ _ _ h₁ h₂ => rw [hf.add_right, hg.add_right, h₁, h₂]
  | smul a v _ hv => rw [hf.smul_right, hg.smul_right, hv]

end IsSesq

/-- The decoded output is sesquilinear in the input. -/
theorem isSesq_decodeOut {Y Λ K B : Type*} [Fintype X] [Fintype Y] [Fintype K] [Fintype B]
    (D : K → Matrix Λ Y ℂ) (W : B → Matrix Y X ℂ) : IsSesq (decodeOut D W) where
  add_left := decodeOut_add_left D W
  smul_left := decodeOut_smul_left D W
  add_right := decodeOut_add_right D W
  smul_right := decodeOut_smul_right D W

/-- The linear map `ρ ↦ A ρ Aᴴ`. -/
def conjLM {m n : Type*} [Fintype m] (A : Matrix n m ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := A * ρ * Aᴴ
  map_add' ρ σ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' a ρ := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The linear map `ρ ↦ ρ m m`. -/
def diagLM {m : Type*} (i : m) : Matrix m m ℂ →ₗ[ℂ] ℂ where
  toFun ρ := ρ i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mul_vecMulVec_star_mul_conjTranspose {m n : Type*} [Fintype m] (A : Matrix n m ℂ)
    (a b : m → ℂ) : A * vecMulVec a (star b) * Aᴴ = vecMulVec (A *ᵥ a) (star (A *ᵥ b)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

end Sesq

/-! ### Weights under transversal Clifford gates -/

end FT

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal Hadamard preserves weights** (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
theorem weight_transversalH (P : Pauli ι) : (transversalH ι P).weight = P.weight := by
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  congr 1
  ext i
  simp only [transversalH_apply, GenPauli.mem_support]
  exact or_comm

/-- **The transversal phase gate preserves weights** (Trivedi, NAT3045 (2026), Part 3, §2.1). -/
theorem weight_transversalS (P : Pauli ι) : (transversalS ι P).weight = P.weight := by
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  congr 1
  ext i
  simp only [transversalS_apply, GenPauli.mem_support]
  change P.x i ≠ 0 ∨ P.z i + P.x i ≠ 0 ↔ _
  rcases F2.eq_zero_or_eq_one (P.x i) with h | h <;> rw [h]
  · simp
  · simp

end PauliAut

namespace FT

/-! ### Transversal gates -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A transversal gate for a stabilizer code** (Trivedi, NAT3045 (2026), Part 3, §2.1; Gottesman,
Definition 11.1 and Theorem 11.3, Sections 11.1-11.2): a unitary `U` on the block that conjugates
every Pauli operator `P` to `f P` for a phase-fixing automorphism `f` of the Pauli group which does
not increase weights (a transversal gate maps weight-`w` errors to weight-`w` errors) and maps the
stabilizer onto itself. -/
structure IsTransversalGate (S : StabCode ι) (U : Matrix (ι → F2) (ι → F2) ℂ)
    (f : PauliAut ι) : Prop where
  conjTranspose_mul_self : Uᴴ * U = 1
  mul_toMatrix : ∀ P : Pauli ι, U * toMatrix P = toMatrix (f P) * U
  weight_le : ∀ P : Pauli ι, (f P).weight ≤ P.weight
  mapAut_eq : S.mapAut f = S

namespace IsTransversalGate

variable {S : StabCode ι} {U : Matrix (ι → F2) (ι → F2) ℂ} {f : PauliAut ι}
  (hU : IsTransversalGate S U f)
include hU

theorem apply_mem {Q : Pauli ι} (hQ : Q ∈ S) : f Q ∈ S := by
  have h : f Q ∈ S.mapAut f := StabCode.mem_mapAut.mpr (by rwa [PauliAut.inv_apply_apply])
  rwa [hU.mapAut_eq] at h

theorem inv_apply_mem {Q : Pauli ι} (hQ : Q ∈ S) : f⁻¹ Q ∈ S := by
  rw [← hU.mapAut_eq] at hQ
  exact StabCode.mem_mapAut.mp hQ

/-- The automorphism of a transversal gate reflects the normalizer. -/
theorem mem_normalizer_of_apply {N : Pauli ι} (hN : f N ∈ S.normalizer) : N ∈ S.normalizer := by
  intro Q hQ
  have h := hN (f Q) (hU.apply_mem hQ)
  exact (f.injective (by rw [map_mul, map_mul]; exact h) : Q * N = N * Q)

/-- A transversal gate preserves the code space. -/
theorem mulVec_mem_codeSpace {ψ : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) :
    U *ᵥ ψ ∈ S.codeSpace := by
  intro P hP
  have h := hU.mul_toMatrix (f⁻¹ P)
  rw [PauliAut.apply_inv_apply] at h
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, hψ _ (hU.inv_apply_mem hP)]

/-- A transversal gate maps a code state with the error `E` to a code state with the error
`f E`. -/
theorem mulVec_toMatrix_mulVec (E : Pauli ι) (ψ : (ι → F2) → ℂ) :
    U *ᵥ (toMatrix E *ᵥ ψ) = toMatrix (f E) *ᵥ (U *ᵥ ψ) := by
  rw [mulVec_mulVec, hU.mul_toMatrix, ← mulVec_mulVec]

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam] (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

omit hU in
/-- **The logical action of a transversal gate** (Trivedi, NAT3045 (2026), Part 3, §2.1): the
operator `Encᴴ U Enc` on the logical qubits. -/
noncomputable def logicalGate (_hU : IsTransversalGate S U f) : Matrix (lam → F2) (lam → F2) ℂ :=
  (F.encoderMatrix z)ᴴ * U * F.encoderMatrix z

/-- **A transversal gate acts on encoded states as its logical action**:
`U Enc = Enc U_L`. -/
theorem mul_encoderMatrix : U * F.encoderMatrix z = F.encoderMatrix z * hU.logicalGate F z := by
  refine ext_iff_mulVec.mpr fun φ ↦ ?_
  have hmem : U *ᵥ (F.encoderMatrix z *ᵥ φ) ∈ S.codeSpace :=
    hU.mulVec_mem_codeSpace (ShorEC.encoderMatrix_mulVec_mem_codeSpace F z φ)
  rw [← F.toLogicalFrame.range_encoderMatrix z] at hmem
  obtain ⟨a, ha⟩ := hmem
  change F.encoderMatrix z *ᵥ a = _ at ha
  calc (U * F.encoderMatrix z) *ᵥ φ = F.encoderMatrix z *ᵥ a := by rw [← mulVec_mulVec, ha]
    _ = F.encoderMatrix z *ᵥ (((F.encoderMatrix z)ᴴ * F.encoderMatrix z) *ᵥ a) := by
        rw [F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z, one_mulVec]
    _ = (F.encoderMatrix z * hU.logicalGate F z) *ᵥ φ := by
        simp only [logicalGate, ← mulVec_mulVec]
        rw [ha]

/-- The logical action of a transversal gate is unitary. -/
theorem conjTranspose_logicalGate_mul_self :
    (hU.logicalGate F z)ᴴ * hU.logicalGate F z = 1 := by
  have h := hU.mul_encoderMatrix F z
  have e : (hU.logicalGate F z)ᴴ = (F.encoderMatrix z)ᴴ * Uᴴ * F.encoderMatrix z := by
    rw [logicalGate, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ U,
    hU.conjTranspose_mul_self, Matrix.mul_one,
    F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z]

end IsTransversalGate

/-! ### The gadget of a transversal gate -/

/-- **The gadget of a transversal gate with Pauli faults** (Trivedi, NAT3045 (2026), Part 3,
§1.2 and §2.1): its locations are the single-qubit gates, a fault applies a Pauli operator on the
qubit of its location after the gate, so that with `s` faults it realizes the single Kraus
operator `G U` with `G` a Pauli operator of weight at most `s`. -/
def transversalGadget (U : Matrix (ι → F2) (ι → F2) ℂ) : Gadget ℕ (ι → F2) (ι → F2) Unit :=
  fun s ↦ {W | ∃ G : Pauli ι, G.weight ≤ s ∧ W = fun _ ↦ toMatrix G * U}

/-- The Kraus families of the gadget of a unitary gate are trace preserving. -/
theorem sum_conjTranspose_mul_self_of_mem_transversalGadget {U : Matrix (ι → F2) (ι → F2) ℂ}
    (hU : Uᴴ * U = 1) {s : ℕ} {W : Unit → Matrix (ι → F2) (ι → F2) ℂ}
    (hW : W ∈ transversalGadget U s) : ∑ c, (W c)ᴴ * W c = 1 := by
  obtain ⟨G, -, rfl⟩ := hW
  rw [Fintype.sum_unique, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix G)ᴴ,
    ShorEC.conjTranspose_toMatrix_mul_self, Matrix.one_mul, hU]

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- Decoding two encoded states with Pauli errors of different syndromes gives zero: the ideal
decoder measures the syndrome. -/
theorem decodeOut_idK_eq_zero_of_syndrome_ne {E E' : Pauli ι} (h : F.syndrome E ≠ F.syndrome E')
    (φ φ' : (lam → F2) → ℂ) :
    decodeOut (F.decodeKraus z) (idK (ι → F2)) (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ φ))
      (toMatrix E' *ᵥ (F.encoderMatrix z *ᵥ φ')) = 0 := by
  rw [decodeOut_idK]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [ShorEC.decodeKraus_mulVec, ShorEC.decodeKraus_mulVec]
  by_cases hk : k = F.syndrome E
  · rw [ite_eq_right (fun h' ↦ h (hk.symm.trans h')), star_zero, vecMulVec_zero]
  · rw [ite_eq_right hk, zero_vecMulVec]

omit [Fintype lam] [DecidableEq lam] [DecidableEq κ] in
/-- The decoded output of the family of one operator is the decoded output of its images. -/
theorem decodeOut_single (D : κ → Matrix (lam → F2) (ι → F2) ℂ) (M : Matrix (ι → F2) (ι → F2) ℂ)
    (u v : (ι → F2) → ℂ) :
    decodeOut D (fun _ : Unit ↦ M) u v = decodeOut D (idK (ι → F2)) (M *ᵥ u) (M *ᵥ v) := by
  rw [decodeOut_eq_sum_idK, Fintype.sum_unique]

/-- **Correctness of a transversal gate with faults** (Trivedi, NAT3045 (2026), Part 3, §1.2,
condition (2) for gates). For a code of distance at least three with a table of least weight, a
transversal gate `U` followed by a Pauli error `G` of weight at most `s`, on inputs with at most
`r` errors and `r + s ≤ 1`, decodes to the logical action `U_L` applied to the decoded input. -/
theorem IsTransversalGate.decodeOut_eq {U : Matrix (ι → F2) (ι → F2) ℂ} {f : PauliAut ι}
    (hU : IsTransversalGate S U f) (hmin : F.IsMinWeight) (hd : S.DistGE 3) {r s : ℕ}
    (hrs : r + s ≤ 1) {G : Pauli ι} (hG : G.weight ≤ s) {u v : (ι → F2) → ℂ}
    (hu : u ∈ S.errorSpace r) (hv : v ∈ S.errorSpace r) :
    decodeOut (F.decodeKraus z) (fun _ : Unit ↦ toMatrix G * U) u v =
      hU.logicalGate F z * decodeOut (F.decodeKraus z) (idK (ι → F2)) u v *
        (hU.logicalGate F z)ᴴ := by
  have hu' := ShorEC.errorSpace_le_span F z hmin hd (r := r) (by omega) hu
  have hv' := ShorEC.errorSpace_le_span F z hmin hd (r := r) (by omega) hv
  refine (isSesq_decodeOut _ _).eq_of_mem_span
    ((isSesq_decodeOut _ _).comp (conjLM (hU.logicalGate F z))) ?_ hu' hv'
  rintro _ ⟨s₁, φ, hs₁, rfl⟩ _ ⟨s₂, φ', hs₂, rfl⟩
  change _ = hU.logicalGate F z * _ * (hU.logicalGate F z)ᴴ
  have hact : ∀ (t : κ → F2) (ψ : (lam → F2) → ℂ),
      (toMatrix G * U) *ᵥ (toMatrix (F.dec t) *ᵥ (F.encoderMatrix z *ᵥ ψ)) =
        toMatrix (G * f (F.dec t)) *ᵥ (F.encoderMatrix z *ᵥ (hU.logicalGate F z *ᵥ ψ)) := by
    intro t ψ
    rw [← mulVec_mulVec, hU.mulVec_toMatrix_mulVec,
      show U *ᵥ (F.encoderMatrix z *ᵥ ψ) = F.encoderMatrix z *ᵥ (hU.logicalGate F z *ᵥ ψ) by
        rw [mulVec_mulVec, hU.mul_encoderMatrix F z, ← mulVec_mulVec], map_mul, ← mulVec_mulVec]
  rw [decodeOut_single, hact, hact]
  by_cases hs : s₁ = s₂
  · subst hs
    have hw : (G * f (F.dec s₁)).weight ≤ 1 := by
      have h1 := GenPauli.weight_mul_le G (f (F.dec s₁))
      have h2 := hU.weight_le (F.dec s₁)
      omega
    rw [ShorEC.decodeOut_toMatrix_encoder_of_weight_le_one F z hmin hd hw,
      ShorEC.decodeOut_toMatrix_encoder_of_weight_le_one F z hmin hd (by omega),
      mul_vecMulVec_star_mul_conjTranspose]
  · have hsyn : F.syndrome (G * f (F.dec s₁)) ≠ F.syndrome (G * f (F.dec s₂)) := by
      intro h
      apply hs
      simp only [StabCode.Frame.syndrome, syndrome_mul] at h
      have h' := add_left_cancel h
      have hN : (F.dec s₁)⁻¹ * F.dec s₂ ∈ S.normalizer := by
        refine hU.mem_normalizer_of_apply ?_
        rw [← F.isBasis.isGeneratedBy.syndrome_eq_zero_iff, map_mul, map_inv, syndrome_mul,
          syndrome_inv, h']
        exact F2.vec_add_self _
      rw [← F.isBasis.isGeneratedBy.syndrome_eq_zero_iff, syndrome_mul, syndrome_inv,
        F.syndrome_dec, F.syndrome_dec] at hN
      have := congrArg (· + s₂) hN
      simpa [add_assoc, F2.vec_add_self] using this
    rw [decodeOut_idK_eq_zero_of_syndrome_ne F z hsyn,
      decodeOut_idK_eq_zero_of_syndrome_ne F z (by simpa [F.syndrome_dec] using hs),
      Matrix.mul_zero, Matrix.zero_mul]

/-- **Transversal gates are fault tolerant** (Trivedi, NAT3045 (2026), Part 3, §1.2, conditions
(1) and (2) for gates, and §2.1). For a stabilizer code of distance at least three with a table
of least weight, the gadget of a transversal gate `U` with Pauli faults satisfies `IsFTGate 1`
on the register of the code, for the logical gate `U_L = Encᴴ U Enc`. -/
theorem IsTransversalGate.isFTGate {U : Matrix (ι → F2) (ι → F2) ℂ} {f : PauliAut ι}
    (hU : IsTransversalGate S U f) (hmin : F.IsMinWeight) (hd : S.DistGE 3) :
    IsFTGate 1 (F.codeReg z) (F.codeReg z) (hU.logicalGate F z) (transversalGadget U) where
  prop s r _ W hW c v hv := by
    obtain ⟨G, hG, rfl⟩ := hW
    rw [StabCode.Frame.codeReg_err] at hv ⊢
    simp only [Fintype.sum_unique] at hv ⊢
    have hle : S.errorSpace (r ()) ≤ (S.errorSpace (r default + s)).comap
        (toMatrix G * U).mulVecLin := by
      rw [StabCode.errorSpace, Submodule.span_le]
      rintro _ ⟨E, hE, ψ, hψ, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
      rw [← mulVec_mulVec, hU.mulVec_toMatrix_mulVec, mulVec_mulVec, ← map_mul]
      refine StabCode.toMatrix_mulVec_mem_errorSpace ?_ (hU.mulVec_mem_codeSpace hψ)
      have h1 := GenPauli.weight_mul_le G (f E)
      have h2 := hU.weight_le E
      change E.weight ≤ r () at hE
      change _ ≤ r () + s
      omega
    exact hle hv
  correct s r hrs W hW u hu v hv := by
    obtain ⟨G, hG, rfl⟩ := hW
    rw [StabCode.Frame.codeReg_err] at hu hv
    rw [StabCode.Frame.codeReg_dec]
    simp only [Fintype.sum_unique] at hrs
    exact hU.decodeOut_eq F z hmin hd hrs hG hu hv

/-- **A Pauli error does not change the decoding of states with few errors** (Trivedi, NAT3045
(2026), Part 3, §1.2): for a code of distance at least three with a table of least weight, if
`G` has weight at most `s` and `r + s ≤ 1`, decoding `G u, G v` equals decoding `u, v` for `u, v`
with at most `r` errors. This is the gadget of the identity gate. -/
theorem decodeOut_toMatrix_mul_eq (hmin : F.IsMinWeight) (hd : S.DistGE 3) {r s : ℕ}
    (hrs : r + s ≤ 1) {G : Pauli ι} (hG : G.weight ≤ s) {u v : (ι → F2) → ℂ}
    (hu : u ∈ S.errorSpace r) (hv : v ∈ S.errorSpace r) :
    decodeOut (F.decodeKraus z) (idK (ι → F2)) (toMatrix G *ᵥ u) (toMatrix G *ᵥ v) =
      decodeOut (F.decodeKraus z) (idK (ι → F2)) u v := by
  have hmap : S.mapAut 1 = S :=
    SetLike.ext fun P ↦ by rw [StabCode.mem_mapAut, inv_one, PauliAut.one_apply]
  have hI : IsTransversalGate S 1 1 :=
    ⟨by simp, fun P ↦ by simp, fun P ↦ le_rfl, hmap⟩
  have h := hI.decodeOut_eq F z hmin hd hrs hG hu hv
  have hL : hI.logicalGate F z = 1 := by
    rw [IsTransversalGate.logicalGate, Matrix.mul_one,
      F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z]
  rw [hL, Matrix.one_mul, conjTranspose_one, Matrix.mul_one, decodeOut_single,
    Matrix.mul_one] at h
  exact h

end FT
