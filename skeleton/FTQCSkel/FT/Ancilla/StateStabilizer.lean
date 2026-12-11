/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCliffordTeleport
import FTQCLean.FT.HilbertShorEC

/-!
# The stabilizer of an ancilla state and the states close to it

The ancilla of the teleportation gadget of a logical Clifford gate `U` is the two-block state
`(I ⊗ Ū)|Φ̄⟩` (`PauliFrame.ECCircuit.cliffordAncState`). To prepare it by the Shor preparation
circuit of Theorem 13.1 one needs its stabilizer, and to feed the prepared state to the
teleportation one needs a description of the prepared state that does not mention a frame.

* `nearSpace ζ s`: the states within `s` Pauli errors of the state `ζ`, the span of the states
  `E ζ` with `E` a Pauli operator of weight at most `s`.
* `stateStab ζ`: the stabilizer of the state `ζ`, the Pauli operators fixing `ζ`.
* `isStateHat_stateStab_cliffordAncState`: the stabilizer of `(I ⊗ Ū)|Φ̄⟩` is the stabilizer of a
  state, for every operator `Ū` that acts on the Pauli frame of the code by a map `w`.
* `errorSpace_stateStab`: when `stateStab ζ` is the stabilizer of a state, its states with at most
  `s` errors are the states within `s` Pauli errors of `ζ`.
* `Gadget.IsPrep.mem_nearSpace`: the output of a fault-tolerant preparation with `s ≤ t` faults is
  within `s` Pauli errors of the encoded state.

The first block of `(I ⊗ Ū)|Φ̄⟩` lies in the complex conjugate of the code, whose stabilizer
consists of the transposes of the elements of the stabilizer of the code. The two-block code is
therefore not used here: Theorem 13.1 is applied to the stabilizer of the state itself.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.1.2 (Theorem 13.1), Section 13.1.3 (Theorem 13.2, Figure 13.4), Definition 10.7.
-/

open Matrix

namespace PauliFrame

namespace Ancilla

open PauliFrame.ECCircuit

section Near

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **The states within `s` Pauli errors of `ζ`**: the span of the states `E ζ` with `E` a Pauli
operator of weight at most `s` (the range of the `s`-filter of Definition 10.7 for the
one-dimensional code spanned by `ζ`). -/
def nearSpace (ζ : (Q → F2) → ℂ) (s : ℕ) : Submodule ℂ ((Q → F2) → ℂ) :=
  Submodule.span ℂ {φ | ∃ E : Pauli Q, E.weight ≤ s ∧ φ = Pauli.toMatrix E *ᵥ ζ}

theorem toMatrix_mulVec_mem_nearSpace {E : Pauli Q} {s : ℕ} (hE : E.weight ≤ s)
    (ζ : (Q → F2) → ℂ) : Pauli.toMatrix E *ᵥ ζ ∈ nearSpace ζ s :=
  Submodule.subset_span ⟨E, hE, rfl⟩

theorem self_mem_nearSpace (ζ : (Q → F2) → ℂ) (s : ℕ) : ζ ∈ nearSpace ζ s := by
  have h := toMatrix_mulVec_mem_nearSpace (E := (1 : Pauli Q)) (s := s) (by simp) ζ
  rwa [map_one, Matrix.one_mulVec] at h

theorem nearSpace_mono (ζ : (Q → F2) → ℂ) {s s' : ℕ} (h : s ≤ s') :
    nearSpace ζ s ≤ nearSpace ζ s' :=
  Submodule.span_mono fun _ ⟨E, hE, hφ⟩ => ⟨E, hE.trans h, hφ⟩

/-- The Pauli operators fixing the state `ζ`, as a subgroup of the Pauli group. -/
def fixer (ζ : (Q → F2) → ℂ) : Subgroup (Pauli Q) where
  carrier := {P | Pauli.toMatrix P *ᵥ ζ = ζ}
  mul_mem' {a b} ha hb := by
    have ha' : Pauli.toMatrix a *ᵥ ζ = ζ := ha
    have hb' : Pauli.toMatrix b *ᵥ ζ = ζ := hb
    change Pauli.toMatrix (a * b) *ᵥ ζ = ζ
    rw [map_mul, ← Matrix.mulVec_mulVec, hb', ha']
  one_mem' := by
    change Pauli.toMatrix 1 *ᵥ ζ = ζ
    rw [map_one, Matrix.one_mulVec]
  inv_mem' {a} ha := by
    have ha' : Pauli.toMatrix a *ᵥ ζ = ζ := ha
    have h : Pauli.toMatrix a⁻¹ *ᵥ (Pauli.toMatrix a *ᵥ ζ) = ζ := by
      rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    rwa [ha'] at h

theorem mem_fixer {ζ : (Q → F2) → ℂ} {P : Pauli Q} :
    P ∈ fixer ζ ↔ Pauli.toMatrix P *ᵥ ζ = ζ :=
  Iff.rfl

theorem neg_one_notMem_fixer {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) : (-1 : Pauli Q) ∉ fixer ζ := by
  intro h
  rw [mem_fixer, Pauli.toMatrix_neg, map_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h
  exact hζ (funext fun x => CharZero.neg_eq_self_iff.1 (congrFun h x))

open Classical in
/-- **The stabilizer of the state `ζ`**: the Pauli operators fixing `ζ`. For `ζ = 0`, which every
operator fixes, it is the trivial stabilizer. -/
noncomputable def stateStab (ζ : (Q → F2) → ℂ) : StabCode Q :=
  if h : ζ = 0 then ⊥ else StabCode.ofSubgroup (fixer ζ) (neg_one_notMem_fixer h)

theorem mem_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) {P : Pauli Q} :
    P ∈ stateStab ζ ↔ Pauli.toMatrix P *ᵥ ζ = ζ := by
  unfold stateStab
  rw [dite_eq_right_of_eq_false (eq_false hζ)]
  rfl

/-- A nonzero state lies in the code space of its stabilizer. -/
theorem mem_codeSpace_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0) :
    ζ ∈ (stateStab ζ).codeSpace :=
  StabCode.mem_codeSpace.2 fun _ hP => (mem_stateStab hζ).1 hP

/-- When the stabilizer of a nonzero state `ζ` is the stabilizer of a state (its classes form a
self-dual subspace), its code space is the line spanned by `ζ`. -/
theorem codeSpace_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) :
    (stateStab ζ).codeSpace = Submodule.span ℂ {ζ} := by
  have h1 := Symp.finrank_add_finrank_dual (stateStab ζ).hat
  rw [le_antisymm hT.dual_le hT.le_dual] at h1
  have h2 := (stateStab ζ).rank_add_numLogical
  rw [StabCode.rank] at h2
  have h3 : Module.finrank ℂ (stateStab ζ).codeSpace = 1 :=
    (StabCode.finrank_codeSpace_eq_one_iff _).2 (by omega)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (mem_codeSpace_stateStab hζ)
  · rw [h3, finrank_span_singleton hζ]

/-- When the stabilizer of a nonzero state `ζ` is the stabilizer of a state, its states with at
most `s` errors (Definition 10.7) are the states within `s` Pauli errors of `ζ`. -/
theorem errorSpace_stateStab {ζ : (Q → F2) → ℂ} (hζ : ζ ≠ 0)
    (hT : IsStateHat (stateStab ζ).hat) (s : ℕ) :
    (stateStab ζ).errorSpace s = nearSpace ζ s := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨E, hE, ψ, hψ, rfl⟩
    rw [codeSpace_stateStab hζ hT, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (toMatrix_mulVec_mem_nearSpace hE ζ)
  · rintro _ ⟨E, hE, rfl⟩
    exact StabCode.toMatrix_mulVec_mem_errorSpace hE (mem_codeSpace_stateStab hζ)

end Near

section CliffordAncilla

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

omit [Fintype ι] [DecidableEq ι] in
/-- A vectorized operator determines the operator: `Γ_A(a, c) = A(c, a)` for the two-block
configuration carrying `a` on block `0` and `c` on block `1`. -/
theorem vecState_injective :
    Function.Injective (vecState : Matrix (ι → F2) (ι → F2) ℂ → (Fin 2 × ι → F2) → ℂ) := by
  intro A B h
  ext c a
  have := congrFun h (fun p => if p.1 = 0 then a p.2 else c p.2)
  simpa [vecState] using this

/-- The ancilla state `(I ⊗ Ū)|Φ̄⟩` of the encoded gate `Ū = enc U enc†` of a unitary logical gate
`U` is not zero. -/
theorem cliffordAncState_encodedGate_ne_zero {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) {U : Matrix (lam → F2) (lam → F2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (lam → F2) ℂ) :
    cliffordAncState S (encodedGate F z U) ≠ 0 := by
  intro h
  have h0 : encodedGate F z U * S.projector = 0 :=
    vecState_injective (h.trans (by funext u; simp [vecState]))
  have hP : S.projector * F.encoderMatrix z = F.encoderMatrix z :=
    matrix_eq_of_forall_mulVec fun v => by
      rw [← Matrix.mulVec_mulVec, StabCode.projector_eq_projMatrix]
      exact Submodule.projMatrix_mulVec_of_mem _ (encoderMatrix_mulVec_mem_codeSpace F z v)
  have hU0 : U = 0 := by
    have h1 := congrArg (fun M => (F.encoderMatrix z)ᴴ * (M * F.encoderMatrix z)) h0
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_assoc, hP] at h1
    rwa [encodedGate_mul_encoderMatrix, ← Matrix.mul_assoc,
      F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mul] at h1
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  rw [hU0, mul_zero] at h2
  exact zero_ne_one h2

-- SKEL unit=g13.ancilla_stabilizer size=L route=(Pᵀ ⊗ P_q) vec(ŪΠ) = vec(P_q ŪΠ P), dimension 2n
/-- **The stabilizer of the ancilla of a teleported gate** (Section 13.1.3, Figure 13.4). Let
`Ū` map the code space of `S` to itself and act on its Pauli frame by `w`
(`ImplementsAction S Ū w`), and let the two-block state `(I ⊗ Ū)|Φ̄⟩` be nonzero. Then the Pauli
operators fixing this state form the stabilizer of a state: their classes are a self-dual
subspace of the symplectic space of the two blocks. -/
theorem isStateHat_stateStab_cliffordAncState {S : StabCode ι}
    {Ubar : Matrix (ι → F2) (ι → F2) ℂ} {w : Symp ι F2 →+ Symp ι F2}
    (hU : ImplementsAction S Ubar w) (hΓ : cliffordAncState S Ubar ≠ 0) :
    IsStateHat (stateStab (cliffordAncState S Ubar)).hat := by
  sorry

-- SKEL unit=g13.ancilla_stabilizer size=S route=isStateHat_stateStab_cliffordAncState at Ū = 1
/-- The stabilizer of the encoded Bell pair `|Φ̄⟩` of a stabilizer code is the stabilizer of a
state (Section 12.4.1). -/
theorem isStateHat_stateStab_bellState (S : StabCode ι) :
    IsStateHat (stateStab (bellState S)).hat := by
  sorry

end CliffordAncilla

end Ancilla

end PauliFrame

namespace Gadget

open PauliFrame.Ancilla

variable {ι lam κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **The output of a fault-tolerant preparation is close to the encoded state** (Definitions
10.12 and 10.7). For a frame of least weight, a state satisfying the preparation properties PPP
and PCP for the logical state `v` with `s ≤ t` faults is within `s` Pauli errors of the encoded
state `enc v`. -/
theorem IsPrep.mem_nearSpace [Finite κ] {S : StabCode ι} {F : S.Frame lam κ}
    {z : F.toLogicalFrame.ZeroState} (hMin : F.IsMinWeight) {t s : ℕ} {v : (lam → F2) → ℂ}
    {ψ : (ι → F2) → ℂ} (h : Gadget.IsPrep F z t v ψ s) (hs : s ≤ t) :
    ψ ∈ nearSpace (F.encoderMatrix z *ᵥ v) s := by
  classical
  cases nonempty_fintype κ
  rw [Gadget.eq_sum_dec_mulVec F z ψ]
  refine Submodule.sum_mem _ fun u _ => ?_
  by_cases hu : (F.dec u).weight ≤ s
  · obtain ⟨c, hc⟩ := h.pcp hs u
    rw [hc, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (toMatrix_mulVec_mem_nearSpace hu _)
  · rw [Gadget.decodeKraus_mulVec_eq_zero_of_mem F z hMin (h.ppp hs) hu, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
    exact Submodule.zero_mem _

end Gadget
